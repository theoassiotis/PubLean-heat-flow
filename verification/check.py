"""Check the published source inventory, interfaces, and optional axiom output."""

from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import tomllib

from lean_lex import self_test, spans, token_hash


ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2"
MATHLIB_REV = "7bcc5e95ffc0d80d94adc6f17715f224d59d209b"
THEOREM_SUFFIXES = {"theorem11", "theorem12", "corollary13"}
TARGETS = {"HeatFlowComparator." + suffix for suffix in THEOREM_SUFFIXES}
PRODUCTION = {"HeatFlow." + suffix for suffix in THEOREM_SUFFIXES}
MODULES = {
    "challenge_module": "Verification.Comparator.Challenge",
    "solution_module": "Verification.Comparator.Solution",
}
MOD_PATHS = {
    key: "comparators/" + name.replace(".", "/") + ".lean"
    for key, name in MODULES.items()
}
INVENTORY = "verification/files.sha256"
REQUIRED = {
    ".gitignore", "README.md", "CORRESPONDENCE.md", "CORRECTIONS.md", "DEPENDENCIES.md",
    "REFERENCES.md", "THIRD_PARTY_NOTICES.md", "VERIFICATION.md", "VERIFICATION_REPORT.md",
    "CITATION.cff", "LICENSE", "lean-toolchain", "lake-manifest.json", "lakefile.toml",
    "HeatFlow.lean", "vendor/ov/lean-toolchain",
    "vendor/ov/lakefile.toml", "vendor/ov/lake-manifest.json",
    "comparators/Axioms.lean", "comparators/comparator.json", "comparators/lean4lean.json",
    "scripts/verify.sh", "scripts/verify-comparator.sh", "verification/Check.lean",
    "verification/check.py", "verification/lean_lex.py", "verification/lean-sources.json",
    "verification/statements.json", "verification/source.json", *MOD_PATHS.values(),
}
SHA256 = re.compile(r"[0-9a-f]{64}")
SHA1 = re.compile(r"[0-9a-f]{40}")
PUBLIC_GIT = re.compile(r"https://github\.com/leanprover(?:-community)?/[A-Za-z0-9_.-]+")
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)")
PRODUCTION_HOLE = {"sorry", "sorryAx", "admit", "axiom"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def load(path):
    return json.loads(read(path))


def file_hash(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def walk_payload():
    for directory, subdirectories, files in os.walk(ROOT):
        parent = Path(directory)
        for name in subdirectories + files:
            path = parent / name
            require(not path.is_symlink(), f"Symbolic link: {path.relative_to(ROOT)}")
        if parent == ROOT:
            subdirectories[:] = [name for name in subdirectories if name not in {".git", ".lake"}]
        for name in subdirectories:
            require(name not in {".git", ".lake", ".github", "__pycache__"},
                    f"Unexpected nested directory: {(parent / name).relative_to(ROOT)}")
        for name in files:
            path = parent / name
            require(path.is_file(), f"Not a regular file: {path.relative_to(ROOT)}")
            yield path.relative_to(ROOT).as_posix()


def verify_inventory():
    expected = {}
    for line in read(INVENTORY).splitlines():
        digest, path = line.split("  ", 1)
        rel = PurePosixPath(path)
        require(not rel.is_absolute() and path == rel.as_posix() and ".." not in rel.parts,
                f"Invalid inventory path: {path}")
        require(SHA256.fullmatch(digest), f"Invalid SHA-256: {path}")
        require(path not in expected and path != INVENTORY, f"Repeated inventory entry: {path}")
        expected[path] = digest
    actual = set(walk_payload())
    require(".github" not in {p.split("/")[0] for p in actual}, "Unexpected workflow directory.")
    require(actual == set(expected) | {INVENTORY},
            f"Unexpected or missing files: {sorted(actual ^ (set(expected) | {INVENTORY}))}")
    require(REQUIRED <= actual, f"Missing release files: {sorted(REQUIRED - actual)}")
    require(any(p.startswith("verification/evidence/") for p in actual), "Missing evidence directory.")
    for path, digest in expected.items():
        require(file_hash(path) == digest, f"File SHA-256 mismatch: {path}")
    print(f"Source snapshot: {len(expected)} files checked.")
    return expected


def verify_lean_sources(files):
    ledger = load("verification/lean-sources.json")
    lean_paths = {path for path in files if path.endswith(".lean")}
    require(set(ledger) == lean_paths, "Lean source ledger does not match the file inventory.")
    imports = {}
    for path, record in sorted(ledger.items()):
        source = read(path)
        require(record == {"sha256": files[path], "executable_token_sha256": token_hash(source)},
                f"Lean source contract mismatch: {path}")
        holes = [token for kind, token in spans(source)
                 if kind == "identifier" and token in PRODUCTION_HOLE]
        expected = ["sorry"] * 3 if path == MOD_PATHS["challenge_module"] else []
        require(holes == expected, f"Unexpected proof holes or axiom declarations: {path}: {holes}")
        uncommented = "".join(
            "".join("\n" if ch == "\n" else " " for ch in token)
            if kind == "comment" else token for kind, token in spans(source)
        )
        imports[path] = {name for row in IMPORT.findall(uncommented) for name in row.split()}

    modules = {}
    for path in sorted(lean_paths):
        if path.startswith("vendor/ov/"):
            rel = path.removeprefix("vendor/ov/")
        elif path.startswith("comparators/Verification/"):
            rel = path.removeprefix("comparators/")
        else:
            rel = path
        if path in {"verification/Check.lean", "comparators/Axioms.lean"}:
            continue
        module = rel.removesuffix(".lean").replace("/", ".")
        require(module not in modules, f"Duplicate module: {module}")
        modules[module] = path
    for path, names in imports.items():
        for name in names:
            if name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std", "Lake"}:
                continue
            require(name in modules, f"Missing bundled module {name}, imported by {path}")
    require(imports[MOD_PATHS["challenge_module"]] == {"HeatFlow.Definitions"},
            "Challenge must import only the reviewed mathematical definitions.")
    require(imports[MOD_PATHS["solution_module"]] ==
            {"HeatFlow.Theorem11", "HeatFlow.Theorem12", "HeatFlow.Corollary13"},
            "Unexpected Solution imports.")
    mathematical_rows = (
        f'{record["executable_token_sha256"]}  {path}\n'
        for path, record in sorted(ledger.items())
        if path == "HeatFlow.lean" or path.startswith(("HeatFlow/", "vendor/"))
    )
    digest = hashlib.sha256("".join(mathematical_rows).encode("utf-8")).hexdigest()
    print(f"Lean source contracts and bundled imports: {len(ledger)}.")
    return digest


def verify_dependencies(math_digest):
    source = load("verification/source.json")
    require(source["schema"] == 1 and source["paper"]["arxiv"] == "2608.05185v2",
            "Unrecognised source record.")
    require(source["mathematical_source_sha256"] == math_digest, "Mathematical source digest mismatch.")
    require(source["lean"] == TOOLCHAIN == read("lean-toolchain").strip()
            == read("vendor/ov/lean-toolchain").strip(), "Toolchain pin mismatch.")

    manifests = {}
    for path in ("lake-manifest.json", "vendor/ov/lake-manifest.json"):
        manifest = load(path)
        require(manifest["version"] == "1.3.0" and manifest["packagesDir"] == ".lake/packages",
                f"Unexpected Lake manifest format: {path}")
        packages = manifest["packages"]
        external = [package for package in packages if package["type"] == "git"]
        local = [package for package in packages if package["type"] != "git"]
        require(len({package["name"] for package in packages}) == len(packages),
                f"Repeated dependency entry: {path}")
        for package in external:
            require(SHA1.fullmatch(package["rev"]) and PUBLIC_GIT.fullmatch(package["url"]),
                    f"Missing exact public Git pin: {package['name']}")
        if path == "lake-manifest.json":
            require(len(local) == 1 and local[0]["type"] == "path"
                    and local[0]["name"] == "ov" and local[0]["dir"] == "vendor/ov"
                    and local[0].get("copy") is True, "Expected the local ov dependency.")
        else:
            require(not local, "Unbundled transitive local dependency.")
        manifests[path] = {p["name"]: (p["url"], p["rev"]) for p in external}

    root_pins = manifests["lake-manifest.json"]
    require(root_pins == manifests["vendor/ov/lake-manifest.json"],
            "Inconsistent external dependency pins.")
    source_specs = {p["name"]: (p["url"], p["rev"]) for p in source["external_packages"]}
    require(source_specs == root_pins and len(source_specs) == len(source["external_packages"]),
            "Source record does not match the Lake pins.")
    require(source["local_packages"] == [{"name": "ov", "path": "vendor/ov"}],
            "Unexpected local package in the source record.")
    expected_mathlib = {"name": "mathlib", "git": root_pins["mathlib"][0], "rev": MATHLIB_REV}
    require(root_pins["mathlib"][1] == MATHLIB_REV, "Unexpected Mathlib revision.")
    root_config = tomllib.loads(read("lakefile.toml"))
    vendor_config = tomllib.loads(read("vendor/ov/lakefile.toml"))
    require(root_config["require"] == [expected_mathlib, {"name": "ov", "path": "vendor/ov", "copy": True}],
            "Expected Mathlib and a local ov dependency in the root Lake file.")
    require(vendor_config["require"] == [expected_mathlib], "Unexpected companion dependencies.")
    require(vendor_config["name"] == "ov" and vendor_config["defaultTargets"] == ["OV"]
            and vendor_config["lean_lib"] == [{"name": "OV", "globs": ["OV.+"]}]
            and not (ROOT / "vendor/ov/OV.lean").exists(),
            "Expected the OV submodule source library without the umbrella module.")
    require(root_config["defaultTargets"] == ["HeatFlow"], "Default target must be HeatFlow.")
    libraries = {entry["name"]: entry for entry in root_config["lean_lib"]}
    for module in MODULES.values():
        require(libraries[module]["srcDir"] == "comparators",
                f"Unexpected source directory for {module}.")
    print(f"Local companion path and {len(root_pins)} exact public dependency pins checked.")


def signatures(source):
    declarations = {}
    for name in THEOREM_SUFFIXES:
        start = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", source)
        require(start is not None, f"Missing statement: {name}")
        end = source.index(":= by", start.end())
        declarations[name] = source[start.start():end].rstrip()
    return declarations


def verify_statements():
    ledger = load("verification/statements.json")
    require(ledger["schema"] == 1, "Unrecognised statement ledger.")
    require(len(ledger["statements"]) == 3
            and {row["declaration"] for row in ledger["statements"]} == TARGETS,
            "Statement ledger does not cover exactly the three main results.")
    for path in ledger["defining_sources"]:
        require(path in {"HeatFlow/Definitions.lean", "HeatFlow/Statements.lean"} or
                (path.startswith("HeatFlow/") and (ROOT / path).is_file()),
                f"Unexpected defining source: {path}")
    require("HeatFlow/Definitions.lean" in ledger["defining_sources"], "Missing defining source.")
    for filename in ("comparator.json", "lean4lean.json"):
        config = load("comparators/" + filename)
        require(all(config[key] == module for key, module in MODULES.items()), "Wrong Comparator modules.")
        require(len(config["theorem_names"]) == 3 and set(config["theorem_names"]) == TARGETS,
                f"Unexpected target declarations: {filename}")
        require(set(config["permitted_axioms"]) == AXIOMS and not config.get("definition_names", []),
                f"Unexpected Comparator policy: {filename}")
        expected_kernel = {"lean4lean": ["lean4lean", "--import"]} if filename == "lean4lean.json" else {}
        require(config.get("external_kernels", {}) == expected_kernel,
                f"Unexpected Comparator kernel command: {filename}")
    challenge = signatures(read(MOD_PATHS["challenge_module"]))
    solution = signatures(read(MOD_PATHS["solution_module"]))
    consumers = read("verification/Check.lean")
    for row in ledger["statements"]:
        name = row["declaration"].split(".")[-1]
        require(row["production_declaration"] == "HeatFlow." + name
                and row["proof_status"] == "proved" and row["external_mathematical_hypotheses"] == [],
                f"Unexpected production theorem metadata: {name}")
        require(challenge[name] == row["signature"], f"Statement text mismatch: {name}")
        expected_hash = row["signature_token_sha256"]
        require(token_hash(challenge[name]) == expected_hash == token_hash(solution[name]),
                f"Challenge/Solution statement mismatch: {name}")
        exact_consumer = row["signature"].replace("theorem " + name, "example", 1)
        require(exact_consumer + " := by" in consumers,
                f"Missing exact production statement consumer: {name}")
    print("Three explicit challenge/solution statements and isolated placeholders checked.")


def verify_axioms(path, scope):
    pattern = re.compile(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
    )
    reports = pattern.findall(path.read_text(encoding="utf-8"))
    expected = PRODUCTION if scope == "production" else TARGETS
    require(len(reports) == len(expected) and {name for name, _ in reports} == expected,
            f"Incomplete, duplicate or unexpected axiom results for {scope}.")
    for name, raw in reports:
        unexpected = {axiom.strip() for axiom in raw.split(",") if axiom.strip()} - AXIOMS
        require(not unexpected, f"{name}: nonstandard axioms: {sorted(unexpected)}")
    print(f"All three {scope} axiom reports use only permitted axioms.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--axiom-log", type=Path)
    parser.add_argument("--axiom-scope", choices=("production", "solution"), default="production")
    options = parser.parse_args()
    require(__debug__, "Run Python without optimization so lexer self-tests execute.")
    self_test()
    files = verify_inventory()
    verify_dependencies(verify_lean_sources(files))
    verify_statements()
    if options.axiom_log:
        verify_axioms(options.axiom_log, options.axiom_scope)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(str(error)) from error
