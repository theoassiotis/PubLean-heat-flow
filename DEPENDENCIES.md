# Dependencies

The package uses Lean `leanprover/lean4:v4.36.0-rc2`. Mathlib is pinned to
`7bcc5e95ffc0d80d94adc6f17715f224d59d209b`. The root and companion lockfiles
fix every external Git dependency by its full revision.

## Bundled companion

Lake resolves `ov` from `vendor/ov` and copies it into the package-local `.lake/packages/ov`.
This puts the companion build outputs inside the location writable by the Comparator sandbox. This contains the 186 transitive `OV`
modules imported by the Heat Flow library, with the original module names,
declarations and import paths. The eight direct companion imports supply
finite product densities, Gaussian and Hermitian matrix constructions,
spectral identities, and unitary Haar measure. The associated paper is
*Random entire functions from random polynomials with real zeros*.
[Companion paper](https://arxiv.org/abs/2202.03362v3)

The bundled Lake configuration builds the included `OV` submodules. Its
source is identified by the content hash in [vendor/ov/SOURCE.json](vendor/ov/SOURCE.json).
All public dependency entries are pinned to the same revisions in both
lockfiles. Lean and public dependencies may be fetched at first setup.
The package requires access only to those public dependencies.

[Source and exact dependency pins](verification/source.json) ·
[Third-party notices](THIRD_PARTY_NOTICES.md)
