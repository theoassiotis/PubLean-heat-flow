module

public import HeatFlow.PolynomialDiskSubmean
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! Finite-cover uniform lower bounds for polynomial disk averages from dense contacts. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace HeatFlow

/-- Dense local contacts and a common Lipschitz constant imply a pointwise
asymptotic lower bound at every point in the closure of the contact centers. -/
theorem eventually_lower_of_dense_local_contacts
    {ι : Type*} (l : Filter ι) (D : Set ℂ) (V : ℂ → ℝ) (hV : Continuous V)
    (a : ι → ℂ → ℝ) (L : ℝ≥0) (hLip : ∀ i, LipschitzWith L (a i))
    (hcontact : ∀ b ∈ D, ∀ r η : ℝ, 0 < r → 0 < η →
      ∀ᶠ i in l, ∃ z ∈ ball b r, V z - η < a i z)
    (b : ℂ) (hb : b ∈ closure D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, V b - ε < a i b := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.mp (hV.continuousAt : ContinuousAt V b) (ε/3) (by positivity)
  let r := min (δ/3) (ε/(6*((L : ℝ)+1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ/3 := min_le_left _ _
  have hrε : r*(6*((L : ℝ)+1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 6*((L : ℝ)+1))).mp (min_le_right _ _)
  obtain ⟨d, hd, hdb⟩ := Metric.mem_closure_iff.mp hb r hr
  rw [dist_comm b d] at hdb
  filter_upwards [hcontact d hd r (ε/3) hr (by positivity)] with i hi
  obtain ⟨z, hz, hza⟩ := hi
  have hzb : dist z b < 2*r := by
    have hzd : dist z d < r := hz
    exact (dist_triangle z d b).trans_lt (by linarith)
  have hzbδ : dist z b < δ := by linarith
  have hdiff := hδV hzbδ
  rw [Real.dist_eq] at hdiff
  have hvz : V b - ε/3 < V z := by linarith [abs_lt.mp hdiff |>.1]
  have hl := (hLip i).dist_le_mul z b
  rw [Real.dist_eq] at hl
  have hld : (L : ℝ)*dist z b ≤ ε/3 := by
    have hm := mul_le_mul_of_nonneg_left hzb.le L.property
    nlinarith
  have hab := (abs_le.mp hl).2
  linarith

/-- Equi-Lipschitz averages with a continuous pointwise asymptotic lower bound
have that lower bound uniformly on every compact set. -/
theorem eventually_uniform_lower_on_compact_of_pointwise
    {ι : Type*} (l : Filter ι) (K : Set ℂ) (hK : IsCompact K)
    (V : ℂ → ℝ) (hV : Continuous V) (a : ι → ℂ → ℝ)
    (L : ℝ≥0) (hLip : ∀ i, LipschitzWith L (a i))
    (hlower : ∀ b ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, V b - ε < a i b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ b ∈ K, V b - ε ≤ a i b := by
  classical
  have hδ (b : K) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℂ, dist x b.val < δ → dist (V x) (V b.val) < ε/3 :=
    Metric.continuousAt_iff.mp hV.continuousAt (ε/3) (by positivity)
  let radius : K → ℝ := fun b => min (hδ b).choose (ε/(3*((L : ℝ)+1)))
  have hrpos (b : K) : 0 < radius b := lt_min (hδ b).choose_spec.1 (by positivity)
  have hrV (b : K) {x : ℂ} (hx : dist x b.val < radius b) : dist (V x) (V b.val) < ε/3 :=
    (hδ b).choose_spec.2 x (hx.trans_le (min_le_left _ _))
  have hrL (b : K) {x : ℂ} (hx : dist x b.val < radius b) : (L : ℝ)*dist x b.val ≤ ε/3 := by
    have hrε : radius b * (3*((L : ℝ)+1)) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 3*((L : ℝ)+1))).mp (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left hx.le L.property
    have hn : 0 ≤ radius b := (hrpos b).le
    nlinarith
  obtain ⟨F, hcover⟩ := hK.elim_finite_subcover (fun b : K => ball b.val (radius b))
    (fun _ => isOpen_ball) (by
      intro b hb
      exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩, by simpa only [mem_ball, dist_self] using hrpos ⟨b,hb⟩⟩)
  have hfinite : ∀ᶠ i in l, ∀ b ∈ F, V b.val - ε/3 < a i b.val :=
    (Filter.eventually_all_finset F).mpr (fun b _ => hlower b.val b.property (ε/3) (by positivity))
  filter_upwards [hfinite] with i hi x hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hcover hx)
  obtain ⟨hbF, hxb⟩ := Set.mem_iUnion.mp hb
  have hval := hi b hbF
  have hv := hrV b hxb
  have hl := (hLip i).dist_le_mul x b.val
  rw [Real.dist_eq] at hv hl
  have hdist := hrL b hxb
  have hxV := (abs_lt.mp hv).2
  have hxa := (abs_le.mp hl).1
  linarith

/-- Dense local contacts give the uniform disk-average lower bound on compact
subsets of their closure, with no countable or uncountable event intersection. -/
theorem eventually_uniform_lower_of_dense_local_contacts
    {ι : Type*} (l : Filter ι) (D K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ closure D)
    (V : ℂ → ℝ) (hV : Continuous V) (a : ι → ℂ → ℝ)
    (L : ℝ≥0) (hLip : ∀ i, LipschitzWith L (a i))
    (hcontact : ∀ b ∈ D, ∀ r η : ℝ, 0 < r → 0 < η →
      ∀ᶠ i in l, ∃ z ∈ ball b r, V z - η < a i z)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ b ∈ K, V b - ε ≤ a i b :=
  eventually_uniform_lower_on_compact_of_pointwise l K hK V hV a L hLip
    (fun b hb ε hε => eventually_lower_of_dense_local_contacts l D V hV a L hLip hcontact b (hKD hb) ε hε)
    ε hε

/-- Version retaining a separate contact function and its submean inequality. -/
theorem eventually_uniform_lower_of_dense_contacts_submean
    {ι : Type*} (l : Filter ι) (D K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ closure D)
    (V : ℂ → ℝ) (hV : Continuous V) (u a : ι → ℂ → ℝ)
    (L : ℝ≥0) (hLip : ∀ i, LipschitzWith L (a i))
    (hcontact : ∀ b ∈ D, ∀ r η : ℝ, 0 < r → 0 < η →
      ∀ᶠ i in l, ∃ z ∈ ball b r, V z - η < u i z ∧ u i z ≤ a i z)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ b ∈ K, V b - ε ≤ a i b := by
  apply eventually_uniform_lower_of_dense_local_contacts l D K hK hKD V hV a L hLip _ ε hε
  intro b hb r η hr hη
  filter_upwards [hcontact b hb r η hr hη] with i hi
  obtain ⟨z, hz, hVz, hza⟩ := hi
  exact ⟨z, hz, hVz.trans_le hza⟩

/-- Actual monic degree-N polynomial disk averages satisfy the uniform compact
lower bound from eventual near contacts at dense centers. -/
theorem eventually_uniform_polynomial_diskAverage_lower
    (D K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ closure D)
    (V : ℂ → ℝ) (hV : Continuous V) (q : Size → Polynomial ℂ)
    (hq : ∀ N, (q N).Monic) (hdegree : ∀ N, (q N).natDegree = (N : ℕ))
    (hcontact : ∀ b ∈ D, ∀ r η : ℝ, 0 < r → 0 < η →
      ∀ᶠ N : Size in atTop, ∃ z ∈ ball b r, (q N).eval z ≠ 0 ∧
        V z - η < polynomialLogPotential N (q N) z)
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ b ∈ K, V b - ε ≤
      (Real.pi*R^2)⁻¹ * ∫ z in ball b R, polynomialLogPotential N (q N) z := by
  apply eventually_uniform_lower_of_dense_local_contacts atTop D K hK hKD V hV
    (fun N b => (Real.pi*R^2)⁻¹ * ∫ z in ball b R, polynomialLogPotential N (q N) z)
    ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
    (fun N => lipschitzWith_polynomialLogPotential_diskAverage N (hq N) (hdegree N) R hR) _ ε hε
  intro b hb r η hr hη
  filter_upwards [hcontact b hb r η hr hη] with N hN
  obtain ⟨z, hz, hne, hVz⟩ := hN
  exact ⟨z, hz, hVz.trans_le (polynomialLogPotential_le_diskAverage N (hq N) hne R hR)⟩

end HeatFlow
