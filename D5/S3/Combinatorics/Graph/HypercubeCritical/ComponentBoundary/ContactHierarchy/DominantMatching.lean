/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ContactHierarchy/DominantMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ContactHierarchy/DominantMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.PosDef]
   utility: none
   digest: Universally singular positive contact defects have a nonempty dominant matching. -/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! The first contact hierarchy obstruction for weighted switched Gram defects.
The hypotheses are on the actual coordinate-weighted contact matrix; no
positivity, singularity or matching assumption is made on its limiting graph. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix Topology
open Filter Matrix

attribute [local instance] Classical.propDecidable

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching

/-- A contact is labelled by the missing coordinate at each endpoint.
Several distinct label pairs between the same vertices are allowed. -/
structure ContactSystem (V A : Type*) [DecidableEq A] where
  missing : V → Finset A
  nonempty : ∀ x, (missing x).Nonempty
  contacts : V → V → Finset (A × A)
  loopless : ∀ x, contacts x x = ∅
  swap : ∀ x y a b, (a, b) ∈ contacts x y ↔ (b, a) ∈ contacts y x
  left_mem : ∀ x y a b, (a, b) ∈ contacts x y → a ∈ missing x

variable {V A : Type*} [Fintype V] [DecidableEq V] [Finite A] [DecidableEq A]

/-- The switched defect: the diagonal is the missing-coordinate energy,
and each contact subtracts the product of its two coordinate weights. -/
def ContactSystem.defect (S : ContactSystem V A) (w : A → ℝ) : Matrix V V ℝ :=
  fun x y => if x = y then ∑ a ∈ S.missing x, w a ^ 2
    else -(∑ p ∈ S.contacts x y, w p.1 * w p.2)

/-- A coordinate is maximal among the coordinates absent at this vertex. -/
def ContactSystem.Dominant (S : ContactSystem V A) (rank : A → ℕ) (x : V) (a : A) : Prop :=
  a ∈ S.missing x ∧ ∀ b ∈ S.missing x, rank b ≤ rank a

/-- Keep exactly those contacts dominant at both endpoints, for the given strict order. -/
def ContactSystem.hierarchyGraph (S : ContactSystem V A) (rank : A → ℕ) : SimpleGraph V where
  Adj x y := ∃ a b, (a, b) ∈ S.contacts x y ∧ S.Dominant rank x a ∧ S.Dominant rank y b
  symm := ⟨by
    rintro x y ⟨a, b, hab, ha, hb⟩
    exact ⟨b, a, (S.swap x y a b).mp hab, hb, ha⟩⟩
  loopless := ⟨by
    rintro x ⟨a, b, hab, _, _⟩
    simpa [S.loopless x] using hab⟩

omit [Fintype V] [DecidableEq V] [Finite A] in
private theorem right_mem (S : ContactSystem V A) {x y : V} {a b : A}
    (h : (a, b) ∈ S.contacts x y) : b ∈ S.missing y :=
  S.left_mem y x b a ((S.swap x y a b).mp h)

private def selectedGraph (S : ContactSystem V A) (m : V → A) : SimpleGraph V where
  Adj x y := (m x, m y) ∈ S.contacts x y
  symm := ⟨fun x y => (S.swap x y (m x) (m y)).mp⟩
  loopless := ⟨by intro x; simp [S.loopless]⟩

/-- Polynomial extension of diagonal congruence, including the endpoint u = 0. -/
private def normalized (S : ContactSystem V A) (r : A → ℕ) (m : V → A)
    (u : ℝ) : Matrix V V ℝ :=
  fun x y => if x = y then ∑ a ∈ S.missing x, u ^ (2 * (r a - r (m x)))
    else -(∑ p ∈ S.contacts x y,
      u ^ ((r p.1 - r (m x)) + (r p.2 - r (m y))))

omit [Fintype V] [Finite A] in
private theorem continuous_normalized (S : ContactSystem V A) (r : A → ℕ) (m : V → A) :
    Continuous (normalized S r m) := by
  apply continuous_pi; intro x
  apply continuous_pi; intro y
  unfold normalized
  split_ifs <;> fun_prop

omit [Fintype V] [Finite A] in
private theorem normalized_zero (S : ContactSystem V A) (r : A → ℕ)
    (hr : Function.Injective r) (m : V → A) (hm : ∀ x, m x ∈ S.missing x)
    (hmin : ∀ x a, a ∈ S.missing x → r (m x) ≤ r a) :
    normalized S r m 0 = 1 - (selectedGraph S m).adjMatrix ℝ := by
  classical
  have hexp (x : V) (a : A) (ha : a ∈ S.missing x) :
      r a - r (m x) = 0 ↔ a = m x := by
    constructor
    · intro h
      exact hr (by have := hmin x a ha; omega)
    · rintro rfl; omega
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [normalized, ite_true, Matrix.sub_apply, Matrix.one_apply_eq,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false, sub_zero]
    rw [Finset.sum_eq_single (m x)]
    · simp
    · intro a ha hne
      have he := (hexp x a ha).not.mpr hne
      simp [zero_pow, he]
    · exact fun h => (h (hm x)).elim
  · simp only [normalized, ite_eq_right hxy, Matrix.sub_apply, Matrix.one_apply_ne hxy, zero_sub]
    congr 1
    have hp (p : A × A) (h : p ∈ S.contacts x y) :
        (r p.1 - r (m x) + (r p.2 - r (m y)) = 0) ↔ p = (m x, m y) := by
      rw [Nat.add_eq_zero_iff, hexp x p.1 (S.left_mem x y p.1 p.2 h),
        hexp y p.2 (right_mem S h)]
      constructor
      · rintro ⟨h₁, h₂⟩; exact Prod.ext h₁ h₂
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases h : (m x, m y) ∈ S.contacts x y
    · rw [Finset.sum_eq_single (m x, m y)]
      · simp [SimpleGraph.adjMatrix, selectedGraph, h]
      · intro p hp' hne
        exact zero_pow ((hp p hp').not.mpr hne)
      · exact fun hn => (hn h).elim
    · have hz : ∀ p ∈ S.contacts x y,
          (0 : ℝ) ^ (r p.1 - r (m x) + (r p.2 - r (m y))) = 0 := by
        intro p hp'
        apply zero_pow
        intro he
        exact h ((hp p hp').mp he ▸ hp')
      simp [Finset.sum_eq_zero hz, SimpleGraph.adjMatrix, selectedGraph, h]

omit [Finite A] in
private theorem factorization (S : ContactSystem V A) (r : A → ℕ) (m : V → A)
    (hmin : ∀ x a, a ∈ S.missing x → r (m x) ≤ r a) (u : ℝ) :
    S.defect (fun a => u ^ r a) =
      diagonal (fun x => u ^ r (m x)) * normalized S r m u *
        diagonal (fun x => u ^ r (m x)) := by
  ext x y
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hxy : x = y
  · subst y
    simp only [ContactSystem.defect, normalized, ite_true]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    have := hmin x a ha
    omega
  · simp only [ContactSystem.defect, normalized, ite_eq_right hxy, mul_neg, neg_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    have := hmin x p.1 (S.left_mem x y p.1 p.2 hp)
    have := hmin y p.2 (right_mem S hp)
    omega

omit [Finite A] in
private theorem normalized_psd_singular (S : ContactSystem V A) (r : A → ℕ) (m : V → A)
    (hmin : ∀ x a, a ∈ S.missing x → r (m x) ≤ r a)
    (h : ∀ w : A → ℝ, (∀ a, 0 < w a) → (S.defect w).PosSemidef ∧ (S.defect w).det = 0)
    {u : ℝ} (hu : 0 < u) :
    (normalized S r m u).PosSemidef ∧ (normalized S r m u).det = 0 := by
  let L : Matrix V V ℝ := diagonal (fun x => u ^ r (m x))
  let K : Matrix V V ℝ := diagonal (fun x => (u ^ r (m x))⁻¹)
  have hLK : L * K = 1 := by
    rw [diagonal_mul_diagonal]
    simp [ne_of_gt hu]
  have hKL : K * L = 1 := by
    rw [diagonal_mul_diagonal]
    simp [ne_of_gt hu]
  have hfact := factorization S r m hmin u
  change S.defect (fun a => u ^ r a) = L * normalized S r m u * L at hfact
  obtain ⟨hpos, hdet⟩ := h (fun a => u ^ r a) (fun a => pow_pos hu _)
  have heq : K * S.defect (fun a => u ^ r a) * K = normalized S r m u := by
    rw [hfact]
    simp only [← mul_assoc, hKL, one_mul]
    rw [mul_assoc, hLK, mul_one]
  constructor
  · have hK : Kᴴ = K := by simp [K]
    simpa only [hK, heq] using hpos.conjTranspose_mul_mul_same K
  · have hd := congrArg Matrix.det heq
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul] at hd
    exact hd.symm

omit [Finite A] in
private theorem limit_psd_singular (S : ContactSystem V A) (r : A → ℕ) (m : V → A)
    (hmin : ∀ x a, a ∈ S.missing x → r (m x) ≤ r a)
    (h : ∀ w : A → ℝ, (∀ a, 0 < w a) → (S.defect w).PosSemidef ∧ (S.defect w).det = 0)
    (hzero : normalized S r m 0 = 1 - (selectedGraph S m).adjMatrix ℝ) :
    (1 - (selectedGraph S m).adjMatrix ℝ).PosSemidef ∧
      (1 - (selectedGraph S m).adjMatrix ℝ).det = 0 := by
  classical
  let N := normalized S r m
  have hc : Continuous N := continuous_normalized S r m
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, (N u).PosSemidef ∧ (N u).det = 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact normalized_psd_singular S r m hmin h hu
  have hsym : (1 - (selectedGraph S m).adjMatrix ℝ).IsHermitian := by
    exact (Matrix.isHermitian_one : (1 : Matrix V V ℝ).IsHermitian).sub
      (Matrix.isHermitian_iff_isSymm.mpr (selectedGraph S m).isSymm_adjMatrix)
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
    intro z
    have hcont : Continuous (fun u => star z ⬝ᵥ N u *ᵥ z) :=
      continuous_const.dotProduct (hc.matrix_mulVec continuous_const)
    have hlim : Tendsto (fun u => star z ⬝ᵥ N u *ᵥ z) (𝓝[>] 0)
        (𝓝 (star z ⬝ᵥ N 0 *ᵥ z)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [N, hzero] using
      (ge_of_tendsto hlim (hp.mono fun u hu => hu.1.dotProduct_mulVec_nonneg z))
  · have hlim : Tendsto (fun u => (N u).det) (𝓝[>] 0) (𝓝 ((N 0).det)) :=
      hc.matrix_det.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he : (fun u => (N u).det) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := hp.mono fun u hu => hu.2
    have hh := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
    simpa only [N, hzero] using hh

private theorem graph_matching (G : SimpleGraph V)
    (hpos : (1 - G.adjMatrix ℝ).PosSemidef)
    (hdet : (1 - G.adjMatrix ℝ).det = 0) :
    (∃ x y, G.Adj x y) ∧ (∀ x y z, G.Adj x y → G.Adj x z → y = z) := by
  classical
  constructor
  · by_contra hn
    have he : G.adjMatrix ℝ = 0 := by
      ext x y
      simp [SimpleGraph.adjMatrix, show ¬ G.Adj x y from fun h => hn ⟨x, y, h⟩]
    simp [he] at hdet
  · intro x y z hxy hxz
    by_contra hyz
    let M : Matrix V V ℝ := 1 - G.adjMatrix ℝ
    have hq : star (Pi.single x (1 : ℝ) + Pi.single y 1) ⬝ᵥ
        M *ᵥ (Pi.single x 1 + Pi.single y 1) = 0 := by
      simp [M, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct,
        single_dotProduct, hxy, hxy.symm, hxy.ne, hxy.ne.symm]
    have hk := hpos.dotProduct_mulVec_zero_iff.mp hq
    have hz := congrFun hk z
    have hzx : z ≠ x := hxz.ne.symm
    have hzy : z ≠ y := Ne.symm hyz
    simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply, Pi.zero_apply] at hz
    change M z x + M z y = 0 at hz
    have hentry : M z x = -1 := by simp [M, hzx, hxz.symm]
    have hle : M z y ≤ 0 := by
      simp only [M, Matrix.sub_apply, Matrix.one_apply_ne hzy, zero_sub]
      exact neg_nonpos.mpr (by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    rw [hentry] at hz
    linarith

/-- For every strict coordinate order, universally PSD singular weighted
contact defects force a nonempty matching of contacts whose labels are
maximal absent coordinates at both endpoints. No positive kernel vector,
connectedness, or hypothesis on the limiting graph is required. -/
theorem dominant_contact_matching (S : ContactSystem V A)
    (h : ∀ w : A → ℝ, (∀ a, 0 < w a) → (S.defect w).PosSemidef ∧ (S.defect w).det = 0)
    (rank : A → ℕ) (hrank : Function.Injective rank) :
    (∃ x y, (S.hierarchyGraph rank).Adj x y) ∧
      (∀ x y z, (S.hierarchyGraph rank).Adj x y →
        (S.hierarchyGraph rank).Adj x z → y = z) := by
  classical
  let := Fintype.ofFinite A
  choose m hm hmax using fun x => (S.missing x).exists_max_image rank (S.nonempty x)
  let B := ∑ a : A, rank a
  have hB (a : A) : rank a ≤ B :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (rank b)) (Finset.mem_univ a)
  let r := fun a => B - rank a
  have hr : Function.Injective r := by
    intro a b he
    apply hrank
    have := hB a
    have := hB b
    dsimp only [r] at he
    omega
  have hmin (x : V) (a : A) (ha : a ∈ S.missing x) : r (m x) ≤ r a := by
    exact Nat.sub_le_sub_left (hmax x a ha) B
  have hzero := normalized_zero S r hr m hm hmin
  obtain ⟨hp, hd⟩ := limit_psd_singular S r m hmin h hzero
  have heq : S.hierarchyGraph rank = selectedGraph S m := by
    ext x y
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have hax : a = m x := hrank (le_antisymm (hmax x a ha.1) (ha.2 _ (hm x)))
      have hby : b = m y := hrank (le_antisymm (hmax y b hb.1) (hb.2 _ (hm y)))
      simpa only [selectedGraph, hax, hby] using hab
    · intro hab
      exact ⟨m x, m y, hab, ⟨hm x, hmax x⟩, ⟨hm y, hmax y⟩⟩
  rw [heq]
  exact graph_matching (selectedGraph S m) hp hd

#print axioms dominant_contact_matching

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching
