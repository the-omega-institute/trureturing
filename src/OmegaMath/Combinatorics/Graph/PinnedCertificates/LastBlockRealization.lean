import OmegaMath.Combinatorics.Graph.PinnedCertificates.LastBlock
import OmegaMath.Combinatorics.Graph.PinnedEuclideanTemplates
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Module

/-! Omega original.

# Intrinsic Euclidean realization of final-block certificates

The ambient index set has cardinality `n + q`. In particular, the centered
simplex is transported out of its redundant coordinate hyperplane before
being combined with the axial coordinates. Each spoke is divided by `q + 1`;
its copies over the final simplex labels have total axial flow equal to the
compressed spoke and total transverse flow zero.
-/

open scoped BigOperators RealInnerProductSpace
namespace SimpleGraph.PinnedSimplex.LastBlock

abbrev Space (n q : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin q)

/-- The axial and final-simplex dimensions add without a redundant coordinate. -/
theorem space_finrank (n q : ℕ) : Module.finrank ℝ (Space n q) = n + q := by
  simp [Space]

noncomputable def lastVector (q : ℕ) (i : Fin (q + 1)) : EuclideanSpace ℝ (Fin q) :=
  (1 / Real.sqrt 2 : ℝ) • PinnedEuclidean.simplex q i

/-- Unit centered-simplex Gram entries in exactly `q` dimensions. -/
theorem lastVector_inner (q : ℕ) (i j : Fin (q + 1)) :
    ⟪lastVector q i, lastVector q j⟫_ℝ =
      (if i = j then 1 else 0) - 1 / (q + 1 : ℝ) := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
    field_simp
    nlinarith
  calc
    _ = ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2) *
        ((if i = j then 1 else 0) - 1 / (q + 1 : ℝ)) := by
      rw [lastVector, lastVector, real_inner_smul_left, real_inner_smul_right,
        PinnedEuclidean.simplex_inner]
      ring
    _ = _ := by rw [hc]; ring

/-- The transverse flow vanishes after averaging over the final labels. -/
theorem lastVector_sum (q : ℕ) : ∑ i, lastVector q i = 0 := by
  simp only [lastVector, ← Finset.smul_sum, PinnedEuclidean.simplex_sum, smul_zero]

variable {h n q : ℕ}

noncomputable def realSite (v : Row n) (i : Fin (q + 1)) : Space n q :=
  WithLp.toLp 2 (Sum.elim (fun r => (v.1 r : ℝ))
    (fun r => (v.2 : ℝ) * lastVector q i r))

noncomputable def realAxis (v : Axis n) : Space n q :=
  WithLp.toLp 2 (Sum.elim (fun r => (v r : ℝ)) (fun _ => 0))

theorem realSite_add (v w : Row n) (i : Fin (q + 1)) :
    realSite (v + w) i = realSite v i + realSite w i := by
  ext r
  cases r <;> simp [realSite, add_mul]

theorem realSite_sub (v w : Row n) (i : Fin (q + 1)) :
    realSite (v - w) i = realSite v i - realSite w i := by
  ext r
  cases r <;> simp [realSite, sub_mul]

theorem realSite_smul (c : ℚ) (v : Row n) (i : Fin (q + 1)) :
    realSite (c • v) i = (c : ℝ) • realSite v i := by
  ext r
  cases r <;> simp [realSite, mul_assoc]

/-- Inner products depend on the final labels only through their equality. -/
theorem realSite_inner (v w : Row n) (i j : Fin (q + 1)) :
    ⟪realSite v i, realSite w j⟫_ℝ =
      (axisPair v.1 w.1 : ℝ) + (v.2 : ℝ) * (w.2 : ℝ) *
        ((if i = j then 1 else 0) - 1 / (q + 1 : ℝ)) := by
  calc
    _ = (∑ r : Fin n, (v.1 r : ℝ) * (w.1 r : ℝ)) +
        (v.2 : ℝ) * (w.2 : ℝ) * ⟪lastVector q i, lastVector q j⟫_ℝ := by
      simp only [realSite, PiLp.inner_apply, Fintype.sum_sum_type,
        WithLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply',
        conj_trivial]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [lastVector_inner]
      simp [axisPair]

/-- The weighted rational square is exactly the real Euclidean norm square. -/
theorem realSite_norm_sq (v : Row n) (i : Fin (q + 1)) :
    ‖realSite v i‖ ^ 2 = (rowSq q v : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, realSite_inner]
  simp only [if_pos rfl]
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  simp only [rowSq, axisPair, axisSq, ell, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum]
  have ha : (∑ r : Fin n, (v.1 r : ℝ) * (v.1 r : ℝ)) =
      ∑ r : Fin n, (v.1 r : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [ha]
  field_simp
  <;> ring

theorem realAxis_norm_sq (v : Axis n) : ‖(realAxis v : Space n q)‖ ^ 2 = (axisSq v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [realAxis, axisSq, Fintype.sum_sum_type]

theorem realSite_norm_le (v : Row n) (R : ℚ) (hR : 0 ≤ R)
    (hv : rowSq q v ≤ R ^ 2) (i : Fin (q + 1)) : ‖realSite v i‖ ≤ (R : ℝ) := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hv' : (rowSq q v : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hv
  rw [← realSite_norm_sq v i] at hv'
  nlinarith [norm_nonneg (realSite v i)]

theorem realAxis_norm_le (v : Axis n) (R : ℚ) (hR : 0 ≤ R)
    (hv : axisSq v ≤ R ^ 2) : ‖(realAxis v : Space n q)‖ ≤ (R : ℝ) := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hv' : (axisSq v : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hv
  rw [← realAxis_norm_sq (q := q) v] at hv'
  nlinarith [norm_nonneg (realAxis v : Space n q)]

namespace Data
variable {m : Fin h → ℕ} (C : Data m n q)

theorem Certificate.spoke_norm_le (H : C.Certificate) (s : Fin (h + 1))
    (x : Label m) (i : Fin (q + 1)) :
    ‖realSite (C.spoke s x) i‖ ≤ (C.spokeCap s x : ℝ) :=
  realSite_norm_le _ _ (H.spokeMass s x).1 (H.spokeMass s x).2 i

theorem Certificate.fresh_norm_le (H : C.Certificate) (p r : Fresh (sizes m q)) :
    ‖(realAxis (C.flow p r) : Space n q)‖ ≤ (C.freshCap p r : ℝ) :=
  realAxis_norm_le _ _ (H.freshMass p r).1 (H.freshMass p r).2

noncomputable def oldGain (x y : Label (sizes m q)) : Space n q :=
  if x = y then 0 else
    let u := earlyLabel m q x
    let v := earlyLabel m q y
    (1 / 2 : ℝ) •
      (realSite (C.site (splitLevel m u v) u) (lastLabel m q x) -
       realSite (C.site (splitLevel m u v) v) (lastLabel m q y))

/-- Gains on the existing old-label and fresh-prefix vertex type. -/
noncomputable def realGain : Vertex (sizes m q) → Vertex (sizes m q) → Space n q
  | .inl x, .inl y => C.oldGain x y
  | .inl x, .inr p => realSite (C.site p.1 (earlyLabel m q x)) (lastLabel m q x)
  | .inr p, .inl x => -realSite (C.site p.1 (earlyLabel m q x)) (lastLabel m q x)
  | .inr p, .inr r => realAxis (C.gain p r) - realAxis (C.gain r p)

theorem oldGain_skew : ChordalResidualExtension.Skew C.oldGain := by
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [oldGain]
  · simp only [oldGain, if_neg hxy, if_neg hxy.symm]
    rw [splitLevel_symm m (earlyLabel m q y) (earlyLabel m q x)]
    module

theorem realGain_skew : ChordalResidualExtension.Skew C.realGain := by
  intro u v
  cases u with
  | inl x =>
    cases v with
    | inl y => exact C.oldGain_skew x y
    | inr p => rfl
  | inr p =>
    cases v with
    | inl x => simp [realGain]
    | inr r =>
      simp only [realGain]
      abel

abbrev SpokeIndex (m : Fin h → ℕ) (q : ℕ) :=
  Fin (h + 1) × Label m × Fin (q + 1)
abbrev FreshEdgeIndex (m : Fin h → ℕ) (q : ℕ) :=
  Fresh (sizes m q) × Fresh (sizes m q)
abbrev Occurrence (m : Fin h → ℕ) (q : ℕ) := SpokeIndex m q ⊕ FreshEdgeIndex m q

def source : Occurrence m q → Vertex (sizes m q)
  | .inl e => .inl (fullLabel m q e.2.1 e.2.2)
  | .inr e => .inr e.1

def target : Occurrence m q → Vertex (sizes m q)
  | .inl e => .inr (branch m q e.1 e.2.1)
  | .inr e => .inr e.2

noncomputable def occurrenceVector : Occurrence m q → Space n q
  | .inl e => (1 / (q + 1 : ℝ)) • realSite (C.spoke e.1 e.2.1) e.2.2
  | .inr e => realAxis (C.flow e.1 e.2)

/-- The skew continuous-dual flow passed to coordinate-line copying. -/
noncomputable def dualFlow :
    Vertex (sizes m q) → Vertex (sizes m q) → PinnedFlow.Dual (Space n q) :=
  PinnedFlow.ofOccurrences source target
    (fun e => InnerProductSpace.toDual ℝ (Space n q) (C.occurrenceVector e))

theorem dualFlow_skew : ChordalResidualExtension.Skew C.dualFlow :=
  PinnedFlow.ofOccurrences_skew _ _ _

end Data
end SimpleGraph.PinnedSimplex.LastBlock
