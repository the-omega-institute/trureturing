/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedCertificates/LastBlockRealization
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Geometric realization of last-block certificates. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.LastBlock
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedEuclideanTemplates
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

open scoped BigOperators InnerProductSpace
open SimpleGraph.ChordalResidualExtension (Triangle holonomy)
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
        PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply',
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
  simp only [ite_eq_left (rfl : i = i), ite_true]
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

private theorem gram_cast (q : ℕ) :
    (ell q : ℝ) = 1 - 1 / (q + 1 : ℝ) := by
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  simp only [ell, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  field_simp
  <;> ring

theorem realSite_cross_inner (v w : Row n) (i j : Fin (q + 1)) :
    ⟪realSite v i, realSite w j⟫_ℝ = (crossPair q v w (decide (i = j)) : ℝ) := by
  rw [realSite_inner]
  by_cases hij : i = j
  · simp [crossPair, hij, gram_cast]
  · simp [crossPair, hij]
    ring

theorem realAxis_add (v w : Axis n) :
    (realAxis (v + w) : Space n q) = realAxis v + realAxis w := by
  ext r
  cases r <;> simp [realAxis]

theorem realAxis_sub (v w : Axis n) :
    (realAxis (v - w) : Space n q) = realAxis v - realAxis w := by
  ext r
  cases r <;> simp [realAxis]

theorem realAxis_zero : (realAxis 0 : Space n q) = 0 := by
  ext r
  cases r <;> simp [realAxis]

theorem realSite_axial (v : Axis n) (i : Fin (q + 1)) :
    realSite (axial v) i = realAxis v := by
  ext r
  cases r <;> simp [axial, realSite, realAxis]

theorem realSite_cross_sq (v w : Row n) (i j : Fin (q + 1)) :
    ‖realSite v i - realSite w j‖ ^ 2 = (crossSq q v w (decide (i = j)) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (realSite v i) (realSite w j)]
  simp only [real_inner_self_eq_norm_sq, realSite_norm_sq, realSite_cross_inner]
  push_cast [crossSq]
  ring

private theorem partition_pattern (i j k : Fin (q + 1)) :
    ∃ p : Fin 5, (p = 4 → 2 ≤ q) ∧
      (i = j ↔ pattern p 0 = pattern p 1) ∧
      (i = k ↔ pattern p 0 = pattern p 2) ∧
      (j = k ↔ pattern p 1 = pattern p 2) := by
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · exact ⟨0, fun h => ((by decide : (0 : Fin 5) ≠ 4) h).elim, by simp [pattern, hik]⟩
    · exact ⟨1, fun h => ((by decide : (1 : Fin 5) ≠ 4) h).elim, by simp [pattern, hik]⟩
  · by_cases hik : i = k
    · subst k
      exact ⟨2, fun h => ((by decide : (2 : Fin 5) ≠ 4) h).elim, by simp [pattern, hij, Ne.symm hij]⟩
    · by_cases hjk : j = k
      · exact ⟨3, fun h => ((by decide : (3 : Fin 5) ≠ 4) h).elim, by simp [pattern, hij, hik, hjk]⟩
      · have hq : 2 ≤ q := by
          have hcard : 3 ≤ q + 1 := by
            let e : Fin 3 ↪ Fin (q + 1) :=
              ⟨![i, j, k], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
            simpa using Fintype.card_le_of_embedding e
          omega
        exact ⟨4, fun _ => hq, by simp [pattern, hij, hik, hjk]⟩

theorem realSite_three_sq (v w z : Row n) (i j k : Fin (q + 1)) {a b c : Fin 3}
    (hij : i = j ↔ a = b) (hik : i = k ↔ a = c) (hjk : j = k ↔ b = c) :
    ‖realSite v i + realSite w j + realSite z k‖ ^ 2 = (threeSq q v w z a b c : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right]
  rw [real_inner_comm (realSite v i) (realSite w j),
    real_inner_comm (realSite v i) (realSite z k),
    real_inner_comm (realSite w j) (realSite z k)]
  simp only [real_inner_self_eq_norm_sq, realSite_norm_sq, realSite_cross_inner,
    hij, hik, hjk, threeSq]
  push_cast
  ring

private theorem norm_le_one_of_sq_le_one {v : Space n q} (h : ‖v‖ ^ 2 ≤ 1) :
    ‖v‖ ≤ 1 := by
  nlinarith [norm_nonneg v]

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
  simp only [oldGain]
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

private theorem half_cap {v : Space n q} (hv : ‖v‖ ^ 2 ≤ 4) :
    ‖(1 / 2 : ℝ) • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [norm_nonneg v]

theorem Certificate.old_gain_cap (H : C.Certificate) (x y : Label (sizes m q)) :
    ‖C.oldGain x y‖ ≤ 1 := by
  unfold oldGain
  apply half_cap
  rw [realSite_cross_sq]
  exact_mod_cast H.old (earlyLabel m q x) (earlyLabel m q y)
    (decide (lastLabel m q x = lastLabel m q y))

private theorem Certificate.old_curl_cap (H : C.Certificate) (x y z : Label (sizes m q)) :
    ‖holonomy C.realGain (.inl x) (.inl y) (.inl z)‖ ≤ 1 := by
  let a := earlyLabel m q x
  let b := earlyLabel m q y
  let c := earlyLabel m q z
  let i := lastLabel m q x
  let j := lastLabel m q y
  let k := lastLabel m q z
  obtain ⟨p, hp, hij, hik, hjk⟩ := partition_pattern i j k
  have he : holonomy C.realGain (.inl x) (.inl y) (.inl z) =
      (1 / 2 : ℝ) •
        (realSite (C.site (splitLevel m a b) a - C.site (splitLevel m a c) a) i +
         realSite (C.site (splitLevel m b c) b - C.site (splitLevel m a b) b) j +
         realSite (C.site (splitLevel m a c) c - C.site (splitLevel m b c) c) k) := by
    simp only [holonomy, realGain, oldGain, realSite_sub, a, b, c, i, j, k]
    module
  rw [he]
  apply half_cap
  rw [realSite_three_sq _ _ _ _ _ _ hij hik hjk]
  exact_mod_cast H.oldTriangle a b c p hp

private theorem Certificate.fresh_gain_of_ancestor (H : C.Certificate)
    {p r : Fresh (sizes m q)} (hp : ancestor m q p r) :
    C.realGain (.inr p) (.inr r) = realAxis (C.gain p r) := by
  have hr : ¬ancestor m q r p := fun he => (Nat.not_lt_of_ge hp.1.le) he.1
  simp only [realGain, (H.support r p hr).1, realAxis_zero, sub_zero]

private theorem Certificate.two_old_cap (H : C.Certificate) (x y : Label (sizes m q))
    (p : Fresh (sizes m q)) (hxy : x ≠ y)
    (hx : Extends (sizes m q) p x) (hy : Extends (sizes m q) p y) :
    ‖holonomy C.realGain (.inl x) (.inl y) (.inr p)‖ ≤ 1 := by
  let a := earlyLabel m q x
  let b := earlyLabel m q y
  let i := lastLabel m q x
  let j := lastLabel m q y
  let s := splitLevel m a b
  let v := C.site p.1 a - (1 / 2 : ℚ) • C.site s a
  let w := C.site p.1 b - (1 / 2 : ℚ) • C.site s b
  have hs : p.1 ≤ s := splitLevel_ge m q hx hy
  have hab : a = b → decide (i = j) = false := by
    intro he
    have hn : i ≠ j := fun h => hxy (label_ext m q he h)
    simp [hn]
  have he : holonomy C.realGain (.inl x) (.inl y) (.inr p) =
      -(realSite v i - realSite w j) := by
    simp only [holonomy, realGain, oldGain, v, w, realSite_sub, realSite_smul,
      a, b, i, j, s, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    module
  rw [he, norm_neg]
  apply norm_le_one_of_sq_le_one
  rw [realSite_cross_sq]
  exact_mod_cast H.twoOld a b p.1 (decide (i = j)) hab hs

private theorem Certificate.one_old_cap (H : C.Certificate) (x : Label (sizes m q))
    (p r : Fresh (sizes m q)) (hx : Extends (sizes m q) p x)
    (hy : Extends (sizes m q) r x) (hp : ancestor m q p r) :
    ‖holonomy C.realGain (.inl x) (.inr p) (.inr r)‖ ≤ 1 := by
  let a := earlyLabel m q x
  let i := lastLabel m q x
  let v := C.site p.1 a - C.site r.1 a + axial (C.gain p r)
  have he : holonomy C.realGain (.inl x) (.inr p) (.inr r) = realSite v i := by
    unfold holonomy
    rw [Certificate.fresh_gain_of_ancestor C H hp]
    simp only [realGain, v, a, i, realSite_add, realSite_sub, realSite_axial]
    abel
  have hc := H.oneOld a p.1 r.1 hp.1
  rw [branch_eq_of_extends m q p hx, branch_eq_of_extends m q r hy] at hc
  rw [he]
  apply norm_le_one_of_sq_le_one
  rw [realSite_norm_sq]
  exact_mod_cast hc

private def depth : Vertex (sizes m q) → ℕ
  | .inl _ => 0
  | .inr p => p.1.val + 1

private theorem precedes_of_depth {p r : Fresh (sizes m q)}
    (hpr : (graph (sizes m q)).Adj (.inr p) (.inr r))
    (hl : depth (.inr p : Vertex (sizes m q)) ≤ depth (.inr r)) :
    ancestor m q p r := by
  rcases hpr.2 with hp | hp
  · exact hp
  · exact False.elim (by have hlt := hp.1; simp only [depth] at hl; omega)

private theorem positive_sizes (H : C.Certificate) (r : Fin (h + 1)) :
    0 < sizes m q r := by
  unfold sizes
  split
  · exact Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (H.early_sizes _))
  · omega

private theorem Certificate.fresh_curl_cap (H : C.Certificate) (p r t : Fresh (sizes m q))
    (hpr : ancestor m q p r) (hrt : ancestor m q r t) (hpt : ancestor m q p t) :
    ‖holonomy C.realGain (.inr p) (.inr r) (.inr t)‖ ≤ 1 := by
  let x : Label (sizes m q) := fun i =>
    if hi : i.val < t.1.val then t.2 ⟨i, hi⟩ else ⟨0, positive_sizes C H i⟩
  have hx : Extends (sizes m q) t x := by
    intro i hi
    have hi' : i < t.1 := hi
    simpa only [x, dite_eq_left hi, dite_eq_left hi']
  have hr := earlier_extends m q hrt hx
  have hp := earlier_extends m q hpr hr
  have hc := H.fresh (earlyLabel m q x) p.1 r.1 t.1 hpr.1 hrt.1
  rw [branch_eq_of_extends m q p hp, branch_eq_of_extends m q r hr,
    branch_eq_of_extends m q t hx] at hc
  rw [holonomy, Certificate.fresh_gain_of_ancestor C H hpr, Certificate.fresh_gain_of_ancestor C H hrt,
    Certificate.fresh_gain_of_ancestor C H hpt, ← realAxis_add, ← realAxis_sub]
  apply norm_le_one_of_sq_le_one
  rw [realAxis_norm_sq]
  exact_mod_cast hc

/-- The finite rational checks give unit curl on every real triangle. -/
theorem Certificate.triangle_cap (H : C.Certificate) (a b c : Vertex (sizes m q))
    (ht : Triangle (graph (sizes m q)) a b c) :
    ‖holonomy C.realGain a b c‖ ≤ 1 := by
  apply PinnedEuclidean.triangle_cap_of_sorted C.realGain C.realGain_skew depth _ _ a b c ht
  intro u v w huv hvw h
  rcases h with ⟨huv', hvw', huw'⟩
  cases u <;> cases v <;> cases w
  all_goals try (simp only [depth] at huv hvw; omega)
  case inl.inl.inl x y z => exact Certificate.old_curl_cap C H x y z
  case inl.inl.inr x y p =>
    exact Certificate.two_old_cap C H x y p (fun he => huv'.ne (congrArg Sum.inl he)) huw'.2 hvw'.2
  case inl.inr.inr x p r => exact Certificate.one_old_cap C H x p r huv'.2 huw'.2 (precedes_of_depth hvw' hvw)
  case inr.inr.inr p r t =>
    exact Certificate.fresh_curl_cap C H p r t (precedes_of_depth huv' huv) (precedes_of_depth hvw' hvw)
      (precedes_of_depth huw' (huv.trans hvw))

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

private theorem realAxis_inner (v w : Axis n) :
    ⟪(realAxis v : Space n q), realAxis w⟫_ℝ = (axisPair v w : ℝ) := by
  rw [← realSite_axial v (0 : Fin (q + 1)), ← realSite_axial w (0 : Fin (q + 1)),
    realSite_inner]
  simp [axial]

private theorem realSite_pair (v w : Row n) (i : Fin (q + 1)) :
    ⟪realSite w i, realSite v i⟫_ℝ = (rowPair q v w : ℝ) := by
  rw [real_inner_comm, realSite_inner]
  simp only [ite_eq_left (rfl : i = i), ite_true, rowPair, Rat.cast_add, Rat.cast_mul, gram_cast]
  ring

private theorem mean_const (q : ℕ) (a : ℝ) :
    (∑ _ : Fin (q + 1), (1 / (q + 1 : ℝ)) * a) = a := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private theorem realSite_average (v : Row n) :
    (∑ i : Fin (q + 1), (1 / (q + 1 : ℝ)) • realSite v i) = realAxis v.1 := by
  ext r
  change PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n ⊕ Fin q => ℝ) 2 r (∑ i : Fin (q + 1), (1 / (q + 1 : ℝ)) • realSite v i) = _
  rw [map_sum]
  cases r with
  | inl r =>
    simpa only [PiLp.projₗ_apply, PiLp.smul_apply, smul_eq_mul, realSite, realAxis,
      PiLp.toLp_apply, Sum.elim_inl] using mean_const q (v.1 r)
  | inr r =>
    have hz := congrArg (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin q => ℝ) 2 r) (lastVector_sum q)
    simp only [map_sum, map_zero, PiLp.projₗ_apply] at hz
    simp only [PiLp.projₗ_apply, PiLp.smul_apply, smul_eq_mul, realSite, realAxis,
      PiLp.toLp_apply, Sum.elim_inr, ← mul_assoc, ← Finset.mul_sum, hz, mul_zero]

private noncomputable def dualAxis : Axis n →+ PinnedFlow.Dual (Space n q) :=
  (InnerProductSpace.toDual ℝ (Space n q)).toLinearEquiv.toAddMonoidHom.comp
    { toFun := realAxis, map_zero' := realAxis_zero, map_add' := realAxis_add }

theorem Certificate.dual_supported (H : C.Certificate) :
    PinnedFlow.Supported (graph (sizes m q)) C.dualFlow := by
  apply PinnedFlow.ofOccurrences_supported
  intro e he
  cases e with
  | inl e =>
    exact ⟨Sum.inl_ne_inr, branch_extends m q e.1 e.2.1 e.2.2⟩
  | inr e =>
    by_cases ha : ancestor m q e.1 e.2
    · exact ⟨fun h => (Nat.ne_of_lt ha.1) (congrArg (fun p : Fresh (sizes m q) => p.1.val)
        (Sum.inr.inj h)), Or.inl ha⟩
    · exact False.elim <| he (by simp [occurrenceVector, (H.support _ _ ha).2.1, realAxis_zero])

theorem dual_nonold (x y : Label (sizes m q)) :
    C.dualFlow (.inl x) (.inl y) = 0 := by
  unfold dualFlow PinnedFlow.ofOccurrences
  apply Finset.sum_eq_zero
  intro e he
  cases e <;> simp [PinnedFlow.elementary, source, target]

private theorem fresh_occurrence_divergence (p : Fresh (sizes m q)) :
    (∑ e : FreshEdgeIndex m q,
      ((if p = e.1 then dualAxis (q := q) (C.flow e.1 e.2) else 0) -
       (if p = e.2 then dualAxis (q := q) (C.flow e.1 e.2) else 0))) =
      dualAxis (q := q) ((∑ r, C.flow p r) - ∑ r, C.flow r p) := by
  rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
  congr 1
  · simp [Fintype.sum_prod_type, eq_comm]
  · simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => by simp [eq_comm]

private theorem spoke_occurrence_divergence (p : Fresh (sizes m q)) :
    (∑ e : SpokeIndex m q, -(if p = branch m q e.1 e.2.1 then
        InnerProductSpace.toDual ℝ (Space n q) ((1 / (q + 1 : ℝ)) •
          realSite (C.spoke e.1 e.2.1) e.2.2) else 0)) =
      -dualAxis (q := q) (∑ s, ∑ x : Label m,
        if branch m q s x = p then (C.spoke s x).1 else 0) := by
  rw [Finset.sum_neg_distrib, map_sum]
  congr 1
  simp_rw [Fintype.sum_prod_type, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : branch m q s x = p
  · simp only [he, ite_true, ← map_sum, realSite_average]
    rfl
  · simp [he, Ne.symm he]

/-- Averaging over the final simplex labels gives the rational prefix balance. -/
theorem Certificate.dual_balance (H : C.Certificate) (p : Fresh (sizes m q)) :
    PinnedFlow.divergence C.dualFlow (.inr p) = 0 := by
  classical
  rw [dualFlow, PinnedFlow.ofOccurrences_divergence, Fintype.sum_sum_type]
  simp only [source, target, occurrenceVector, Sum.inr_ne_inl, ite_false, zero_sub, Sum.inr.injEq]
  change _ + (∑ e : FreshEdgeIndex m q,
    ((if p = e.1 then dualAxis (q := q) (C.flow e.1 e.2) else 0) -
     (if p = e.2 then dualAxis (q := q) (C.flow e.1 e.2) else 0))) = 0
  rw [C.spoke_occurrence_divergence, C.fresh_occurrence_divergence, neg_add_eq_sub, ← map_sub]
  change dualAxis (q := q) (C.freshDivergence p) = 0
  rw [H.balance, map_zero]

/-- The expanded flow has the same pairing as the compressed rational data. -/
theorem Certificate.dual_pairing (H : C.Certificate) :
    PinnedFlow.pairing C.dualFlow C.realGain = (C.numerator : ℝ) := by
  rw [dualFlow, PinnedFlow.ofOccurrences_pairing _ _ _ _ C.realGain_skew, Fintype.sum_sum_type]
  simp only [source, target, occurrenceVector, InnerProductSpace.toDual_apply_apply]
  simp only [numerator, Rat.cast_add, Rat.cast_sum]
  congr 1
  · simp only [Fintype.sum_prod_type, realGain, earlyLabel_full, lastLabel_full,
      real_inner_smul_left, realSite_pair, mean_const, branch]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro r hr
    by_cases ha : ancestor m q p r
    · rw [Certificate.fresh_gain_of_ancestor C H ha, real_inner_comm, realAxis_inner]
    · simp [(H.support p r ha).2.1, realAxis_zero, axisPair]

private noncomputable def occurrenceCap : Occurrence m q → ℝ
  | .inl e => (1 / (q + 1 : ℝ)) * C.spokeCap e.1 e.2.1
  | .inr e => C.freshCap e.1 e.2

/-- Compressing parallel occurrences can only reduce dual mass. -/
theorem Certificate.dual_mass_le (H : C.Certificate) :
    PinnedFlow.mass C.dualFlow ≤ (C.massCap : ℝ) := by
  calc
    _ ≤ ∑ e, ‖C.occurrenceVector e‖ := by
      simpa only [dualFlow, LinearIsometryEquiv.norm_map] using
        PinnedFlow.ofOccurrences_mass_le source target
          (fun e => InnerProductSpace.toDual ℝ (Space n q) (C.occurrenceVector e))
    _ ≤ ∑ e, C.occurrenceCap e := by
      apply Finset.sum_le_sum
      intro e he
      cases e with
      | inl e =>
        simp only [occurrenceVector, occurrenceCap, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (q + 1 : ℝ))]
        exact mul_le_mul_of_nonneg_left (Certificate.spoke_norm_le C H e.1 e.2.1 e.2.2) (by positivity)
      | inr e => exact Certificate.fresh_norm_le C H e.1 e.2
    _ = _ := by
      simp only [massCap, Rat.cast_add, Rat.cast_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, occurrenceCap, mean_const]

theorem Certificate.dual_mass_pos (H : C.Certificate) : 0 < PinnedFlow.mass C.dualFlow := by
  apply PinnedFlow.mass_pos_of_pairing_pos (g := C.realGain)
  rw [H.dual_pairing]
  have h : (0 : ℝ) ≤ C.threshold := by exact_mod_cast H.threshold_nonneg
  have hm : (0 : ℝ) < C.massCap := by exact_mod_cast H.mass_pos
  have hc : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  have hn := (lt_div_iff₀ (add_pos hm hc)).mp H.corrected_ratio
  linarith [mul_nonneg h (add_nonneg hm.le hc.le)]

/-- The correction budget also bounds the correction for the realized mass. -/
theorem Certificate.dual_word_error_le (H : C.Certificate) :
    PinnedFlow.mass C.dualFlow *
        Real.sqrt (((Fintype.card (Label (sizes m q)) : ℝ) - 1) / C.length) ≤ C.correction := by
  rw [old_card_eq]
  apply le_trans (mul_le_mul_of_nonneg_right H.dual_mass_le (Real.sqrt_nonneg _))
  exact H.word_error_le

/-- The exact finite certificate exceeds its threshold after word copying. -/
theorem Certificate.dual_corrected_ratio (H : C.Certificate) :
    (C.threshold : ℝ) <
      (PinnedFlow.pairing C.dualFlow C.realGain - PinnedFlow.mass C.dualFlow *
        Real.sqrt (((Fintype.card (Label (sizes m q)) : ℝ) - 1) / C.length)) /
      (PinnedFlow.mass C.dualFlow + PinnedFlow.mass C.dualFlow *
        Real.sqrt (((Fintype.card (Label (sizes m q)) : ℝ) - 1) / C.length)) := by
  let M := PinnedFlow.mass C.dualFlow
  let b := M * Real.sqrt (((Fintype.card (Label (sizes m q)) : ℝ) - 1) / C.length)
  have hm : 0 < M := H.dual_mass_pos
  have hb : 0 ≤ b := mul_nonneg hm.le (Real.sqrt_nonneg _)
  have ht : (0 : ℝ) ≤ C.threshold := by exact_mod_cast H.threshold_nonneg
  have hM : (0 : ℝ) < C.massCap := by exact_mod_cast H.mass_pos
  have hb' : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  rw [H.dual_pairing]
  apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg hm hb)).mpr
  calc
    _ ≤ (C.threshold : ℝ) * ((C.massCap : ℝ) + C.correction) :=
      mul_le_mul_of_nonneg_left (add_le_add H.dual_mass_le H.dual_word_error_le) ht
    _ < (C.numerator : ℝ) - C.correction :=
      (lt_div_iff₀ (add_pos hM hb')).mp H.corrected_ratio
    _ ≤ (C.numerator : ℝ) - b := sub_le_sub_left H.dual_word_error_le _

end Data
end SimpleGraph.PinnedSimplex.LastBlock
