/- GID: D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Representability/MoralesRankThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lake/module/D5.S3.Combinatorics.Matroids.Representability.MoralesRankThreeCoordinate, mathlib/module/Mathlib.Combinatorics.Matroid.Rank.ENat, mathlib/module/Mathlib.LinearAlgebra.Matrix.Nonsingular]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103; instance=D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103
   digest: An orientable rank-three matroid on nineteen points requires characteristic 103. -/

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic
import D5.S3.Combinatorics.Matroids.Representability.MoralesRankThreeCoordinate

namespace MoralesRankThree

abbrev Point := Fin 19

/-- The nineteen integer columns, indexed in construction order. -/
def columns (i : Point) : Fin 3 → ℤ :=
  match i.val with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![0, 1, 1]
  | 5 => ![1, 1, 0]
  | 6 => ![1, 2, 1]
  | 7 => ![2, 2, 1]
  | 8 => ![2, 3, 2]
  | 9 => ![1, 2, 2]
  | 10 => ![0, 1, 2]
  | 11 => ![1, 0, -1]
  | 12 => ![1, 0, -3]
  | 13 => ![1, 4, 2]
  | 14 => ![13, 22, 16]
  | 15 => ![5, 8, 5]
  | 16 => ![10, 13, 5]
  | 17 => ![52, 39, 15]
  | _ => ![52, 15, 15]

/-- The determinant of three columns over any commutative ring. -/
def bracket {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  (a 1 * b 2 - a 2 * b 1) * c 0 +
  (a 2 * b 0 - a 0 * b 2) * c 1 +
  (a 0 * b 1 - a 1 * b 0) * c 2

theorem bracket_eq_det {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    bracket a b c = (Matrix.of ![a, b, c]).det := by
  simp [bracket, Matrix.det_fin_three, Matrix.of_apply]
  ring

private theorem bracket_swap_first {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    bracket a b c = -bracket b a c := by
  unfold bracket
  ring

private theorem bracket_swap_last {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    bracket a b c = -bracket a c b := by
  unfold bracket
  ring

private theorem bracket_repeat_first {R : Type*} [CommRing R] (a c : Fin 3 → R) :
    bracket a a c = 0 := by
  unfold bracket
  ring

private theorem bracket_repeat_last {R : Type*} [CommRing R] (a b : Fin 3 → R) :
    bracket a b b = 0 := by
  unfold bracket
  ring

/-- The three-term determinant identity, including coincident columns. -/
theorem bracket_grassmannPlucker {R : Type*} [CommRing R] (a b c d e : Fin 3 → R) :
    bracket a b c * bracket a d e - bracket a b d * bracket a c e +
      bracket a b e * bracket a c d = 0 := by
  unfold bracket
  ring

def intDet (a b c : Point) : ℤ := bracket (columns a) (columns b) (columns c)

def fieldColumns (a : Point) (i : Fin 3) : ZMod 103 := (columns a i : ℤ)

def fieldDet (a b c : Point) : ZMod 103 :=
  bracket (fieldColumns a) (fieldColumns b) (fieldColumns c)

theorem fieldDet_eq_cast (a b c : Point) : fieldDet a b c = (intDet a b c : ZMod 103) := by
  push_cast [fieldDet, intDet, bracket, fieldColumns]
  rfl

def inExceptional (a : Point) : Prop := a = 13 ∨ a = 15 ∨ a = 18

instance (a : Point) : Decidable (inExceptional a) := by
  unfold inExceptional
  infer_instance

/-- All orderings of the exceptional triple. -/
def exceptional (a b c : Point) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ inExceptional a ∧ inExceptional b ∧ inExceptional c

instance (a b c : Point) : Decidable (exceptional a b c) := by
  unfold exceptional
  infer_instance

private theorem exceptional_swap_first (a b c : Point) :
    exceptional a b c ↔ exceptional b a c := by
  unfold exceptional
  rw [@ne_comm _ a b]
  tauto

private theorem exceptional_swap_last (a b c : Point) :
    exceptional a b c ↔ exceptional a c b := by
  unfold exceptional
  rw [@ne_comm _ b c]
  tauto

def chi (a b c : Point) : ℤ := if exceptional a b c then 0 else (intDet a b c).sign

theorem chi_swap_first (a b c : Point) : chi a b c = -chi b a c := by
  unfold chi
  have he := exceptional_swap_first a b c
  by_cases h : exceptional a b c
  · simp [h, he.mp h]
  · simp only [h, he.not.mp h, ite_false, intDet]
    rw [bracket_swap_first (columns a) (columns b), Int.sign_neg]

theorem chi_swap_last (a b c : Point) : chi a b c = -chi a c b := by
  unfold chi
  have he := exceptional_swap_last a b c
  by_cases h : exceptional a b c
  · simp [h, he.mp h]
  · simp only [h, he.not.mp h, ite_false, intDet]
    rw [bracket_swap_last (columns a) (columns b), Int.sign_neg]

@[simp] theorem chi_repeat_first (a c : Point) : chi a a c = 0 := by
  simp [chi, exceptional, intDet, bracket_repeat_first]

@[simp] theorem chi_repeat_last (a b : Point) : chi a b b = 0 := by
  simp [chi, exceptional, intDet, bracket_repeat_last]

@[simp] theorem chi_repeat_ends (a b : Point) : chi a b a = 0 := by
  rw [chi_swap_first, chi_repeat_last, neg_zero]

theorem chi_range (a b c : Point) : chi a b c = -1 ∨ chi a b c = 0 ∨ chi a b c = 1 := by
  unfold chi
  split
  · exact Or.inr (Or.inl rfl)
  · simp only [Int.sign_eq_neg_one_iff_neg, Int.sign_eq_zero_iff_zero, Int.sign_eq_one_iff_pos]
    omega

private def increasingTriples : List (Point × Point × Point) :=
  (List.finRange 19).flatMap fun a =>
    (List.finRange 19).flatMap fun b =>
      ((List.finRange 19).filter fun c => decide (a < b ∧ b < c)).map fun c => (a, b, c)

private theorem mem_increasingTriples (a b c : Point) (hab : a < b) (hbc : b < c) :
    (a, b, c) ∈ increasingTriples := by
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_finRange _, List.mem_flatMap.mpr ⟨b, List.mem_finRange _, ?_⟩⟩
  exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hab, hbc]⟩, rfl⟩

private def supportTest (t : Point × Point × Point) : Bool :=
  decide ((103 : ℤ) ∣ intDet t.1 t.2.1 t.2.2) == decide (chi t.1 t.2.1 t.2.2 = 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- A kernel-reduced certificate for the support comparison. -/
theorem supportCertificate :
    increasingTriples.all supportTest = true := by
  decide

private theorem support_of_increasing (a b c : Point) (hab : a < b) (hbc : b < c) :
    fieldDet a b c = 0 ↔ chi a b c = 0 := by
  have h := List.all_eq_true.mp supportCertificate _ (mem_increasingTriples a b c hab hbc)
  have h' : ((103 : ℤ) ∣ intDet a b c) ↔ chi a b c = 0 := by
    simpa [supportTest] using h
  simpa [fieldDet_eq_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] using h'

private theorem support_swap_first (a b c : Point) :
    (fieldDet a b c = 0 ↔ chi a b c = 0) ↔ (fieldDet b a c = 0 ↔ chi b a c = 0) := by
  rw [chi_swap_first]
  unfold fieldDet
  rw [bracket_swap_first (fieldColumns a) (fieldColumns b)]
  simp

private theorem support_swap_last (a b c : Point) :
    (fieldDet a b c = 0 ↔ chi a b c = 0) ↔ (fieldDet a c b = 0 ↔ chi a c b = 0) := by
  rw [chi_swap_last]
  unfold fieldDet
  rw [bracket_swap_last (fieldColumns a) (fieldColumns b)]
  simp

/-- Exact support equality on ordered triples, including repeated indices. -/
theorem fieldDet_eq_zero_iff_chi (a b c : Point) :
    fieldDet a b c = 0 ↔ chi a b c = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact support_of_increasing a b c hab hbc
    · simp [fieldDet, bracket_repeat_last]
    · rcases lt_trichotomy a c with hac | rfl | hca
      · exact (support_swap_last a b c).mpr (support_of_increasing a c b hac hcb)
      · simp [fieldDet, bracket_swap_first (fieldColumns a) (fieldColumns b), bracket_repeat_last]
      · exact (support_swap_last a b c).mpr
          ((support_swap_first a c b).mpr (support_of_increasing c a b hca hab))
  · simp [fieldDet, bracket_repeat_first]
  · apply (support_swap_first a b c).mpr
    rcases lt_trichotomy a c with hac | rfl | hca
    · exact support_of_increasing b a c hba hac
    · simp [fieldDet, bracket_repeat_last]
    · rcases lt_trichotomy b c with hbc | rfl | hcb
      · exact (support_swap_last b a c).mpr (support_of_increasing b c a hbc hca)
      · simp [fieldDet, bracket_swap_first (fieldColumns b) (fieldColumns a), bracket_repeat_last]
      · exact (support_swap_last b a c).mpr
          ((support_swap_first b c a).mpr (support_of_increasing c b a hcb hba))

/-- Three integer terms are balanced if all vanish or both signs occur. -/
def Balanced (x y z : ℤ) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨
  ((0 < x ∨ 0 < y ∨ 0 < z) ∧ (x < 0 ∨ y < 0 ∨ z < 0))

private theorem balanced_of_sum_zero {x y z : ℤ} (h : x + y + z = 0) :
    Balanced x y z := by
  unfold Balanced
  omega

private theorem balanced_signs (x y z : ℤ) :
    Balanced x.sign y.sign z.sign ↔ Balanced x y z := by
  simp [Balanced]

private theorem balanced_swap_last_neg (x y z : ℤ) :
    Balanced x y z ↔ Balanced (-x) (-z) (-y) := by
  unfold Balanced
  omega

private theorem balanced_swap_first_neg (x y z : ℤ) :
    Balanced x y z ↔ Balanced (-y) (-x) (-z) := by
  unfold Balanced
  omega

/-- The three-term chirotope relation with the pivot already fixed. -/
def GP {E : Type*} (f : E → E → ℤ) (b c d e : E) : Prop :=
  Balanced (f b c * f d e) (-(f b d * f c e)) (f b e * f c d)

private theorem gp_swap_first {E : Type*} {f : E → E → ℤ}
    (h : ∀ x y, f x y = -f y x) (b c d e : E) :
    GP f b c d e ↔ GP f c b d e := by
  unfold GP
  rw [h c b]
  simpa only [neg_mul, neg_neg, mul_comm (f c d) (f b e), mul_comm (f c e) (f b d)] using
    balanced_swap_last_neg (f b c * f d e) (-(f b d * f c e)) (f b e * f c d)

private theorem gp_swap_middle {E : Type*} {f : E → E → ℤ}
    (h : ∀ x y, f x y = -f y x) (b c d e : E) :
    GP f b c d e ↔ GP f b d c e := by
  unfold GP
  rw [h d c]
  simpa only [mul_neg, neg_neg] using
    balanced_swap_first_neg (f b c * f d e) (-(f b d * f c e)) (f b e * f c d)

private theorem gp_swap_last {E : Type*} {f : E → E → ℤ}
    (h : ∀ x y, f x y = -f y x) (b c d e : E) :
    GP f b c d e ↔ GP f b c e d := by
  unfold GP
  rw [h e d]
  simpa only [mul_neg, neg_neg] using
    balanced_swap_last_neg (f b c * f d e) (-(f b d * f c e)) (f b e * f c d)

/-- Unmodified determinant signs satisfy Grassmann–Plücker on all tuples. -/
theorem signed_bracket_GP {E : Type*} (v : E → Fin 3 → ℤ) (a b c d e : E) :
    GP (fun x y => (bracket (v a) (v x) (v y)).sign) b c d e := by
  unfold GP
  simp only [← Int.sign_mul, ← Int.sign_neg, balanced_signs]
  apply balanced_of_sum_zero
  rw [← sub_eq_add_neg]
  exact bracket_grassmannPlucker (v a) (v b) (v c) (v d) (v e)

private def pivotTest (a b c : Point) (sgn : ℤ) : Prop :=
  (List.finRange 19).all (fun x => decide (inExceptional x ∨
    (intDet a b x * intDet a c x).sign = sgn)) = true

private theorem pivot13 : pivotTest 13 15 18 1 := by
  unfold pivotTest
  decide

private theorem pivot15 : pivotTest 15 13 18 (-1) := by
  unfold pivotTest
  decide

private theorem pivot18 : pivotTest 18 13 15 1 := by
  unfold pivotTest
  decide

private theorem pivotTest_outside {a b c : Point} {sgn : ℤ} (h : pivotTest a b c sgn)
    {x : Point} (hx : ¬ inExceptional x) : (intDet a b x * intDet a c x).sign = sgn :=
  (of_decide_eq_true (List.all_eq_true.mp h x (List.mem_finRange x))).resolve_left hx

private theorem chi_on_exceptional_set {a b c : Point}
    (ha : inExceptional a) (hb : inExceptional b) (hc : inExceptional c) :
    chi a b c = 0 := by
  by_cases hab : a = b
  · subst b
    simp
  by_cases hbc : b = c
  · subst c
    simp
  by_cases hac : a = c
  · subst c
    simp
  exact ite_eq_left ⟨hab, hbc, hac, ha, hb, hc⟩

private theorem chi_product_outside {a b c x : Point} (hx : ¬ inExceptional x) :
    chi a b x * chi a c x = (intDet a b x * intDet a c x).sign := by
  have h₁ : ¬ exceptional a b x := fun h => hx h.2.2.2.2.2
  have h₂ : ¬ exceptional a c x := fun h => hx h.2.2.2.2.2
  simp [chi, h₁, h₂]

private theorem gp_of_pivotTest {a b c d e : Point} {sgn : ℤ}
    (h : pivotTest a b c sgn) (hs : sgn = 1 ∨ sgn = -1)
    (habc : exceptional a b c) (hd : ¬ inExceptional d) (he : ¬ inExceptional e) :
    GP (chi a) b c d e := by
  have hd' := (chi_product_outside (a := a) (b := b) (c := c) hd).trans
    (pivotTest_outside h hd)
  have he' := (chi_product_outside (a := a) (b := b) (c := c) he).trans
    (pivotTest_outside h he)
  have hCross : (chi a b d * chi a c e) * (chi a b e * chi a c d) = 1 := by
    calc
      _ = (chi a b d * chi a c d) * (chi a b e * chi a c e) := by ring
      _ = 1 := by rw [hd', he']; rcases hs with rfl | rfl <;> decide
  have hFirst : chi a b c = 0 := ite_eq_left habc
  unfold GP Balanced
  rw [hFirst, zero_mul]
  have hSigns :
      (0 < chi a b d * chi a c e ∧ 0 < chi a b e * chi a c d) ∨
      (chi a b d * chi a c e < 0 ∧ chi a b e * chi a c d < 0) :=
    mul_pos_iff.mp (hCross ▸ (by decide : (0 : ℤ) < 1))
  rcases hSigns with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

private theorem gp_exceptional_first {a b c : Point} (d e : Point)
    (h : exceptional a b c) : GP (chi a) b c d e := by
  have ⟨hab, hbc, hac, ha, hb, hc⟩ := h
  by_cases hd : inExceptional d
  · simp [GP, Balanced, chi_on_exceptional_set ha hb hc, chi_on_exceptional_set ha hb hd,
      chi_on_exceptional_set ha hc hd]
  by_cases he : inExceptional e
  · simp [GP, Balanced, chi_on_exceptional_set ha hb hc, chi_on_exceptional_set ha hb he,
      chi_on_exceptional_set ha hc he]
  have flip (hp : GP (chi a) c b d e) := (gp_swap_first (chi_swap_last a) b c d e).mpr hp
  have hFlip := (exceptional_swap_last a b c).mp h
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> try contradiction
  · exact gp_of_pivotTest pivot13 (Or.inl rfl) h hd he
  · exact flip (gp_of_pivotTest pivot13 (Or.inl rfl) hFlip hd he)
  · exact gp_of_pivotTest pivot15 (Or.inr rfl) h hd he
  · exact flip (gp_of_pivotTest pivot15 (Or.inr rfl) hFlip hd he)
  · exact gp_of_pivotTest pivot18 (Or.inl rfl) h hd he
  · exact flip (gp_of_pivotTest pivot18 (Or.inl rfl) hFlip hd he)

/-- Morales's three-term sign axiom on every ordered quintuple. -/
theorem chi_GP (a b c d e : Point) : GP (chi a) b c d e := by
  have hSkew := chi_swap_last a
  by_cases hbc : exceptional a b c
  · exact gp_exceptional_first d e hbc
  by_cases hbd : exceptional a b d
  · exact (gp_swap_middle hSkew b c d e).mpr (gp_exceptional_first c e hbd)
  by_cases hbe : exceptional a b e
  · exact (gp_swap_last hSkew b c d e).mpr
      ((gp_swap_middle hSkew b c e d).mpr (gp_exceptional_first c d hbe))
  by_cases hcd : exceptional a c d
  · exact (gp_swap_first hSkew b c d e).mpr
      ((gp_swap_middle hSkew c b d e).mpr (gp_exceptional_first b e hcd))
  by_cases hce : exceptional a c e
  · exact (gp_swap_first hSkew b c d e).mpr
      ((gp_swap_last hSkew c b d e).mpr
        ((gp_swap_middle hSkew c b e d).mpr (gp_exceptional_first b d hce)))
  by_cases hde : exceptional a d e
  · exact (gp_swap_middle hSkew b c d e).mpr
      ((gp_swap_first hSkew b d c e).mpr
        ((gp_swap_last hSkew d b c e).mpr
          ((gp_swap_middle hSkew d b e c).mpr (gp_exceptional_first b c hde))))
  simpa only [GP, chi, hbc, hbd, hbe, hcd, hce, hde, ite_false, intDet] using
    (show GP (fun x y => (intDet a x y).sign) b c d e from signed_bracket_GP columns a b c d e)

instance : Fact (Nat.Prime 103) := ⟨by decide⟩

section ColumnMatroid

open Set Submodule Module

/-- The matroid of the nineteen columns in the prime field. -/
noncomputable def matroid : Matroid Point :=
  MoralesMatroidBridge.columnMatroid (K := ZMod 103) fieldColumns

theorem matroid_ground : matroid.E = univ :=
  MoralesMatroidBridge.columnMatroid_ground (K := ZMod 103) fieldColumns

theorem matroid_indep_iff (I : Set Point) :
    matroid.Indep I ↔ LinearIndepOn (ZMod 103) fieldColumns I :=
  MoralesMatroidBridge.columnMatroid_represents (K := ZMod 103) fieldColumns I (Set.subset_univ I)

abbrev triple (a b c : Point) : Fin 3 → Point := ![a, b, c]

private theorem independent_triple_iff (a b c : Point) :
    LinearIndependent (ZMod 103) (fieldColumns ∘ triple a b c) ↔ fieldDet a b c ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 103) :=
    Matrix.of ![fieldColumns a, fieldColumns b, fieldColumns c]
  have hRows : A.row = fieldColumns ∘ triple a b c := by
    funext i
    fin_cases i <;> rfl
  rw [← hRows, Matrix.linearIndependent_row_iff, Matrix.nonsingular_iff_det_ne_zero]
  rw [fieldDet, bracket_eq_det]

private theorem independent_ncard_le_three {I : Set Point} (h : matroid.Indep I) :
    I.ncard ≤ 3 := by
  classical
  have hLI := (matroid_indep_iff I).mp h
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa [Module.finrank_pi] using hLI.fintype_card_le_finrank

private theorem triple_isBase_of_det_ne_zero {a b c : Point} (h : fieldDet a b c ≠ 0) :
    matroid.IsBase (range (triple a b c)) := by
  have hLI := (independent_triple_iff a b c).mpr h
  have hInj : Function.Injective (triple a b c) :=
    fun _ _ hEq => hLI.injective (congrArg fieldColumns hEq)
  have hI := (matroid_indep_iff _).mpr ((linearIndepOn_range_iff hInj fieldColumns).mpr hLI)
  refine hI.isBase_of_maximal fun J hJ hSub => Set.eq_of_subset_of_ncard_le hSub ?_
  rw [Set.ncard_range_of_injective hInj, Nat.card_fin]
  exact independent_ncard_le_three hJ

theorem matroid_rank : matroid.eRank = 3 := by
  have hDet : fieldDet 0 1 2 ≠ 0 := by decide
  have hB := triple_isBase_of_det_ne_zero hDet
  have hInj : Function.Injective (triple 0 1 2) := by decide
  have hNcard : (range (triple 0 1 2)).ncard = 3 := by
    rw [Set.ncard_range_of_injective hInj, Nat.card_fin]
  rw [← hB.encard_eq_eRank, (Set.finite_range _).encard_eq_coe, ← Set.ncard, hNcard]
  rfl

/-- Support is exactly the ordered bases. Injectivity excludes every repeated tuple. -/
theorem chi_ne_zero_iff_ordered_base (a b c : Point) :
    chi a b c ≠ 0 ↔ Function.Injective (triple a b c) ∧ matroid.IsBase (range (triple a b c)) := by
  refine (fieldDet_eq_zero_iff_chi a b c).not.symm.trans ?_
  constructor
  · intro h
    have hLI := (independent_triple_iff a b c).mpr h
    exact ⟨fun _ _ hEq => hLI.injective (congrArg fieldColumns hEq),
      triple_isBase_of_det_ne_zero h⟩
  · rintro ⟨hInj, hB⟩
    apply (independent_triple_iff a b c).mp
    exact (linearIndepOn_range_iff hInj fieldColumns).mp
      ((matroid_indep_iff _).mp hB.indep)

/-- The exact sign-value condition of Morales Definition 2.2(iii). -/
def GPValues {E : Type*} (f : E → E → ℤ) (b c d e : E) : Prop :=
  let x := f b c * f d e
  let y := -(f b d * f c e)
  let z := f b e * f c d
  (x = 0 ∧ y = 0 ∧ z = 0) ∨
    ((x = 1 ∨ y = 1 ∨ z = 1) ∧ (x = -1 ∨ y = -1 ∨ z = -1))

private theorem gpsign_mul {x y : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    x * y = -1 ∨ x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

private theorem gpValues_of_balanced {x y z : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) (h : Balanced x y z) :
    (x = 0 ∧ y = 0 ∧ z = 0) ∨
      ((x = 1 ∨ y = 1 ∨ z = 1) ∧ (x = -1 ∨ y = -1 ∨ z = -1)) := by
  have pos {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1) (hp : 0 < t) : t = 1 := by omega
  have neg {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1) (hn : t < 0) : t = -1 := by omega
  rcases h with h | ⟨hp, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨hp.imp (pos hx) (Or.imp (pos hy) (pos hz)),
      hn.imp (neg hx) (Or.imp (neg hy) (neg hz))⟩

theorem chi_GPValues (a b c d e : Point) : GPValues (chi a) b c d e := by
  have hx := gpsign_mul (chi_range a b c) (chi_range a d e)
  have hy := gpsign_mul (chi_range a b d) (chi_range a c e)
  have hz := gpsign_mul (chi_range a b e) (chi_range a c d)
  have hyNeg : ∀ {y : ℤ}, (y = -1 ∨ y = 0 ∨ y = 1) →
      -y = -1 ∨ -y = 0 ∨ -y = 1 := by
    intro y h
    omega
  exact gpValues_of_balanced hx (hyNeg hy) hz (chi_GP a b c d e)

/-- Rank-three specialization of Morales Definition 2.2 on the complete ground type. -/
structure IsRankThreeChirotope (M : Matroid Point) (s : Point → Point → Point → ℤ) : Prop where
  range_signs : ∀ a b c, s a b c = -1 ∨ s a b c = 0 ∨ s a b c = 1
  nonzero : ∃ a b c, s a b c ≠ 0
  swap_first : ∀ a b c, s a b c = -s b a c
  swap_last : ∀ a b c, s a b c = -s a c b
  support : ∀ a b c, s a b c ≠ 0 ↔
    Function.Injective (triple a b c) ∧ M.IsBase (range (triple a b c))
  grassmann_plucker : ∀ a b c d e, GPValues (s a) b c d e

theorem chi_chirotope : IsRankThreeChirotope matroid chi where
  range_signs := chi_range
  nonzero := ⟨0, 1, 2, by decide⟩
  swap_first := chi_swap_first
  swap_last := chi_swap_last
  support := chi_ne_zero_iff_ordered_base
  grassmann_plucker := chi_GPValues

end ColumnMatroid

open MoralesMatroidBridge (Represents)

universe u v

/-- The same rank-three matroid has a chirotope and an `𝔽₁₀₃` representation.
Every vector representation of it over a field forces characteristic 103. -/
theorem exists_rank_three_orientable_only_char_103 :
    ∃ M : Matroid (Fin 19),
      M.E = Set.univ ∧ M.eRank = 3 ∧
      (∃ s : Fin 19 → Fin 19 → Fin 19 → ℤ, IsRankThreeChirotope M s) ∧
      (∃ w : Fin 19 → (Fin 3 → ZMod 103), Represents (K := ZMod 103) M w) ∧
      (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
        (w : Fin 19 → V), Represents (K := K) M w → ringChar K = 103) := by
  have integerEntries :
      ∀ (i : Fin 19) (j : Fin 3), columns i j = MoralesRankThreeCoordinate.integerPoint i j := by
    decide
  have sameColumns : fieldColumns = MoralesRankThreeCoordinate.point (ZMod 103) := by
    funext i j
    exact congrArg (fun z : ℤ => (z : ZMod 103)) (integerEntries i j)
  refine ⟨matroid, matroid_ground, matroid_rank, ⟨chi, chi_chirotope⟩,
    ⟨fieldColumns, fun I _ => matroid_indep_iff I⟩, ?_⟩
  intro K _ V _ _ w hw
  apply MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence (K := K) (v := w)
  intro I
  rw [← sameColumns]
  have hGround : I ⊆ matroid.E := by
    rw [matroid_ground]
    exact Set.subset_univ I
  exact (matroid_indep_iff I).symm.trans (hw I hGround)

end MoralesRankThree
