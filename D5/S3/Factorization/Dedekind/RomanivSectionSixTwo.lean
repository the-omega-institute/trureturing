/- GID: D5/S3/Factorization/Dedekind/RomanivSectionSixTwo
   generality: G
   mirror-B: D5/B/S3/Factorization/Dedekind/RomanivSectionSixTwo
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.claim; result=D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.result; claim=D5/S3/Factorization/Dedekind/RomanivSectionSixTwo.claim
   digest: Clearness implies 2-goodness for two-by-two matrices over domains of finite character, ruling out Romaniv's proposed Dedekind domain. -/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! The existence question in Romaniv, arXiv:2612.09557v1, §6(2). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.Factorization.Dedekind.RomanivSectionSixTwo


abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

private def HasDetOneSplit (A : Mat2 R) : Prop :=
  ∃ X Y : Mat2 R, A = X + Y ∧ X.det = 1 ∧ Y.det = 1

def IsTwoGood (A : Mat2 R) : Prop :=
  ∃ X Y : Mat2 R, A = X + Y ∧ IsUnit X ∧ IsUnit Y

private theorem HasDetOneSplit.isTwoGood {A : Mat2 R} (h : HasDetOneSplit A) :
    IsTwoGood A := by
  obtain ⟨X, Y, hA, hX, hY⟩ := h
  exact ⟨X, Y, hA, (Matrix.isUnit_iff_isUnit_det X).mpr (by rw [hX]; exact isUnit_one),
    (Matrix.isUnit_iff_isUnit_det Y).mpr (by rw [hY]; exact isUnit_one)⟩

private theorem upperTriangular_detOneSplit (b d : R) :
    HasDetOneSplit (!![1, b; 0, d] : Mat2 R) := by
  refine ⟨!![0, 1; -1, d - b], !![1, b - 1; 1, b], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply]
  · rw [Matrix.det_fin_two_of]
    ring
  · rw [Matrix.det_fin_two_of]
    ring


/-- Complete the input column with a shear, and the output column with a Bézout row. -/
private theorem detOneSplit_of_unimodular_image (A : Mat2 R) (x : R)
    (h : ∃ a b : R, a * (A 0 0 + A 0 1 * x) + b * (A 1 0 + A 1 1 * x) = 1) :
    HasDetOneSplit A := by
  obtain ⟨a, b, hab⟩ := h
  let u := A 0 0 + A 0 1 * x
  let v := A 1 0 + A 1 1 * x
  let S : Mat2 R := !![1, 0; x, 1]
  let L : Mat2 R := !![a, b; -v, u]
  have hS : S.det = 1 := by simp [S, Matrix.det_fin_two_of]
  have hL : L.det = 1 := by
    rw [show L = !![a, b; -v, u] by rfl, Matrix.det_fin_two_of]
    change a * u + b * v = 1 at hab
    rw [mul_neg, sub_neg_eq_add, hab]
  let N := L * (A * S)
  have hN0 : N 0 0 = 1 := by
    simp only [N, L, S, Matrix.mul_apply, Fin.sum_univ_two]
    change a * (A 0 0 * 1 + A 0 1 * x) + b * (A 1 0 * 1 + A 1 1 * x) = 1
    simpa only [mul_one] using hab
  have hN1 : N 1 0 = 0 := by
    simp only [N, L, S, Matrix.mul_apply, Fin.sum_univ_two]
    change -v * (A 0 0 * 1 + A 0 1 * x) + u * (A 1 0 * 1 + A 1 1 * x) = 0
    simpa only [mul_one] using (show -v * u + u * v = 0 by ring)
  have hN : N = !![1, N 0 1; 0, N 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hN0
    · rfl
    · exact hN1
    · rfl
  obtain ⟨X, Y, hXY, hX, hY⟩ :=
    upperTriangular_detOneSplit (N 0 1) (N 1 1)
  have hBack : L.adjugate * N * S.adjugate = A := by
    dsimp only [N]
    rw [← mul_assoc L.adjugate L, Matrix.adjugate_mul, hL, one_smul, one_mul,
      mul_assoc, Matrix.mul_adjugate, hS, one_smul, mul_one]
  refine ⟨L.adjugate * X * S.adjugate, L.adjugate * Y * S.adjugate, ?_, ?_, ?_⟩
  · calc
      A = L.adjugate * N * S.adjugate := hBack.symm
      _ = L.adjugate * (X + Y) * S.adjugate := by rw [hN, hXY]
      _ = _ := by rw [mul_add, add_mul]
  · simp [Matrix.det_mul, Matrix.det_adjugate, hL, hS, hX]
  · simp [Matrix.det_mul, Matrix.det_adjugate, hL, hS, hY]


def HasFiniteCharacter (R : Type*) [CommRing R] : Prop :=
  ∀ t : R, t ≠ 0 → {m : Ideal R | m.IsMaximal ∧ t ∈ m}.Finite

private theorem crt_maximalIdealsContaining {t : R}
    (hfin : {m : Ideal R | m.IsMaximal ∧ t ∈ m}.Finite)
    (residue : {m : Ideal R // m.IsMaximal ∧ t ∈ m} → R) :
    ∃ x : R, ∀ m : {m : Ideal R // m.IsMaximal ∧ t ∈ m},
      x - residue m ∈ (m : Ideal R) := by
  let : Finite {m : Ideal R // m.IsMaximal ∧ t ∈ m} := hfin
  apply Ideal.exists_forall_sub_mem_ideal (I := Subtype.val) _ residue
  intro m n hne
  let : (m : Ideal R).IsMaximal := m.property.1
  let : (n : Ideal R).IsMaximal := n.property.1
  exact Ideal.isCoprime_of_isMaximal (fun h ↦ hne (Subtype.ext h))

private theorem exists_bezout_of_no_common_maximal {u v : R}
    (h : ∀ m : Ideal R, m.IsMaximal → ¬ (u ∈ m ∧ v ∈ m)) :
    ∃ a b : R, a * u + b * v = 1 := by
  apply Ideal.mem_span_pair.mp
  by_contra hn
  have hproper := (Ideal.ne_top_iff_one (I := Ideal.span ({u, v} : Set R))).mpr hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  exact h m hm ⟨hle (Ideal.subset_span (by simp)), hle (Ideal.subset_span (by simp))⟩

private theorem hasFiniteCharacter_of_isDedekindDomain [IsDedekindDomain R] :
    HasFiniteCharacter R := by
  intro t ht
  let I := Ideal.span ({t} : Set R)
  have hI : I ≠ 0 := fun h ↦ ht (Ideal.span_singleton_eq_bot.mp h)
  refine ((Ideal.finite_factors hI).image
    (IsDedekindDomain.HeightOneSpectrum.asIdeal (R := R))).subset ?_
  intro m hm
  have hm0 : m ≠ ⊥ := by
    intro h
    exact ht (by simpa [h] using hm.2)
  let v : IsDedekindDomain.HeightOneSpectrum R := ⟨m, hm.1.isPrime, hm0⟩
  refine ⟨v, Ideal.dvd_iff_le.mpr ?_, rfl⟩
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm.2)

private theorem exists_local_column (A : Mat2 R) (hA : (A - 1).det = 0)
    (m : Ideal R) (hm : m.IsMaximal) :
    ∃ x : R, ¬ (A 0 0 + A 0 1 * x ∈ m ∧ A 1 0 + A 1 1 * x ∈ m) := by
  have hshift : (A - 1).det = A.det - (A 0 0 + A 1 1) + 1 := by
    simp [Matrix.det_fin_two, Matrix.sub_apply]
    ring
  have hone : A 0 0 + A 1 1 - A.det = 1 := by
    rw [hshift, ← sub_neg_eq_add, sub_eq_zero] at hA
    -- Move the diagonal sum to the other side of the determinant relation.
    calc
      A 0 0 + A 1 1 - A.det = - (A.det - (A 0 0 + A 1 1)) := by ring
      _ = 1 := by rw [hA, neg_neg]
  by_cases hz : A 0 0 ∈ m ∧ A 1 0 ∈ m
  · refine ⟨1, ?_⟩
    simp only [mul_one]
    intro h
    have h11 : A 1 1 ∈ m := by simpa using m.sub_mem h.2 hz.2
    have hdet : A.det ∈ m := by
      rw [Matrix.det_fin_two]
      exact m.sub_mem (m.mul_mem_left _ h11) (m.mul_mem_left _ hz.2)
    exact hm.isPrime.one_notMem (hone ▸ m.sub_mem (m.add_mem hz.1 h11) hdet)
  · exact ⟨0, by simpa using hz⟩

/-- The finite CRT is needed only at the maximal ideals containing the determinant. -/
private theorem exists_unimodular_image (A : Mat2 R) (hA : (A - 1).det = 0)
    (hfin : {m : Ideal R | m.IsMaximal ∧ A.det ∈ m}.Finite) :
    ∃ x a b : R, a * (A 0 0 + A 0 1 * x) + b * (A 1 0 + A 1 1 * x) = 1 := by
  classical
  let Bad := {m : Ideal R // m.IsMaximal ∧ A.det ∈ m}
  have hlocal (m : Bad) := exists_local_column A hA m.val m.property.1
  let residue (m : Bad) := (hlocal m).choose
  have hresidue (m : Bad) := (hlocal m).choose_spec
  obtain ⟨x, hx⟩ := crt_maximalIdealsContaining hfin residue
  refine ⟨x, exists_bezout_of_no_common_maximal (fun m hm hboth ↦ ?_)⟩
  have hd : A.det ∈ m := by
    have heq : A.det =
        A 1 1 * (A 0 0 + A 0 1 * x) - A 0 1 * (A 1 0 + A 1 1 * x) := by
      rw [Matrix.det_fin_two]
      ring
    rw [heq]
    exact m.sub_mem (m.mul_mem_left _ hboth.1) (m.mul_mem_left _ hboth.2)
  let bad : Bad := ⟨m, hm, hd⟩
  have lift_mem (u v : R) (h : u + v * x ∈ m) :
      u + v * residue bad ∈ m := by
    have heq : u + v * residue bad = (u + v * x) - v * (x - residue bad) := by
      ring
    rw [heq]
    exact m.sub_mem h (m.mul_mem_left v (hx bad))
  exact hresidue bad ⟨lift_mem _ _ hboth.1, lift_mem _ _ hboth.2⟩

private theorem detOneSplit_of_finiteCharacter (hR : HasFiniteCharacter R)
    (A : Mat2 R) (hA : (A - 1).det = 0) (hdet : A.det ≠ 0) :
    HasDetOneSplit A := by
  obtain ⟨x, a, b, hab⟩ := exists_unimodular_image A hA (hR A.det hdet)
  exact detOneSplit_of_unimodular_image A x ⟨a, b, hab⟩

def IsUnitRegular (H : Mat2 R) : Prop :=
  ∃ V : Mat2 R, IsUnit V ∧ H = H * V * H

def IsClear (A : Mat2 R) : Prop :=
  ∃ U H : Mat2 R, A = U + H ∧ IsUnit U ∧ IsUnitRegular H

def IsClearRing (R : Type*) [CommRing R] : Prop :=
  ∀ A : Mat2 R, IsClear A

def IsTwoGoodRing (R : Type*) [CommRing R] : Prop :=
  ∀ A : Mat2 R, IsTwoGood A

private theorem IsUnitRegular.isUnit_of_det_ne_zero [IsDomain R] {H : Mat2 R}
    (hH : IsUnitRegular H) (hne : H.det ≠ 0) : IsUnit H := by
  obtain ⟨V, _, h⟩ := hH
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul] at hdet
  apply (Matrix.isUnit_iff_isUnit_det H).mpr
  apply IsUnit.of_mul_eq_one V.det
  apply mul_left_cancel₀ hne
  calc
    H.det * (H.det * V.det) = H.det * V.det * H.det := by ring
    _ = H.det := hdet.symm
    _ = H.det * 1 := (mul_one _).symm

private theorem IsTwoGood.mul_unit {A : Mat2 R} (hA : IsTwoGood A) (U : (Mat2 R)ˣ) :
    IsTwoGood (A * (↑U : Mat2 R)) := by
  obtain ⟨X, Y, h, hX, hY⟩ := hA
  exact ⟨X * (↑U : Mat2 R), Y * (↑U : Mat2 R), by rw [h, add_mul],
    hX.mul U.isUnit, hY.mul U.isUnit⟩

/-- A clear decomposition either supplies two units or can be normalized by its unit summand. -/
private theorem IsClear.twoGood_or_normalize [IsDomain R] {A : Mat2 R} (hA : IsClear A) :
    IsTwoGood A ∨ ∃ (N : Mat2 R) (U : (Mat2 R)ˣ), A = N * ↑U ∧ (N - 1).det = 0 := by
  obtain ⟨_, H, heq, ⟨U, rfl⟩, hH⟩ := hA
  by_cases hdet : H.det = 0
  · let N := A * (↑U⁻¹ : Mat2 R)
    have hback : A = N * ↑U := by simp [N, mul_assoc]
    have hshift : N - 1 = H * (↑U⁻¹ : Mat2 R) := by
      simp [N, heq, add_mul]
    exact Or.inr ⟨N, U, hback, by rw [hshift, Matrix.det_mul, hdet, zero_mul]⟩
  · exact Or.inl ⟨↑U, H, heq, U.isUnit, hH.isUnit_of_det_ne_zero hdet⟩

private theorem diagSum_eq_one_of_det_sub_one_eq_zero {A : Mat2 R}
    (hshift : (A - 1).det = 0) (hdet : A.det = 0) :
    A 0 0 + A 1 1 = 1 := by
  have hformula : (A - 1).det = A.det - (A 0 0 + A 1 1) + 1 := by
    simp [Matrix.det_fin_two, Matrix.sub_apply]
    ring
  rw [hformula, hdet, zero_sub, neg_add_eq_sub, sub_eq_zero] at hshift
  exact hshift.symm

private def offDiagonalCommutator (P : Mat2 R) (b c : R) : Mat2 R :=
  P * !![0, b; c, 0] - !![0, b; c, 0] * P

private def commutatorDetExpr (P : Mat2 R) (b c : R) : R :=
  b * c - (P 0 1 * c + P 1 0 * b) ^ 2

private theorem det_offDiagonalCommutator (P : Mat2 R)
    (hdiag : P 0 0 + P 1 1 = 1) (hdet : P.det = 0) (b c : R) :
    (offDiagonalCommutator P b c).det = commutatorDetExpr P b c := by
  have h11 : P 1 1 = 1 - P 0 0 := eq_sub_of_add_eq (by rw [add_comm, hdiag])
  suffices heq : (offDiagonalCommutator P b c).det =
      commutatorDetExpr P b c - 4 * b * c * P.det by
    simpa [hdet] using heq
  simp [offDiagonalCommutator, commutatorDetExpr, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11]
  ring

private theorem exists_local_commutator (P : Mat2 R) (m : Ideal R) (hm : m.IsMaximal) :
    ∃ b c : R, commutatorDetExpr P b c ∉ m := by
  let : m.IsPrime := hm.isPrime
  have hmap (x : R) : Ideal.Quotient.mk m x = 0 ↔ x ∈ m :=
    Ideal.Quotient.eq_zero_iff_mem
  by_cases hr : P 1 0 ∈ m
  · by_cases hq : P 0 1 ∈ m
    · refine ⟨1, 1, ?_⟩
      rw [← hmap]
      simp [commutatorDetExpr, (hmap _).mpr hr, (hmap _).mpr hq]
    · refine ⟨0, 1, ?_⟩
      rw [← hmap]
      simpa [commutatorDetExpr, hmap] using hq
  · refine ⟨1, 0, ?_⟩
    rw [← hmap]
    simpa [commutatorDetExpr, hmap] using hr

private theorem exists_commutator_bezout (hR : HasFiniteCharacter R)
    (P : Mat2 R) (hdiag : P 0 0 + P 1 1 = 1) (hdet : P.det = 0)
    (d : R) (hd : d ≠ 0) :
    ∃ b c a s : R, a * d + s * (offDiagonalCommutator P b c).det = 1 := by
  classical
  let Bad := {m : Ideal R // m.IsMaximal ∧ d ∈ m}
  have hlocal (m : Bad) := exists_local_commutator P m.val m.property.1
  let bResidue (m : Bad) := (hlocal m).choose
  let cResidue (m : Bad) := (hlocal m).choose_spec.choose
  have hresidue (m : Bad) : commutatorDetExpr P (bResidue m) (cResidue m) ∉ m.val :=
    (hlocal m).choose_spec.choose_spec
  obtain ⟨b, hb⟩ := crt_maximalIdealsContaining (hR d hd) bResidue
  obtain ⟨c, hc⟩ := crt_maximalIdealsContaining (hR d hd) cResidue
  refine ⟨b, c, exists_bezout_of_no_common_maximal (fun m hm hboth ↦ ?_)⟩
  let bad : Bad := ⟨m, hm, hboth.1⟩
  have hb' : Ideal.Quotient.mk m b = Ideal.Quotient.mk m (bResidue bad) :=
    Ideal.Quotient.eq.mpr (hb bad)
  have hc' : Ideal.Quotient.mk m c = Ideal.Quotient.mk m (cResidue bad) :=
    Ideal.Quotient.eq.mpr (hc bad)
  apply hresidue bad
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk m (commutatorDetExpr P (bResidue bad) (cResidue bad)) = 0
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hboth.2
  rw [det_offDiagonalCommutator P hdiag hdet] at hzero
  simpa only [commutatorDetExpr, map_sub, map_add, map_mul, map_pow, hb', hc'] using hzero

private def splitMatrix (P : Mat2 R) (a d s b c : R) : Mat2 R :=
  a • P + d • (1 - P) + (1 + (s - 1) • P) * offDiagonalCommutator P b c

set_option maxHeartbeats 1600000 in
private theorem det_splitMatrix (P : Mat2 R) (hdiag : P 0 0 + P 1 1 = 1)
    (a d s b c : R) :
    (splitMatrix P a d s b c).det =
      a * d + s * (offDiagonalCommutator P b c).det +
        ((a - d) ^ 2 + (s - 1) ^ 2 * (offDiagonalCommutator P b c).det) * P.det := by
  have h11 : P 1 1 = 1 - P 0 0 := eq_sub_of_add_eq (by rw [add_comm, hdiag])
  simp [splitMatrix, offDiagonalCommutator, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct, Matrix.one_apply, smul_eq_mul, h11]
  ring

/-- Over a domain of finite character, a nonidentity scalar unit suffices for the singular split. -/
private theorem twoGood_of_singular_of_nontrivial_unit (hR : HasFiniteCharacter R)
    (P : Mat2 R) (hshift : (P - 1).det = 0) (hdet : P.det = 0)
    (ε : R) (hε : IsUnit ε) (hne : ε ≠ 1) : IsTwoGood P := by
  have hdiag := diagSum_eq_one_of_det_sub_one_eq_zero hshift hdet
  let d := 1 - ε
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨b, c, a, s, hbezout⟩ := exists_commutator_bezout hR P hdiag hdet d hd
  let X := splitMatrix P a d s b c
  have hdetSplit (z : R) :
      (splitMatrix P z d s b c).det = z * d + s * (offDiagonalCommutator P b c).det := by
    simp [det_splitMatrix P hdiag, hdet]
  have hX : X.det = 1 := (hdetSplit a).trans hbezout
  have hsub : X - P = splitMatrix P (a - 1) d s b c := by
    simp only [X, splitMatrix, sub_smul, one_smul]
    rw [add_sub_right_comm, add_sub_right_comm]
  have hPX : (P - X).det = ε := by
    rw [← neg_sub X P, Matrix.det_neg]
    simp only [Fintype.card_fin, neg_one_sq, one_mul, hsub, hdetSplit]
    calc
      (a - 1) * d + s * (offDiagonalCommutator P b c).det =
          (a * d + s * (offDiagonalCommutator P b c).det) - d := by ring
      _ = ε := by rw [hbezout, show d = 1 - ε by rfl, sub_sub_cancel]
  exact ⟨X, P - X, by simp, (Matrix.isUnit_iff_isUnit_det X).mpr (by rw [hX]; exact isUnit_one),
    (Matrix.isUnit_iff_isUnit_det (P - X)).mpr (by rwa [hPX])⟩

private theorem detOneSplit_of_isField (hR : IsField R)
    (P : Mat2 R) (hdiag : P 0 0 + P 1 1 = 1) : HasDetOneSplit P := by
  by_cases h00 : P 0 0 = 0
  · by_cases h10 : P 1 0 = 0
    · have h11 : P 1 1 = 1 := by simpa [h00] using hdiag
      exact detOneSplit_of_unimodular_image P 1 ⟨0, 1, by simp [h10, h11]⟩
    · obtain ⟨b, hb⟩ := hR.mul_inv_cancel h10
      exact detOneSplit_of_unimodular_image P 0 ⟨0, b, by simpa [mul_comm] using hb⟩
  · obtain ⟨a, ha⟩ := hR.mul_inv_cancel h00
    exact detOneSplit_of_unimodular_image P 0 ⟨a, 0, by simpa [mul_comm] using ha⟩

private def detSubSlope (P Y : Mat2 R) : R :=
  P 0 1 * Y 1 0 + P 1 0 * Y 0 1 - (P 0 0 * Y 1 1 + P 1 1 * Y 0 0)

private theorem det_smul_sub_of_det_eq_zero (P Y : Mat2 R) (hdet : P.det = 0) (t : R) :
    (t • P - Y).det = Y.det + t * detSubSlope P Y := by
  suffices heq : (t • P - Y).det = Y.det + t * detSubSlope P Y + t ^ 2 * P.det by
    simpa [hdet] using heq
  simp only [detSubSlope, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem detOneSplit_of_nonunit [IsDomain R]
    (hclear : IsClearRing R) (honly : ∀ x : R, IsUnit x → x = 1)
    (P : Mat2 R) (hdet : P.det = 0) {t : R} (ht : t ≠ 0) (htunit : ¬ IsUnit t) :
    HasDetOneSplit P := by
  obtain ⟨Y, K, hsum, hY, hK⟩ := hclear (t • P)
  have hYdet : Y.det = 1 := honly _ ((Matrix.isUnit_iff_isUnit_det Y).mp hY)
  have hKdet : K.det = 1 + t * detSubSlope P Y := by
    rw [show K = t • P - Y by rw [hsum, add_sub_cancel_left], det_smul_sub_of_det_eq_zero P Y hdet,
      hYdet]
  obtain ⟨m, hm, hle⟩ :=
    Ideal.exists_le_maximal (Ideal.span ({t} : Set R)) (mt Ideal.span_singleton_eq_top.mp htunit)
  have htmem : t ∈ m := hle (Ideal.subset_span (Set.mem_singleton t))
  have hKne : K.det ≠ 0 := by
    intro hz
    have hmem : K.det ∈ m := hz.symm ▸ m.zero_mem
    have hdiff := m.sub_mem hmem (m.mul_mem_left (detSubSlope P Y) htmem)
    rw [hKdet, mul_comm (detSubSlope P Y) t, add_sub_cancel_right] at hdiff
    exact hm.isPrime.one_notMem hdiff
  have hKone := honly _ ((Matrix.isUnit_iff_isUnit_det K).mp (hK.isUnit_of_det_ne_zero hKne))
  have hslope : detSubSlope P Y = 0 := by
    rw [hKone, eq_comm, add_eq_left] at hKdet
    exact (mul_eq_zero.mp hKdet).resolve_left ht
  refine ⟨Y, P - Y, by simp, hYdet, ?_⟩
  simpa [hslope, hYdet] using det_smul_sub_of_det_eq_zero P Y hdet (1 : R)

/-- For a domain with only the scalar unit 1, the nonfield case uses clearness on a scalar multiple. -/
private theorem detOneSplit_of_singular_of_only_one_unit [IsDomain R]
    (hclear : IsClearRing R) (honly : ∀ x : R, IsUnit x → x = 1)
    (P : Mat2 R) (hshift : (P - 1).det = 0) (hdet : P.det = 0) : HasDetOneSplit P := by
  by_cases hfield : IsField R
  · exact detOneSplit_of_isField hfield P (diagSum_eq_one_of_det_sub_one_eq_zero hshift hdet)
  · obtain ⟨t, ht, htunit⟩ : ∃ t : R, t ≠ 0 ∧ ¬ IsUnit t := by
      by_contra! h
      apply hfield
      exact ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun hx ↦ (h _ hx).exists_right_inv⟩
    exact detOneSplit_of_nonunit hclear honly P hdet ht htunit

/-- A clear two-by-two matrix ring over a domain of finite character is 2-good.
The determinants of the two summands are scalar units. -/
theorem twoGoodRing_of_clearRing_of_finiteCharacter [IsDomain R]
    (hR : HasFiniteCharacter R) (hclear : IsClearRing R) :
    ∀ A : Mat2 R, ∃ X Y : Mat2 R, A = X + Y ∧ IsUnit X.det ∧ IsUnit Y.det := by
  intro A
  suffices h : IsTwoGood A by
    obtain ⟨X, Y, hA, hX, hY⟩ := h
    exact ⟨X, Y, hA, (Matrix.isUnit_iff_isUnit_det X).mp hX,
      (Matrix.isUnit_iff_isUnit_det Y).mp hY⟩
  rcases (hclear A).twoGood_or_normalize with hA | ⟨N, U, hback, hshift⟩
  · exact hA
  · rw [hback]
    apply IsTwoGood.mul_unit _ U
    by_cases hdet : N.det = 0
    · by_cases hunit : ∃ ε : R, IsUnit ε ∧ ε ≠ 1
      · obtain ⟨ε, hε, hne⟩ := hunit
        exact twoGood_of_singular_of_nontrivial_unit hR N hshift hdet ε hε hne
      · have honly (x : R) (hx : IsUnit x) : x = 1 := by
          by_contra hne
          exact hunit ⟨x, hx, hne⟩
        exact (detOneSplit_of_singular_of_only_one_unit hclear honly N hshift hdet).isTwoGood
    · exact (detOneSplit_of_finiteCharacter hR N hshift hdet).isTwoGood

/-- Romaniv's proposed Dedekind-domain example, in the ordinary carrier universe. -/
def claim : Prop :=
  ∃ (S : Type) (ring : CommRing S) (dedekind : @IsDedekindDomain S ring),
    letI : CommRing S := ring
    letI : IsDedekindDomain S := dedekind
    Nontrivial (ClassGroup S) ∧ IsClearRing S ∧ ¬ IsTwoGoodRing S

/-- The Dedekind domain in Romaniv v1, §6(2), does not exist. -/
theorem result : ¬ claim := by
  rintro ⟨S, ring, dedekind, _, hclear, hnot⟩
  let : CommRing S := ring
  let : IsDedekindDomain S := dedekind
  apply hnot
  intro A
  obtain ⟨X, Y, hA, hX, hY⟩ :=
    twoGoodRing_of_clearRing_of_finiteCharacter hasFiniteCharacter_of_isDedekindDomain hclear A
  exact ⟨X, Y, hA, (Matrix.isUnit_iff_isUnit_det X).mpr hX,
    (Matrix.isUnit_iff_isUnit_det Y).mpr hY⟩

end D5.S3.Factorization.Dedekind.RomanivSectionSixTwo
