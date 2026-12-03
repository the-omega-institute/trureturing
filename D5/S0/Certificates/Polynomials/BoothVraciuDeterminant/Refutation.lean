/- GID: D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.Group.ForwardDiff]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.claim; result=D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result; claim=D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.claim
   digest: Booth and Vraciu's determinant degree prediction fails at (5, 10, 5, 0). -/

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Factors0To17
import D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Factors18To35
import D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Factors36To53
import D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Factors54To71
import D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Factors72To83

set_option autoImplicit false

namespace D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Refutation

open Polynomial
open D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.PLU (Certificate)

/-- The paper's binomial polynomial, including the negative lower index convention. -/
private noncomputable def binomPoly (p : ℚ[X]) (k : ℤ) : ℚ[X] :=
  if k < 0 then 0 else (descPochhammer ℚ k.toNat).comp p * C ((k.toNat.factorial : ℚ)⁻¹)

/-- Matrix entries of (10) and (11), with one-based coordinates and signed indices. -/
private def paperEntry {S : Type*} [Ring S] (K L a ε : ℕ)
    (left : ℤ → S) (top bottom : ℤ → ℤ → S)
    (r c : Fin (2*L)) : S :=
  let i : ℤ := (r.val : ℤ) + 1
  let j : ℤ := (c.val : ℤ) + 1
  let ell := j - (2*(L : ℤ) - a + 1)
  if j ≤ 2*(L : ℤ) - a then
    if i ≤ L then left (i-j+K) else left (j-i+L-K)
  else if i ≤ L then
    (if ((L : ℤ)-K+i-ell) % 2 = 0 then 1 else -1) *
      top ((L : ℤ)-i+ell) ((a : ℤ)-1)
  else
    (if (i-K-ell+ε) % 2 = 0 then 1 else -1) *
      bottom (2*(L : ℤ)-i+ell) ((a : ℤ)-1)

noncomputable def paperMatrix (K L a ε : ℕ) : Matrix (Fin (2*L)) (Fin (2*L)) ℚ[X] :=
  paperEntry K L a ε (binomPoly X)
    (fun s => binomPoly (X + C (s : ℚ)))
    (fun s => binomPoly (C (s : ℚ)))

noncomputable def determinantPolynomial (K L a ε : ℕ) : ℚ[X] :=
  (paperMatrix K L a ε).det

def predictedDegree (K L a : ℕ) : ℕ :=
  ((L : ℤ)^2 - (a : ℤ)*((L : ℤ)-K) + max 0 ((L : ℤ)-K-K+2*a-3)).toNat

def claim : Prop :=
  ∀ K L a ε : ℕ, 1 ≤ K → 1 ≤ a → K+a ≤ L → L ≤ 2*K → ε ≤ 1 →
    (determinantPolynomial K L a ε).natDegree = predictedDegree K L a

private theorem degree_vanishing (P : ℚ[X]) (h : P.natDegree ≤ 82) :
    (fwdDiff (1 : ℚ))^[83] P.eval 0 = 0 := by
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega : P.natDegree < 83)]
  rfl

private theorem conjecture_vanishing (h : claim) :
    (fwdDiff (1 : ℚ))^[83] (determinantPolynomial 5 10 5 0).eval 0 = 0 := by
  apply degree_vanishing
  rw [h 5 10 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

private abbrev modulus := 1000003
private abbrev R := ZMod modulus

private def chooseNat {S : Type*} [Ring S] (n : ℕ) (k : ℤ) : S :=
  if k < 0 then 0 else (Nat.fast_choose n k.toNat : S)

private def sampleMatrix {S : Type*} [Ring S] (t : ℕ) : Matrix (Fin 20) (Fin 20) S :=
  paperEntry 5 10 5 0 (chooseNat t)
    (fun s => chooseNat (t + s.toNat))
    (fun s => chooseNat s.toNat)

private theorem eval_binom (p : ℚ[X]) (t n : ℕ) (k : ℤ)
    (h : p.eval (t : ℚ) = (n : ℚ)) :
    (binomPoly p k).eval (t : ℚ) = chooseNat n k := by
  simp only [binomPoly, chooseNat]
  split
  · simp
  · rw [eval_mul, eval_C, eval_comp, h, ← div_eq_mul_inv,
      ← Nat.cast_choose_eq_descPochhammer_div, Nat.choose_eq_fast_choose]

private theorem paper_entry_eval (t : ℕ) (r c : Fin 20) :
    (paperMatrix 5 10 5 0 r c).eval (t : ℚ) = sampleMatrix t r c := by
  have hr := r.isLt
  dsimp only [paperMatrix, sampleMatrix, paperEntry]
  norm_num only [Nat.cast_ofNat]
  split <;> rename_i hleft
  · split <;> exact eval_binom X t t _ eval_X
  · split <;> rename_i htop
    · simp only [eval_mul, apply_ite, eval_one, eval_neg]
      congr 1
      apply eval_binom
      rw [eval_add, eval_X, eval_C, Nat.cast_add]
      congr 1
      rw [← Int.cast_natCast]
      apply congrArg (fun x : ℤ => (x : ℚ))
      symm
      apply Int.toNat_of_nonneg
      change 0 ≤ 10 - ((r.val : ℤ)+1) + ((c.val : ℤ)+1-16)
      omega
    · simp only [eval_mul, apply_ite, eval_one, eval_neg]
      congr 1
      apply eval_binom
      rw [eval_C, ← Int.cast_natCast]
      apply congrArg (fun x : ℤ => (x : ℚ))
      symm
      apply Int.toNat_of_nonneg
      change 0 ≤ 20 - ((r.val : ℤ)+1) + ((c.val : ℤ)+1-16)
      omega

private theorem sampleMatrix_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (t : ℕ) :
    (sampleMatrix (S := S) t).map f = sampleMatrix t := by
  ext r c
  change f (sampleMatrix t r c) = sampleMatrix t r c
  simp only [sampleMatrix, paperEntry, chooseNat]
  split_ifs <;> simp

private def integerDet (t : ℕ) : ℤ := (sampleMatrix t).det

private theorem paper_eval_det (t : ℕ) :
    (determinantPolynomial 5 10 5 0).eval (t : ℚ) = (integerDet t : ℚ) := by
  change (Polynomial.evalRingHom (t : ℚ)) (paperMatrix 5 10 5 0).det =
    (Int.castRingHom ℚ) (sampleMatrix t).det
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    sampleMatrix_map]
  congr 1
  ext i j
  exact paper_entry_eval t i j

private theorem integerDet_mod (t : ℕ) : (integerDet t : R) = (sampleMatrix t).det := by
  rw [integerDet, Int.cast_det]
  exact congrArg Matrix.det (sampleMatrix_map (Int.castRingHom R) t)

private def weight (k : ℕ) : ℤ := (-1)^(83-k) * Nat.fast_choose 83 k

private noncomputable def integerDifference : ℤ :=
  ∑ k ∈ Finset.range 84, weight k * integerDet k

private theorem paper_difference :
    (fwdDiff (1 : ℚ))^[83] (determinantPolynomial 5 10 5 0).eval 0 =
    (integerDifference : ℚ) := by
  rw [fwdDiff_iter_eq_sum_shift]
  rw [integerDifference, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [nsmul_eq_mul, mul_one, zero_add, paper_eval_det, Int.cast_mul, weight,
    ← Nat.choose_eq_fast_choose, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

namespace PLU

private abbrev Index := Fin 20
private abbrev Mat := Matrix Index Index R


private def entry (a : Array (Array ℕ)) (i j : Index) : R :=
  ((a.getD i.val #[]).getD j.val 0 : ℕ)

private def matrix (a : Array (Array ℕ)) : Mat := entry a

private def swapRows (A : Mat) (ij : Index × Index) : Mat :=
  fun i j => A (Equiv.swap ij.1 ij.2 i) j

/-- The sign factor contributed by the specified row swaps. -/
private def swapSign (swaps : List (Index × Index)) : R :=
  (swaps.map (fun (i, j) => if i = j then 1 else -1)).prod

private def permute (A : Mat) (swaps : List (Index × Index)) : Mat :=
  swaps.foldl swapRows A

private theorem det_swap (A : Mat) (ij : Index × Index) :
    (swapRows A ij).det = (if ij.1 = ij.2 then 1 else -1) * A.det := by
  change (A.submatrix (Equiv.swap ij.1 ij.2) id).det = _
  rw [Matrix.det_permute, Equiv.Perm.sign_swap']
  split <;> norm_num

private theorem det_permute (A : Mat) (swaps : List (Index × Index)) :
    (permute A swaps).det = swapSign swaps * A.det := by
  induction swaps generalizing A with
  | nil => simp [permute, swapSign]
  | cons ij rest ih =>
    rw [show permute A (ij :: rest) = permute (swapRows A ij) rest by rfl, ih, det_swap]
    simp [swapSign]

private theorem sq_swapSign (swaps : List (Index × Index)) : swapSign swaps * swapSign swaps = 1 := by
  induction swaps with
  | nil => simp [swapSign]
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    by_cases h : i = j
    · simpa [swapSign, h] using ih
    · simpa [swapSign, h] using ih

private def dot (l u : Mat) (i j : Index) : R :=
  ((List.finRange 20).map (fun k => l i k * u k j)).sum

private theorem dot_eq (l u : Mat) (i j : Index) : dot l u i j = (l * u) i j := by
  rw [Matrix.mul_apply]
  simp [dot, ← List.sum_toFinset _ (List.nodup_finRange 20)]

private def rowCheck (A : Mat) (c : Certificate) (i : Index) : Bool :=
  (List.finRange 20).all (fun j =>
    let l := matrix c.lower
    let u := matrix c.upper
    decide ((i < j → l i j = 0) ∧ (j < i → u i j = 0) ∧
      dot l u i j = permute A c.swaps i j)) &&
  decide (matrix c.lower i i = 1)

private def check (A : Mat) (c : Certificate) : Bool :=
  (List.finRange 20).all (rowCheck A c) &&
  decide (swapSign c.swaps * ((List.finRange 20).map (fun i => matrix c.upper i i)).prod =
    (c.value : R))

private theorem sound (A : Mat) (c : Certificate) (h : check A c = true) :
    A.det = (c.value : R) := by
  have rows := (Bool.and_eq_true_iff.mp h).1
  have tests (i : Index) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rows i (List.mem_finRange i))
  have cell (i j : Index) := of_decide_eq_true
    (List.all_eq_true.mp (tests i).1 j (List.mem_finRange j))
  have hl : (matrix c.lower).IsLowerTriangular := fun i j hij => (cell i j).1 hij
  have hu : (matrix c.upper).IsUpperTriangular := fun i j hij => (cell i j).2.1 hij
  have hd : (matrix c.lower).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hl]
    have he (i : Index) : matrix c.lower i i = 1 := of_decide_eq_true (tests i).2
    simp [he]
  have hm : matrix c.lower * matrix c.upper = permute A c.swaps := by
    ext i j
    exact (dot_eq _ _ _ _).symm.trans (cell i j).2.2
  have hp : (matrix c.upper).det = swapSign c.swaps * A.det := by
    simpa only [Matrix.det_mul, hd, one_mul, det_permute] using congrArg Matrix.det hm
  have hv := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [Matrix.det_of_isUpperTriangular hu] at hp
  simp only [← List.prod_toFinset _ (List.nodup_finRange 20), List.toFinset_finRange] at hv
  rw [hp, ← mul_assoc, sq_swapSign, one_mul] at hv
  exact hv

end PLU

open _root_.D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Refutation.PLU
open D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.PLU

private theorem determinant0 : (sampleMatrix 0 : Mat).det = (0 : R) :=
  sound _ certificate0 (by decide +kernel)

private theorem determinant1 : (sampleMatrix 1 : Mat).det = (0 : R) :=
  sound _ certificate1 (by decide +kernel)

private theorem determinant2 : (sampleMatrix 2 : Mat).det = (0 : R) :=
  sound _ certificate2 (by decide +kernel)

private theorem determinant3 : (sampleMatrix 3 : Mat).det = (0 : R) :=
  sound _ certificate3 (by decide +kernel)

private theorem determinant4 : (sampleMatrix 4 : Mat).det = (0 : R) :=
  sound _ certificate4 (by decide +kernel)

private theorem determinant5 : (sampleMatrix 5 : Mat).det = (999971 : R) :=
  sound _ certificate5 (by decide +kernel)

private theorem determinant6 : (sampleMatrix 6 : Mat).det = (0 : R) :=
  sound _ certificate6 (by decide +kernel)

private theorem determinant7 : (sampleMatrix 7 : Mat).det = (428620 : R) :=
  sound _ certificate7 (by decide +kernel)

private theorem determinant8 : (sampleMatrix 8 : Mat).det = (0 : R) :=
  sound _ certificate8 (by decide +kernel)

private theorem determinant9 : (sampleMatrix 9 : Mat).det = (822307 : R) :=
  sound _ certificate9 (by decide +kernel)

private theorem determinant10 : (sampleMatrix 10 : Mat).det = (693412 : R) :=
  sound _ certificate10 (by decide +kernel)

private theorem determinant11 : (sampleMatrix 11 : Mat).det = (391827 : R) :=
  sound _ certificate11 (by decide +kernel)

private theorem determinant12 : (sampleMatrix 12 : Mat).det = (252137 : R) :=
  sound _ certificate12 (by decide +kernel)

private theorem determinant13 : (sampleMatrix 13 : Mat).det = (624921 : R) :=
  sound _ certificate13 (by decide +kernel)

private theorem determinant14 : (sampleMatrix 14 : Mat).det = (127113 : R) :=
  sound _ certificate14 (by decide +kernel)

private theorem determinant15 : (sampleMatrix 15 : Mat).det = (820407 : R) :=
  sound _ certificate15 (by decide +kernel)

private theorem determinant16 : (sampleMatrix 16 : Mat).det = (38166 : R) :=
  sound _ certificate16 (by decide +kernel)

private theorem determinant17 : (sampleMatrix 17 : Mat).det = (790679 : R) :=
  sound _ certificate17 (by decide +kernel)

private theorem determinant18 : (sampleMatrix 18 : Mat).det = (842683 : R) :=
  sound _ certificate18 (by decide +kernel)

private theorem determinant19 : (sampleMatrix 19 : Mat).det = (247776 : R) :=
  sound _ certificate19 (by decide +kernel)

private theorem determinant20 : (sampleMatrix 20 : Mat).det = (176193 : R) :=
  sound _ certificate20 (by decide +kernel)

private theorem determinant21 : (sampleMatrix 21 : Mat).det = (634371 : R) :=
  sound _ certificate21 (by decide +kernel)

private theorem determinant22 : (sampleMatrix 22 : Mat).det = (639295 : R) :=
  sound _ certificate22 (by decide +kernel)

private theorem determinant23 : (sampleMatrix 23 : Mat).det = (773260 : R) :=
  sound _ certificate23 (by decide +kernel)

private theorem determinant24 : (sampleMatrix 24 : Mat).det = (906622 : R) :=
  sound _ certificate24 (by decide +kernel)

private theorem determinant25 : (sampleMatrix 25 : Mat).det = (841572 : R) :=
  sound _ certificate25 (by decide +kernel)

private theorem determinant26 : (sampleMatrix 26 : Mat).det = (678539 : R) :=
  sound _ certificate26 (by decide +kernel)

private theorem determinant27 : (sampleMatrix 27 : Mat).det = (311871 : R) :=
  sound _ certificate27 (by decide +kernel)

private theorem determinant28 : (sampleMatrix 28 : Mat).det = (646158 : R) :=
  sound _ certificate28 (by decide +kernel)

private theorem determinant29 : (sampleMatrix 29 : Mat).det = (958367 : R) :=
  sound _ certificate29 (by decide +kernel)

private theorem determinant30 : (sampleMatrix 30 : Mat).det = (93034 : R) :=
  sound _ certificate30 (by decide +kernel)

private theorem determinant31 : (sampleMatrix 31 : Mat).det = (416527 : R) :=
  sound _ certificate31 (by decide +kernel)

private theorem determinant32 : (sampleMatrix 32 : Mat).det = (434426 : R) :=
  sound _ certificate32 (by decide +kernel)

private theorem determinant33 : (sampleMatrix 33 : Mat).det = (937207 : R) :=
  sound _ certificate33 (by decide +kernel)

private theorem determinant34 : (sampleMatrix 34 : Mat).det = (812396 : R) :=
  sound _ certificate34 (by decide +kernel)

private theorem determinant35 : (sampleMatrix 35 : Mat).det = (268305 : R) :=
  sound _ certificate35 (by decide +kernel)

private theorem determinant36 : (sampleMatrix 36 : Mat).det = (210160 : R) :=
  sound _ certificate36 (by decide +kernel)

private theorem determinant37 : (sampleMatrix 37 : Mat).det = (472693 : R) :=
  sound _ certificate37 (by decide +kernel)

private theorem determinant38 : (sampleMatrix 38 : Mat).det = (186151 : R) :=
  sound _ certificate38 (by decide +kernel)

private theorem determinant39 : (sampleMatrix 39 : Mat).det = (295983 : R) :=
  sound _ certificate39 (by decide +kernel)

private theorem determinant40 : (sampleMatrix 40 : Mat).det = (380349 : R) :=
  sound _ certificate40 (by decide +kernel)

private theorem determinant41 : (sampleMatrix 41 : Mat).det = (122744 : R) :=
  sound _ certificate41 (by decide +kernel)

private theorem determinant42 : (sampleMatrix 42 : Mat).det = (819691 : R) :=
  sound _ certificate42 (by decide +kernel)

private theorem determinant43 : (sampleMatrix 43 : Mat).det = (932883 : R) :=
  sound _ certificate43 (by decide +kernel)

private theorem determinant44 : (sampleMatrix 44 : Mat).det = (201266 : R) :=
  sound _ certificate44 (by decide +kernel)

private theorem determinant45 : (sampleMatrix 45 : Mat).det = (81857 : R) :=
  sound _ certificate45 (by decide +kernel)

private theorem determinant46 : (sampleMatrix 46 : Mat).det = (281039 : R) :=
  sound _ certificate46 (by decide +kernel)

private theorem determinant47 : (sampleMatrix 47 : Mat).det = (614329 : R) :=
  sound _ certificate47 (by decide +kernel)

private theorem determinant48 : (sampleMatrix 48 : Mat).det = (104163 : R) :=
  sound _ certificate48 (by decide +kernel)

private theorem determinant49 : (sampleMatrix 49 : Mat).det = (600669 : R) :=
  sound _ certificate49 (by decide +kernel)

private theorem determinant50 : (sampleMatrix 50 : Mat).det = (652275 : R) :=
  sound _ certificate50 (by decide +kernel)

private theorem determinant51 : (sampleMatrix 51 : Mat).det = (201490 : R) :=
  sound _ certificate51 (by decide +kernel)

private theorem determinant52 : (sampleMatrix 52 : Mat).det = (694533 : R) :=
  sound _ certificate52 (by decide +kernel)

private theorem determinant53 : (sampleMatrix 53 : Mat).det = (182760 : R) :=
  sound _ certificate53 (by decide +kernel)

private theorem determinant54 : (sampleMatrix 54 : Mat).det = (904259 : R) :=
  sound _ certificate54 (by decide +kernel)

private theorem determinant55 : (sampleMatrix 55 : Mat).det = (173444 : R) :=
  sound _ certificate55 (by decide +kernel)

private theorem determinant56 : (sampleMatrix 56 : Mat).det = (27343 : R) :=
  sound _ certificate56 (by decide +kernel)

private theorem determinant57 : (sampleMatrix 57 : Mat).det = (170017 : R) :=
  sound _ certificate57 (by decide +kernel)

private theorem determinant58 : (sampleMatrix 58 : Mat).det = (237665 : R) :=
  sound _ certificate58 (by decide +kernel)

private theorem determinant59 : (sampleMatrix 59 : Mat).det = (647336 : R) :=
  sound _ certificate59 (by decide +kernel)

private theorem determinant60 : (sampleMatrix 60 : Mat).det = (983605 : R) :=
  sound _ certificate60 (by decide +kernel)

private theorem determinant61 : (sampleMatrix 61 : Mat).det = (790497 : R) :=
  sound _ certificate61 (by decide +kernel)

private theorem determinant62 : (sampleMatrix 62 : Mat).det = (238129 : R) :=
  sound _ certificate62 (by decide +kernel)

private theorem determinant63 : (sampleMatrix 63 : Mat).det = (435586 : R) :=
  sound _ certificate63 (by decide +kernel)

private theorem determinant64 : (sampleMatrix 64 : Mat).det = (174962 : R) :=
  sound _ certificate64 (by decide +kernel)

private theorem determinant65 : (sampleMatrix 65 : Mat).det = (632762 : R) :=
  sound _ certificate65 (by decide +kernel)

private theorem determinant66 : (sampleMatrix 66 : Mat).det = (341802 : R) :=
  sound _ certificate66 (by decide +kernel)

private theorem determinant67 : (sampleMatrix 67 : Mat).det = (764988 : R) :=
  sound _ certificate67 (by decide +kernel)

private theorem determinant68 : (sampleMatrix 68 : Mat).det = (536013 : R) :=
  sound _ certificate68 (by decide +kernel)

private theorem determinant69 : (sampleMatrix 69 : Mat).det = (488067 : R) :=
  sound _ certificate69 (by decide +kernel)

private theorem determinant70 : (sampleMatrix 70 : Mat).det = (8711 : R) :=
  sound _ certificate70 (by decide +kernel)

private theorem determinant71 : (sampleMatrix 71 : Mat).det = (864501 : R) :=
  sound _ certificate71 (by decide +kernel)

private theorem determinant72 : (sampleMatrix 72 : Mat).det = (786138 : R) :=
  sound _ certificate72 (by decide +kernel)

private theorem determinant73 : (sampleMatrix 73 : Mat).det = (370489 : R) :=
  sound _ certificate73 (by decide +kernel)

private theorem determinant74 : (sampleMatrix 74 : Mat).det = (400311 : R) :=
  sound _ certificate74 (by decide +kernel)

private theorem determinant75 : (sampleMatrix 75 : Mat).det = (574087 : R) :=
  sound _ certificate75 (by decide +kernel)

private theorem determinant76 : (sampleMatrix 76 : Mat).det = (20969 : R) :=
  sound _ certificate76 (by decide +kernel)

private theorem determinant77 : (sampleMatrix 77 : Mat).det = (62145 : R) :=
  sound _ certificate77 (by decide +kernel)

private theorem determinant78 : (sampleMatrix 78 : Mat).det = (383335 : R) :=
  sound _ certificate78 (by decide +kernel)

private theorem determinant79 : (sampleMatrix 79 : Mat).det = (496924 : R) :=
  sound _ certificate79 (by decide +kernel)

private theorem determinant80 : (sampleMatrix 80 : Mat).det = (977222 : R) :=
  sound _ certificate80 (by decide +kernel)

private theorem determinant81 : (sampleMatrix 81 : Mat).det = (664131 : R) :=
  sound _ certificate81 (by decide +kernel)

private theorem determinant82 : (sampleMatrix 82 : Mat).det = (953779 : R) :=
  sound _ certificate82 (by decide +kernel)

private theorem determinant83 : (sampleMatrix 83 : Mat).det = (55935 : R) :=
  sound _ certificate83 (by decide +kernel)

private def determinantValues : Array ℕ := #[
  0, 0, 0, 0, 0, 999971, 0, 428620, 0, 822307, 693412, 391827,
  252137, 624921, 127113, 820407, 38166, 790679, 842683, 247776, 176193, 634371, 639295, 773260,
  906622, 841572, 678539, 311871, 646158, 958367, 93034, 416527, 434426, 937207, 812396, 268305,
  210160, 472693, 186151, 295983, 380349, 122744, 819691, 932883, 201266, 81857, 281039, 614329,
  104163, 600669, 652275, 201490, 694533, 182760, 904259, 173444, 27343, 170017, 237665, 647336,
  983605, 790497, 238129, 435586, 174962, 632762, 341802, 764988, 536013, 488067, 8711, 864501,
  786138, 370489, 400311, 574087, 20969, 62145, 383335, 496924, 977222, 664131, 953779, 55935]

private theorem determinantValues_correct (k : Fin 84) :
    (sampleMatrix k.val : Mat).det = (determinantValues.getD k.val 0 : R) := by
  fin_cases k
  · exact determinant0
  · exact determinant1
  · exact determinant2
  · exact determinant3
  · exact determinant4
  · exact determinant5
  · exact determinant6
  · exact determinant7
  · exact determinant8
  · exact determinant9
  · exact determinant10
  · exact determinant11
  · exact determinant12
  · exact determinant13
  · exact determinant14
  · exact determinant15
  · exact determinant16
  · exact determinant17
  · exact determinant18
  · exact determinant19
  · exact determinant20
  · exact determinant21
  · exact determinant22
  · exact determinant23
  · exact determinant24
  · exact determinant25
  · exact determinant26
  · exact determinant27
  · exact determinant28
  · exact determinant29
  · exact determinant30
  · exact determinant31
  · exact determinant32
  · exact determinant33
  · exact determinant34
  · exact determinant35
  · exact determinant36
  · exact determinant37
  · exact determinant38
  · exact determinant39
  · exact determinant40
  · exact determinant41
  · exact determinant42
  · exact determinant43
  · exact determinant44
  · exact determinant45
  · exact determinant46
  · exact determinant47
  · exact determinant48
  · exact determinant49
  · exact determinant50
  · exact determinant51
  · exact determinant52
  · exact determinant53
  · exact determinant54
  · exact determinant55
  · exact determinant56
  · exact determinant57
  · exact determinant58
  · exact determinant59
  · exact determinant60
  · exact determinant61
  · exact determinant62
  · exact determinant63
  · exact determinant64
  · exact determinant65
  · exact determinant66
  · exact determinant67
  · exact determinant68
  · exact determinant69
  · exact determinant70
  · exact determinant71
  · exact determinant72
  · exact determinant73
  · exact determinant74
  · exact determinant75
  · exact determinant76
  · exact determinant77
  · exact determinant78
  · exact determinant79
  · exact determinant80
  · exact determinant81
  · exact determinant82
  · exact determinant83

private def weightedValues : R :=
  ((List.finRange 84).map fun k =>
    (weight k.val : R) * (determinantValues.getD k.val 0 : R)).sum

private theorem weightedValues_eq : weightedValues = (375536 : R) := by
  decide +kernel

private theorem difference_residue : (integerDifference : R) = (375536 : R) := by
  rw [← weightedValues_eq, integerDifference, Int.cast_sum, weightedValues,
    ← List.sum_toFinset _ (List.nodup_finRange 84), List.toFinset_finRange,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (weight k : R) * (determinantValues.getD k 0 : R)) 84]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 84 := Finset.mem_range.mp hk
  rw [Int.cast_mul, integerDet_mod, determinantValues_correct ⟨k, hk'⟩]

private theorem witness_difference_ne_zero :
    (fwdDiff (1 : ℚ))^[83] (determinantPolynomial 5 10 5 0).eval 0 ≠ 0 := by
  intro h
  have hq : (integerDifference : ℚ) = 0 := paper_difference.symm.trans h
  have hz : integerDifference = 0 := by exact_mod_cast hq
  have hn : (375536 : R) ≠ 0 := by decide
  exact hn (difference_residue.symm.trans (by simp [hz]))

theorem result : ¬ claim :=
  fun h => witness_difference_ne_zero (conjecture_vanishing h)

#print axioms paper_difference
#print axioms difference_residue
#print axioms result

end D5.S0.Certificates.Polynomials.BoothVraciuDeterminant.Refutation
