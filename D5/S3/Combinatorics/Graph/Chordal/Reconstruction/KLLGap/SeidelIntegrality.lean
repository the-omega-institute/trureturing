/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SeidelIntegrality
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral characteristic coefficients bound products of the nonzero spectral factors of Seidel matrices. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open scoped BigOperators Matrix Polynomial
open Polynomial Matrix Finset Unitary

private theorem integer_polynomial_nonzero_product {I : Type*} [Fintype I]
    (p : ℤ[X]) (ell : I → ℝ)
    (hp : p.map (Int.castRingHom ℝ) = ∏ i, (X - C (ell i))) :
    1 ≤ ∏ i ∈ univ.filter (fun i => ell i ≠ 0), |ell i| := by
  classical
  let z : Finset I := univ.filter (fun i => ell i = 0)
  let nz : Finset I := univ.filter (fun i => ell i ≠ 0)
  have hprod : p.map (Int.castRingHom ℝ) = (X : ℝ[X])^z.card *
      ∏ i ∈ nz, (X - C (ell i)) := by
    rw [hp, ← prod_filter_mul_prod_filter_not univ (fun i : I => ell i = 0)]
    congr 1
    calc
      (∏ i ∈ z, (X - C (ell i))) = ∏ _i ∈ z, (X : ℝ[X]) := by
        apply prod_congr rfl
        intro i hi
        have hzero : ell i = 0 := (mem_filter.mp hi).2
        simp [hzero]
      _ = _ := by simp
  have hcoeff := congrArg (fun f : ℝ[X] => f.coeff z.card) hprod
  change (p.map (Int.castRingHom ℝ)).coeff z.card =
    ((X : ℝ[X])^z.card * ∏ i ∈ nz, (X - C (ell i))).coeff z.card at hcoeff
  have hc_eq := coeff_X_pow_mul (∏ i ∈ nz, (X - C (ell i))) z.card 0
  simp only [Nat.zero_add] at hc_eq
  rw [coeff_map, hc_eq] at hcoeff
  simp only [coeff_zero_eq_eval_zero,
    eval_prod, eval_sub, eval_X, eval_C, zero_sub] at hcoeff
  change (p.coeff z.card : ℝ) = ∏ i ∈ nz, -ell i at hcoeff
  have hpne : (∏ i ∈ nz, -ell i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (mem_filter.mp hi).2
  have hzne : p.coeff z.card ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hcoeff
    exact hpne hcoeff.symm
  have hpos : (1 : ℤ) ≤ |p.coeff z.card| := by
    have hh := abs_pos.mpr hzne
    omega
  have hpos' : (1 : ℝ) ≤ |(p.coeff z.card : ℝ)| := by exact_mod_cast hpos
  rw [hcoeff, abs_prod] at hpos'
  simpa only [abs_neg] using hpos'

private theorem opposite_root {D : ℕ} (hD : ¬ IsSquare D) (p : ℤ[X]) :
    (p.map (Int.castRingHom ℝ)).IsRoot (Real.sqrt D) ↔
      (p.map (Int.castRingHom ℝ)).IsRoot (-Real.sqrt D) := by
  let q : ℝ := Real.sqrt D
  let m : ℤ[X] := X^2 - C (D : ℤ)
  have hm : m.Monic := monic_X_pow_sub_C _ (by decide)
  have hmdeg : m.natDegree = 2 := natDegree_X_pow_sub_C
  have hmne : m ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hmdeg
    omega
  have hdeg := natDegree_modByMonic_lt p hm hmne
  rw [hmdeg] at hdeg
  obtain ⟨a,b,hab⟩ :=
    exists_eq_X_add_C_of_natDegree_le_one (show (p %ₘ m).natDegree ≤ 1 by omega)
  have hq : q^2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  have hqirr : Irrational q := irrational_sqrt_natCast_iff.mpr hD
  have habroot (x : ℝ) (hx : x^2 = (D : ℝ)) :
      (p.map (Int.castRingHom ℝ)).eval x = (a : ℝ) * x + (b : ℝ) := by
    have hpm : p = C a * X + C b + m * (p /ₘ m) := by
      nth_rw 1 [← modByMonic_add_div p m, hab]
    rw [hpm]
    simp [m, hx]
  change (p.map (Int.castRingHom ℝ)).eval q = 0 ↔
    (p.map (Int.castRingHom ℝ)).eval (-q) = 0
  rw [habroot q hq, habroot (-q) (by rw [neg_sq, hq])]
  have hzero {x : ℝ} (hxirr : Irrational x) (he : (a : ℝ) * x + (b : ℝ) = 0) :
      a = 0 ∧ b = 0 := by
    by_contra h
    have ha : a ≠ 0 := by
      intro ha
      rw [ha, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at he
      exact h ⟨ha,he⟩
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hrat : x = (-b : ℝ) / (a : ℝ) := by
      apply (eq_div_iff ha').mpr
      linarith
    exact (hxirr.ne_rational (-b) a) (by simpa only [Int.cast_neg] using hrat)
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := hzero hqirr h
    simp [ha,hb]
  · intro h
    obtain ⟨ha,hb⟩ := hzero hqirr.neg h
    simp [ha,hb]

private theorem integer_polynomial_opposite_multiplicity {D : ℕ} (hD : ¬ IsSquare D)
    (p : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) ≠ 0) :
    rootMultiplicity (Real.sqrt D) (p.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-Real.sqrt D) (p.map (Int.castRingHom ℝ)) := by
  apply le_antisymm
  · by_contra h
    have hlt := lt_of_not_ge h
    rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hp] at hlt
    have h' :
        (derivative^[rootMultiplicity (-Real.sqrt D) (p.map (Int.castRingHom ℝ))]
          (p.map (Int.castRingHom ℝ))).IsRoot (-Real.sqrt D) := by
      rw [iterate_derivative_map]
      apply (opposite_root hD _).mp
      simpa only [iterate_derivative_map] using hlt _ le_rfl
    have hx := lt_rootMultiplicity_of_isRoot_iterate_derivative hp
      (fun m hm => by
        rw [iterate_derivative_map]
        apply (opposite_root hD _).mp
        simpa only [iterate_derivative_map] using hlt m hm)
    exact (Nat.lt_irrefl _) hx
  · by_contra h
    have hlt := lt_of_not_ge h
    rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hp] at hlt
    have hx := lt_rootMultiplicity_of_isRoot_iterate_derivative hp
      (fun m hm => by
        rw [iterate_derivative_map]
        apply (opposite_root hD _).mpr
        simpa only [iterate_derivative_map] using hlt m hm)
    exact (Nat.lt_irrefl _) hx

private theorem conjugated_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (conjStarAlgAut ℝ _ U A).charpoly = A.charpoly := by
  rw [conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
  simp

/-- Nonsquare shift by a quadratic integer gives conjugate eigenvalues with equal multiplicity. -/
theorem seidel_nonsquare_multiplicities_eq {n D : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian) (hD : ¬ IsSquare D) :
    (univ.filter fun i => hA.eigenvalues i = -Real.sqrt D).card =
      (univ.filter fun i => hA.eigenvalues i = Real.sqrt D).card := by
  classical
  have hp : S.charpoly.map (Int.castRingHom ℝ) ≠ 0 :=
    (S.charpoly_monic.map _).ne_zero
  have h := integer_polynomial_opposite_multiplicity hD S.charpoly hp
  rw [← Matrix.charpoly_map, ← count_roots, ← count_roots,
    hA.roots_charpoly_eq_eigenvalues] at h
  have hc (x : ℝ) :
      (Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) (univ : Finset (Fin n)).val).count x =
        (univ.filter fun i => hA.eigenvalues i = x).card := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change ((univ : Finset (Fin n)).val.filter fun i => x = hA.eigenvalues i).card = _
    apply congrArg Multiset.card
    change Multiset.filter (fun i => x = hA.eigenvalues i) univ.val =
      Multiset.filter (fun i => hA.eigenvalues i = x) univ.val
    congr 1
    funext i
    exact propext eq_comm
  rw [hc, hc] at h
  exact h.symm

/-- The nonzero quadratic spectral factors of any integral symmetric matrix have absolute product at least one. -/
theorem seidel_nonsquare_nonzero_prod_ge_one {n D : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian) :
    1 ≤ ∏ i ∈ univ.filter (fun i => hA.eigenvalues i ^ 2 - (D : ℝ) ≠ 0),
      |hA.eigenvalues i ^ 2 - (D : ℝ)| := by
  classical
  let A := S.map (Int.castRingHom ℝ)
  let B : Matrix (Fin n) (Fin n) ℤ := S^2 - (D : Matrix (Fin n) (Fin n) ℤ)
  have hmap : B.map (Int.castRingHom ℝ) = A^2 - (D : Matrix (Fin n) (Fin n) ℝ) := by
    change (Int.castRingHom ℝ).mapMatrix B = _
    dsimp only [B]
    rw [map_sub, map_pow, map_natCast]
    rfl
  apply integer_polynomial_nonzero_product B.charpoly
  rw [← Matrix.charpoly_map, hmap]
  change (A^2 - (D : Matrix (Fin n) (Fin n) ℝ)).charpoly = _
  let U := hA.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  have hspec : A = F (diagonal hA.eigenvalues) := by
    exact hA.spectral_theorem
  rw [hspec, ← map_pow, ← map_natCast F, ← map_sub]
  dsimp only [F]
  rw [conjugated_charpoly, Matrix.diagonal_pow, ← Matrix.diagonal_natCast]
  rw [Matrix.diagonal_sub, Matrix.charpoly_diagonal]
  rfl

/-- The nonzero linear spectral factors of an integer shift have absolute product at least one. -/
theorem seidel_even_nonzero_prod_ge_one {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (q : ℤ)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian) :
    1 ≤ ∏ i ∈ univ.filter (fun i => hA.eigenvalues i + (q : ℝ) ≠ 0),
      |hA.eigenvalues i + (q : ℝ)| := by
  classical
  let A := S.map (Int.castRingHom ℝ)
  let B : Matrix (Fin n) (Fin n) ℤ := S + (q : Matrix (Fin n) (Fin n) ℤ)
  have hmap : B.map (Int.castRingHom ℝ) = A + (q : Matrix (Fin n) (Fin n) ℝ) := by
    change (Int.castRingHom ℝ).mapMatrix B = _
    dsimp only [B]
    rw [map_add, map_intCast]
    rfl
  apply integer_polynomial_nonzero_product B.charpoly
  rw [← Matrix.charpoly_map, hmap]
  change (A + (q : Matrix (Fin n) (Fin n) ℝ)).charpoly = _
  let U := hA.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  have hspec : A = F (diagonal hA.eigenvalues) := by
    exact hA.spectral_theorem
  rw [hspec, ← map_intCast F, ← map_add]
  dsimp only [F]
  rw [conjugated_charpoly, ← Matrix.diagonal_intCast]
  rw [Matrix.diagonal_add, Matrix.charpoly_diagonal]
private theorem parity_matrix_mul_self {m : ℕ} (hm : Even m) :
    let P : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j => if i = j then 0 else 1
    P * P = 1 := by
  let J : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun _ _ => 1
  let P : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j => if i = j then 0 else 1
  change P * P = 1
  have hm0 : (m : ZMod 2) = 0 := hm.natCast_zmod_two
  have hJJ : J * J = 0 := by
    ext i j
    simpa [J, Matrix.mul_apply] using hm0
  have hP : P = J - 1 := by
    ext i j
    by_cases h : i = j <;> simp [P, J, h]
  rw [hP, sub_mul, mul_sub, mul_sub, hJJ, one_mul, mul_one, one_mul, zero_sub]
  have hadd : J + J = 0 := by
    ext i j
    change (1 : ZMod 2) + 1 = 0
    decide
  calc
    -J - (J - 1) = -(J + J) + 1 := by abel
    _ = 1 := by simp [hadd]

/-- Even shifts of a Seidel matrix have at most one zero eigenvalue. -/
theorem seidel_even_multiplicity_le_one {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (q : ℤ) (hq : Even q)
    (hdiag : ∀ i, S i i = 0) (hoff : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)
    (hA : (S.map (Int.castRingHom ℝ)).IsHermitian) :
    (univ.filter fun i => hA.eigenvalues i = -(q : ℝ)).card ≤ 1 := by
  classical
  let m := n - n % 2
  have hm : Even m := by
    rw [Nat.even_iff]
    dsimp [m]
    omega
  have hmn : m ≤ n := Nat.sub_le ..
  let cut : Fin m → Fin n := Fin.castLE hmn
  let B : Matrix (Fin n) (Fin n) ℤ := S + (q : Matrix (Fin n) (Fin n) ℤ)
  let C := B.submatrix cut cut
  let P : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j => if i = j then 0 else 1
  have hPC : C.map (Int.castRingHom (ZMod 2)) = P := by
    ext i j
    by_cases h : i = j
    · subst j
      have hq0 : (q : ZMod 2) = 0 := hq.intCast_zmod_two
      simp [C, B, P, ← Matrix.diagonal_intCast, hdiag, hq0]
    · have hcut : cut i ≠ cut j := fun h' => h (Fin.ext (congrArg (fun x : Fin n => x.val) h'))
      rcases hoff (cut i) (cut j) hcut with hS | hS <;>
        simp [C, B, P, ← Matrix.diagonal_intCast, h, hcut, hS]
  have hP : P * P = 1 := parity_matrix_mul_self hm
  have hdetP : P.det ≠ 0 := by
    intro hd
    have he := congrArg Matrix.det hP
    simp only [Matrix.det_mul, Matrix.det_one, hd, zero_mul] at he
    exact zero_ne_one he
  have hdetC : C.det ≠ 0 := by
    intro hd
    apply hdetP
    rw [← hPC]
    change ((Int.castRingHom (ZMod 2)).mapMatrix C).det = 0
    rw [← (Int.castRingHom (ZMod 2)).map_det, hd, map_zero]
  let A := S.map (Int.castRingHom ℝ)
  let T := B.map (Int.castRingHom ℝ)
  have hmap : T = A + (q : Matrix (Fin n) (Fin n) ℝ) := by
    change (Int.castRingHom ℝ).mapMatrix B = _
    dsimp only [B]
    rw [map_add, map_intCast]
    rfl
  have hdetT : (T.submatrix cut cut).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix C).det ≠ 0
    rw [← (Int.castRingHom ℝ).map_det]
    change (C.det : ℝ) ≠ 0
    exact_mod_cast hdetC
  have hrank : m ≤ T.rank := by
    have hr := Matrix.rank_of_det_ne_zero hdetT
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans (Matrix.rank_submatrix_le T cut cut)
  let U := hA.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let eig := fun i => hA.eigenvalues i + (q : ℝ)
  have hspec : A = F (diagonal hA.eigenvalues) := hA.spectral_theorem
  have hT : T = F (diagonal eig) := by
    rw [hmap, hspec, ← map_intCast F, ← map_add]
    congr 1
    rw [← Matrix.diagonal_intCast, Matrix.diagonal_add]
  have hmult : (star (U : Matrix (Fin n) (Fin n) ℝ)).det *
      (U : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [← Matrix.det_mul, coe_star_mul_self, Matrix.det_one]
  have hunit : (U : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmult
    exact zero_ne_one hmult
  have hstar : (star (U : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmult
    exact zero_ne_one hmult
  have hTra : T.rank = Fintype.card {i // eig i ≠ 0} := by
    rw [hT]
    dsimp only [F]
    rw [conjStarAlgAut_apply, rank_mul_eq_left_of_det_ne_zero _ _ hstar,
      rank_mul_eq_right_of_det_ne_zero _ _ hunit, Matrix.rank_diagonal]
  rw [hTra] at hrank
  have hfilter : Fintype.card {i // eig i ≠ 0} =
      (univ.filter fun i => hA.eigenvalues i ≠ -(q : ℝ)).card := by
    refine Fintype.card_of_subtype _ (fun i => ?_)
    simp [eig, Ne, eq_neg_iff_add_eq_zero]
  rw [hfilter] at hrank
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun i => hA.eigenvalues i = -(q : ℝ))
  rw [card_univ, Fintype.card_fin] at hc
  dsimp [m] at hrank
  omega

end KLLChordalGap
