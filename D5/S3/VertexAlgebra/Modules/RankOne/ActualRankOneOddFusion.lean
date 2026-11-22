/- GID: D5/S3/VertexAlgebra/Modules/RankOne/ActualRankOneOddFusion
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/ActualRankOneOddFusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lowest-current detection for the actual odd rank-one intertwiner. -/

import D5.S3.VertexAlgebra.Modules.RankOne.ActualCoordinateDiagonalCurrent
import D5.S3.VertexAlgebra.Lattice.FixedC2.ActualFixedC2NeutralMonomials
import D5.S3.VertexAlgebra.LatticeHalfFockCurrentBorcherds

/-!
The odd-source reduction uses the left and right Zhu residues of Abe,
arXiv:math/9907120, Lemmas 3.5–3.6 and Proposition 3.15. The reduction on
this carrier uses the oscillator length of quadratic products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.ActualRankOneOddFusion

open LatticeGeneratingFieldLocality LatticePositiveEnergy LatticeInvolution
open LatticeAllStateField LatticeAllStateReconstruction LatticeFiniteNegativeGeneration
open LatticeSugawaraCurrents LatticeActualConformalState FieldNormalProduct
open RankOneTwistedParity RankOneTwistedTopDetection
open ActualCoordinateDiagonalCurrent IntertwinerZhuTop
open LatticeHalfFockChargedTensorCoefficients LatticeHalfFockCorrectedField MvPolynomial
open LatticeHalfFock (frequency)
open LatticeHalfFockGradedTrace (actualTensorL0)
open Lattice.ActualRankOneOddZhu (L)
open Lattice.ActualFixedC2 (neutralPair neutralWord neutralLength quadratic_word_length)
open scoped BigOperators DirectSum VertexOperator

open LatticeHalfFockCurrentBorcherds (current_coeff)
open private seed borcherds_sub shifts_sub from
  D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedTopDetection
open private eval_residue first_vanish second_vanish from
  D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerZhuTop
open private normalized normalized_ne_zero current_grade omega_grade omega_top sourceL from
  D5.S3.VertexAlgebra.Modules.RankOne.ActualCoordinateDiagonalCurrent
open private L_on_X jet_coeff current_negative current_positive_X current_zero v_eq x_grade
  from D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu
open private Supported coordinateSpace word_coordinate from
  D5.S3.VertexAlgebra.Modules.RankOne.RankOneSource
open private single_mode_create polynomialLength from
  D5.S3.VertexAlgebra.Lattice.FixedC2.ActualFixedC2NeutralMonomials

noncomputable section

variable {D : LatticeData} {i : Fin D.rank} {a : ℂ}
variable {hu : IsUnit D.G.det} {g : ActualGround D hu} {e f : ℕ}

private abbrev G (e : ℕ) := sectorGrade D hu i a g e
private abbrev A := ActualCoordinateDiagonalCurrent.oddModes D i

section Residues

variable (hn : a ^ 2 * (D.G i i : ℂ) = 1) (he : e < 2) (hf : f < 2)
variable {I : Modes (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g f)}
variable (jac : Borcherds (A (D := D) (i := i))
    (sectorModes (normalized hn) he) (sectorModes (normalized hn) hf) I)
variable (shift : Shifts I (oddGrade D i) (G (i := i) (a := a) (g := g) e) (G f))

local notation "T" => topMode I (oddGrade D i) (G e) (G f)
local notation "C" => sectorModes (hu := hu) (g := g) (normalized hn) he
local notation "B" => sectorModes (hu := hu) (g := g) (normalized hn) hf

include jac shift in
/-- Higher circle residues at fixed numerator weight. Both ordered sums
vanish by the physical twisted gradings. -/
private theorem higherCircle {k : ℕ} {d r : ℤ}
    {b : evenHeisenberg D i} {u : oddCoordinate D i}
    (hb : b ∈ sourceGrade D i k) (hu' : u ∈ oddGrade D i d) (hr : r ≤ -2)
    (w : G e 0) :
    T (residueProduct (A (D := D) (i := i)) k r b u) w = 0 := by
  let q := d - r - 2
  apply Subtype.ext
  change (T (residueProduct (A (D := D) (i := i)) k r b u) w : Sector D hu i a g f) = 0
  rw [eval_residue oddModes_shift shift hb hu' w k q r (by dsimp [q]; omega),
    (jac b u w k q r).2.2.2]
  have h₁ (j : ℕ) : firstTerm B I b u w k q r j = 0 :=
    first_vanish shift (sectorGrade_nonnegative hf) hu' w k q r j (by dsimp [q]; omega)
  have h₂ (j : ℕ) : secondTerm C I b u w k q r j = 0 :=
    second_vanish (sectorModes_shift (normalized hn) he) (sectorGrade_nonnegative he)
      hb u w k q r j (by omega)
  simp only [h₁, h₂, finsum_zero, sub_zero]

set_option synthInstance.maxHeartbeats 200000 in
-- Scalar subtraction infers the module structure on the output lowest space.
include jac shift in
private theorem eval_omega_zero {d : ℤ} {u : oddCoordinate D i}
    (hu' : u ∈ oddGrade D i d) (w : G e 0) :
    T (A 0 (omega i a) u) w =
      (localWeight f - localWeight e) • T u w - T (A 1 (omega i a) u) w := by
  have hsC := sectorModes_shift (hu := hu) (g := g) (normalized hn) he
  have hsB := sectorModes_shift (hu := hu) (g := g) (normalized hn) hf
  have hb := omega_grade (D := D) (i := i) (a := a)
  have hl := DFunLike.congr_fun (eval_leftStar jac oddModes_shift hsC hsB shift
    (sectorGrade_nonnegative he) (sectorGrade_nonnegative hf) (k := 2) hb hu') w
  have hr := DFunLike.congr_fun (eval_rightStar jac oddModes_shift hsC shift
    (sectorGrade_nonnegative he) (sectorGrade_nonnegative hf) (k := 2) (by decide) hb hu') w
  rw [LinearMap.comp_apply] at hl
  rw [LinearMap.comp_apply] at hr
  have hl' : T (leftStar A 2 (omega i a) u) w = localWeight f • T u w := by
    apply Subtype.ext
    rw [hl, topMode_homogeneous hsB hb, show (2 : ℤ) - 1 = 1 by decide, omega_top hn hf]
    rfl
  have hw : topMode C (sourceGrade D i) (G e) (G e) (omega i a) w = localWeight e • w := by
    apply Subtype.ext
    rw [topMode_homogeneous hsC hb, show (2 : ℤ) - 1 = 1 by decide, omega_top hn he]
    rfl
  rw [hw, map_smul] at hr
  have hleft : leftStar A 2 (omega i a) u =
      A (-1) (omega i a) u + (2 : ℂ) • A 0 (omega i a) u + A 1 (omega i a) u := by
    norm_num [residueProduct, LinearMap.sum_apply, Finset.sum_range_succ, Nat.choose]
  have hright : rightStar A 2 (omega i a) u =
      A (-1) (omega i a) u + A 0 (omega i a) u := by
    norm_num [residueProduct, LinearMap.sum_apply, Finset.sum_range_succ, Nat.choose]
  rw [hleft] at hl'
  rw [hright] at hr
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hl' hr
  have htwo := two_smul ℂ (T (A 0 (omega i a) u) w)
  have hscale := sub_smul (localWeight f) (localWeight e) (T u w)
  rw [hscale, ← hl', ← hr, htwo]
  abel

set_option maxHeartbeats 800000 in
-- Elaborating the finite residue sum unfolds the sector submodules.
include jac shift in
private theorem eval_negative_of_lower {k : ℕ} {d r : ℤ}
    {b : evenHeisenberg D i} {u : oddCoordinate D i}
    (hb : b ∈ sourceGrade D i k) (hu' : u ∈ oddGrade D i d) (hk : 0 < k) (hr : r < 0)
    (w : G e 0)
    (lower : ∀ n (v : oddCoordinate D i), v ∈ oddGrade D i n →
      n < (k : ℤ) + d - r - 1 → T v w = 0) :
    T (A r b u) w = 0 := by
  have hres : T (residueProduct A k r b u) w = 0 := by
    by_cases h' : r = -1
    · subst r
      have hz := lower d u hu' (by omega)
      have h := DFunLike.congr_fun (eval_leftStar jac oddModes_shift
        (sectorModes_shift (normalized hn) he) (sectorModes_shift (normalized hn) hf)
        shift (sectorGrade_nonnegative he) (sectorGrade_nonnegative hf) hb hu') w
      simpa only [LinearMap.comp_apply, hz, map_zero] using h
    · exact higherCircle hn he hf jac shift hb hu' (by omega) w
  have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • T (A (r + j) b u) w) = 0 := by
    simpa only [residueProduct, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      using hres
  rw [Finset.sum_eq_single 0] at hsum
  · simpa using hsum
  · intro j _ hj
    have hg := oddModes_shift (n := r + (j : ℤ)) hb hu'
    rw [lower _ _ hg (by omega), smul_zero]
  · simp

end Residues

section Words

private def coordinateWordState (i : Fin D.rank) (w : List ℕ) : Carrier D :=
  Finsupp.single 0 (coordinateWord D i w)

private theorem neutralWord_coordinate (i : Fin D.rank) (w : List ℕ) :
    neutralWord D (w.map (fun n => (i, n))) = coordinateWordState i w := by
  simp [neutralWord, Lattice.ActualFixedC2.neutralPolynomial, coordinateWordState,
    coordinateWord, List.map_map, Function.comp_def]

private theorem word_mem (i : Fin D.rank) (w : List ℕ) (hw : w.length % 2 = 1) :
    coordinateWordState i w ∈ oddCoordinate D i := by
  refine ⟨(mem_eigenspace D (-1) _).mpr ?_, ⟨_, word_coordinate w, rfl⟩⟩
  change thetaLinear D (Finsupp.single 0 (coordinateWord D i w)) = _
  rw [theta_single, neg_zero]
  have hs := sigma_word_product D (w.map (fun n => (i, n)))
  simp only [List.length_map, List.map_map, Function.comp_def] at hs
  change sigma D (coordinateWord D i w) = (-1 : ℂ)^w.length • coordinateWord D i w at hs
  rw [hs, neg_one_pow_eq_pow_mod_two, hw, pow_one]
  exact (Finsupp.smul_single _ _ _).symm

private def oddWord (i : Fin D.rank) (w : List ℕ) (hw : w.length % 2 = 1) :
    oddCoordinate D i := ⟨coordinateWordState i w, word_mem i w hw⟩

private def wordWeight (w : List ℕ) : ℤ := (w.map fun r => (r : ℤ) + 1).sum

private theorem wordWeight_nonneg (w : List ℕ) : 0 ≤ wordWeight w := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    change 0 ≤ (r : ℤ) + 1 + wordWeight w
    omega

private theorem coordinateWordState_grade (i : Fin D.rank) (w : List ℕ) :
    coordinateWordState i w ∈ grade D (wordWeight w) := by
  induction w with
  | nil =>
    have he : energy D ((0 : Charge D), (0 : Exponent D)) = 0 := by
      simp [energy, chargeEnergy_zero, oscillatorEnergy]
    rw [show wordWeight [] = 0 by rfl, ← he, grade_eq_span]
    exact Submodule.subset_span ⟨_, rfl, by simp [carrierBasis_apply,
      coordinateWordState, coordinateWord]⟩
  | cons r w ih =>
    have hp := LatticeCoefficientEnergy.actual_mode_grade D ((r : ℤ) + 1) (wordWeight w) (-1)
      (Finsupp.single 0 (X (i,r))) (coordinateWordState i w)
      (x_grade i r) ih
    change mu D (Finsupp.single 0 (X (i,r))) (-1)
      (Finsupp.single 0 (coordinateWord D i w)) ∈ _ at hp
    have hcreate : mu D (Finsupp.single 0 (X (i,r))) (-1)
        (Finsupp.single 0 (coordinateWord D i w)) = coordinateWordState i (r :: w) :=
      single_mode_create D (i,r) (coordinateWord D i w)
    rw [show (r : ℤ) + 1 + wordWeight w - (-1) - 1 = wordWeight (r :: w) by
      change _ = (r : ℤ) + 1 + wordWeight w
      omega, hcreate] at hp
    exact hp

private theorem oddWord_grade (w : List ℕ) (hw : w.length % 2 = 1) :
    oddWord i w hw ∈ oddGrade D i (wordWeight w - 1) := by
  change coordinateWordState i w ∈ grade D (1 + (wordWeight w - 1))
  rw [show 1 + (wordWeight w - 1) = wordWeight w by omega]
  exact coordinateWordState_grade i w

private def evenPair (i : Fin D.rank) (r s : ℕ) : evenHeisenberg D i :=
  ⟨coordinateWordState i [r,s], Submodule.subset_span ⟨[r,s], by simp, rfl⟩⟩

private theorem evenPair_grade (i : Fin D.rank) (r s : ℕ) :
    evenPair i r s ∈ sourceGrade D i ((r + s + 2 : ℕ) : ℤ) := by
  change coordinateWordState i [r,s] ∈ grade D ((r + s + 2 : ℕ) : ℤ)
  have h : wordWeight [r,s] = ((r + s + 2 : ℕ) : ℤ) := by
    simp [wordWeight]
    omega
  rw [← h]
  exact coordinateWordState_grade i [r,s]

private def coordinateRetraction (i : Fin D.rank) : Oscillator D →ₐ[ℂ] Oscillator D :=
  aeval fun x : Index D => if x.1 = i then X x else 0

private theorem coordinateRetraction_word (i : Fin D.rank) (w : List (Index D)) :
    coordinateRetraction i (Lattice.ActualFixedC2.neutralPolynomial D w) =
      if ∀ x ∈ w, x.1 = i then coordinateWord D i (w.map Prod.snd) else 0 := by
  induction w with
  | nil => simp [Lattice.ActualFixedC2.neutralPolynomial, coordinateWord]
  | cons x w ih =>
    rw [show Lattice.ActualFixedC2.neutralPolynomial D (x :: w) =
      X x * Lattice.ActualFixedC2.neutralPolynomial D w from rfl, map_mul, ih]
    by_cases hx : x.1 = i
    · have he : (i, x.2) = x := Prod.ext hx.symm rfl
      simp only [List.forall_mem_cons, hx, true_and]
      split_ifs <;> simp [coordinateRetraction, hx, coordinateWord, he]
    · simp [coordinateRetraction, hx]

private theorem monomial_to_word {d : Exponent D} (hd : Supported i d) :
    (monomial d 1 : Oscillator D) = coordinateWord D i ((occurrences D d).map Prod.snd) := by
  rw [← occurrences_product]
  simp only [coordinateWord, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hs : x.1 = i := hd x ((Finsupp.mem_toMultiset _ _).mp (by simpa [occurrences] using hx))
  rw [show (i, x.2) = x from Prod.ext hs.symm rfl]

private theorem coordinateRetraction_fix {p : Oscillator D} (hp : p ∈ coordinateSpace i) :
    coordinateRetraction i p = p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hs : Supported i d := by
    by_contra h
    exact (mem_support_iff.mp hd) (hp d h)
  have hw : ∀ x ∈ occurrences D d, x.1 = i := fun x hx =>
    hs x ((Finsupp.mem_toMultiset _ _).mp (by simpa [occurrences] using hx))
  have hm : (monomial d 1 : Oscillator D) = Lattice.ActualFixedC2.neutralPolynomial D
      (occurrences D d) := (occurrences_product D d).symm
  rw [show monomial d (p.coeff d) = p.coeff d • (monomial d 1 : Oscillator D) by
    rw [smul_monomial, smul_eq_mul, mul_one] ]
  change (coordinateRetraction i).toLinearMap (p.coeff d • (monomial d 1 : Oscillator D)) = _
  rw [map_smul]
  congr 1
  change coordinateRetraction i (monomial d 1) = monomial d 1
  rw [hm, coordinateRetraction_word, ite_eq_left hw, ← monomial_to_word hs, ← hm]

set_option maxHeartbeats 800000 in
-- The attached coefficient sum compares in the original subtype.
private theorem actual_odd_span :
    Submodule.span ℂ {u : oddCoordinate D i | ∃ (w : List ℕ) (hw : w.length % 2 = 1),
      oddWord i w hw = u} = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro u _
  obtain ⟨p, hp, he⟩ := u.property.2
  have hs := (mem_eigenspace D (-1) u.val).mp u.property.1
  rw [← he] at hs
  change thetaLinear D (Finsupp.single 0 p) = (-1 : ℂ) • Finsupp.single 0 p at hs
  rw [theta_single, neg_zero, Finsupp.smul_single] at hs
  have ht := Finsupp.single_injective _ hs
  have parity (d : Exponent D) (hd : d ∈ p.support) :
      (occurrences D d).length % 2 = 1 := by
    have h := congrArg (fun q : Oscillator D => q.coeff d) ht
    conv_lhs at h => rw [p.as_sum]
    have hmon (b : Exponent D) :
        sigma D (monomial b (p.coeff b)) =
          ((-1 : ℂ) ^ (occurrences D b).length * p.coeff b) • monomial b 1 := by
      rw [show monomial b (p.coeff b) = p.coeff b • (monomial b 1 : Oscillator D) by
        rw [smul_monomial, smul_eq_mul, mul_one],
        sigma_smul, sigma_monomial, smul_smul, mul_comm]
    simp only [map_sum, coeff_sum, hmon, coeff_smul, coeff_monomial,
      smul_eq_mul, mul_ite, mul_zero, mul_one] at h
    rw [Finset.sum_ite_eq', ite_eq_left hd] at h
    have hz := mul_right_cancel₀ (mem_support_iff.mp hd) h
    rw [neg_one_pow_eq_pow_mod_two] at hz
    by_contra hn
    rw [show (occurrences D d).length % 2 = 0 by omega, pow_zero] at hz
    norm_num at hz
  have hor (d : Exponent D) (hd : d ∈ p.support) :
      ((occurrences D d).map Prod.snd).length % 2 = 1 := by simpa using parity d hd
  let W (d : p.support) := oddWord i ((occurrences D d.val).map Prod.snd) (hor d d.property)
  have eq : u = ∑ d ∈ p.support.attach, p.coeff d.val • W d := by
    apply Subtype.ext
    rw [← he, Submodule.coe_sum]
    change (Finsupp.lsingle (0 : Charge D) : Oscillator D →ₗ[ℂ] Carrier D) p = _
    nth_rw 1 [p.as_sum]
    rw [map_sum, ← Finset.sum_attach p.support]
    apply Finset.sum_congr rfl
    intro d _
    have hds : Supported i d.val := by
      by_contra h
      exact (mem_support_iff.mp d.property) (hp d.val h)
    change Finsupp.single (0 : Charge D) (monomial d.val (p.coeff d.val)) =
        p.coeff d.val • Finsupp.single (0 : Charge D)
          (coordinateWord D i ((occurrences D d.val).map Prod.snd))
    rw [← monomial_to_word hds, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
  rw [eq]
  exact Submodule.sum_mem _ fun d _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

private theorem oddLength_map {n : ℕ} (hn : n % 2 = 1)
    {u : oddCoordinate D i} (h : u.val ∈ neutralLength D n) :
    u ∈ Submodule.span ℂ {v : oddCoordinate D i | ∃ (w : List ℕ) (hw : w.length % 2 = 1),
      w.length = n ∧ oddWord i w hw = v} := by
  classical
  let S := Submodule.span ℂ {v : oddCoordinate D i | ∃ (w : List ℕ) (hw : w.length % 2 = 1),
    w.length = n ∧ oddWord i w hw = v}
  obtain ⟨p, hp, he⟩ := h
  have hp' : p ∈ coordinateSpace i := by
    obtain ⟨q, hq, hqu⟩ := u.property.2
    exact (Finsupp.single_injective 0 (he.trans hqu.symm)).symm ▸ hq
  let P := (Finsupp.lsingle (0 : Charge D)).comp (coordinateRetraction i).toLinearMap
  have hspan : polynomialLength D n ≤ (S.map (oddCoordinate D i).subtype).comap P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change Finsupp.single 0 (coordinateRetraction i (Lattice.ActualFixedC2.neutralPolynomial D w))
      ∈ S.map (oddCoordinate D i).subtype
    rw [coordinateRetraction_word]
    split_ifs
    · have hodd : (w.map Prod.snd).length % 2 = 1 := by simpa [hw] using hn
      exact ⟨oddWord i (w.map Prod.snd) hodd,
        Submodule.subset_span ⟨_, hodd, by simpa using hw, rfl⟩, rfl⟩
    · simp
  have hout := hspan hp
  change Finsupp.single 0 (coordinateRetraction i p) ∈ S.map (oddCoordinate D i).subtype at hout
  rw [coordinateRetraction_fix hp', show Finsupp.single (0 : Charge D) p = u.val from he] at hout
  obtain ⟨v, hv, hvu⟩ := hout
  exact (Subtype.ext hvu : v = u) ▸ hv

private theorem oddModes_val (n : ℤ) (b : evenHeisenberg D i) (u : oddCoordinate D i) :
    (A n b u).val = mu D b.val n u.val := rfl

private theorem evenPair_val (i : Fin D.rank) (r s : ℕ) :
    (evenPair i r s).val = (neutralPair D i i r s).val := by
  change Finsupp.single (0 : Charge D) (X (i,r) * (X (i,s) * 1)) =
    Finsupp.single 0 (X (i,r) * X (i,s))
  rw [mul_one]

private theorem oddWord_val (i : Fin D.rank) (w : List ℕ) (hw : w.length % 2 = 1) :
    (oddWord i w hw).val = coordinateWordState i w := rfl

private theorem pair_correction (i : Fin D.rank) (r s : ℕ) (w : List ℕ) :
    mu D (neutralPair D i i r s).val (-1) (coordinateWordState i w) -
      coordinateWordState i (r :: s :: w) ∈ neutralLength D w.length := by
  have h := quadratic_word_length D (i,r) (i,s) (w.map (fun k => (i,k)))
  have hword : neutralWord D ((i,r) :: (i,s) :: w.map (fun k => (i,k))) =
      coordinateWordState i (r :: s :: w) := neutralWord_coordinate i (r :: s :: w)
  rw [List.length_map, hword, neutralWord_coordinate i w] at h
  exact h

private theorem omega_zero_word (hn : a ^ 2 * (D.G i i : ℂ) = 1) (r : ℕ) :
    A 0 (omega i a) (oddWord i [r] rfl) =
      ((r : ℂ) + 1) • oddWord i [r + 1] rfl := by
  apply Subtype.ext
  change L i a (-1) (Finsupp.single 0 (X (i,r) * 1)) =
    ((r : ℂ) + 1) • Finsupp.single 0 (X (i,r + 1) * 1)
  simp only [mul_one]
  rw [L_on_X]
  let v : Carrier D := Finsupp.single 0 (X (i,r))
  let F (j : ℕ) := neutralMode D i (-(j : ℤ) - 1) (neutralMode D i j v)
  have hF (j : ℕ) : F j =
      if j = r + 1 then (((r : ℂ) + 1) * (D.G i i : ℂ)) •
        (Finsupp.single 0 (X (i,r + 1)) : Carrier D) else 0 := by
    by_cases hj0 : j = 0
    · subst j
      change neutralMode D i (-1) (neutralMode D i 0 (Finsupp.single 0 (X (i,r)))) = _
      rw [current_zero, map_zero, ite_eq_right (by omega)]
    dsimp only [F, v]
    rw [current_positive_X _ _ (by omega)]
    by_cases hj : j = r + 1
    · subst j
      rw [ite_eq_left (by omega), ite_eq_left rfl, map_smul,
        current_negative _ _ (by omega)]
      congr 1
      · push_cast
        ring
      · simp
    · rw [ite_eq_right (by omega), ite_eq_right hj, map_zero]
  have hsum : (∑ᶠ j : ℕ, F j) =
      (((r : ℂ) + 1) * (D.G i i : ℂ)) • (Finsupp.single 0 (X (i,r + 1)) : Carrier D) := by
    rw [finsum_eq_single _ (r+1)]
    · exact (hF _).trans (ite_eq_left rfl)
    · intro j hj
      exact (hF j).trans (ite_eq_right hj)
  have hnprod := (FieldNormalProduct.normalMinusOne (dividedDerivative 0 (neutralField D i))
    (neutralField D i)).2 0 v
  have hjet (m : ℤ) : (dividedDerivative 0 (neutralField D i))[[m]] = neutralMode D i m := by
    rw [jet_coeff, Ring.choose_zero_right, Int.cast_one, Nat.cast_zero, sub_zero, one_smul]
  simp only [hjet, neutralField_ncoeff, zero_add, zero_sub] at hnprod
  change _ • (((normalMinusOne (dividedDerivative 0 (neutralField D i))
    (neutralField D i)).1[[0]]) v) = _
  rw [hnprod]
  change _ • ((∑ᶠ j : ℕ, F j) + ∑ᶠ j : ℕ, F j) = _
  rw [hsum, ← add_smul, smul_smul]
  congr 1
  linear_combination ((r : ℂ) + 1) * hn

private theorem oddGrade_project_span
    {S : Set (oddCoordinate D i)} {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (F : oddCoordinate D i →ₗ[ℂ] Z) {d : ℤ} {u : oddCoordinate D i}
    (hu' : u ∈ oddGrade D i d) (hS : u ∈ Submodule.span ℂ S)
    (gen : ∀ x ∈ S, ∃ n : ℤ, x ∈ oddGrade D i n ∧ (n = d → F x = 0)) :
    F u = 0 := by
  let P : oddCoordinate D i →ₗ[ℂ] oddCoordinate D i :=
    (oddGrade D i d).subtype.comp ((DirectSum.component ℂ ℤ (fun n => ↥(oddGrade D i n)) d).comp
      (DirectSum.decomposeLinearEquiv _).toLinearMap)
  have eval (x : oddCoordinate D i) :
      P x = (DirectSum.decompose (oddGrade D i) x d : oddCoordinate D i) := rfl
  have hle : Submodule.span ℂ S ≤ LinearMap.ker (F.comp P) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨n, hn, hz⟩ := gen x hx
    change x ∈ LinearMap.ker (F.comp P)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, eval]
    by_cases heq : n = d
    · subst n
      rw [DirectSum.decompose_of_mem_same _ hn]
      exact hz rfl
    · rw [DirectSum.decompose_of_mem_ne _ hn heq, map_zero]
  have hz := LinearMap.mem_ker.mp (hle hS)
  simpa only [LinearMap.comp_apply, eval, DirectSum.decompose_of_mem_same _ hu'] using hz

end Words

section Detection

variable (hn : a ^ 2 * (D.G i i : ℂ) = 1) (he : e < 2) (hf : f < 2)
variable {I : Modes (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g f)}
variable (jac : Borcherds A (sectorModes (normalized hn) he) (sectorModes (normalized hn) hf) I)
variable (shift : Shifts I (oddGrade D i) (G e) (G f))

local notation "top" => topMode I (oddGrade D i) (G e) (G f)

set_option maxHeartbeats 3000000 in
-- The two inductions elaborate the grade and length of the actual quadratic mode.
include jac shift in
private theorem top_eq_zero_of_current (w : G e 0) (hz : top (current i a) w = 0) :
    ∀ u : oddCoordinate D i, top u w = 0 := by
  let F : oddCoordinate D i →ₗ[ℂ] G f 0 := (LinearMap.applyₗ w).comp top
  have hfirst : F (oddWord i [0] rfl) = 0 := by
    have h : current i a = a • oddWord i [0] rfl := by
      apply Subtype.ext
      rw [Submodule.coe_smul]
      simpa only [oddWord, current, coordinateWordState, coordinateWord, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one] using v_eq i a
    rw [h, map_smul, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.mp hz).resolve_left (normalized_ne_zero hn)
  have fromWords {d : ℤ} {u : oddCoordinate D i} (hdu : u ∈ oddGrade D i d)
      (kill : ∀ (w' : List ℕ) (ho : w'.length % 2 = 1), wordWeight w' - 1 = d →
        F (oddWord i w' ho) = 0) : F u = 0 := by
    apply oddGrade_project_span F hdu (S := {u | ∃ (w : List ℕ) (hw : w.length % 2 = 1),
      oddWord i w hw = u})
    · rw [actual_odd_span]
      exact Submodule.mem_top
    · rintro _ ⟨w', ho, rfl⟩
      exact ⟨_, oddWord_grade w' ho, kill w' ho⟩
  have all (weight : ℕ) : ∀ (v : List ℕ) (hv : v.length % 2 = 1),
      wordWeight v = (weight : ℤ) → F (oddWord i v hv) = 0 := by
    induction weight using Nat.strong_induction_on with
    | h weight ih =>
      have lower (d : ℤ) (u : oddCoordinate D i) (hu' : u ∈ oddGrade D i d)
          (hl : d < (weight : ℤ) - 1) : F u = 0 := by
        apply fromWords hu'
        intro v hv hd
        have hn' := wordWeight_nonneg v
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn'
        exact ih n (by omega) v hv hn
      have same (len : ℕ) : ∀ (v : List ℕ) (hv : v.length % 2 = 1),
          v.length = len → wordWeight v = (weight : ℤ) → F (oddWord i v hv) = 0 := by
        induction len using Nat.strong_induction_on with
        | h len ihlen =>
          intro v hv hlen hd
          match v with
          | [] => simp at hv
          | [0] => exact hfirst
          | [r + 1] =>
            let u := oddWord i [r] rfl
            have hw : u ∈ oddGrade D i (wordWeight [r] - 1) := oddWord_grade [r] rfl
            have hbefore : wordWeight [r] - 1 < (weight : ℤ) - 1 := by
              simp [wordWeight] at hd ⊢
              omega
            have h0 := eval_omega_zero hn he hf jac shift hw w
            have hu0 := lower _ u hw hbefore
            have hu1 := lower (wordWeight [r] - 1) (A 1 (omega i a) u) (by
              have hz := oddModes_shift (n := 1) (omega_grade (a := a)) hw
              simpa only [show ∀ d : ℤ, 2 + d - 1 - 1 = d by intro d; omega] using hz) hbefore
            change F (A 0 (omega i a) u) = _ at h0
            rw [omega_zero_word hn, map_smul, show top u w = F u from rfl, hu0,
              show top (A 1 (omega i a) u) w = F (A 1 (omega i a) u) from rfl, hu1,
              smul_zero, sub_self] at h0
            exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast (Nat.succ_ne_zero r))
          | r :: s :: tail =>
            have ht : tail.length % 2 = 1 := by
              simp only [List.length_cons] at hv
              omega
            let b := evenPair i r s
            let u := oddWord i tail ht
            let v := oddWord i (r :: s :: tail) hv
            have hh : ((r + s + 2 : ℕ) : ℤ) + (wordWeight tail - 1) - (-1) - 1 =
                (weight : ℤ) - 1 := by
              change (r : ℤ) + 1 + ((s : ℤ) + 1 + wordWeight tail) = (weight : ℤ) at hd
              push_cast
              omega
            have hz' : F (A (-1) b u) = 0 :=
              eval_negative_of_lower hn he hf jac shift (evenPair_grade i r s)
                (oddWord_grade tail ht) (by omega) (by decide) w (by rw [hh]; exact lower)
            let z := A (-1) b u - v
            have hzgrade : z ∈ oddGrade D i ((weight : ℤ) - 1) := by
              apply Submodule.sub_mem
              · rw [← hh]
                exact oddModes_shift (evenPair_grade i r s) (oddWord_grade tail ht)
              · rw [← hd]
                exact oddWord_grade (r :: s :: tail) hv
            have hcorrect : z.val ∈ neutralLength D tail.length := by
              simpa only [z, Submodule.coe_sub, oddModes_val, b, u, v, evenPair_val, oddWord_val]
                using pair_correction i r s tail
            have hsp := oddLength_map ht hcorrect
            have hkill : F z = 0 := by
              apply oddGrade_project_span F hzgrade hsp
              rintro _ ⟨v', ho, hl, rfl⟩
              refine ⟨_, oddWord_grade v' ho, fun hdegree => ?_⟩
              exact ihlen tail.length (by simp at hlen; omega) v' ho hl (by omega)
            have hzsub : F z = F (A (-1) b u) - F v := map_sub F _ _
            rw [hzsub, hz', zero_sub, neg_eq_zero] at hkill
            exact hkill
      exact fun v hv => same v.length v hv rfl
  have htotal : F = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply eq_top_iff.mpr
    rw [← actual_odd_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (wordWeight_nonneg v)
    exact LinearMap.mem_ker.mpr (all n v hv hn)
  intro u
  exact DFunLike.congr_fun htotal u


end Detection

section Physical

variable (hn : a ^ 2 * (D.G i i : ℂ) = 1) (hg : g ≠ 0) (he : e < 2) (hf : f < 2)

local notation "Y₀" => sectorGrade D hu i a g e 0
local notation "σ" => (1 + lowestWeight D e - lowestWeight D f)

private abbrev Admissible
    (hn : a ^ 2 * (D.G i i : ℂ) = 1) (he : e < 2) (hf : f < 2)
    (F : PhysicalCoefficients (oddCoordinate D i)
      (Sector D hu i a g e) (Sector D hu i a g f)) : Prop :=
  PhysicalCovariance 1 (oddGrade D i) F ∧
    Borcherds A (sectorModes (normalized hn) he) (sectorModes (normalized hn) hf)
      (shiftedModes F σ)

set_option maxHeartbeats 1200000 in
-- Compare the physical modes through the two sector submodules.
include hg in
/-- A physical family satisfying mixed Borcherds and full tensor energy
covariance is determined by its lowest current coefficient. The index is
`-1/2` from even to odd and `1/2` from odd to even. The uniform ambient
`rank/16` in the two tensor weights cancels in this coefficient index. -/
theorem physical_current_injective :
    Function.Injective (fun F :
      {F : PhysicalCoefficients (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g f) //
        Admissible hn he hf F} =>
      F.val (((e : ℂ) - (f : ℂ)) / 2) (current i a) (lowestVector he)) := by
  intro F H hcurrent
  let I := shiftedModes F.val σ
  let J := shiftedModes H.val σ
  let K := I - J
  have hi := physical_shifts 1 F.property.1
  have hj := physical_shifts 1 H.property.1
  have hk : Shifts K (oddGrade D i) (G e) (G f) := shifts_sub hi hj
  have jac : Borcherds A (sectorModes (normalized hn) he) (sectorModes (normalized hn) hf) K :=
    borcherds_sub F.property.2 H.property.2
  let w : Y₀ := ⟨lowestVector he, lowestVector_mem_grade_zero he⟩
  have hp : σ + ((-1 : ℤ) : ℂ) = ((e : ℂ) - (f : ℂ)) / 2 := by
    unfold lowestWeight
    norm_num
    ring
  have hzero : topMode K (oddGrade D i) (G e) (G f) (current i a) w = 0 := by
    apply Subtype.ext
    rw [topMode_homogeneous hk (current_grade (a := a))]
    change I (-1) (current i a) w.val - J (-1) (current i a) w.val = 0
    simpa only [I, J, w, shiftedModes, hp] using sub_eq_zero.mpr hcurrent
  have htop : ∀ u : oddCoordinate D i, topMode K (oddGrade D i) (G e) (G f) u w = 0 :=
    top_eq_zero_of_current hn he hf jac hk w hzero
  have hcoset : I = J := by
    apply eq_of_lowest_coefficients (normalized hn) hg he hf F.property.2 H.property.2 hi hj
    intro d u v
    have hv : v.val ∈ ℂ ∙ lowestVector he := (sectorGrade_zero_eq_line he).le v.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    have hcv : c • w = v := Subtype.ext hc
    have h := htop u.val
    have hvzero : topMode K (oddGrade D i) (G e) (G f) u.val v = 0 := by
      rw [← hcv, map_smul, h, smul_zero]
    have hmode := congrArg Subtype.val hvzero
    rw [topMode_homogeneous hk u.property] at hmode
    exact sub_eq_zero.mp hmode
  apply Subtype.ext
  funext p
  by_cases hp' : ∃ n : ℤ, p = σ + (n : ℂ)
  · obtain ⟨n, rfl⟩ := hp'
    exact congrFun hcoset n
  · have hout (n : ℤ) : p ≠ σ + (n : ℂ) := fun hn' => hp' ⟨n, hn'⟩
    rw [physical_off_coset_eq_zero 1 F.property.1 p hout,
      physical_off_coset_eq_zero 1 H.property.1 p hout]

include hn in
private theorem corrected_lowest_coefficient (hne : e ≠ f) :
    (correctedField D hu (current i a).val).coeff (-(e : ℤ) + (f : ℤ) - 2)
      (lowestVector (hu := hu) (i := i) (a := a) (g := g) he).val =
        (if e = 0 then (1 : ℂ) else 1 / 2) •
          (lowestVector (hu := hu) (i := i) (a := a) (g := g) hf).val := by
  have h (k : ℤ) (p : Fock) :
      (correctedField D hu (current i a).val).coeff (-2 * k - 3) (put D hu i a g p) =
        put D hu i a g (oscillator k p) := by
    change (correctedField D hu
      (a • neutralMode D i (-1) (vacuum D))).coeff (-2 * k - 3) (put D hu i a g p) = _
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
    rw [current_coeff]
    exact normalized_current D hu i a (normalized hn) g k p
  interval_cases e <;> interval_cases f
  · exact (hne rfl).elim
  · simpa [lowestVector, seed, oscillator, LinearMap.mulLeft_apply] using h (-1) 1
  · have hhalf : oscillator 0 (X 0 : Fock) = (1 / 2 : ℂ) • 1 := by
      simp [oscillator, frequency, pderiv_X, Pi.single_apply]
    simpa [lowestVector, seed, hhalf] using h 0 (X 0)
  · exact (hne rfl).elim

private theorem admissible_smul
    {F : PhysicalCoefficients (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g f)}
    (hF : Admissible hn he hf F) (c : ℂ) : Admissible hn he hf (c • F) := by
  refine ⟨?_, ?_⟩
  · intro p d b u v
    let weight := (1 : ℂ) + (d : ℂ) + (lowestWeight D e + (b : ℂ)) - p - 1
    change actualTensorL0 D hu (c • (F p u v).val) = weight • (c • (F p u v).val)
    rw [map_smul, hF.1 p d b u v]
    exact smul_comm c weight (F p u v).val
  · apply Borcherds.project hF.2
      (LinearMap.id : evenHeisenberg D i →ₗ[ℂ] evenHeisenberg D i)
      (LinearMap.id : oddCoordinate D i →ₗ[ℂ] oddCoordinate D i)
      (LinearMap.id : Sector D hu i a g e →ₗ[ℂ] Sector D hu i a g e)
      (c • (LinearMap.id : Sector D hu i a g f →ₗ[ℂ] Sector D hu i a g f))
    · intros
      rfl
    · intros
      rfl
    · intros
      simp [map_smul]

set_option maxHeartbeats 1200000 in
-- Compare the actual projected coefficient against the nonzero output lowest vector.
include hg in
/-- In the parity-changing channel a reference family with the corrected
field's lowest current coefficient generates every admissible family by a
unique scalar. The native coefficient is computed before the comparison. -/
theorem physical_unique_up_to_scalar
    {F H : PhysicalCoefficients (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g f)}
    (hF : Admissible hn he hf F) (hH : Admissible hn he hf H) (hne : e ≠ f)
    (hcorrect : (H (((e : ℂ) - (f : ℂ)) / 2) (current i a) (lowestVector he)).val =
      (correctedField D hu (current i a).val).coeff (-(e : ℤ) + (f : ℤ) - 2)
        (lowestVector (i := i) (a := a) (g := g) he).val) :
    ∃! c : ℂ, F = c • H := by
  let p : ℂ := ((e : ℂ) - (f : ℂ)) / 2
  let u := current i a
  let w : Y₀ := ⟨lowestVector he, lowestVector_mem_grade_zero he⟩
  let t := if e = 0 then (1 : ℂ) else 1 / 2
  have hnorm : H p u w.val = t • lowestVector hf := by
    apply Subtype.ext
    exact hcorrect.trans (corrected_lowest_coefficient hn he hf hne)
  have ht : t ≠ 0 := by
    dsimp only [t]
    split_ifs <;> norm_num
  have hnonzero : H p u w.val ≠ 0 := by
    rw [hnorm]
    exact smul_ne_zero ht (lowestVector_ne_zero (normalized_ne_zero hn) hg hf)
  have hweight : F p u w.val ∈ sectorGrade D hu i a g f 0 := by
    have hs := physical_shifts 1 hF.1 (n := -1) (current_grade (a := a)) w.property
    have hp : σ + ((-1 : ℤ) : ℂ) = p := by
      simp only [lowestWeight, p, Int.cast_neg, Int.cast_one]
      ring
    simpa only [shiftedModes, hp, show (0 : ℤ) + 0 - (-1) - 1 = 0 by decide] using hs
  have hline := (sectorGrade_zero_eq_line hf).le hweight
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hline
  let c := b / t
  have hmatch : F p u w.val = c • H p u w.val := by
    rw [hnorm, smul_smul, div_mul_cancel₀ b ht]
    exact hb.symm
  have heq : F = c • H := by
    have eq := physical_current_injective hn hg he hf
      (a₁ := ⟨F, hF⟩) (a₂ := ⟨c • H, admissible_smul hn he hf hH c⟩) hmatch
    exact congrArg Subtype.val eq
  refine ⟨c, heq, ?_⟩
  intro d hd
  have hd' : d • H p u w.val = c • H p u w.val := by
    change (d • H) p u w.val = (c • H) p u w.val
    rw [← hd, ← heq]
  exact (smul_left_injective ℂ hnonzero) hd'

#print axioms physical_current_injective
#print axioms physical_unique_up_to_scalar

end Physical
end
end D5.S3.VertexAlgebra.ActualRankOneOddFusion
