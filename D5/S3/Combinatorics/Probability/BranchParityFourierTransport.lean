/- GID: D5/S3/Combinatorics/Probability/BranchParityFourierTransport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/BranchParityFourierTransport
   mirror-E: none(waiver:finite-branch-parity-observation)
   anchors: []
   utility: none
   digest: Fourier transport and total variation for coordinate-dependent branch observations. -/
import D5.S3.Combinatorics.Probability.PathParityFourierTransport

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.BranchParityFourierTransport
open D5.S3.Combinatorics.Probability.ParityBlockObservation
open D5.S3.Combinatorics.Probability.PathParityFourierTransport
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The coordinates read downstream of a given edge. -/
def cutMask (P : I → Finset J) (j : J) : Finset I :=
  Finset.univ.filter fun i => j ∈ P i

/-- Each coordinate is read at a possibly different vertex, with P i its
root-to-observation edge set. Addition is also its own inverse. -/
def transport (P : I → Finset J) (a : Cube I) (d : J → Cube I) : Cube I :=
  fun i => a i + ∑ j : J, if j ∈ P i then d j i else 0

omit [Fintype I] [DecidableEq I] in
theorem transport_involutive (P : I → Finset J) (a : Cube I) (d : J → Cube I) :
    transport P (transport P a d) d = a := by
  funext i
  unfold transport
  rw [add_assoc,show ∀ v : ZMod 2, v+v=0 by decide,add_zero]

omit [DecidableEq I] in
theorem transport_parity (P : I → Finset J) (a : Cube I) (d : J → Cube I) :
    parity (transport P a d) =
      parity a + ∑ j : J, ∑ i ∈ cutMask P j, d j i := by
  classical
  unfold transport parity cutMask
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_filter]

omit [Fintype J] in
private theorem bitSign_sum' (s : Finset J) (f : J → ZMod 2) :
    bitSign (∑ j ∈ s, f j) = ∏ j ∈ s, bitSign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert j s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,bitSign_add,ih]

omit [DecidableEq I] in
theorem transport_character (P : I → Finset J) (a : Cube I) (d : J → Cube I) :
    bitSign (parity (transport P a d)) =
      bitSign (parity a) * ∏ j, maskChar (cutMask P j) (d j) := by
  rw [transport_parity,bitSign_add,bitSign_sum']
  rfl

theorem variable_mask_fourier (A : J → Finset I) (w : J → Cube I → ℝ) :
    (∑ d : J → Cube I, (∏ j, w j (d j)) * (∏ j,maskChar (A j) (d j))) =
      ∏ j, ∑ x : Cube I, w j x*maskChar (A j) x := by
  classical
  simp_rw [←Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem rootLaw_character (e : ZMod 2) (x : Cube I) :
    rootLaw e x = (1+bitSign e*bitSign (parity x))/(Fintype.card (Cube I):ℝ) := by
  unfold rootLaw
  rw [←bitSign_indicator]
  by_cases h : parity x = e
  · simp [h]
  · simp [h,Ne.symm h]

/-- Actual probability of combined coordinate labels and retained edge flags
in independent root and even-increment coordinates. -/
def branchLikelihood (P : I → Finset J) (a : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) : ℝ :=
  ∑ d : J → Cube I, rootLaw e (transport P a d) * ∏ j, w j (d j)

theorem branch_likelihood_literal (P : I → Finset J) (a : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) :
    branchLikelihood P a e w =
      ∑ d : J → Cube I, ∑ x : Cube I,
        if transport P x d = a then rootLaw e x * ∏ j, w j (d j) else 0 := by
  classical
  unfold branchLikelihood
  apply Finset.sum_congr rfl
  intro d _
  have heq : ∀ x, transport P x d = a ↔ x = transport P a d := by
    intro x
    constructor
    · intro h
      rw [←h,transport_involutive]
    · intro h
      rw [h,transport_involutive]
  simp_rw [heq]
  rw [Finset.sum_eq_single (transport P a d)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem branch_likelihood_fourier (P : I → Finset J) (a : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) :
    branchLikelihood P a e w =
      ((∏ j,∑ x : Cube I, w j x) +
        bitSign e * bitSign (parity a) *
          (∏ j,∑ x : Cube I, w j x * maskChar (cutMask P j) x)) /
          (Fintype.card (Cube I):ℝ) := by
  classical
  unfold branchLikelihood
  simp_rw [rootLaw_character,transport_character]
  let C : ℝ := Fintype.card (Cube I)
  calc
    _ = (∑ d : J → Cube I, ((∏ j, w j (d j)) +
         (bitSign e * bitSign (parity a)) *
           ((∏ j, w j (d j)) * (∏ j,maskChar (cutMask P j) (d j))))) / C := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      dsimp [C]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,total_increment_mass,variable_mask_fourier]

def cutCharacter (A F : Finset I) (z : Bool) : ℝ :=
  ∑ x : Cube I, flagWeight F z x * maskChar A x

theorem branch_flag_fourier (P : I → Finset J) (a : Cube I) (e : ZMod 2)
    (F : J → Finset I) (z : J → Bool) :
    branchLikelihood P a e (fun j => flagWeight (F j) (z j)) =
      ((∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
        bitSign e * bitSign (parity a) * (∏ j,cutCharacter (cutMask P j) (F j) (z j))) /
        (Fintype.card (Cube I):ℝ) := by
  exact branch_likelihood_fourier P a e _

theorem branch_difference_abs (P : I → Finset J) (a : Cube I)
    (F : J → Finset I) (z : J → Bool) :
    |branchLikelihood P a 0 (fun j => flagWeight (F j) (z j)) -
      branchLikelihood P a 1 (fun j => flagWeight (F j) (z j))| =
      2*|(∏ j,cutCharacter (cutMask P j) (F j) (z j))| /
        (Fintype.card (Cube I):ℝ) := by
  rw [branch_flag_fourier,branch_flag_fourier]
  have h : (0:ℝ)<(Fintype.card (Cube I):ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Cube I)
  simp only [bitSign,show (1:ZMod 2)≠0 by decide,ite_true,ite_false,one_mul,neg_mul]
  rw [←sub_div]
  have hr : (∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
      (if parity a=0 then (1:ℝ) else -1)*(∏ j,cutCharacter (cutMask P j) (F j) (z j)) -
      ((∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
        - ((if parity a=0 then (1:ℝ) else -1)*(∏ j,cutCharacter (cutMask P j) (F j) (z j)))) =
      2*bitSign (parity a)*(∏ j,cutCharacter (cutMask P j) (F j) (z j)) := by
    unfold bitSign
    ring
  rw [hr,abs_div,abs_mul,abs_mul,bitSign_abs,abs_of_pos h]
  norm_num

omit [Fintype J] in
private theorem abs_prod' (s : Finset J) (f : J → ℝ) : |∏ j∈s,f j|=∏ j∈s,|f j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => rw [Finset.prod_insert h,Finset.prod_insert h,abs_mul,ih]

theorem branch_fixed_flag_tv (P : I → Finset J) (F : J → Finset I) (z : J → Bool) :
    (∑ a : Cube I, |branchLikelihood P a 0 (fun j => flagWeight (F j) (z j)) -
      branchLikelihood P a 1 (fun j => flagWeight (F j) (z j))|)/2 =
      |∏ j,cutCharacter (cutMask P j) (F j) (z j)| := by
  simp_rw [branch_difference_abs P _ F z]
  have hc : (Fintype.card (Cube I):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube I)≠0)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem branch_tv (P : I → Finset J) (F : J → Finset I) :
    (∑ z : J → Bool, (∑ a : Cube I, |branchLikelihood P a 0 (fun j => flagWeight (F j) (z j)) -
      branchLikelihood P a 1 (fun j => flagWeight (F j) (z j))|)/2) =
      ∏ j, ∑ b : Bool, |cutCharacter (cutMask P j) (F j) b| := by
  classical
  simp_rw [branch_fixed_flag_tv P F,abs_prod']
  rw [Fintype.prod_sum]

theorem branch_proper_cut_tv (P : I → Finset J) (F : J → Finset I)
    (h : ∀ j, (cutMask P j).Nonempty ∧ (Finset.univ \ cutMask P j).Nonempty) :
    (∑ z : J → Bool, (∑ a : Cube I, |branchLikelihood P a 0 (fun j => flagWeight (F j) (z j)) -
      branchLikelihood P a 1 (fun j => flagWeight (F j) (z j))|)/2) =
      ∏ j, if cutMask P j⊆F j ∨ (Finset.univ \ cutMask P j)⊆F j then
        2*(∑ d : Cube I,flagWeight (F j) true d) else 0 := by
  rw [branch_tv]
  apply Finset.prod_congr rfl
  intro j _
  unfold cutCharacter
  simp_rw [edgeCharacter_exact _ _ _ (h j).1 (h j).2]
  exact edgeCharacter_abs_sum _ _

theorem trivial_cut_character (A F : Finset I) (z : Bool)
    (h : A=∅ ∨ A=Finset.univ) :
    cutCharacter A F z = ∑ x : Cube I, flagWeight F z x := by
  unfold cutCharacter
  apply Finset.sum_congr rfl
  intro x _
  rcases h with h | h
  · simp [h,maskChar,bitSign]
  · by_cases hx : parity x=0
    · have hchar : maskChar A x=1 := by
        rw [h]
        change bitSign (parity x)=1
        simp [hx,bitSign]
      rw [hchar,mul_one]
    · simp [flagWeight,evenLaw,hx]

theorem trivial_cut_factor (i : I) (A F : Finset I) (h : A=∅ ∨ A=Finset.univ) :
    (∑ b : Bool,|cutCharacter A F b|)=1 := by
  simp_rw [trivial_cut_character A F _ h,
    abs_of_nonneg (Finset.sum_nonneg (fun x _ => flagWeight_nonnegative F _ x))]
  rw [Fintype.sum_bool,←Finset.sum_add_distrib]
  calc
    _ = ∑ x : Cube I,evenLaw x := by
      apply Finset.sum_congr rfl
      intro x _
      exact flagWeight_sum F x
    _ = 1 := (parity_laws_disjoint i).2.2.1

/-- Exact factor for every cut, including unobserved branches and a branch
carrying all coordinates. The latter reveal no extra parity information. -/
theorem branch_all_cut_tv (i : I) (P : I → Finset J) (F : J → Finset I) :
    (∑ z : J → Bool, (∑ a : Cube I, |branchLikelihood P a 0 (fun j => flagWeight (F j) (z j)) -
      branchLikelihood P a 1 (fun j => flagWeight (F j) (z j))|)/2) =
      ∏ j, if cutMask P j=∅ ∨ cutMask P j=Finset.univ then 1 else
        if cutMask P j⊆F j ∨ (Finset.univ \ cutMask P j)⊆F j then
          2*(∑ d : Cube I,flagWeight (F j) true d) else 0 := by
  rw [branch_tv]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : cutMask P j=∅ ∨ cutMask P j=Finset.univ
  · simp only [h,ite_true]
    exact trivial_cut_factor i _ _ h
  · simp only [h,ite_false]
    have ha : (cutMask P j).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => h (Or.inl he))
    have hb : (Finset.univ \ cutMask P j).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply h
      right
      ext k
      by_contra hh
      simp only [Finset.mem_univ,iff_true] at hh
      have hm : k ∈ (Finset.univ \ cutMask P j) := by simp [hh]
      rw [he] at hm
      simp at hm
    unfold cutCharacter
    simp_rw [edgeCharacter_exact _ _ _ ha hb]
    exact edgeCharacter_abs_sum _ _

#print axioms branch_likelihood_literal
#print axioms branch_likelihood_fourier
#print axioms branch_tv
#print axioms branch_proper_cut_tv
#print axioms branch_all_cut_tv
end
end D5.S3.Combinatorics.Probability.BranchParityFourierTransport
