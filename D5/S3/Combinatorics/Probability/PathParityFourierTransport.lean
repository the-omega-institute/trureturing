/- GID: D5/S3/Combinatorics/Probability/PathParityFourierTransport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/PathParityFourierTransport
   mirror-E: none(waiver:exact-parity-path-characters)
   anchors: []
   utility: none
   digest: Exact finite Fourier factorization of complementary endpoint parity transport. -/
import D5.S3.Combinatorics.Probability.PairwiseParityErasure
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.PathParityFourierTransport
open D5.S3.Combinatorics.Probability.ParityBlockObservation
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem bit_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  exact (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a

theorem bitSign_add (a b : ZMod 2) : bitSign (a+b) = bitSign a * bitSign b := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    rw [ha,hb] <;> simp [bitSign,show (1:ZMod 2)≠0 by decide,
      show (0:ZMod 2)≠1 by decide,show (1:ZMod 2)+1=0 by decide]

theorem bitSign_square (a : ZMod 2) : bitSign a * bitSign a = 1 := by
  rcases bit_cases a with h | h <;> rw [h] <;> simp [bitSign,show (1:ZMod 2)≠0 by decide]

theorem bitSign_indicator (a b : ZMod 2) :
    (if a=b then (2:ℝ) else 0) = 1+bitSign a*bitSign b := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    rw [ha,hb] <;> simp [bitSign,show (1:ZMod 2)≠0 by decide,
      show (0:ZMod 2)≠1 by decide,show (1:ZMod 2)+1=0 by decide] <;> norm_num

private theorem bitSign_sum (s : Finset J) (f : J → ZMod 2) :
    bitSign (∑ j ∈ s, f j) = ∏ j ∈ s, bitSign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert j s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,bitSign_add,ih]

/-- Character of the actual binary cube on a selected coordinate mask. -/
def maskChar (A : Finset I) (x : Cube I) : ℝ :=
  bitSign (∑ i ∈ A, x i)

/-- Sum of all independent increments in the actual cube. -/
def totalIncrement (d : J → Cube I) : Cube I := fun i => ∑ j, d j i

theorem maskChar_total (A : Finset I) (d : J → Cube I) :
    maskChar A (totalIncrement d) = ∏ j, maskChar A (d j) := by
  unfold maskChar totalIncrement
  rw [Finset.sum_comm]
  exact bitSign_sum _ _

/-- Arbitrary indicator-weighted independent increments have multiplicative
Fourier coefficient. Weights can retain either branch of each agreement flag. -/
theorem weighted_increment_character (A : Finset I) (w : J → Cube I → ℝ) :
    (∑ d : J → Cube I, (∏ j, w j (d j))*maskChar A (totalIncrement d)) =
      ∏ j, ∑ x : Cube I, w j x*maskChar A x := by
  classical
  calc
    _ = ∑ d : J → Cube I, ∏ j, w j (d j)*maskChar A (d j) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [maskChar_total,Finset.prod_mul_distrib]
    _ = _ := by rw [Fintype.prod_sum]

theorem total_increment_mass (w : J → Cube I → ℝ) :
    (∑ d : J → Cube I, ∏ j, w j (d j)) = ∏ j, ∑ x : Cube I, w j x := by
  classical
  rw [Fintype.prod_sum]

/-- Endpoint labels glue to one first word, after transport on the
complementary mask. Labels are represented by full words, but only
their selected coordinates are used. -/
def glued (A : Finset I) (a c d : Cube I) : Cube I :=
  fun i => if i ∈ A then a i else c i + d i

theorem glued_unique (A : Finset I) (a c d x : Cube I) :
    ((∀ i ∈ A, x i = a i) ∧ (∀ i ∉ A, x i + d i = c i)) ↔ x = glued A a c d := by
  constructor
  · rintro ⟨ha,hc⟩
    funext i
    by_cases hi : i∈A
    · simp [glued,hi,ha i hi]
    · have h := congrArg (fun z : ZMod 2 => z+d i) (hc i hi)
      simpa [glued,hi,add_assoc,show ∀ z : ZMod 2, z+z=0 by decide] using h
  · intro h
    subst x
    constructor
    · intro i hi
      simp [glued,hi]
    · intro i hi
      simp [glued,hi,add_assoc,show ∀ z : ZMod 2, z+z=0 by decide]

theorem glued_parity (A : Finset I) (a c d : Cube I) :
    parity (glued A a c d) = parity (glued A a c (fun _ => 0)) +
      ∑ i ∈ (Finset.univ \ A), d i := by
  classical
  unfold parity
  have h : (∑ i, glued A a c d i) =
      ∑ i, (glued A a c (fun _ => 0) i + if i∈(Finset.univ \ A) then d i else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈A <;> simp [glued,hi]
  rw [h,Finset.sum_add_distrib]
  congr 1
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Uniform homogeneous root law, in the normalization of the actual
parity observation model. -/
def rootLaw (e : ZMod 2) (x : Cube I) : ℝ :=
  if parity x = e then 2/(Fintype.card (Cube I):ℝ) else 0

theorem rootLaw_zero (x : Cube I) : rootLaw 0 x = evenLaw x := by
  rfl

theorem rootLaw_one (x : Cube I) : rootLaw 1 x = oddLaw x := by
  change (if parity x=1 then (2:ℝ)/(Fintype.card (Cube I):ℝ) else 0) =
    (if parity x=0 then 0 else (2:ℝ)/(Fintype.card (Cube I):ℝ))
  have h : parity x=0 ∨ parity x=1 := by
    have hv := ZMod.val_lt (parity x)
    have hz : (parity x).val=0 ∨ (parity x).val=1 := by omega
    rcases hz with hz | hz
    · left
      rw [←ZMod.natCast_zmod_val (parity x),hz]
      simp
    · right
      rw [←ZMod.natCast_zmod_val (parity x),hz]
      simp
  rcases h with h | h <;> simp [h]

theorem glued_rootLaw (A : Finset I) (a c d : Cube I) (e : ZMod 2) :
    rootLaw e (glued A a c d) =
      (1 + bitSign e * bitSign (parity (glued A a c (fun _ => 0))) *
        maskChar (Finset.univ \ A) d)/(Fintype.card (Cube I):ℝ) := by
  calc
    rootLaw e (glued A a c d) =
        (if parity (glued A a c d)=e then (2:ℝ) else 0)/(Fintype.card (Cube I):ℝ) := by
      unfold rootLaw
      split <;> simp
    _ = _ := by
      rw [bitSign_indicator,glued_parity,bitSign_add]
      unfold maskChar
      ring

/-- Independent-increment likelihood with two complementary endpoint labels.
Each flag-specific edge weight may be any real weight on the actual cube. -/
def endpointLikelihood (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) : ℝ :=
  ∑ d : J → Cube I, (∏ j,w j (d j))*rootLaw e (glued A a c (totalIncrement d))

theorem endpoint_likelihood_fourier (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) :
    endpointLikelihood A a c e w =
      ((∏ j,∑ x : Cube I,w j x) +
        bitSign e * bitSign (parity (glued A a c (fun _ => 0))) *
        (∏ j,∑ x : Cube I,w j x*maskChar (Finset.univ \ A) x)) /
          (Fintype.card (Cube I):ℝ) := by
  classical
  unfold endpointLikelihood
  simp only [glued_rootLaw, ← mul_div_assoc, mul_add]
  simp_rw [show ∀ x y z : ℝ, x*(y*z) = y*(x*z) by intros; ring]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, mul_one,
    ← Finset.mul_sum]
  rw [total_increment_mass, weighted_increment_character]

/-- The glued-root likelihood is the literal sum over root words satisfying
both endpoint labels; it does not assume that a root is observed. -/
theorem literal_glued_root (A : Finset I) (a c d : Cube I) (e : ZMod 2) :
    (∑ x : Cube I, if (∀ i ∈ A, x i=a i) ∧
        (∀ i ∉ A, x i+d i=c i) then rootLaw e x else 0) =
      rootLaw e (glued A a c d) := by
  classical
  simp_rw [glued_unique]
  simp

theorem endpoint_likelihood_literal (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (w : J → Cube I → ℝ) :
    endpointLikelihood A a c e w =
      ∑ d : J → Cube I, (∏ j,w j (d j))*
        (∑ x : Cube I, if (∀ i ∈ A, x i=a i) ∧
          (∀ i ∉ A, x i+totalIncrement d i=c i) then rootLaw e x else 0) := by
  classical
  simp_rw [literal_glued_root]
  rfl

/-- Literal success of a two-row face comparison is vanishing restricted
increment. -/
def faceMatch (F : Finset I) (d : Cube I) : Prop := ∀ i ∈ F,d i=0

theorem faceMatch_iff_equal (F : Finset I) (x y : Cube I) :
    faceMatch F (fun i => x i+y i) ↔ ∀ i ∈ F,x i=y i := by
  unfold faceMatch
  constructor <;> intro h i hi
  · have hxy := h i hi
    have hs : y i+y i=0 := (by decide : ∀ z : ZMod 2,z+z=0) _
    have h := congrArg (fun z : ZMod 2 => z+y i) hxy
    simpa [add_assoc,hs] using h
  · change x i+y i=0
    rw [h i hi]
    exact (by decide : ∀ z : ZMod 2,z+z=0) _

def faceFlag (F : Finset I) (d : Cube I) : Bool := by
  classical
  exact decide (faceMatch F d)

/-- The actual even-increment weight of a flag, including the bottom flag. -/
def flagWeight (F : Finset I) (z : Bool) (d : Cube I) : ℝ := by
  classical
  exact if faceFlag F d=z then evenLaw d else 0

theorem flagWeight_sum (F : Finset I) (d : Cube I) :
    flagWeight F true d+flagWeight F false d=evenLaw d := by
  classical
  unfold flagWeight faceFlag
  by_cases h : faceMatch F d <;> simp [h]

theorem maskChar_match_of_subset (A F : Finset I) (d : Cube I)
    (hAF : A⊆F) (hd : faceMatch F d) : maskChar A d=1 := by
  have h : (∑ i∈A,d i)=0 := Finset.sum_eq_zero (fun i hi => hd i (hAF hi))
  simp [maskChar,h,bitSign]

/-- A mask disjoint from the constrained-away directions carries the
entire positive success character mass. -/
theorem informative_success_character (A F : Finset I) (hAF : A⊆F) :
    (∑ d : Cube I, flagWeight F true d*maskChar A d)=
      ∑ d : Cube I, flagWeight F true d := by
  classical
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : faceMatch F d
  · rw [maskChar_match_of_subset A F d hAF h,mul_one]
  · simp [flagWeight,faceFlag,h]

def cubeAdd (x y : Cube I) : Cube I := fun i => x i+y i

theorem cubeAdd_parity (x y : Cube I) :
    parity (cubeAdd x y)=parity x+parity y := by
  simp [parity,cubeAdd,Finset.sum_add_distrib]

theorem cubeAdd_character (A : Finset I) (x y : Cube I) :
    maskChar A (cubeAdd x y)=maskChar A x*maskChar A y := by
  simp [maskChar,cubeAdd,Finset.sum_add_distrib,bitSign_add]

def shiftEquiv (t : Cube I) : Equiv.Perm (Cube I) where
  toFun x := cubeAdd x t
  invFun x := cubeAdd x t
  left_inv x := by
    funext i
    simp [cubeAdd,add_assoc,show ∀ z : ZMod 2,z+z=0 by decide]
  right_inv x := by
    funext i
    simp [cubeAdd,add_assoc,show ∀ z : ZMod 2,z+z=0 by decide]

theorem even_shift_invariance (x t : Cube I) (ht : parity t=0) :
    evenLaw (cubeAdd x t)=evenLaw x := by
  unfold evenLaw
  rw [cubeAdd_parity,ht,add_zero]

theorem flag_shift_invariance (F : Finset I) (z : Bool) (x t : Cube I)
    (ht : parity t=0) (hF : ∀ i∈F,t i=0) :
    flagWeight F z (cubeAdd x t)=flagWeight F z x := by
  classical
  have h : faceMatch F (cubeAdd x t) ↔ faceMatch F x := by
    unfold faceMatch cubeAdd
    constructor <;> intro h i hi <;> simpa [hF i hi] using h i hi
  unfold flagWeight faceFlag
  rw [show faceMatch F (cubeAdd x t)=faceMatch F x from propext h,even_shift_invariance _ _ ht]

theorem character_sum_cancels (A : Finset I) (w : Cube I → ℝ) (t : Cube I)
    (ht : maskChar A t= -1) (hw : ∀ x, w (cubeAdd x t)=w x) :
    (∑ x : Cube I,w x*maskChar A x)=0 := by
  classical
  have h := Equiv.sum_comp (shiftEquiv t) (fun x : Cube I => w x*maskChar A x)
  change (∑ x : Cube I,w (cubeAdd x t)*maskChar A (cubeAdd x t)) =
    ∑ x : Cube I,w x*maskChar A x at h
  simp_rw [hw,cubeAdd_character,ht,mul_neg, mul_one,Finset.sum_neg_distrib] at h
  linarith

/-- A pair of unmeasured bits on opposing sides of the endpoint mask gives
an even translation that leaves the edge flag unchanged and reverses the
character. This is the actual vanishing criterion in the path model. -/
theorem uninformative_flag_character (A F : Finset I) (z : Bool)
    (hA : ¬ A⊆F) (hB : ¬ (Finset.univ \ A)⊆F) :
    (∑ x : Cube I,flagWeight F z x*maskChar A x)=0 := by
  classical
  obtain ⟨i,hiA,hiF⟩ := Finset.not_subset.mp hA
  obtain ⟨j,hjB,hjF⟩ := Finset.not_subset.mp hB
  have hjA : j∉A := by simpa using hjB
  let t : Cube I := fun k => (if k=i then 1 else 0)+(if k=j then 1 else 0)
  have ht : parity t=0 := by
    simp [parity,t,Finset.sum_add_distrib,show (1:ZMod 2)+1=0 by decide]
  have ha : maskChar A t= -1 := by
    simp [maskChar,t,Finset.sum_add_distrib,hiA,hjA,bitSign,
      show (1:ZMod 2)≠0 by decide]
  have hF : ∀ k∈F,t k=0 := by
    intro k hk
    have hki : k≠i := fun h => hiF (h ▸ hk)
    have hkj : k≠j := fun h => hjF (h ▸ hk)
    simp [t,hki,hkj]
  exact character_sum_cancels A _ t ha (fun x => flag_shift_invariance F z x t ht hF)

/-- Nontrivial parity character has zero mean on the actual even cube. -/
theorem even_character_zero (A : Finset I) (hA : A.Nonempty)
    (hB : (Finset.univ \ A).Nonempty) :
    (∑ x : Cube I,evenLaw x*maskChar A x)=0 := by
  have h1 : ¬ A⊆(∅ : Finset I) := by
    intro h
    obtain ⟨i,hi⟩ := hA
    simpa using h hi
  have h2 : ¬ (Finset.univ \ A)⊆(∅ : Finset I) := by
    intro h
    obtain ⟨i,hi⟩ := hB
    simpa using h hi
  have h := uninformative_flag_character A ∅ true h1 h2
  simpa [flagWeight,faceFlag,faceMatch] using h

theorem informative_failure_character (A F : Finset I) (hAF : A⊆F)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    (∑ d : Cube I,flagWeight F false d*maskChar A d)=
      -(∑ d : Cube I,flagWeight F true d) := by
  have h := even_character_zero A hA hB
  have h' : (∑ d : Cube I,evenLaw d*maskChar A d)=
      (∑ d : Cube I,flagWeight F true d*maskChar A d)+
      (∑ d : Cube I,flagWeight F false d*maskChar A d) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [←add_mul,flagWeight_sum]
  rw [informative_success_character A F hAF] at h'
  linarith

theorem maskChar_complement_even (A : Finset I) (d : Cube I)
    (hd : parity d=0) : maskChar A d=maskChar (Finset.univ \ A) d := by
  classical
  have h := Finset.sum_sdiff (f := d) (Finset.subset_univ A)
  change (∑ i∈(Finset.univ \ A),d i)+(∑ i∈A,d i)=parity d at h
  have h' : (∑ i∈(Finset.univ \ A),d i)=(∑ i∈A,d i) := by
    rw [hd] at h
    have h2 : (∑ i∈A,d i)+(∑ i∈A,d i)=0 := (by decide : ∀ z : ZMod 2,z+z=0) _
    exact add_right_cancel (h.trans h2.symm)
  unfold maskChar
  rw [h']

theorem informative_complement_success (A F : Finset I)
    (hAF : (Finset.univ \ A)⊆F) :
    (∑ d : Cube I,flagWeight F true d*maskChar A d)=
      ∑ d : Cube I,flagWeight F true d := by
  classical
  calc
    _ = ∑ d : Cube I,flagWeight F true d*maskChar (Finset.univ \ A) d := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : parity d=0
      · rw [maskChar_complement_even A d hd]
      · simp [flagWeight,faceFlag,evenLaw,hd]
    _ = _ := informative_success_character _ _ hAF

theorem informative_flag_character (A F : Finset I) (z : Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty)
    (h : A⊆F ∨ (Finset.univ \ A)⊆F) :
    (∑ d : Cube I,flagWeight F z d*maskChar A d)=
      (if z then 1 else -1)*(∑ d : Cube I,flagWeight F true d) := by
  have hs : (∑ d : Cube I,flagWeight F true d*maskChar A d)=
      ∑ d : Cube I,flagWeight F true d :=
    h.elim (informative_success_character A F) (informative_complement_success A F)
  have hz := even_character_zero A hA hB
  have hsum : (∑ d : Cube I,evenLaw d*maskChar A d)=
      (∑ d : Cube I,flagWeight F true d*maskChar A d)+
      (∑ d : Cube I,flagWeight F false d*maskChar A d) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [←add_mul,flagWeight_sum]
  cases z
  · simp only [Bool.false_eq_true,ite_false,neg_mul,one_mul]
    linarith
  · simpa using hs

def edgeCharacter (A F : Finset I) (z : Bool) : ℝ := by
  classical
  exact if A⊆F ∨ (Finset.univ \ A)⊆F then
    (if z then 1 else -1)*(∑ d : Cube I,flagWeight F true d) else 0

theorem edgeCharacter_exact (A F : Finset I) (z : Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    (∑ d : Cube I,flagWeight F z d*maskChar A d)=edgeCharacter A F z := by
  classical
  unfold edgeCharacter
  by_cases h : A⊆F ∨ (Finset.univ \ A)⊆F
  · rw [if_pos h]
    exact informative_flag_character A F z hA hB h
  · rw [if_neg h]
    exact uninformative_flag_character A F z (fun hh => h (Or.inl hh))
      (fun hh => h (Or.inr hh))

/-- Complete complementary endpoint formula for actual agreement flags,
in independent even-increment coordinates. -/
theorem flagged_endpoint_fourier (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (F : J → Finset I) (z : J → Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    endpointLikelihood A a c e (fun j => flagWeight (F j) (z j)) =
      ((∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
        bitSign e * bitSign (parity (glued A a c (fun _ => 0))) *
        (∏ j, edgeCharacter (Finset.univ \ A) (F j) (z j))) /
        (Fintype.card (Cube I):ℝ) := by
  rw [endpoint_likelihood_fourier]
  have hAB : (Finset.univ \ (Finset.univ \ A))=A := by
    ext i
    simp
  simp_rw [edgeCharacter_exact _ _ _ hB (by rw [hAB]; exact hA)]

/-- Reconstruct all actual raw words on a path from its first word and edge
increments, not only its endpoint. -/
def pathFrom (x : Cube I) : (n : ℕ) → (Fin n → Cube I) → Fin (n+1) → Cube I
  | 0, _, _ => x
  | n+1, d, r => Fin.cases x (fun j => pathFrom (cubeAdd x (d 0)) n
      (fun k => d k.succ) j) r

theorem pathFrom_first (x : Cube I) (n : ℕ) (d : Fin n → Cube I) :
    pathFrom x n d 0=x := by
  cases n <;> rfl

theorem pathFrom_terminal (x : Cube I) (n : ℕ) (d : Fin n → Cube I) :
    pathFrom x n d (Fin.last n)=cubeAdd x (totalIncrement d) := by
  induction n generalizing x with
  | zero =>
    funext i
    simp [pathFrom,cubeAdd,totalIncrement]
  | succ n ih =>
    rw [show Fin.last (n+1)=(Fin.last n).succ by rfl]
    change pathFrom (cubeAdd x (d 0)) n (fun j => d j.succ) (Fin.last n)=_
    rw [ih]
    funext i
    simp [cubeAdd,totalIncrement,Fin.sum_univ_succ,add_assoc]

theorem pathFrom_parity (x : Cube I) (n : ℕ) (d : Fin n → Cube I) (e : ZMod 2)
    (hx : parity x=e) (hd : ∀ j,parity (d j)=0) :
    ∀ r,parity (pathFrom x n d r)=e := by
  induction n generalizing x with
  | zero =>
    intro r
    simpa [pathFrom] using hx
  | succ n ih =>
    intro r
    refine Fin.cases ?_ (fun j => ?_) r
    · simpa [pathFrom] using hx
    · change parity (pathFrom (cubeAdd x (d 0)) n (fun k => d k.succ) j)=e
      apply ih
      · rw [cubeAdd_parity,hx,hd,add_zero]
      · intro j
        exact hd j.succ

/-- Literal adjacent-row increment coordinates. -/
def rawIncrement (n : ℕ) (p : Fin (n+1) → Cube I) : Fin n → Cube I :=
  fun j => cubeAdd (p j.castSucc) (p j.succ)

theorem rawIncrement_even (n : ℕ) (p : Fin (n+1) → Cube I) (e : ZMod 2)
    (hp : ∀ j,parity (p j)=e) : ∀ j,parity (rawIncrement n p j)=0 := by
  intro j
  simp [rawIncrement,cubeAdd_parity,hp,show ∀ z : ZMod 2,z+z=0 by decide]

theorem pathFrom_rawIncrement (n : ℕ) (p : Fin (n+1) → Cube I) :
    pathFrom (p 0) n (rawIncrement n p)=p := by
  induction n with
  | zero =>
    funext r
    exact congrArg p (Fin.ext (by have h := r.isLt; omega))
  | succ n ih =>
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · rfl
    · change pathFrom (cubeAdd (p 0) (rawIncrement (n+1) p 0)) n
        (fun k => rawIncrement (n+1) p k.succ) j = p j.succ
      have h₀ : cubeAdd (p 0) (rawIncrement (n+1) p 0) = p (Fin.succ 0) := by
        funext i
        simp [rawIncrement,cubeAdd,←add_assoc,show ∀ z : ZMod 2,z+z=0 by decide]
      rw [h₀]
      have hh := congrFun (ih (fun j => p j.succ)) j
      exact hh

theorem rawIncrement_pathFrom (n : ℕ) (x : Cube I) (d : Fin n → Cube I) :
    rawIncrement n (pathFrom x n d)=d := by
  induction n generalizing x with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change cubeAdd x (pathFrom (cubeAdd x (d 0)) n
        (fun k => d k.succ) 0)=d 0
      rw [pathFrom_first]
      funext i
      simp [cubeAdd,←add_assoc,show ∀ z : ZMod 2,z+z=0 by decide]
    · exact congrFun (ih (cubeAdd x (d 0)) (fun k => d k.succ)) k

/-- Exact path-coordinate bijection; uniform raw panels can be replaced
by one root and the independent edge increments. -/
def pathCoordinates (n : ℕ) : (Fin (n+1) → Cube I) ≃ (Cube I × (Fin n → Cube I)) where
  toFun p := (p 0,rawIncrement n p)
  invFun z := pathFrom z.1 n z.2
  left_inv := pathFrom_rawIncrement n
  right_inv z := by
    rcases z with ⟨x,d⟩
    simp [pathFrom_first,rawIncrement_pathFrom]

theorem path_homogeneous_iff (n : ℕ) (x : Cube I) (d : Fin n → Cube I)
    (e : ZMod 2) : (∀ r,parity (pathFrom x n d r)=e) ↔
      parity x=e ∧ (∀ j,parity (d j)=0) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [pathFrom_first] using h 0
    · have h' := rawIncrement_even n (pathFrom x n d) e h
      rwa [rawIncrement_pathFrom] at h'
  · rintro ⟨hx,hd⟩
    exact pathFrom_parity x n d e hx hd

theorem rootLaw_weight (e : ZMod 2) (x : Cube I) :
    rootLaw e x=(if parity x=e then (2/(Fintype.card (Cube I):ℝ)) else 0) := rfl

/-- Exact product weight under the path-coordinate bijection: a common
parity raw panel maps to a homogeneous root and independently even increments. -/
theorem path_weight_factor (n : ℕ) (x : Cube I) (d : Fin n → Cube I) (e : ZMod 2) :
    (∏ r : Fin (n+1),rootLaw e (pathFrom x n d r)) =
      rootLaw e x*(∏ j : Fin n,evenLaw (d j)) := by
  classical
  by_cases h : ∀ r,parity (pathFrom x n d r)=e
  · obtain ⟨hx,hd⟩ := (path_homogeneous_iff n x d e).mp h
    simp only [rootLaw_weight,h,hx,ite_true]
    simp_rw [← rootLaw_zero, rootLaw_weight,hd,ite_true]
    simp [pow_succ,mul_comm] <;> ring
  · have h' : ¬ (parity x=e ∧ ∀ j,parity (d j)=0) := fun h' =>
      h ((path_homogeneous_iff n x d e).mpr h')
    have hz : ∃ r,parity (pathFrom x n d r)≠e := not_forall.mp h
    obtain ⟨r,hr⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [rootLaw,hr])]
    by_cases hx : parity x=e
    · have hd : ∃ j,parity (d j)≠0 := not_forall.mp (fun hd => h' ⟨hx,hd⟩)
      obtain ⟨j,hj⟩ := hd
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [←rootLaw_zero]; simp [rootLaw,hj]),mul_zero]
    · simp [rootLaw,hx]

theorem flagWeight_product (n : ℕ) (F : Fin n → Finset I)
    (z : Fin n → Bool) (d : Fin n → Cube I) :
    (∏ j,flagWeight (F j) (z j) (d j)) =
      if ∀ j,faceFlag (F j) (d j)=z j
      then ∏ j,evenLaw (d j) else 0 := by
  classical
  by_cases h : ∀ j,faceFlag (F j) (d j)=z j
  · simp [flagWeight,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [flagWeight,hj]

/-- Literal probability of endpoint labels and all interior agreement flags
on the raw path, with the actual product of homogeneous parity laws. -/
def rawPathLikelihood (n : ℕ) (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (F : Fin n → Finset I) (z : Fin n → Bool) : ℝ := by
  classical
  exact ∑ p : Fin (n+1) → Cube I,
    if ((∀ i∈A,p 0 i=a i) ∧ (∀ i∉A,p (Fin.last n) i=c i)) ∧
      (∀ j,faceFlag (F j) (rawIncrement n p j)=z j) then
        ∏ r,rootLaw e (p r) else 0

theorem raw_path_likelihood_eq (n : ℕ) (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (F : Fin n → Finset I) (z : Fin n → Bool) :
    rawPathLikelihood n A a c e F z =
      endpointLikelihood A a c e (fun j => flagWeight (F j) (z j)) := by
  classical
  unfold rawPathLikelihood
  rw [←Equiv.sum_comp (pathCoordinates n).symm]
  rw [←Finset.univ_product_univ,Finset.sum_product_right]
  change (∑ d : Fin n → Cube I, ∑ x : Cube I,
    if ((∀ i∈A,pathFrom x n d 0 i=a i) ∧
        (∀ i∉A,pathFrom x n d (Fin.last n) i=c i)) ∧
      (∀ j,faceFlag (F j) (rawIncrement n (pathFrom x n d) j)=z j) then
        ∏ r,rootLaw e (pathFrom x n d r) else 0) = _
  simp_rw [pathFrom_first,pathFrom_terminal,rawIncrement_pathFrom,path_weight_factor]
  rw [endpoint_likelihood_literal]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum,flagWeight_product]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ j,faceFlag (F j) (d j)=z j
  · simp only [h,and_true,ite_true]
    by_cases hx : (∀ i∈A,x i=a i) ∧ (∀ i∉A,x i+totalIncrement d i=c i)
    · simp [cubeAdd,hx,mul_comm]
    · simp [cubeAdd,hx]
  · simp [h]

/-- Full literal raw-path Fourier likelihood, without dropping any failure
flag. The mask comparison itself is exact in the finite cube. -/
theorem actual_raw_path_fourier (n : ℕ) (A : Finset I) (a c : Cube I) (e : ZMod 2)
    (F : Fin n → Finset I) (z : Fin n → Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    rawPathLikelihood n A a c e F z =
      ((∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
        bitSign e * bitSign (parity (glued A a c (fun _ => 0))) *
        (∏ j, edgeCharacter (Finset.univ \ A) (F j) (z j))) /
        (Fintype.card (Cube I):ℝ) := by
  rw [raw_path_likelihood_eq]
  exact flagged_endpoint_fourier A a c e F z hA hB

theorem bitSign_abs (e : ZMod 2) : |bitSign e|=1 := by
  unfold bitSign
  split <;> norm_num

theorem glued_equal_zero (A : Finset I) (a : Cube I) :
    glued A a a (fun _ => 0)=a := by
  funext i
  simp [glued]

/-- For a fixed vector of flags the raw parity likelihood difference is a
single character on the combined complementary endpoint assignment. -/
theorem raw_path_difference_abs (n : ℕ) (A : Finset I) (a : Cube I)
    (F : Fin n → Finset I) (z : Fin n → Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    |rawPathLikelihood n A a a 0 F z-rawPathLikelihood n A a a 1 F z|=
      2*|(∏ j,edgeCharacter (Finset.univ \ A) (F j) (z j))|/
        (Fintype.card (Cube I):ℝ) := by
  rw [actual_raw_path_fourier n A a a 0 F z hA hB,
    actual_raw_path_fourier n A a a 1 F z hA hB,glued_equal_zero]
  have h : (0:ℝ)<(Fintype.card (Cube I):ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Cube I)
  simp only [bitSign,show (1:ZMod 2)≠0 by decide,ite_true,ite_false,one_mul,neg_mul]
  rw [←sub_div]
  have hr : (∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
      (if parity a=0 then (1:ℝ) else -1)*(∏ j,edgeCharacter (Finset.univ \ A) (F j) (z j)) -
      ((∏ j,∑ x : Cube I,flagWeight (F j) (z j) x) +
        - ((if parity a=0 then (1:ℝ) else -1)*
          (∏ j,edgeCharacter (Finset.univ \ A) (F j) (z j)))) =
      2*bitSign (parity a)*(∏ j,edgeCharacter (Finset.univ \ A) (F j) (z j)) := by
    unfold bitSign
    ring
  rw [hr,abs_div,abs_mul,abs_mul,bitSign_abs,abs_of_pos h]
  norm_num

theorem raw_path_fixed_flag_tv (n : ℕ) (A : Finset I)
    (F : Fin n → Finset I) (z : Fin n → Bool)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    (∑ a : Cube I,|rawPathLikelihood n A a a 0 F z-
      rawPathLikelihood n A a a 1 F z|)/2 =
      |∏ j,edgeCharacter (Finset.univ \ A) (F j) (z j)| := by
  simp_rw [raw_path_difference_abs n A _ F z hA hB]
  have hc : (Fintype.card (Cube I):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube I)≠0)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem flagWeight_nonnegative (F : Finset I) (z : Bool) (d : Cube I) :
    0≤flagWeight F z d := by
  unfold flagWeight
  split
  · rw [←rootLaw_zero]
    unfold rootLaw
    split <;> positivity
  · exact le_rfl

theorem edgeCharacter_abs_sum (A F : Finset I) :
    (∑ z : Bool,|edgeCharacter A F z|)=
      if A⊆F ∨ (Finset.univ \ A)⊆F then
        2*(∑ d : Cube I,flagWeight F true d) else 0 := by
  classical
  have hn : 0≤∑ d : Cube I,flagWeight F true d :=
    Finset.sum_nonneg (fun d _ => flagWeight_nonnegative F true d)
  by_cases h : A⊆F ∨ (Finset.univ \ A)⊆F
  · rw [Fintype.sum_bool,if_pos h]
    unfold edgeCharacter
    rw [if_pos h,if_pos h]
    simp [abs_of_nonneg hn,two_mul]
  · rw [Fintype.sum_bool,if_neg h]
    unfold edgeCharacter
    rw [if_neg h,if_neg h]
    norm_num

private theorem abs_prod_aux (s : Finset J) (f : J → ℝ) :
    |∏ j∈s,f j|=∏ j∈s,|f j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => rw [Finset.prod_insert h,Finset.prod_insert h,abs_mul,ih]

/-- Exact total variation for the entire actual complementary-endpoint
flag experiment: multiply the informative edge masses, or zero for an
uninformative face. No enumeration of raw path histories is needed. -/
theorem actual_raw_path_tv (n : ℕ) (A : Finset I)
    (F : Fin n → Finset I)
    (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty) :
    (∑ z : Fin n → Bool, (∑ a : Cube I,|rawPathLikelihood n A a a 0 F z-
      rawPathLikelihood n A a a 1 F z|)/2) =
      ∏ j, if (Finset.univ \ A)⊆F j ∨ A⊆F j then
        2*(∑ d : Cube I,flagWeight (F j) true d) else 0 := by
  classical
  simp_rw [raw_path_fixed_flag_tv n A F _ hA hB,abs_prod_aux]
  calc
    _ = ∏ j : Fin n, ∑ b : Bool, |edgeCharacter (Finset.univ \ A) (F j) b| := by
      rw [Fintype.prod_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [edgeCharacter_abs_sum]
      have h : (Finset.univ \ (Finset.univ \ A))=A := by ext i; simp
      rw [h]

#print axioms endpoint_likelihood_fourier
#print axioms endpoint_likelihood_literal
#print axioms informative_success_character
#print axioms uninformative_flag_character
#print axioms flagged_endpoint_fourier
#print axioms pathFrom_terminal
#print axioms pathCoordinates
#print axioms path_weight_factor
#print axioms actual_raw_path_fourier
#print axioms actual_raw_path_tv

end
end D5.S3.Combinatorics.Probability.PathParityFourierTransport
