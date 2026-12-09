/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATOrderedCutBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATOrderedCutBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every fixed entry order of a square matrix, exact rational separation at the middle and existential separation of binary matching feasibility each need at least two to the floor of the dimension divided by eight states. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedPermanentProbe
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedCutBounds
set_option autoImplicit false

open Finset Matrix KleinOctantSATBalancedCellPacking KleinOctantSATOrderedPermanentProbe
variable {n g : ℕ}
abbrev Word (g : ℕ) := Fin g → Bool

private def sign (b : Bool) : ℚ := if b then 1 else -1

private def diagonal (a : Word g) := ∏ i,(sign (a i)+sign (a i))

private theorem diagonal_ne (a : Word g) : diagonal a ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases h : a i <;> norm_num [sign]

private theorem off (a b : Word g) (ne : a≠b) : (∏ i,(sign (a i)+sign (b i)))=0 := by
  obtain ⟨i,h⟩ : ∃ i,a i≠b i := Function.ne_iff.mp ne
  apply prod_eq_zero (mem_univ i)
  cases ha : a i <;> cases hb : b i <;> simp_all [sign]

/-- The two routines receive only their own side. The exactness requirement
holds for every independent choice of their input matrices. -/
theorem exact_width (order : Cell n ≃ Fin (n*n)) {J : Type*} [Fintype J]
    (L R : Square n → J → ℚ)
    (correct : ∀ A B,(splice (firstHalf order) A B).permanent=∑ j,L A j*R B j) :
    2^(n/8)≤Fintype.card J := by
  classical
  let g := n/8
  obtain ⟨P⟩ := middle order
  let left (a : Word g) := probe P (sign ∘ a) 0
  let right (b : Word g) := probe P 0 (sign ∘ b)
  let X : Matrix (Word g) J ℚ := fun a j => (diagonal a)⁻¹*L (left a) j
  let Y : Matrix J (Word g) ℚ := fun j b => R (right b) j
  have iden : X*Y=1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ j,((diagonal a)⁻¹*L (left a) j)*R (right b) j)=_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,← correct]
    dsimp only [left,right]
    rw [locality,value]
    by_cases eq : a=b
    · subst b
      exact (inv_mul_cancel₀ (diagonal_ne a)).trans (ite_eq_left rfl).symm
    · simp only [Function.comp_apply,ite_eq_right eq]
      rw [off a b eq,mul_zero]
  have bound := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  rw [iden,Matrix.rank_one] at bound
  simpa [Word,g,Fintype.card_fun] using bound

private def bit (b : Bool) : ℚ := if b then 1 else 0
private def Includes (a b : Word g) := ∀ i,b i=true → a i=true

private theorem positive (a b : Word g) :
    0<(∏ i,(bit (a i)+bit (!(b i)))) ↔ Includes a b := by
  constructor
  · intro pos i hb
    by_contra h
    have zero : (∏ i,(bit (a i)+bit (!(b i))))=0 :=
      prod_eq_zero (mem_univ i) (by simp [bit,h,hb])
    exact (ne_of_gt pos) zero
  · intro inc
    apply prod_pos
    intro i _
    specialize inc i
    cases ha : a i <;> cases hb : b i <;> simp_all [bit]

/-- On binary matrices, two independent verifiers accepting a shared message
must accommodate a distinct message for each diagonal word pair. -/
theorem witness_width (order : Cell n ≃ Fin (n*n)) {J : Type*} [Fintype J]
    (L R : Square n → J → Prop)
    (correct : ∀ A B,Binary A → Binary B →
      (0<(splice (firstHalf order) A B).permanent ↔ ∃ j,L A j ∧ R B j)) :
    2^(n/8)≤Fintype.card J := by
  classical
  let g := n/8
  obtain ⟨P⟩ := middle order
  let left (a : Word g) := probe P (fun i => bit (a i)) 0
  let right (a : Word g) := probe P 0 (fun i => bit (!(a i)))
  have bin (b : Bool) : bit b=0 ∨ bit b=1 := by cases b <;> simp [bit]
  have iffTag (a b : Word g) : Includes a b ↔ ∃ j,L (left a) j ∧ R (right b) j := by
    rw [← correct _ _ (binary_probe _ _ _ (fun i => bin _) (by simp))
      (binary_probe _ _ _ (by simp) (fun i => bin _))]
    rw [locality,value,positive]
  choose tag hl hr using fun a : Word g => (iffTag a a).mp (fun _ h => h)
  have inj : Function.Injective tag := by
    intro a b eq
    have ab := (iffTag a b).mpr ⟨tag a,hl a,eq ▸ hr b⟩
    have ba := (iffTag b a).mpr ⟨tag a,eq ▸ hl b,hr a⟩
    funext i
    specialize ab i
    specialize ba i
    cases ha : a i <;> cases hb : b i <;> simp_all
  simpa [Word,g,Fintype.card_fun] using Fintype.card_le_of_injective tag inj


end D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedCutBounds
