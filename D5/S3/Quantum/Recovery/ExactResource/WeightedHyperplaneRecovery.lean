/- GID: D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact weighted-hyperplane encoder and authorized decoder basis permutations. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.ExactResource.WeightedHyperplaneRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

def weightedSum (w x : ι → F) : F := ∑ j, w j * x j
def Hyperplane (w : ι → F) := {h : ι → F // weightedSum w h = 0}

omit [DecidableEq ι] in
theorem weightedSum_add (w x y : ι → F) :
    weightedSum w (fun j => x j+y j) = weightedSum w x+weightedSum w y := by
  simp [weightedSum,mul_add,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem weightedSum_const (w : ι → F) (a : F) :
    weightedSum w (fun _ => a) = (∑ j, w j)*a := by
  simp [weightedSum,Finset.sum_mul]

omit [DecidableEq ι] in
theorem weightedSum_sub (w x y : ι → F) :
    weightedSum w (fun j => x j-y j) = weightedSum w x-weightedSum w y := by
  simp [weightedSum,mul_sub,Finset.sum_sub_distrib]

def encoder (w : ι → F) (hw : (∑ j, w j) ≠ 0) : (F × Hyperplane w) ≃ (ι → F) where
  toFun x := fun j => x.1+x.2.val j
  invFun s :=
    let a := weightedSum w s / (∑ j, w j)
    (a,⟨fun j => s j-a, by
      rw [weightedSum_sub,weightedSum_const,mul_div_cancel₀ _ hw,sub_self]⟩)
  left_inv x := by
    rcases x with ⟨a,h⟩
    have hzero := h.property
    have he : weightedSum w (fun j => a+h.val j) / (∑ j,w j) = a := by
      rw [weightedSum_add,weightedSum_const,hzero,add_zero]
      exact (div_eq_iff hw).2 (mul_comm _ _)
    apply Prod.ext
    · exact he
    · apply Subtype.ext
      funext j
      dsimp only
      rw [he]
      ring
  right_inv s := by funext j; dsimp only; ring

abbrev Outside (i : ι) := {j : ι // j ≠ i}

def pad (i : ι) (y : Outside i → F) (j : ι) : F :=
  if h : j = i then 0 else y ⟨j,h⟩

omit [Fintype ι] in
theorem pad_at (i : ι) (y : Outside i → F) : pad i y i = 0 := by simp [pad]
omit [Fintype ι] in
theorem pad_outside (i : ι) (y : Outside i → F) (j : Outside i) :
    pad i y j = y j := by simp [pad,j.property]

theorem weightedSum_single (w : ι → F) (i : ι) (a : F) :
    weightedSum w (fun j => if j = i then a else 0) = w i*a := by
  unfold weightedSum
  simp only [mul_ite,mul_zero,Fintype.sum_ite_eq']

def fill (w : ι → F) (i : ι) (hi : w i ≠ 0) (y : Outside i → F) : Hyperplane w :=
  ⟨fun j => pad i y j + if j=i then -weightedSum w (pad i y) / w i else 0, by
    rw [weightedSum_add,weightedSum_single,mul_div_cancel₀ _ hi,add_neg_cancel]⟩

/-- Deleting any nonzero-weight coordinate is an equivalence on the hyperplane. -/
def deleteCoordinate (w : ι → F) (i : ι) (hi : w i ≠ 0) :
    Hyperplane w ≃ (Outside i → F) where
  toFun h := fun j => h.val j
  invFun := fill w i hi
  right_inv y := by funext j; simp [fill,pad_outside,j.property]
  left_inv h := by
    let y : Outside i → F := fun j => h.val j
    have hd : h.val = fun j => pad i y j + if j=i then h.val i else 0 := by
      funext j
      by_cases hj : j=i
      · subst j; simp [pad]
      · simp [pad,hj,y]
    have hsum : weightedSum w (pad i y) + w i*h.val i = 0 := by
      rw [← weightedSum_single w i (h.val i),← weightedSum_add,← hd]
      exact h.property
    have hmissing : -weightedSum w (pad i y) / w i = h.val i := by
      apply (div_eq_iff hi).2
      rw [mul_comm]
      exact (eq_neg_of_add_eq_zero_right hsum).symm
    apply Subtype.ext
    funext j
    change pad i y j + (if j=i then -weightedSum w (pad i y) / w i else 0) = h.val j
    rw [hmissing]
    exact (congrFun hd j).symm

/-- The authorized map takes a single output symbol and common hyperplane label
    to the input symbol and the complementary output labels. -/
def authorizedDecoder (w : ι → F) (i : ι) (hi : w i ≠ 0) :
    (F × Hyperplane w) ≃ (F × (Outside i → F)) where
  toFun x :=
    let a := x.1-x.2.val i
    (a,fun j => a+x.2.val j)
  invFun x :=
    let h := (deleteCoordinate w i hi).symm (fun j => x.2 j-x.1)
    (x.1+h.val i,h)
  left_inv x := by
    rcases x with ⟨s,h⟩
    have he : (deleteCoordinate w i hi).symm
        (fun j => s-h.val i+h.val j-(s-h.val i)) = h := by
      have hd : (fun j : Outside i => s-h.val i+h.val j-(s-h.val i)) =
          deleteCoordinate w i hi h := by
        funext j
        change s-h.val i+h.val j-(s-h.val i) = h.val j
        ring
      rw [hd,Equiv.symm_apply_apply]
    apply Prod.ext
    · dsimp only
      rw [he]
      ring
    · exact he
  right_inv x := by
    rcases x with ⟨a,y⟩
    let h := (deleteCoordinate w i hi).symm (fun j => y j-a)
    have he : (deleteCoordinate w i hi) h = fun j => y j-a := (deleteCoordinate w i hi).apply_symm_apply _
    apply Prod.ext
    · change a+h.val i-h.val i = a
      ring
    · funext j
      change a+h.val i-h.val i+h.val j = y j
      have hj := congrFun he j
      change h.val j = y j-a at hj
      rw [hj]
      ring

/-- The decoder recovers the literal encoded symbol and outputs the remaining encoder symbols. -/
theorem decoder_on_encoder (w : ι → F) (hw : (∑ j,w j) ≠ 0)
    (i : ι) (hi : w i ≠ 0) (a : F) (h : Hyperplane w) :
    authorizedDecoder w i hi ((encoder w hw (a,h)) i,h) =
      (a,fun j : Outside i => (encoder w hw (a,h)) j) := by
  apply Prod.ext
  · change a+h.val i-h.val i = a
    ring
  · funext j
    change a+h.val i-h.val i+h.val j = a+h.val j
    ring

end D5.S3.Quantum.Recovery.ExactResource.WeightedHyperplaneRecovery
