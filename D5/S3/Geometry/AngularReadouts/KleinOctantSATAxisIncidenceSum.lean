/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisIncidenceSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisIncidenceSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subdividing each conflict edge once and summing three signed helper-axis weights realizes the weighted independent-set polynomial. Each proper colouring is implemented using point joins of horizontally sewn and cut squares. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartJoins
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisIncidenceSum
set_option autoImplicit false

open Equiv Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisChartJoins DiagonalSlotRooks
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R]
abbrev Sites (g : Edges n) := Fin n ⊕ ↥g
abbrev Wires (g : Edges n) := ↥g × Bool

def ends (g : Edges n) (t : Wires g) : Sites g × Sites g :=
  (.inl (if t.2 then t.1.val.2 else t.1.val.1),.inr t.1)

def vertex (w : R) (a : Axis) := (![1,w,0] : Axis → R) a
def helper (a : Axis) : R := (![-1,0,1] : Axis → R) a
def weights (g : Edges n) (w : Fin n → R) : Sites g → Axis → R :=
  Sum.elim (fun i => vertex (w i)) (fun _ => helper)

private def interaction (a b t : Axis) : R := if a≠t ∧ b≠t then helper t else 0
def bit (a : Bool) : Axis := if a then 1 else 0

private theorem exclude (a b : Bool) :
    (∑ t : Axis,interaction (R:=R) (bit a) (bit b) t) = if a=true ∧ b=true then 0 else 1 := by
  cases a <;> cases b <;> simp [Fin.sum_univ_three,interaction,bit,helper]

private theorem allowed (g : Edges n) (a : Fin n → Axis) (z : ↥g → Axis) :
    Proper (ends g) (Sum.elim a z) ↔ ∀ e : ↥g,a e.val.1≠z e ∧ a e.val.2≠z e := by
  constructor
  · intro h e; exact ⟨h (e,false),h (e,true)⟩
  · rintro h ⟨e,b⟩; cases b
    · exact (h e).1
    · exact (h e).2

private theorem contract (g : Edges n) (w : Fin n → R) : partition (ends g) (weights g w) =
    ∑ a : Fin n → Axis,(∏ i,vertex (w i) (a i))*∏ e : ↥g,∑ t : Axis,interaction (R:=R) (a e.val.1) (a e.val.2) t := by
  let : DecidableEq (Sites g) := Classical.decEq _
  rw [partition_eq]
  let mass (a : Sites g → Axis) : R := if Proper (ends g) a then ∏ i,weights g w i (a i) else 0
  change (∑ a,mass a)=_
  rw [←(Equiv.sumArrowEquivProdArrow (Fin n) ↥g Axis).symm.sum_comp mass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  change (if Proper (ends g) (Sum.elim a z) then ∏ i,weights g w i (Sum.elim a z i) else 0)=_
  rw [allowed,Fintype.prod_sum_type]
  simp only [weights,Sum.elim_inl,Sum.elim_inr,interaction,Fintype.prod_ite_zero,mul_ite_zero]
  by_cases h : ∀ e : ↥g,a e.val.1≠z e ∧ a e.val.2≠z e <;> simp [h]

private def encode (a : Fin n → Bool) := fun i => bit (a i)
private def decode (a : Fin n → Axis) := fun i => decide (a i=1)
private theorem inverse (a : Fin n → Bool) : decode (encode a)=a := by
  funext i; cases e : a i <;> simp [encode,decode,bit,e]

theorem binary_sum (w : Fin n → R) (g : (Fin n → Axis) → R) :
    (∑ a : Fin n → Axis, (∏ i,vertex (w i) (a i))*g a) =
    ∑ a : Fin n → Bool, (∏ i,if a i then w i else 1)*g (bit ∘ a) := by
  let term (a : Fin n → Axis) := (∏ i,vertex (w i) (a i))*g a
  let bs := univ.image (@encode n)
  have supported (a : Fin n → Axis) (_ : a∈univ) (out : a∉bs) : term a=0 := by
    have bad : ∃ i,a i=2 := by
      by_contra! no
      apply out
      exact mem_image.mpr ⟨decode a,mem_univ _,funext fun i => by
        have ne := no i
        unfold encode decode bit
        have finite : ∀ t : Axis,t≠2 → (if decide (t=1) then (1:Axis) else 0)=t := by decide
        exact finite _ ne⟩
    obtain ⟨i,hi⟩ := bad
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [hi,vertex])) _
  change (∑ a,term a)=_
  rw [←sum_subset (subset_univ bs) supported,sum_image (fun _ _ _ _ h => by simpa only [inverse] using congrArg decode h)]
  apply sum_congr rfl
  intro a _
  have localWeight (i) : vertex (w i) (bit (a i))=if a i then w i else 1 := by cases a i <;> simp [vertex,bit]
  simp only [term,encode,localWeight,Function.comp_def]
  rfl

theorem stable (g : Edges n) (w : Fin n → R) : partition (ends g) (weights g w) =
    ∑ a : {a : Fin n → Bool // independent g a},∏ i,if a.val i then w i else 1 := by
  let gFactor (a : Fin n → Axis) := ∏ e : ↥g,∑ t : Axis,interaction (R:=R) (a e.val.1) (a e.val.2) t
  rw [contract]
  change (∑ a : Fin n → Axis, (∏ i,vertex (w i) (a i))*gFactor a)=_
  rw [binary_sum]
  have row (a : Fin n → Bool) : ((∏ i,if a i then w i else 1)*gFactor (bit ∘ a)) =
      if independent g a then (∏ i,if a i then w i else 1) else 0 := by
    simp only [gFactor,Function.comp_apply,exclude]
    by_cases ok : independent g a
    · rw [ite_eq_left ok]
      have unit (e : ↥g) : ¬(a e.val.1=true ∧ a e.val.2=true) := ok e.val e.property
      simp [unit]
    · rw [ite_eq_right ok]
      obtain ⟨e,he,bad⟩ : ∃ e∈g,a e.1=true ∧ a e.2=true := by simpa [independent] using ok
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ (⟨e,he⟩ : ↥g)) (ite_eq_left bad)
  simp_rw [row]
  rw [←sum_filter,sum_subtype (p:=independent g) (F:=inferInstance) _ (fun _ => by simp)]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisIncidenceSum
