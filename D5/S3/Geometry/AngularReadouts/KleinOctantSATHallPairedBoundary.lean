/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPairedBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPairedBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Hall boundary rectangle avoiding all nonzero diagonal cells has one shared sentinel and exactly one side for every other index. This gives a bijection with subsets and a weighted summation identity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPairedBoundary
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles KleinOctantSATHallThreshold
variable {k : ℕ}

def side (s : Finset (Fin k)) := insert 0 (s.map (Fin.succEmb k))
def rectangle (s : Finset (Fin k)) : Rect (k+1) := (side s,side sᶜ)
def picked (r : Rect (k+1)) := univ.filter fun i : Fin k => i.succ∈r.1
def Avoids (r : Rect (k+1)) := ∀ i : Fin k, ¬(i.succ∈r.1 ∧ i.succ∈r.2)

@[simp] theorem zero_side (s : Finset (Fin k)) : 0∈side s := mem_insert_self ..
@[simp] theorem succ_side (s : Finset (Fin k)) (i : Fin k) : i.succ∈side s ↔ i∈s := by
  simp [side,Fin.coe_succEmb]
private theorem side_card (s : Finset (Fin k)) : (side s).card=s.card+1 := by
  rw [side,card_insert_of_notMem,card_map]
  simp [Fin.coe_succEmb]

theorem selected (s : Finset (Fin k)) : picked (rectangle s)=s := by ext i; simp [picked,rectangle]
theorem on_boundary (s : Finset (Fin k)) : rectangle s∈bank (k+1) (k+1) := by
  have cap : radius (rectangle s)≤k+1 := (min_le_left ..).trans (by simpa [rectangle] using (side s).card_le_univ)
  have sz := s.card_le_univ
  simp only [Fintype.card_fin] at sz
  simp [bank,rectangle,side_card,card_compl,show radius (side s,side sᶜ)≤k+1 from cap]
  omega

theorem reconstruct (r : Rect (k+1)) (boundary : r∈bank (k+1) (k+1)) (avoids : Avoids r) :
    rectangle (picked r)=r := by
  have size := (mem_filter.mp boundary).2.1
  have incl : r.1∩r.2⊆{0} := by
    intro i hi
    induction i using Fin.cases with
    | zero => simp
    | succ i => exact (avoids i (mem_inter.mp hi)).elim
  have ucap := (r.1∪r.2).card_le_univ
  simp only [Fintype.card_fin] at ucap
  have icap := card_le_card incl
  rw [card_singleton] at icap
  have both := card_union_add_card_inter r.1 r.2
  have full : r.1∪r.2=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
  have common : r.1∩r.2={0} := eq_of_subset_of_card_le incl (by rw [card_singleton]; omega)
  have zero : (0:Fin (k+1))∈r.1 ∧ (0:Fin (k+1))∈r.2 := mem_inter.mp (common ▸ mem_singleton_self _)
  apply Prod.ext
  · ext i
    induction i using Fin.cases with
    | zero => simpa [rectangle] using zero.1
    | succ i => simp [rectangle,picked]
  · ext i
    induction i using Fin.cases with
    | zero => simpa [rectangle] using zero.2
    | succ i =>
      have either := mem_union.mp (show i.succ∈r.1∪r.2 from full ▸ mem_univ _)
      have no := avoids i
      simp only [rectangle,succ_side,mem_compl,picked,mem_filter,mem_univ,true_and]
      tauto

theorem sum_rectangles {R : Type*} [AddCommMonoid R] (f : Rect (k+1) → R)
    (vanish : ∀ r ∈ bank (k+1) (k+1), ¬Avoids r → f r=0) :
    ∑ r ∈ bank (k+1) (k+1), f r = ∑ s : Finset (Fin k), f (rectangle s) := by
  classical
  symm
  apply sum_of_injOn rectangle
  · intro s _ t _ eq
    simpa only [selected] using congrArg picked eq
  · intro s _; exact on_boundary s
  · intro r hr absent
    apply vanish _ hr
    intro ok
    exact absent ⟨picked r,mem_univ _,reconstruct r hr ok⟩
  · intro _ _; rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPairedBoundary
