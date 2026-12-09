/- GID: D5/S3/Geometry/AngularReadouts/SignedCycleCover
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedCycleCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With unit self-loops, a negative cycle-cover product exists exactly when a vertex can reach its opposite parity copy. Disjoint cycle factors account for both directions. -/
import D5.S3.Geometry.AngularReadouts.NegativeClosedWalk

namespace D5.S3.Geometry.AngularReadouts.SignedCycleCover
open NegativeClosedWalk Finset
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α]

def weight (g : α → α → ℤ) (s : Equiv.Perm α) := ∏ x, g x (s x)

omit [Fintype α] [DecidableEq α] in
private theorem gain_map (g : α → α → ℤ) (f : α → α) (l : List α) (z : α)
    (eq : ∀ i (h : i<l.length), f (l[i]'h)=(l[i+1]?).getD z) :
    gain g l z = (l.map (fun x => g x (f x))).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have head : f x=xs.headD z := by
      have h : f x=xs[0]?.getD z := eq 0 (by simp)
      simpa [List.headD_eq_head?_getD,List.head?_eq_getElem?] using h
    have tail (i) (hi : i<xs.length) := eq (i+1) (by simpa)
    simp [gain,head,ih (fun i hi => by simpa using tail i hi)]

private theorem form_weight (g : α → α → ℤ) (diag : ∀ i, g i i=1) (l : List α) (z : α)
    (nd : l.Nodup) (start : l.headD z=z) : weight g l.formPerm=gain g l z := by
  unfold weight
  rw [←Finset.prod_subset (Finset.subset_univ l.toFinset) (fun i _ hi => by
    rw [List.formPerm_apply_of_notMem (by simpa using hi),diag])]
  rw [List.prod_toFinset _ nd]
  apply (gain_map g l.formPerm l z ?_).symm
  intro i hi
  by_cases hs : i+1<l.length
  · rw [List.formPerm_apply_lt_getElem l nd i hs,List.getElem?_eq_getElem hs]; rfl
  · have last : i+1=l.length := by omega
    rw [List.formPerm_apply_getElem l nd i hi]
    simp only [last,Nat.mod_self,List.getElem?_eq_none (Nat.le_refl _),Option.getD_none]
    cases l with
    | nil => simp at hi
    | cons x xs => exact start

omit [DecidableEq α] in
private theorem disjoint_weight (g : α → α → ℤ) (diag : ∀ i, g i i=1) {s t : Equiv.Perm α}
    (d : Equiv.Perm.Disjoint s t) : weight g (s*t)=weight g s * weight g t := by
  unfold weight
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rcases Equiv.Perm.disjoint_iff_eq_or_eq.mp d x with hs|ht
  · rw [d.commute.eq]
    simp [Equiv.Perm.mul_apply,hs,diag]
  · simp [Equiv.Perm.mul_apply,ht,diag]

theorem negative_iff (g : α → α → ℤ) (diag : ∀ i, g i i=1) :
    (∃ s : Equiv.Perm α, weight g s<0) ↔
    ∃ x : α, Relation.ReflTransGen (Lift g) (x,false) (x,true) := by
  classical
  constructor
  · rintro ⟨s,hs⟩
    let goal := ∃ x : α, Relation.ReflTransGen (Lift g) (x,false) (x,true)
    apply Equiv.Perm.cycle_induction_on (fun s => weight g s<0 → goal) s _ _ _ hs
    · simp [weight,diag]
    · intro q cycle neg
      obtain ⟨x,hx⟩ := cycle.nonempty_support
      let l := q.toList x
      let z := l.headD x
      have start : l.headD z=z := by dsimp [z]; cases l <;> rfl
      have eq : l.formPerm=q := (Equiv.Perm.formPerm_toList q x).trans (cycle.cycleOf_eq (Equiv.Perm.mem_support.mp hx))
      exact ⟨z,(lift_iff g z).mpr ⟨l,start,by rw [←form_weight g diag l z (q.nodup_toList x) start,eq]; exact neg⟩⟩
    · intro a b d _ ha hb neg
      rw [disjoint_weight g diag d] at neg
      by_cases h : weight g a<0
      · exact ha h
      · exact hb (lt_of_not_ge (fun hn => neg.not_ge (mul_nonneg (le_of_not_gt h) hn)))
  · rintro ⟨x,walk⟩
    obtain ⟨l,closed⟩ := (lift_iff g x).mp walk
    obtain ⟨t,y,h,nd⟩ := simple closed
    exact ⟨t.formPerm,by rw [form_weight g diag t y nd h.1]; exact h.2⟩

end D5.S3.Geometry.AngularReadouts.SignedCycleCover
