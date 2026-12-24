/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Orientation
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Orientation. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Slots

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339.GraphLayout

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [DecidableEq V]
variable {ps : ∀ C : OffComponent s, ComponentPath s C}
variable {w : Sym2 V → ℝ} {k : ℝ}
variable (ht : G.IsTree) (hs : s.IsPath)

abbrev SlotProfiles (ps : ∀ C : OffComponent s, ComponentPath s C) (w : Sym2 V → ℝ)
    (k : ℝ) := ∀ e : Slot ps, CauchyEdge k (w (e.edge ps).val)

def orient (F : SlotProfiles ps w k) {x y : V} (h : G.Adj x y) : CauchyEdge k (w s(x,y)) :=
  let e := (edgeSlots ps ht hs).symm ⟨s(x,y),h⟩
  have he : (e.edge ps).val = s(x,y) := congrArg Subtype.val ((edgeSlots ps ht hs).apply_symm_apply _)
  congrArg w he ▸ if e.src ps = x then F e else (F e).flip

theorem orient_forward (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps)).state t = (F e).state t := by
  unfold orient
  rw [CauchyEdge.cast_state]
  change (if ((edgeSlots ps ht hs).symm ((edgeSlots ps ht hs) e)).src ps = e.src ps
    then F ((edgeSlots ps ht hs).symm ((edgeSlots ps ht hs) e))
    else (F ((edgeSlots ps ht hs).symm ((edgeSlots ps ht hs) e))).flip).state t = _
  rw [Equiv.symm_apply_apply,ite_eq_left rfl]

theorem orient_backward (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps).symm).state t = ((F e).flip).state t := by
  unfold orient
  rw [CauchyEdge.cast_state]
  have hE : (⟨s(e.dst ps,e.src ps),(e.adj ps).symm⟩ : G.edgeSet) = (edgeSlots ps ht hs) e :=
    Subtype.ext (Sym2.eq_swap)
  have he := (congrArg (edgeSlots ps ht hs).symm hE).trans ((edgeSlots ps ht hs).symm_apply_apply e)
  rw [he,ite_eq_right (e.adj ps).ne]

theorem orient_reverse (F : SlotProfiles ps w k) {x y : V} (h : G.Adj x y) (t : ℝ) :
    (orient ht hs F h.symm).state (w s(x,y)-t) =
      ((orient ht hs F h).value t,-(orient ht hs F h).velocity t) := by
  obtain ⟨e,he⟩ : ∃ e : Slot ps, s(e.src ps,e.dst ps) = s(x,y) :=
    ⟨(edgeSlots ps ht hs).symm ⟨s(x,y),h⟩,
      congrArg Subtype.val ((edgeSlots ps ht hs).apply_symm_apply _)⟩
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · subst x
    subst y
    rw [orient_backward]
    change (F e).flip.state (w (e.edge ps).val-t) = _
    rw [CauchyEdge.flip_state]
    exact congrArg (fun z : State => (z.1,-z.2)) (orient_forward ht hs F e t).symm
  · subst x
    subst y
    rw [orient_forward]
    have hF := orient_backward ht hs F e t
    have hw : w s(e.dst ps,e.src ps) = w (e.edge ps).val := congrArg w Sym2.eq_swap
    rw [show (orient ht hs F (e.adj ps).symm).value t = ((F e).flip).value t from congrArg Prod.fst hF,
      show (orient ht hs F (e.adj ps).symm).velocity t = ((F e).flip).velocity t from congrArg Prod.snd hF]
    rw [hw]
    simp [CauchyEdge.state,CauchyEdge.flip]

@[simp] theorem orient_forward_value (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps)).value t = (F e).value t :=
  congrArg Prod.fst (orient_forward ht hs F e t)

@[simp] theorem orient_backward_value (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps).symm).value t = (F e).value (w (e.edge ps).val-t) :=
  congrArg Prod.fst (orient_backward ht hs F e t)

@[simp] theorem orient_forward_velocity (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps)).velocity t = (F e).velocity t :=
  congrArg Prod.snd (orient_forward ht hs F e t)

@[simp] theorem orient_backward_velocity (F : SlotProfiles ps w k) (e : Slot ps) (t : ℝ) :
    (orient ht hs F (e.adj ps).symm).velocity t = -(F e).velocity (w (e.edge ps).val-t) :=
  congrArg Prod.snd (orient_backward ht hs F e t)

theorem orient_starts (F : SlotProfiles ps w k) (U : V → ℝ)
    (hF : ∀ e : Slot ps, (F e).value 0 = U (e.src ps) ∧
      (F e).value (w (e.edge ps).val) = U (e.dst ps))
    {x y : V} (h : G.Adj x y) : (orient ht hs F h).value 0 = U x := by
  obtain ⟨e,he⟩ : ∃ e : Slot ps, s(e.src ps,e.dst ps) = s(x,y) :=
    ⟨(edgeSlots ps ht hs).symm ⟨s(x,y),h⟩,
      congrArg Subtype.val ((edgeSlots ps ht hs).apply_symm_apply _)⟩
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · subst x
    subst y
    exact (orient_forward_value ht hs F e 0).trans (hF e).1
  · subst x
    subst y
    rw [orient_backward_value,sub_zero]
    exact (hF e).2

end Pineda42339.GraphLayout
