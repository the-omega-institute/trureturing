/- GID: D5/S3/Geometry/AngularReadouts/FullBoxResidues
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FullBoxResidues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With complete coordinate coverage, any native window polynomial factors through five rational linear sums of the 36 slot weights, indexed by unsigned residues modulo nine. -/
import D5.S3.Geometry.AngularReadouts.FullFramePower

namespace D5.S3.Geometry.AngularReadouts.FullBoxResidues
open BoundedSlotPermanent FreeSlotPolynomial IntervalSlotReader IntervalTape RunCoefficientWitness
open MvPolynomial PrimitiveGateReduction BlueprintRayAddress SlotCompletion
set_option autoImplicit false
open scoped Classical

def orbit (r : Fin 9) : Fin 5 := ⟨min r.val (9-r.val),by have := r.isLt; omega⟩
def gap (s : Name) := orbit (modNine ⟨8*s.val.1.val+s.val.2.val,by have := s.val.1.isLt; have := s.val.2.isLt; omega⟩)
def liftResidue (r : Fin 9) : Gate := ⟨r.val,by have := r.isLt; omega⟩

variable {R : Type} [CommSemiring R]

noncomputable def aggregate (weight : Name → R) (o : Fin 5) :=
  ∑ s : Name, if gap s=o then weight s else 0

private theorem fibers (r : Fin 9) (s : Name) :
    (Finset.univ.filter (fun g : Gate => modNine g=r ∧ name (slot g)=s)).card =
      if gap s=orbit r then 1 else 0 := by
  have table : ∀ (r : Fin 9) (s : Name), (Finset.univ.filter (fun g : Gate =>
    modNine g=r ∧ name (slot g)=s)).card = if gap s=orbit r then 1 else 0 := by
    exact of_decide_eq_true (by decide +kernel)
  exact table r s

theorem row_sum (weight : Name → R) (r : Fin 9) :
    (∑ g : Gate, if modNine g=r then weight (name (slot g)) else 0)=aggregate weight (orbit r) := by
  classical
  rw [←Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ.filter (fun g : Gate => modNine g=r))
    (t:=Finset.univ) (g:=fun g => name (slot g)) (fun _ _ => Finset.mem_univ _) weight]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_const,Finset.filter_filter,fibers]
  split <;> simp_all

noncomputable def windowSum (T : ℕ) (ws : List Window) (weights : Fin 5 → R) :=
  ∑ u : Fin T → Fin 9, if tests (List.ofFn (fun i => liftResidue (u i))) ws then
    ∏ i, weights (orbit (u i)) else 0

theorem group (T : ℕ) (ws : List Window) (weight : Name → R) :
    (∑ a : Fin T → Gate, if tests (List.ofFn a) ws then ∏ i, weight (name (slot (a i))) else 0)=
      windowSum T ws (aggregate weight) := by
  classical
  let test := fun u : Fin T → Fin 9 => tests (List.ofFn (fun i => liftResidue (u i))) ws
  let term := fun a : Fin T → Gate => ∏ i, weight (name (slot (a i)))
  have trace (a : Fin T → Gate) : test (fun i => modNine (a i)) ↔ tests (List.ofFn a) ws := by
    apply UnrestrictedSlotWindows.same_tests
    have law : ∀ r : Fin 9, modNine (liftResidue r)=r := by decide
    simp [List.map_ofFn,Function.comp_def,law]
  have splitRow (u : Fin T → Fin 9) : (∏ i, aggregate weight (orbit (u i)))=
      ∑ a : Fin T → Gate, if (fun i => modNine (a i))=u then term a else 0 := by
    simp_rw [←row_sum]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases eq : (fun i => modNine (a i))=u
    · have all (i) := congrFun eq i
      simp [all,term]
    · obtain ⟨i,miss⟩ : ∃ i, modNine (a i)≠u i := by simpa only [funext_iff,not_forall] using eq
      rw [ite_eq_right eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right miss)
  unfold windowSum
  simp only [splitRow]
  change _=∑ u : Fin T → Fin 9, if test u then (∑ a, if (fun i => modNine (a i))=u then term a else 0) else 0
  have distribute (u : Fin T → Fin 9) : (if test u then (∑ a, if (fun i => modNine (a i))=u then term a else 0) else 0)=
      ∑ a, if test u then (if (fun i => modNine (a i))=u then term a else 0) else 0 := by
    by_cases h : test u <;> simp [h]
  simp only [distribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let res := fun i => modNine (a i)
  have shuffle (u : Fin T → Fin 9) :
      (if test u then (if res=u then term a else 0) else 0)=
      if res=u then (if test res then term a else 0) else 0 := by
    by_cases eq : res=u
    · subst u; simp
    · simp [eq]
  change _ = ∑ u, if test u then (if res=u then term a else 0) else 0
  simp only [shuffle,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact if_congr (trace a).symm rfl rfl

theorem full {v : ℕ} (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (fit : ∀ a : Fin T → Gate, address c (List.ofFn a)≤((B,B,B) : Ray)) :
    BoxCoefficientTickets.polynomial B (3*T) c ws row =
      windowSum T ws (aggregate (fun s => monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))) := by
  rw [frame_sum]
  simp only [fit,true_and]
  simpa only [native] using group T ws (fun s => monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))

end D5.S3.Geometry.AngularReadouts.FullBoxResidues
