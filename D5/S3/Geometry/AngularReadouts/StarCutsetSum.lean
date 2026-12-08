/- GID: D5/S3/Geometry/AngularReadouts/StarCutsetSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCutsetSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Condition distinct live vertices on their nine possible residues before width-two elimination. Summation includes every weighted fiber exactly once, and conditioning all remaining vertices always succeeds. -/
import D5.S3.Geometry.AngularReadouts.StarWidthTwoSum

namespace D5.S3.Geometry.AngularReadouts.StarCutsetSum
open StarFactorElimination StarWidthTwoSum MixedStarGaps
set_option autoImplicit false
variable {V R : Type} [DecidableEq V] [CommSemiring R]

/-- Remove the fixed endpoint from the graph and substitute its residue in the table. -/
def fix (v : V) (x : Fin 9) (f : Factor V R) : Factor V R :=
  let l := decide (f.left = some v)
  let r := decide (f.right = some v)
  match l,r with
  | true,true => ⟨none,none,.scalar (f.table.read x x)⟩
  | true,false => ⟨f.right,none,.unary (Vector.ofFn (fun y => f.table.read x y))⟩
  | false,true => ⟨f.left,none,.unary (Vector.ofFn (fun y => f.table.read y x))⟩
  | false,false => f

omit [CommSemiring R] in
private theorem fix_eval (v : V) (x : Fin 9) (f : Factor V R) (c : V → Fin 9) :
    evaluate (fix v x f) c = evaluate f (Function.update c v x) := by
  have read (o : Option V) : value (Function.update c v x) o =
      if o=some v then x else value c o := by
    cases o with
    | none => rfl
    | some u => by_cases h : u=v <;> simp [value,h]
  by_cases l : f.left=some v <;> by_cases r : f.right=some v <;>
    simp [fix,evaluate,read,Table.read,l,r]

private theorem fiber_sum [Fintype V] (vs : List V) (nd : vs.Nodup) (v : V) (mem : v ∈ vs)
    (fs : List (Factor V R)) :
    mass vs fs = ∑ x : Fin 9, mass (vs.erase v) (fs.map (fix v x)) := by
  classical
  unfold mass
  rw [sumOn_erase vs nd v mem (product fs)]
  unfold sumOn
  rw [Finset.sum_comm (f := fun (x : Fin 9) c =>
    if ∀ u ∉ vs.erase v, c u=0 then product (fs.map (fix v x)) c else 0)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases live : ∀ u ∉ vs.erase v, c u=0
  · simp only [ite_eq_left live]
    apply Finset.sum_congr rfl
    intro x _
    simp [product,List.map_map,Function.comp_def,fix_eval]
  · simp [live]

private def collect {A : Type} (f : A → Option R) : List A → Option R
  | [] => some 0
  | a::as => do return (← f a) + (← collect f as)

private theorem collect_iff {A : Type} (f : A → Option R) (target : A → R) (as : List A)
    (sound : ∀ a ∈ as, ∀ s, f a=some s → s=target a) :
    ∀ s, collect f as=some s ↔ s=(as.map target).sum ∧ ∀ a ∈ as, f a=some (target a) := by
  induction as with
  | nil => simp [collect,eq_comm]
  | cons a as ih =>
    have tail := ih (fun u hu => sound u (List.mem_cons_of_mem _ hu))
    intro s
    cases ha : f a with
    | none => simp [collect,ha]
    | some r =>
      have val := sound a (List.mem_cons_self ..) r ha
      subst r
      cases ht : collect f as with
      | none =>
        have bad : ¬ ∀ u ∈ as, f u=some (target u) := fun h =>
          (by simpa [ht] using (tail _).mpr ⟨rfl,h⟩ : False)
        simp [collect,ha,ht,bad]
      | some t =>
        obtain ⟨rfl,h⟩ := (tail t).mp ht
        simp only [List.forall_mem_cons]
        simp [collect,ha,ht,eq_comm]
        exact fun _ => h

def run : List V → List V → List (Factor V R) → Option R
  | [],vs,fs => StarWidthTwoSum.run vs fs
  | v::cut,vs,fs =>
    if v ∈ vs then collect (fun x => run cut (vs.erase v) (fs.map (fix v x))) (List.finRange 9)
    else run cut vs fs

private theorem fin_total (f : Fin 9 → R) : ((List.finRange 9).map f).sum = ∑ x, f x := by
  rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem exact [Fintype V] (cut vs : List V) (nd : vs.Nodup) (fs : List (Factor V R)) (s : R)
    (ok : run cut vs fs=some s) : s=mass vs fs := by
  induction cut generalizing vs fs s with
  | nil => exact StarWidthTwoSum.run_exact vs nd fs s ok
  | cons v cut ih =>
    by_cases mem : v ∈ vs
    · simp only [run,mem,ite_true] at ok
      have sound (x : Fin 9) (r : R) (h : run cut (vs.erase v) (fs.map (fix v x))=some r) :=
        ih (vs.erase v) (nd.erase v) (fs.map (fix v x)) r h
      exact ((collect_iff _ _ _ (fun x _ => sound x) s).mp ok).1.trans
        ((fin_total _).trans (fiber_sum vs nd v mem fs).symm)
    · exact ih vs nd fs s (by simpa [run,mem] using ok)

theorem covers [Fintype V] (cut vs : List V) (nd : vs.Nodup) (cover : ∀ v ∈ vs, v ∈ cut)
    (fs : List (Factor V R)) : run cut vs fs = some (mass vs fs) := by
  induction cut generalizing vs fs with
  | nil =>
    have nil : vs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun v h => by simpa using cover v h)
    subst vs
    rw [run,StarWidthTwoSum.run]
    change some (product fs (fun _ => 0)) = _
    exact congrArg some (StarWidthTwoSum.run_exact [] (by simp) fs _ (by rw [StarWidthTwoSum.run]; rfl))
  | cons v cut ih =>
    by_cases mem : v ∈ vs
    · rw [run,ite_eq_left mem]
      have tail (u : V) (hu : u ∈ vs.erase v) : u ∈ cut := by
        obtain ⟨ne,inside⟩ := nd.mem_erase_iff.mp hu
        exact (List.mem_cons.mp (cover u inside)).resolve_left ne
      let val (x : Fin 9) := mass (vs.erase v) (fs.map (fix v x))
      apply (collect_iff _ val _ (fun x _ r h => exact cut _ (nd.erase v) _ r h) _).mpr
      exact ⟨(fiber_sum vs nd v mem fs).trans (fin_total val).symm,fun x _ => ih _ (nd.erase v) tail _⟩
    · rw [run,ite_eq_right mem]
      exact ih vs nd (fun u hu => (List.mem_cons.mp (cover u hu)).resolve_left (fun eq => mem (eq ▸ hu))) fs

end D5.S3.Geometry.AngularReadouts.StarCutsetSum
