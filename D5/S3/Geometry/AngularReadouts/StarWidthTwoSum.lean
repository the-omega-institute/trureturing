/- GID: D5/S3/Geometry/AngularReadouts/StarWidthTwoSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarWidthTwoSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Find eliminable residues on the changing factor graph and certify every returned partition sum. A result of none records a failed width-two elimination. -/
import D5.S3.Geometry.AngularReadouts.StarFactorElimination

namespace D5.S3.Geometry.AngularReadouts.StarWidthTwoSum
open MixedStarGaps StarFactorElimination
set_option autoImplicit false
variable {V R : Type} [DecidableEq V] [CommSemiring R]

private def sites (v : V) (fs : List (Factor V R)) := boundary v (fs.filter (touches v))

/-- Start with a leaf if possible, then try vertices with two remaining neighbors. -/
private def pick (vs : List V) (fs : List (Factor V R)) : Option V :=
  (vs.find? (fun v => ((sites v fs).map (fun p => p.2.isNone)).getD false)).orElse
    (fun _ => vs.find? (fun v => (sites v fs).isSome))

omit [CommSemiring R] in
private theorem pick_mem (vs : List V) (fs : List (Factor V R)) (v : V) (h : pick vs fs = some v) :
    v ∈ vs := by
  unfold pick at h
  cases eq : vs.find? (fun v => ((sites v fs).map (fun p => p.2.isNone)).getD false) with
  | none =>
    simp only [eq,Option.orElse_none] at h
    exact List.mem_of_find?_eq_some h
  | some u =>
    simp only [eq,Option.orElse_some,Option.some.injEq] at h
    exact h ▸ List.mem_of_find?_eq_some eq

/-- outside the list, residues are held at zero; the public entry traverses every leaf. -/
def run (vs : List V) (fs : List (Factor V R)) : Option R :=
  if vs.isEmpty then some (product fs (fun _ => 0)) else
    match _h : pick vs fs with
    | none => none
    | some v =>
      match sites v fs with
      | none => none
      | some (a,b) => run (vs.erase v) (step v fs a b)
termination_by vs.length
decreasing_by
  have mem := pick_mem vs fs v _h
  rw [List.length_erase_of_mem mem]
  have pos := List.length_pos_of_mem mem
  omega

open scoped Classical in
noncomputable def sumOn [Fintype V] (vs : List V) (f : (V → Fin 9) → R) : R :=
  ∑ c : V → Fin 9, if ∀ u ∉ vs, c u=0 then f c else 0

noncomputable abbrev mass [Fintype V] (vs : List V) (fs : List (Factor V R)) : R :=
  sumOn vs (product fs)

private theorem marginal [Fintype V] (v : V) (F : (V → Fin 9) → R) :
    (∑ c, F c) = ∑ c, if c v=0 then ∑ x : Fin 9, F (Function.update c v x) else 0 := by
  classical
  let E := Equiv.funSplitAt v (Fin 9)
  let join (x : Fin 9) (t : {u : V // u≠v} → Fin 9) := E.symm (x,t)
  have read (x t) : join x t v=x := by simp [join,E]
  have upd (x y t) : Function.update (join x t) v y = join y t := by
    funext u
    by_cases h : u=v
    · subst u; simp [read]
    · simp [join,E,Equiv.funSplitAt_symm_apply,h]
  rw [← E.symm.sum_comp F,← E.symm.sum_comp (fun c => if c v=0 then ∑ x, F (Function.update c v x) else 0)]
  simp only [Fintype.sum_prod_type]
  change (∑ x, ∑ t, F (join x t)) = ∑ x, ∑ t, if join x t v=0 then ∑ y, F (Function.update (join x t) v y) else 0
  simp only [read,upd]
  rw [Finset.sum_comm (f := fun (x : Fin 9) t => if x=0 then ∑ y, F (join y t) else 0)]
  simp
  exact Finset.sum_comm

theorem sumOn_erase [Fintype V] (vs : List V) (distinct : vs.Nodup) (v : V) (mem : v ∈ vs)
    (f : (V → Fin 9) → R) : sumOn vs f = sumOn (vs.erase v) (fun c => ∑ x : Fin 9, f (Function.update c v x)) := by
  classical
  unfold sumOn
  rw [marginal v]
  apply Finset.sum_congr rfl
  intro c _
  have absent := (List.Nodup.mem_erase_iff distinct : ∀ {u : V}, u ∈ vs.erase v ↔ u≠v ∧ u∈vs)
  have outside (x : Fin 9) : (∀ u ∉ vs, Function.update c v x u=0) ↔ ∀ u ∉ vs, c u=0 := by
    apply forall_congr'
    intro u
    apply forall_congr'
    intro hu
    have ne : u≠v := fun eq => hu (eq ▸ mem)
    simp [ne]
  have erased : (∀ u ∉ vs.erase v, c u=0) ↔ c v=0 ∧ ∀ u ∉ vs, c u=0 := by
    simp only [absent]
    constructor
    · intro yes
      exact ⟨yes v (by simp),fun u hu => yes u (by simp [hu])⟩
    · rintro ⟨atV,rest⟩ u hu
      by_cases eq : u=v
      · simpa [eq] using atV
      · exact rest u (fun inside => hu ⟨eq,inside⟩)
  by_cases atV : c v=0 <;> by_cases rest : ∀ u ∉ vs, c u=0 <;>
    simp [outside,erased,atV,rest]

private theorem mass_step [Fintype V] (vs : List V) (distinct : vs.Nodup) (v : V) (mem : v ∈ vs)
    (fs : List (Factor V R)) (a b : Option V) (h : sites v fs = some (a,b)) :
    mass vs fs = mass (vs.erase v) (step v fs a b) := by
  exact (sumOn_erase vs distinct v mem (product fs)).trans
    (congrArg (sumOn (vs.erase v)) (funext (fun c => (step_exact v fs a b h c).symm)))

theorem run_exact [Fintype V] (vs : List V) (distinct : vs.Nodup) (fs : List (Factor V R))
    (r : R) (ok : run vs fs = some r) :
    r = mass vs fs := by
  classical
  induction vs using (measure (fun vs : List V => vs.length)).wf.induction generalizing fs with
  | h vs ih =>
    rw [run] at ok
    split at ok
    · rename_i empty
      have nil : vs=[] := by simpa using empty
      subst vs
      have eq : ∀ c : V → Fin 9, (∀ u, c u=0) ↔ c=(fun _ => 0) :=
        fun _ => ⟨funext,fun e u => congrFun e u⟩
      simpa [mass,sumOn,eq] using (Option.some.inj ok).symm
    · split at ok
      · contradiction
      · rename_i v hp
        have mem := pick_mem vs fs v hp
        split at ok
        · contradiction
        · rename_i a b hb
          have size : (vs.erase v).length < vs.length := by
            rw [List.length_erase_of_mem mem]
            have pos := List.length_pos_of_mem mem
            omega
          exact (ih _ size (distinct.erase v) _ ok).trans (mass_step vs distinct v mem fs a b hb).symm

open scoped Classical in
theorem sum_exact [Fintype V] (vs : List V) (distinct : vs.Nodup) (all : ∀ v, v ∈ vs)
    (fs : List (Factor V R)) (r : R) (ok : run vs fs = some r) : r = ∑ c : V → Fin 9, product fs c := by
  simpa [mass,sumOn,all] using run_exact vs distinct fs r ok

end D5.S3.Geometry.AngularReadouts.StarWidthTwoSum
