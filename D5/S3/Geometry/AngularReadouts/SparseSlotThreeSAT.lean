/- GID: D5/S3/Geometry/AngularReadouts/SparseSlotThreeSAT
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseSlotThreeSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary-depth sparse slot feasibility compiles into native Boolean clauses of width at most three with a linear clause bound in the listed pins and windows. -/
import D5.S3.Geometry.AngularReadouts.SparseSlotOrientations
import Std.Sat.CNF.Sat

namespace D5.S3.Geometry.AngularReadouts.SparseSlotThreeSAT
open SparseSlotOrientations EndpointElimination PartialSlotFeasibility IntervalTape
open Std.Sat
set_option autoImplicit false

structure Link where
  src : ℕ
  dst : ℕ
  allowed : Fin 9 → Bool

private def links {n : ℕ} (ps : Pins n) (ws : List Window) : List Link :=
  (windowEquations n ws).map (fun e => ⟨e.src,e.dst,fun d => decide (d=e.diff)⟩) ++
    ps.entries.map (fun x => ⟨x.1.val,x.1.val+1,fun d => decide (d=delta x.2 ∨ d= -delta x.2)⟩)

private theorem link_models {n : ℕ} (ps : Pins n) (ws : List Window) :
    feasible ps.lookup ws ↔ ∃ p : Labels, ∀ e ∈ links ps ws, e.allowed (p e.dst-p e.src)=true := by
  rw [sparse_paths]
  apply exists_congr
  intro p
  simp only [links,List.forall_mem_append,List.forall_mem_map,decide_eq_true_eq]
  rfl

/-- An endpoint number and a local finite label name each Boolean variable. -/
inductive Var
  | value (endpoint : ℕ) (r : Fin 9)
  | tail (endpoint mark : ℕ)
  deriving DecidableEq, Repr

private abbrev Clause := CNF.Clause Var
private abbrev lit := CNF.Clause.ofLiterals (α := Var)

private def ladder (j : ℕ) : List Clause :=
  lit [(.tail j 0,true)] :: lit [(.tail j 9,false)] ::
    (List.finRange 9).map fun i => lit [(.tail j i.val,false),(.value j i,true),(.tail j (i.val+1),true)]

private def pairs := (List.finRange 9).product (List.finRange 9)
private def bad (e : Link) := pairs.filter fun (a,b) => !(e.allowed (b-a))
private def forbid (e : Link) (ab : Fin 9 × Fin 9) : Clause :=
  lit [(.value e.src ab.1,false),(.value e.dst ab.2,false)]
private def clauses (e : Link) := ladder e.src ++ ladder e.dst ++ (bad e).map (forbid e)

def formula {n : ℕ} (ps : Pins n) (ws : List Window) : CNF Var :=
  ⟨((links ps ws).flatMap clauses).toArray⟩

private theorem ladder_iff (v : Var → Bool) (j : ℕ) :
    (∀ c ∈ ladder j, c.eval v=true) ↔ v (.tail j 0)=true ∧ v (.tail j 9)=false ∧
      ∀ i : Fin 9, v (.tail j i.val)=false ∨ v (.value j i)=true ∨ v (.tail j (i.val+1))=true := by
  simp only [ladder,List.forall_mem_cons,List.forall_mem_map,lit,CNF.Clause.eval,
    CNF.Clause.literals_ofLiterals,List.any_cons,List.any_nil]
  simp

private def positive (v : Var → Bool) (j : ℕ) :=
  ((List.finRange 9).find? fun i => v (.value j i)).getD 0

private theorem choose_value (v : Var → Bool) (j : ℕ) (ok : ∀ c ∈ ladder j, c.eval v=true) :
    v (.value j (positive v j))=true := by
  obtain ⟨start,stop,advance⟩ := (ladder_iff ..).mp ok
  cases f : (List.finRange 9).find? (fun i => v (.value j i)) with
  | some i => simpa [positive,f] using List.find?_some f
  | none =>
    have no := List.find?_eq_none.mp f
    have active (k : ℕ) (bound : k≤9) : v (.tail j k)=true := by
      induction k with
      | zero => exact start
      | succ k ih =>
        let i : Fin 9 := ⟨k,by omega⟩
        have off := no i (List.mem_finRange i)
        have before := ih (by omega)
        simpa [i,before,off] using advance i
    exact False.elim (by simpa [stop] using active 9 le_rfl)

private def valuation (p : Labels) : Var → Bool
  | .value j a => decide (p j=a)
  | .tail j k => decide (k≤(p j).val)

private theorem set_ladder (p : Labels) (j : ℕ) : ∀ c ∈ ladder j, c.eval (valuation p)=true := by
  apply (ladder_iff ..).mpr
  simp [valuation]
  intro i
  by_cases less : (p j).val < i.val
  · exact Or.inl less
  · by_cases eq : p j=i
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (by have diff : (p j).val≠i.val := fun h => eq (Fin.ext h); omega))

private theorem local_sound (v : Var → Bool) (e : Link) (valid : ∀ c ∈ clauses e, c.eval v=true) :
    e.allowed (positive v e.dst-positive v e.src)=true := by
  have all := (List.forall_mem_append.mp valid)
  obtain ⟨src,dst⟩ := List.forall_mem_append.mp all.1
  have a := choose_value v e.src src
  have b := choose_value v e.dst dst
  by_contra! wrong
  have mem : (positive v e.src,positive v e.dst) ∈ bad e := by simp [bad,pairs,wrong]
  have h := all.2 _ (List.mem_map_of_mem mem)
  simp [forbid,lit,CNF.Clause.eval,a,b] at h

private theorem local_complete (p : Labels) (e : Link) (ok : e.allowed (p e.dst-p e.src)=true) :
    ∀ c ∈ clauses e, c.eval (valuation p)=true := by
  simp only [clauses,List.forall_mem_append,List.forall_mem_map]
  refine ⟨⟨set_ladder p e.src,set_ladder p e.dst⟩,?_⟩
  rintro ⟨a,b⟩ hab
  have no := (List.mem_filter.mp hab).2
  simp only [Bool.not_eq_true'] at no
  by_cases eq : p e.src=a <;> by_cases eq' : p e.dst=b <;>
    simp_all [forbid,lit,CNF.Clause.eval,valuation]

private theorem sat_iff {n : ℕ} (ps : Pins n) (ws : List Window) (v : Var → Bool) :
    (formula ps ws).Sat v ↔ ∀ e ∈ links ps ws, ∀ c ∈ clauses e, c.eval v=true := by
  simp [formula,CNF.Sat,CNF.eval]

theorem reduction {n : ℕ} (ps : Pins n) (ws : List Window) :
    feasible ps.lookup ws ↔ ∃ v, (formula ps ws).Sat v := by
  rw [link_models]
  constructor
  · rintro ⟨p,ok⟩
    exact ⟨valuation p,(sat_iff ..).mpr fun e he => local_complete _ _ (ok e he)⟩
  · rintro ⟨v,ok⟩
    exact ⟨positive v,fun e he => local_sound _ _ ((sat_iff ..).mp ok e he)⟩

private theorem local_bound (e : Link) : (clauses e).length≤103 := by
  have le := List.length_filter_le (fun (ab : Fin 9 × Fin 9) => !(e.allowed (ab.2-ab.1))) pairs
  have count : pairs.length=81 := by decide
  simp [clauses,ladder,bad]
  omega

theorem clause_bound {n : ℕ} (ps : Pins n) (ws : List Window) :
    (formula ps ws).clauses.size≤103*(ws.length+ps.entries.length) := by
  have bound (es : List Link) : (es.flatMap clauses).length≤103*es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have le := local_bound e
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa [formula,links,windowEquations,equations] using bound (links ps ws)

theorem width_three {n : ℕ} (ps : Pins n) (ws : List Window) :
    ∀ c ∈ (formula ps ws).clauses, c.size≤3 := by
  have sz (xs : List (Var × Bool)) : (lit xs).size=xs.length := by rw [← CNF.Clause.length_literals,CNF.Clause.literals_ofLiterals]
  have sizes (j : ℕ) : ∀ c ∈ ladder j, c.size≤3 := by simp [ladder,sz]
  simp only [formula,List.mem_toArray,List.forall_mem_flatMap,clauses,List.forall_mem_append,
    List.forall_mem_map]
  exact fun e _ => ⟨⟨sizes _,sizes _⟩,fun ab _ => by simp [forbid,sz]⟩

end D5.S3.Geometry.AngularReadouts.SparseSlotThreeSAT
