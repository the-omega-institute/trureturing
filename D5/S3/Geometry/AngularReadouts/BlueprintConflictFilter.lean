/- GID: D5/S3/Geometry/AngularReadouts/BlueprintConflictFilter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintConflictFilter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two private selector bits per edge and one signed endpoint bit cancel every violating shared assignment in the mod-three endpoint sum. -/
import D5.S3.Geometry.AngularReadouts.BlueprintWallProgram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.BlueprintConflictFilter
open BlueprintWallProgram
open scoped BigOperators
set_option autoImplicit false

/-- The signed final bit subtracts the shifted endpoint from the unshifted one. -/
def endpoint (h : Fin 3) : ℤ := (if h=0 then 1 else 0) - (if h+1=0 then 1 else 0)

/-- With an active violation, a true selector contributes one, or two if the
    second bit is true. Its weight two makes the three residue masses equal. -/
def addEdge (bad : Bool) (f : Fin 3 → ℤ) (h : Fin 3) : ℤ :=
  ∑ a : Bool, ∑ b : Bool, (if a then 2 else 1) *
    f (h + (if bad && a then (if b then 2 else 1) else 0))

def total : List Bool → Fin 3 → ℤ
  | [] => endpoint
  | v::vs => addEdge v (total vs)

private theorem one_edge : ∀ v h, addEdge v endpoint h =
    (if v then 0 else 6) * endpoint h := by decide

private theorem scale (v : Bool) (c : ℤ) (f : Fin 3 → ℤ) (h : Fin 3) :
    addEdge v (fun i => c*f i) h = c * addEdge v f h := by
  simp only [addEdge, Finset.mul_sum, mul_left_comm]

theorem all_edges (vs : List Bool) (h : Fin 3) :
    total vs h = (if true ∈ vs then 0 else (6:ℤ)^vs.length) * endpoint h := by
  induction vs generalizing h with
  | nil => simp [total]
  | cons v vs ih =>
    change addEdge v (total vs) h = _
    rw [show total vs = _ from funext ih, scale, one_edge]
    cases v <;> by_cases bad : true ∈ vs <;> simp [bad, pow_succ, mul_assoc]

theorem signed_filter (vs : List Bool) :
    total vs 0 = if true ∈ vs then 0 else (6:ℤ)^vs.length := by
  rw [all_edges]
  have e : endpoint 0 = 1 := by decide
  rw [e, mul_one]

/-- Encode one trit by shifting the common sentinel by six per unit. -/
def address (h c : Fin 3) : State := (1+6*(⟨h.val, by omega⟩ : Fin 9), c)

def edgeWord (x y a b : Bool) : Word := tape x y a true ++ tape x y a b

private theorem run_append (u v : Word) (s : State) :
    run (u++v) s = run v (run u s) := List.foldl_append

theorem edge_run (x y a b : Bool) (h c : Fin 3) :
    run (edgeWord x y a b) (address h c) =
      address (h + (if (x && y) && a then (if b then 2 else 1) else 0)) c := by
  simp only [edgeWord, run_append, tape_correct, address, Prod.mk.injEq,
    and_true]
  revert x y a b h
  decide

/-- Enumerate the private bits at each edge and at the final signed endpoint,
    literally executing each word on the original reader alphabet. -/
def rawSum : List (Bool × Bool) → State → ℤ
  | [], s => ∑ finalBit : Bool, (if finalBit then -1 else 1) *
      (if (run (tape finalBit true true true) s).1 = 1 then 1 else 0)
  | (x,y)::es, s => ∑ a : Bool, ∑ b : Bool, (if a then 2 else 1) *
      rawSum es (run (edgeWord x y a b) s)

theorem raw_eq (es : List (Bool × Bool)) (h c : Fin 3) :
    rawSum es (address h c) = total (es.map (fun xy => xy.1 && xy.2)) h := by
  induction es generalizing h with
  | nil =>
    simp only [rawSum, List.map_nil, total, tape_correct, Fintype.sum_bool, address]
    revert h
    decide
  | cons xy es ih =>
    obtain ⟨x,y⟩ := xy
    simp only [rawSum, edge_run, ih, List.map_cons, total, addEdge]

/-- All auxiliary assignments cancel on a conflict. In its absence their total
    mass is six per edge, including the empty edge list. -/
theorem raw_conflict_filter (es : List (Bool × Bool)) (c : Fin 3) :
    rawSum es (address 0 c) =
      if true ∈ es.map (fun xy => xy.1 && xy.2) then 0 else (6:ℤ)^es.length := by
  rw [raw_eq, signed_filter, List.length_map]

end D5.S3.Geometry.AngularReadouts.BlueprintConflictFilter
