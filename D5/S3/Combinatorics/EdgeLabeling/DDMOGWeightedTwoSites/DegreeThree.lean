/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/DegreeThree
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/DegreeThree.claim; result=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/DegreeThree.result; claim=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/DegreeThree.claim
   digest: Integer elimination for the six-active degree-three two-site obstruction. -/

import D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Ring

/-! Two balanced triples prescribe six internal weights and six vertex labels.
For each degree-three representative the weight equations are homogeneous integer
linear forms. Elimination forces one of eight labels to vanish or two to coincide. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.DegreeThree

open AceskaLortRippergerSparsest14
open scoped BigOperators

/-- Coordinates are the two smaller labels in each triple, followed by the two site labels. -/
private structure Row where
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq

private def Row.zero : Row := ⟨0, 0, 0, 0, 0, 0⟩

private def Row.coeff (u : Row) : Fin 6 → ℤ := ![u.p, u.q, u.r, u.t, u.a, u.b]

private def Row.eval (u x : Row) : ℤ :=
  u.p * x.p + u.q * x.q + u.r * x.r + u.t * x.t + u.a * x.a + u.b * x.b

private def Row.add (u v : Row) : Row :=
  ⟨u.p + v.p, u.q + v.q, u.r + v.r, u.t + v.t, u.a + v.a, u.b + v.b⟩

private def Row.sub (u v : Row) : Row :=
  ⟨u.p - v.p, u.q - v.q, u.r - v.r, u.t - v.t, u.a - v.a, u.b - v.b⟩

private def Row.scale (k : ℤ) (u : Row) : Row :=
  ⟨k * u.p, k * u.q, k * u.r, k * u.t, k * u.a, k * u.b⟩

@[simp] private theorem Row.eval_zero (x : Row) : zero.eval x = 0 := by simp [zero, eval]

@[simp] private theorem Row.eval_add (u v x : Row) :
    (u.add v).eval x = u.eval x + v.eval x := by simp only [add, eval]; ring

@[simp] private theorem Row.eval_sub (u v x : Row) :
    (u.sub v).eval x = u.eval x - v.eval x := by simp only [sub, eval]; ring

@[simp] private theorem Row.eval_scale (k : ℤ) (u x : Row) :
    (scale k u).eval x = k * u.eval x := by simp only [scale, eval]; ring

private def eliminate (j : Fin 6) (pivot u : Row) : Row :=
  if u.coeff j = 0 then u else
    (u.scale (pivot.coeff j)).sub (pivot.scale (u.coeff j))

private def pivots : List (Fin 6) → List Row → List (Fin 6 × Row)
  | [], _ => []
  | j :: js, rows =>
    match rows.find? (fun h => h.coeff j != 0) with
    | none => pivots js rows
    | some h => (j, h) :: pivots js ((rows.erase h).map (eliminate j h))

private def reduce (steps : List (Fin 6 × Row)) (u : Row) : Row :=
  steps.foldl (fun v (j, h) => eliminate j h v) u

private theorem pivots_valid (x : Row) (columns : List (Fin 6)) (rows : List Row)
    (hrows : ∀ row ∈ rows, row.eval x = 0) :
    ∀ step ∈ pivots columns rows, step.2.coeff step.1 ≠ 0 ∧ step.2.eval x = 0 := by
  induction columns generalizing rows with
  | nil => simp [pivots]
  | cons j js ih =>
    simp only [pivots]
    split
    · exact ih rows hrows
    · rename_i pivot hp
      have hz := hrows pivot (List.mem_of_find?_eq_some hp)
      have hj : pivot.coeff j ≠ 0 := by
        have := List.find?_some hp
        simpa using this
      intro step hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hj, hz⟩
      · refine ih _ ?_ step hs
        intro row hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        have h := hrows u (List.mem_of_mem_erase hu)
        simp [eliminate, h, hz, apply_ite (fun v : Row => v.eval x)]

private theorem eval_eq_zero_of_reduce_eq_zero (x : Row) (steps : List (Fin 6 × Row))
    (hsteps : ∀ step ∈ steps, step.2.coeff step.1 ≠ 0 ∧ step.2.eval x = 0)
    (u : Row) (hu : reduce steps u = Row.zero) : u.eval x = 0 := by
  induction steps generalizing u with
  | nil => simpa [reduce] using congrArg (fun v : Row => v.eval x) hu
  | cons step steps ih =>
    obtain ⟨hj, hz⟩ := hsteps step (by simp)
    have h := ih (fun s hs => hsteps s (by simp [hs])) (eliminate step.1 step.2 u) hu
    by_cases huj : u.coeff step.1 = 0
    · simpa [eliminate, huj] using h
    · simp [eliminate, huj, hz] at h
      exact h.resolve_left hj

/-- The first six forms are vertex labels and the last two are site labels. -/
private def labelForm : Fin 8 → Row :=
  ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩]

private def highForm (i : Fin 6) : Row := labelForm (i.castAdd 2)

private def weightForm (negative : Bool) : Fin 6 → Row :=
  let a := labelForm 6
  let b := (labelForm 7).scale (if negative then -1 else 1)
  ![a, a, a.scale (-1), b, b, b.scale (-1)]

private def forbiddenForms : List Row :=
  let indices := List.finRange 8
  indices.map labelForm ++ indices.flatMap fun i =>
    (indices.filter (i < ·)).map fun j => (labelForm i).sub (labelForm j)

private theorem eval_ne_zero_of_mem_forbidden (x : Row)
    (hn : ∀ i, (labelForm i).eval x ≠ 0)
    (hi : Function.Injective (fun i => (labelForm i).eval x))
    {u : Row} (hu : u ∈ forbiddenForms) : u.eval x ≠ 0 := by
  simp only [forbiddenForms, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq] at hu
  rcases hu with ⟨i, _, rfl⟩ | ⟨i, _, j, ⟨_, hlt⟩, rfl⟩
  · exact hn i
  · simpa only [Row.eval_sub, sub_ne_zero] using fun h => hlt.ne (hi h)

private def excludes (rows : List Row) : Bool :=
  let steps := pivots (List.finRange 6) rows
  forbiddenForms.any fun u => decide (reduce steps u = Row.zero)

private theorem excludes_sound (rows : List Row) (x : Row) (hcheck : excludes rows = true)
    (hrows : ∀ row ∈ rows, row.eval x = 0)
    (hn : ∀ i, (labelForm i).eval x ≠ 0)
    (hi : Function.Injective (fun i => (labelForm i).eval x)) : False := by
  obtain ⟨u, hu, hz⟩ := List.any_eq_true.mp hcheck
  exact eval_ne_zero_of_mem_forbidden x hn hi hu
    (eval_eq_zero_of_reduce_eq_zero x _ (pivots_valid x _ rows hrows) u (of_decide_eq_true hz))

abbrev Arcs := List (Fin 6 × Fin 6)

/-- The seven path-length choices, followed by two directed triangles joined by one arc.
Vertices 0 and 1 have outdegree two and indegree two, respectively. -/
def representative : Fin 8 → Arcs :=
  ![[(0, 1), (0, 2), (2, 1), (1, 3), (3, 4), (4, 5), (5, 0)],
    [(0, 1), (0, 2), (2, 3), (3, 1), (1, 4), (4, 5), (5, 0)],
    [(0, 1), (0, 2), (2, 3), (3, 4), (4, 1), (1, 5), (5, 0)],
    [(0, 2), (2, 1), (0, 3), (3, 1), (1, 4), (4, 5), (5, 0)],
    [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (1, 5), (5, 0)],
    [(0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 1), (1, 0)],
    [(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (1, 0)],
    [(0, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 1), (0, 1)]]

private def rowSum (f : Fin 6 → Row) : Row :=
  ((List.finRange 6).map f).foldr Row.add Row.zero

private theorem eval_rowSum (f : Fin 6 → Row) (x : Row) :
    (rowSum f).eval x = ∑ i, (f i).eval x := by
  simp [rowSum, List.finRange_succ, Fin.sum_univ_succ]

private def system (arcs : Arcs) (pos : Fin 6 → Fin 6) (negative : Bool) : List Row :=
  (List.finRange 6).map fun i =>
    let incoming := rowSum fun j => if (pos j, pos i) ∈ arcs then highForm j else Row.zero
    let outgoing := rowSum fun j => if (pos i, pos j) ∈ arcs then highForm j else Row.zero
    (incoming.sub outgoing).sub (weightForm negative i)

private def listPlacement (p : List (Fin 6)) (i : Fin 6) : Fin 6 := p[i.val]?.getD 0

private def placements : List (List (Fin 6)) :=
  (List.finRange 6).permutations.filter fun p =>
    listPlacement p 0 < listPlacement p 1 && listPlacement p 3 < listPlacement p 4

private theorem listPlacement_ofFn (pos : Fin 6 → Fin 6) :
    listPlacement (List.ofFn pos) = pos := by
  funext i
  simp only [listPlacement, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem ofFn_mem_placements (pos : Fin 6 ≃ Fin 6)
    (h01 : pos 0 < pos 1) (h34 : pos 3 < pos 4) : List.ofFn pos ∈ placements := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_permutations.mpr ?_, ?_⟩
  · rw [List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm pos
  · change (decide (listPlacement (List.ofFn pos) 0 < listPlacement (List.ofFn pos) 1) &&
        decide (listPlacement (List.ofFn pos) 3 < listPlacement (List.ofFn pos) 4)) = true
    simp only [listPlacement_ofFn, h01, h34, decide_true, Bool.and_self]

private def checkRepresentative (arcs : Arcs) : Bool :=
  placements.all fun p =>
    excludes (system arcs (listPlacement p) false) &&
    excludes (system arcs (listPlacement p) true)

private theorem pivots_none (j : Fin 6) (js : List (Fin 6)) (rows : List Row)
    (steps : List (Fin 6 × Row)) (h : rows.find? (fun u => u.coeff j != 0) = none)
    (ht : pivots js rows = steps) : pivots (j :: js) rows = steps := by
  simpa only [pivots, h] using ht

private theorem pivots_some (j : Fin 6) (js : List (Fin 6)) (rows : List Row)
    (pivot : Row) (next : List Row) (steps : List (Fin 6 × Row))
    (h : rows.find? (fun u => u.coeff j != 0) = some pivot)
    (hn : (rows.erase pivot).map (eliminate j pivot) = next)
    (ht : pivots js next = steps) : pivots (j :: js) rows = (j, pivot) :: steps := by
  simp only [pivots, h, hn, ht]

private def checkSteps (steps : List (Fin 6 × Row)) : Bool :=
  forbiddenForms.any fun u => decide (reduce steps u = Row.zero)

private theorem excludes_of_evaluations (rows normalized : List Row) (steps : List (Fin 6 × Row))
    (hr : rows = normalized) (hs : pivots (List.finRange 6) normalized = steps)
    (hc : checkSteps steps = true) : excludes rows = true := by
  simp only [excludes, hr, hs]
  exact hc

private def checkPlacement (arcs : Arcs) (p : List (Fin 6)) : Bool :=
  excludes (system arcs (listPlacement p) false) &&
  excludes (system arcs (listPlacement p) true)

private theorem checked_cons (arcs : Arcs) (p : List (Fin 6)) (ps : List (List (Fin 6)))
    (hf : excludes (system arcs (listPlacement p) false) = true)
    (ht : excludes (system arcs (listPlacement p) true) = true)
    (hps : ps.all (checkPlacement arcs) = true) : (p :: ps).all (checkPlacement arcs) = true := by
  simp only [List.all_cons, checkPlacement, hf, ht, hps, Bool.and_self]

open Lean in
private def quoteRow (r : Row) : Expr :=
  mkAppN (mkConst ``Row.mk) (#[r.p, r.q, r.r, r.t, r.a, r.b].map toExpr)

open Lean in
private instance : ToExpr Row := ⟨quoteRow, mkConst ``Row⟩

open Lean in
private def reflectedRefl {α : Type} [ToExpr α] (x : α) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr α) (toExpr x)

-- The literal rows and pivots are computed during elaboration. Each equality
-- is checked by kernel conversion on a single elimination step.
open Lean in
private def reflectPivots (columns : List (Fin 6)) (rows : List Row) :
    List (Fin 6 × Row) × Expr :=
  match columns with
  | [] => ([], reflectedRefl ([] : List (Fin 6 × Row)))
  | j :: js =>
    match rows.find? (fun u => u.coeff j != 0) with
    | none =>
      let (steps, proof) := reflectPivots js rows
      (steps, mkAppN (mkConst ``pivots_none)
        #[toExpr j, toExpr js, toExpr rows, toExpr steps, reflectedRefl (none : Option Row), proof])
    | some pivot =>
      let next := (rows.erase pivot).map (eliminate j pivot)
      let (steps, proof) := reflectPivots js next
      ((j, pivot) :: steps, mkAppN (mkConst ``pivots_some)
        #[toExpr j, toExpr js, toExpr rows, toExpr pivot, toExpr next, toExpr steps,
          reflectedRefl (some pivot), reflectedRefl next, proof])

open Lean in
private def reflectSystem (i : Fin 8) (p : List (Fin 6)) (negative : Bool) : Expr :=
  let rows := system (representative i) (listPlacement p) negative
  let (steps, proof) := reflectPivots (List.finRange 6) rows
  let arcs := mkApp (mkConst ``representative) (toExpr i)
  let pos := mkApp (mkConst ``listPlacement) (toExpr p)
  mkAppN (mkConst ``excludes_of_evaluations)
    #[mkApp3 (mkConst ``system) arcs pos (toExpr negative), toExpr rows, toExpr steps,
      reflectedRefl rows, proof, reflectedRefl true]

open Lean in
private def reflectPlacements (i : Fin 8) (ps : List (List (Fin 6))) : Expr :=
  match ps with
  | [] => reflectedRefl true
  | p :: ps =>
    mkAppN (mkConst ``checked_cons)
      #[mkApp (mkConst ``representative) (toExpr i), toExpr p, toExpr ps,
        reflectSystem i p false, reflectSystem i p true, reflectPlacements i ps]

-- The structurally recursive enumeration can reduce in the kernel.
private def kernelPlacements : List (List (Fin 6)) :=
  (List.finRange 6).permutations'.filter fun p =>
    listPlacement p 0 < listPlacement p 1 && listPlacement p 3 < listPlacement p 4

private theorem placements_perm : List.Perm placements kernelPlacements :=
  (List.permutations_perm_permutations' _).filter _

private theorem checked_append (arcs : Arcs) (ps qs : List (List (Fin 6)))
    (hp : ps.all (checkPlacement arcs) = true) (hq : qs.all (checkPlacement arcs) = true) :
    (ps ++ qs).all (checkPlacement arcs) = true := by
  simp only [List.all_append, hp, hq, Bool.and_self]

open Lean Meta in
private def reflectPlacementShards (i : Fin 8) : ℕ → List (List (Fin 6)) → MetaM Expr
  | _, [] => return reflectedRefl true
  | 0, _ :: _ => throwError "insufficient placement shards"
  | n + 1, ps@(_ :: _) => do
    let (shard, rest) := ps.splitAt 15
    let arcs := mkApp (mkConst ``representative) (toExpr i)
    let check := mkApp (mkConst ``checkPlacement) arcs
    let all := mkApp3 (mkConst ``List.all [0]) (toTypeExpr (List (Fin 6))) (toExpr shard) check
    let name ← mkAuxLemma [] (← mkEq all (toExpr true)) (reflectPlacements i shard)
    let tail ← reflectPlacementShards i n rest
    return mkAppN (mkConst ``checked_append) #[arcs, toExpr shard, toExpr rest, mkConst name, tail]

open Lean Elab Tactic Meta in
local elab "check_placements" i:num : tactic => do
  let index : Fin 8 := Fin.ofNat 8 i.getNat
  let goal ← getMainGoal
  let ps := kernelPlacements
  let proof ← withOptions (Elab.async.set · false) <|
    reflectPlacementShards index ps.length ps
  goal.assign (mkExpectedPropHint proof (← goal.getType))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_representative (i : Fin 8) :
    checkRepresentative (representative i) = true := by
  change placements.all (checkPlacement (representative i)) = true
  rw [placements_perm.all_eq]
  fin_cases i
  · check_placements 0
  · check_placements 1
  · check_placements 2
  · check_placements 3
  · check_placements 4
  · check_placements 5
  · check_placements 6
  · check_placements 7

private theorem checked_system (i : Fin 8) (pos : Fin 6 ≃ Fin 6)
    (h01 : pos 0 < pos 1) (h34 : pos 3 < pos 4) (negative : Bool) :
    excludes (system (representative i) pos negative) = true := by
  have h := List.all_eq_true.mp (checked_representative i) _
    (ofFn_mem_placements pos h01 h34)
  rw [listPlacement_ofFn, Bool.and_eq_true] at h
  cases negative
  · exact h.1
  · exact h.2


/-- In each triple the third label is the sum of the first two. -/
def BalancedTriples (label : Fin 6 → ℤ) : Prop :=
  label 2 = label 0 + label 1 ∧ label 5 = label 3 + label 4

/-- The singleton sign in each triple opposes the repeated sign.
The signed site values `a` and `b` need not be positive. -/
def tripleWeights (a b : ℤ) : Fin 6 → ℤ := ![a, a, -a, b, b, -b]

private theorem sort_placement (pos : Fin 6 ≃ Fin 6) (label w : Fin 6 → ℤ) (a b : ℤ)
    (hlabel : BalancedTriples (label ∘ pos))
    (hw : ∀ j, w (pos j) = tripleWeights a b j) :
    ∃ pos' : Fin 6 ≃ Fin 6, pos' 0 < pos' 1 ∧ pos' 3 < pos' 4 ∧
      BalancedTriples (label ∘ pos') ∧ ∀ j, w (pos' j) = tripleWeights a b j := by
  have h01 : ∃ pos' : Fin 6 ≃ Fin 6, pos' 0 < pos' 1 ∧
      BalancedTriples (label ∘ pos') ∧ ∀ j, w (pos' j) = tripleWeights a b j := by
    by_cases h : pos 0 < pos 1
    · exact ⟨pos, h, hlabel, hw⟩
    · have hlt := lt_of_le_of_ne (le_of_not_gt h)
        (pos.injective.ne (show (1 : Fin 6) ≠ 0 by decide))
      refine ⟨(Equiv.swap 0 1).trans pos, by simpa using hlt, ?_, ?_⟩
      · simpa [BalancedTriples, Equiv.swap_apply_def, add_comm] using hlabel
      · intro j
        have hs : tripleWeights a b (Equiv.swap 0 1 j) = tripleWeights a b j := by
          fin_cases j <;> rfl
        exact (hw _).trans hs
  obtain ⟨pos, h01, hlabel, hw⟩ := h01
  by_cases h : pos 3 < pos 4
  · exact ⟨pos, h01, h, hlabel, hw⟩
  · have hlt := lt_of_le_of_ne (le_of_not_gt h)
      (pos.injective.ne (show (4 : Fin 6) ≠ 3 by decide))
    refine ⟨(Equiv.swap 3 4).trans pos, ?_, by simpa using hlt, ?_, ?_⟩
    · simpa [Equiv.swap_apply_def] using h01
    · simpa [BalancedTriples, Equiv.swap_apply_def, add_comm] using hlabel
    · intro j
      have hs : tripleWeights a b (Equiv.swap 3 4 j) = tripleWeights a b j := by
        fin_cases j <;> rfl
      exact (hw _).trans hs

private def reverseVertex : Fin 8 → Fin 6 → Fin 6 :=
  ![![1, 0, 2, 5, 4, 3], ![1, 0, 3, 2, 5, 4], ![1, 0, 4, 3, 2, 5],
    ![1, 0, 2, 3, 5, 4], ![1, 0, 2, 4, 3, 5], ![1, 0, 2, 5, 4, 3],
    ![1, 0, 3, 2, 5, 4], ![1, 0, 5, 4, 3, 2]]

private theorem reverseVertex_involutive (i : Fin 8) :
    Function.Involutive (reverseVertex i) := by
  intro u
  fin_cases i <;> fin_cases u <;> rfl

private def reverseEquiv (i : Fin 8) : Fin 6 ≃ Fin 6 where
  toFun := reverseVertex i
  invFun := reverseVertex i
  left_inv := reverseVertex_involutive i
  right_inv := reverseVertex_involutive i

private theorem reverse_mem (i : Fin 8) (u v : Fin 6) :
    (reverseEquiv i u, reverseEquiv i v) ∈ representative i ↔ (v, u) ∈ representative i := by
  fin_cases i <;> fin_cases u <;> fin_cases v <;> decide +kernel

/-- The represented graph is on six selected vertices. All their incident arcs
are internal to the selected set. -/
def Represents {V : Type*} (D : Digraph V) (e : Fin 6 ↪ V) (i : Fin 8) : Prop :=
  (∀ u v, D.Adj (e u) (e v) ↔ (u, v) ∈ representative i) ∧
  ∀ y ∉ Set.range e, ∀ u, ¬ D.Adj y (e u) ∧ ¬ D.Adj (e u) y

/-! After naming the two exceptional vertices 0 and 1, the successors of 0
determine which two entries to remove from the incoming-degree multiset.
Permuting the five remaining targets assigns one outgoing arc to each other
vertex. The asymmetry filter rules out loops and opposite arcs. -/

private def arcIndex (arc : Fin 6 × Fin 6) : ℕ := 6 * arc.1.val + arc.2.val

private theorem arcIndex_injective : Function.Injective arcIndex := by
  rintro ⟨u, v⟩ ⟨x, y⟩ h
  change 6 * u.val + v.val = 6 * x.val + y.val at h
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change u.val = x.val; omega
  · change v.val = y.val; omega

private def arcMask : Arcs → ℕ
  | [] => 0
  | arc :: arcs => 2 ^ arcIndex arc ||| arcMask arcs

private theorem testBit_arcMask (arcs : Arcs) (arc : Fin 6 × Fin 6) :
    (arcMask arcs).testBit (arcIndex arc) = true ↔ arc ∈ arcs := by
  induction arcs with
  | nil => simp [arcMask]
  | cons e es ih =>
    simp [arcMask, Nat.testBit_two_pow, arcIndex_injective.eq_iff, eq_comm (a := e), ih]

private def permuteArcs (p : Fin 6 → Fin 6) (arcs : Arcs) : Arcs :=
  arcs.map fun (u, v) => (p u, p v)

private def ordinaryPlacements : List (List (Fin 6)) :=
  ([2, 3, 4, 5] : List (Fin 6)).permutations'.map fun p => 0 :: 1 :: p

private theorem injective_of_mem_ordinaryPlacements (p : List (Fin 6))
    (hp : p ∈ ordinaryPlacements) : Function.Injective (listPlacement p) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  let hperm : List.Perm (0 :: 1 :: q) (List.finRange 6) :=
    (List.mem_permutations'.mp hq).cons 1 |>.cons 0
  have hlen := hperm.length_eq
  have hnodup := hperm.nodup_iff.mpr (List.nodup_finRange 6)
  intro i j hij
  have hi : i.val < (0 :: 1 :: q).length := by rw [hlen, List.length_finRange]; exact i.isLt
  have hj : j.val < (0 :: 1 :: q).length := by rw [hlen, List.length_finRange]; exact j.isLt
  apply Fin.ext
  have heq : (0 :: 1 :: q : List (Fin 6)).get ⟨i.val, hi⟩ =
      (0 :: 1 :: q : List (Fin 6)).get ⟨j.val, hj⟩ := by
    simpa only [listPlacement, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some, List.get_eq_getElem] using hij
  exact congrArg (fun k : Fin (0 :: 1 :: q).length => k.val)
    (List.nodup_iff_injective_get.mp hnodup heq)

private def graphRepresentatives : List ((Fin 8 × List (Fin 6)) × ℕ) :=
  (List.finRange 8).flatMap fun i => ordinaryPlacements.map fun p =>
    ((i, p), arcMask (permuteArcs (listPlacement p) (representative i)))

private def outgoingArcs (a b : Fin 6) (targets : List (Fin 6)) : Arcs :=
  (0, a) :: (0, b) :: ([1, 2, 3, 4, 5] : List (Fin 6)).zip targets

private def incomingTargets : List (Fin 6) := [0, 1, 1, 2, 3, 4, 5]

private def orientedCandidates (a b : Fin 6) : List Arcs :=
  (((incomingTargets.erase a).erase b).permutations'.map (outgoingArcs a b)).filter
    fun arcs => arcs.all fun (u, v) => !(arcs.contains (v, u))

private def checkGraphs (a : Fin 6) : Bool :=
  (List.finRange 6).all fun b =>
    if a ≠ 0 ∧ a < b then
      (orientedCandidates a b).all fun arcs =>
        graphRepresentatives.any fun rep => rep.2 == arcMask arcs
    else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_graphs (a : Fin 6) : checkGraphs a = true := by
  fin_cases a <;> decide +kernel

private theorem exists_graph_rep_of_mem (a b : Fin 6) (ha : a ≠ 0) (hab : a < b)
    (arcs : Arcs) (harcs : arcs ∈ orientedCandidates a b) :
    ∃ (i : Fin 8) (p : Fin 6 ≃ Fin 6), ∀ u v,
      (p u, p v) ∈ arcs ↔ (u, v) ∈ representative i := by
  have hb := List.all_eq_true.mp (checked_graphs a) b (List.mem_finRange b)
  rw [ite_eq_left (show a ≠ 0 ∧ a < b from ⟨ha, hab⟩)] at hb
  obtain ⟨⟨⟨i, p⟩, m⟩, hm, hmask⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hb arcs harcs)
  simp only [graphRepresentatives, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨j, _, q, hq, h⟩ := hm
  cases h
  have hmask' := beq_iff_eq.mp hmask
  have hp := injective_of_mem_ordinaryPlacements p hq
  let eqv := Equiv.ofBijective (listPlacement p) (Finite.injective_iff_bijective.mp hp)
  refine ⟨i, eqv, fun u v => ?_⟩
  rw [← testBit_arcMask, ← hmask', testBit_arcMask]
  change (listPlacement p u, listPlacement p v) ∈ permuteArcs (listPlacement p) (representative i) ↔ _
  simp [permuteArcs, List.mem_map, hp.eq_iff, Prod.ext_iff, Prod.exists]

open Classical in
private noncomputable def indicator (p : Prop) : ℕ := if p then 1 else 0

private theorem ite_eq_indicator (p : Prop) [Decidable p] :
    (if p then 1 else 0) = indicator p := by
  by_cases hp : p <;> simp [indicator, hp]

open Classical in
private theorem exists_graph_rep (adj : Fin 6 → Fin 6 → Prop) (hor : Std.Asymm adj)
    (hout : ∀ u, ((Finset.univ : Finset (Fin 6)).filter (adj u)).card =
      if u = 0 then 2 else 1)
    (hin : ∀ v, ((Finset.univ : Finset (Fin 6)).filter (fun u => adj u v)).card =
      if v = 1 then 2 else 1) :
    ∃ (i : Fin 8) (p : Fin 6 ≃ Fin 6), ∀ u v, adj (p u) (p v) ↔
      (u, v) ∈ representative i := by
  classical
  obtain ⟨a, b, hne, hab⟩ := Finset.card_eq_two.mp (by simpa using hout 0)
  have hzero (v : Fin 6) : adj 0 v ↔ v = a ∨ v = b := by
    have h := Finset.ext_iff.mp hab v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using h
  suffices classify : ∀ (a b : Fin 6), a < b →
      (∀ v, adj 0 v ↔ v = a ∨ v = b) →
      ∃ (i : Fin 8) (p : Fin 6 ≃ Fin 6), ∀ u v, adj (p u) (p v) ↔
        (u, v) ∈ representative i by
    rcases lt_or_gt_of_ne hne with h | h
    · exact classify a b h hzero
    · exact classify b a h (fun v => (hzero v).trans or_comm)
  clear hzero a b hne hab
  intro a b hab hzero
  have ha : a ≠ 0 := by
    intro h
    have hadj := (hzero 0).mpr (Or.inl h.symm)
    exact (hor.asymm 0 0 hadj) hadj
  have hs (u : Fin 6) (hu : u ≠ 0) : ∃ t, ∀ v, adj u v ↔ v = t := by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by simpa [hu] using hout u)
    exact ⟨t, fun v => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        using Finset.ext_iff.mp ht v⟩
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide)
  have h5 := hs 5 (by decide)
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  obtain ⟨t3, ht3⟩ := h3
  obtain ⟨t4, ht4⟩ := h4
  obtain ⟨t5, ht5⟩ := h5
  let targets : List (Fin 6) := [t1, t2, t3, t4, t5]
  let arcs := outgoingArcs a b targets
  have hmem (u v : Fin 6) : adj u v ↔ (u, v) ∈ arcs := by
    fin_cases u <;>
      simp [arcs, outgoingArcs, targets, hzero, ht1, ht2, ht3, ht4, ht5, Prod.ext_iff]
  have hperm : List.Perm (a :: b :: targets) incomingTargets := by
    refine List.perm_iff_count.mpr fun v => ?_
    have hdeg := hin v
    simp only [Fin.card_filter_univ_succ', Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, add_zero] at hdeg
    change (if adj 0 v then 1 else 0) + ((if adj 1 v then 1 else 0) +
      ((if adj 2 v then 1 else 0) + ((if adj 3 v then 1 else 0) +
      ((if adj 4 v then 1 else 0) + (if adj 5 v then 1 else 0))))) =
        if v = 1 then 2 else 1 at hdeg
    rw [hzero, ht1, ht2, ht3, ht4, ht5] at hdeg
    have htarg : incomingTargets.count v = if v = 1 then 2 else 1 := by
      fin_cases v <;> decide
    rw [htarg]
    have hflip (x : Fin 6) : indicator (x = v) = indicator (v = x) :=
      congrArg indicator (propext eq_comm)
    have hsplit : indicator (v = a ∨ v = b) = indicator (v = a) + indicator (v = b) := by
      by_cases hv : v = a <;> by_cases hw : v = b
      · exact (hab.ne (hv.symm.trans hw)).elim
      all_goals simp [indicator, hv, hw, hab.ne, hab.ne.symm]
    simp only [targets, List.count_cons, beq_iff_eq, List.count_nil, ite_eq_indicator,
      hflip, zero_add]
    simp only [ite_eq_indicator, hsplit] at hdeg
    omega
  have htargets : targets ∈ ((incomingTargets.erase a).erase b).permutations' := by
    apply List.mem_permutations'.mpr
    simpa using (hperm.erase a).erase b
  have hcand : arcs ∈ orientedCandidates a b := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨targets, htargets, rfl⟩, List.all_eq_true.mpr ?_⟩
    rintro ⟨u, v⟩ huv
    simpa using fun h => hor.asymm u v ((hmem u v).mpr huv) ((hmem v u).mpr h)
  obtain ⟨i, p, hrep⟩ := exists_graph_rep_of_mem a b ha hab arcs hcand
  exact ⟨i, p, fun u v => (hmem (p u) (p v)).trans (hrep u v)⟩

open Classical in
/-- An isolated six-vertex support with one extra outgoing arc and one extra
incoming arc at distinct vertices is isomorphic to one of the eight representatives. -/
theorem exists_represents_of_degree_three {V : Type*} (D : Digraph V) (e : Fin 6 ↪ V)
    (source sink : Fin 6) (hne : source ≠ sink)
    (hor : Std.Asymm fun u v => D.Adj (e u) (e v))
    (hout : ∀ u, ((Finset.univ : Finset (Fin 6)).filter (fun v => D.Adj (e u) (e v))).card =
      if u = source then 2 else 1)
    (hin : ∀ v, ((Finset.univ : Finset (Fin 6)).filter (fun u => D.Adj (e u) (e v))).card =
      if v = sink then 2 else 1)
    (houtside : ∀ y ∉ Set.range e, ∀ u, ¬ D.Adj y (e u) ∧ ¬ D.Adj (e u) y) :
    ∃ (i : Fin 8) (p : Fin 6 ≃ Fin 6), Represents D (p.toEmbedding.trans e) i := by
  classical
  let front := Equiv.swap (0 : Fin 6) source
  have hfront : front 0 = source := Equiv.swap_apply_left _ _
  have hpre : front.symm sink ≠ 0 := by
    intro h
    apply hne
    rw [← hfront, ← h, front.apply_symm_apply]
  let order := (Equiv.swap 1 (front.symm sink)).trans front
  have hzero : order 0 = source := by
    change front (Equiv.swap 1 (front.symm sink) 0) = source
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hpre.symm, hfront]
  have hone : order 1 = sink := by simp [order]
  have card_reindex (P : Fin 6 → Prop) :
      ((Finset.univ : Finset (Fin 6)).filter (fun u => P (order u))).card =
        ((Finset.univ : Finset (Fin 6)).filter P).card := by
    rw [← Finset.card_map order.toEmbedding]
    congr 1
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx,
      fun hv => ⟨order.symm v, by simpa using hv, order.apply_symm_apply v⟩⟩
  let adj := fun u v => D.Adj (e (order u)) (e (order v))
  obtain ⟨i, p, hp⟩ := exists_graph_rep adj
    ⟨fun u v h => hor.asymm (order u) (order v) h⟩
    (fun u => by
      change ((Finset.univ : Finset (Fin 6)).filter
        (fun v => D.Adj (e (order u)) (e (order v)))).card = _
      rw [card_reindex (fun v => D.Adj (e (order u)) (e v)), hout]
      simp only [← hzero, order.injective.eq_iff])
    (fun v => by
      change ((Finset.univ : Finset (Fin 6)).filter
        (fun u => D.Adj (e (order u)) (e (order v)))).card = _
      rw [card_reindex (fun u => D.Adj (e u) (e (order v))), hin]
      simp only [← hone, order.injective.eq_iff])
  let relabel := p.trans order
  refine ⟨i, relabel, hp, fun y hy u => houtside y ?_ (relabel u)⟩
  rintro ⟨v, rfl⟩
  exact hy ⟨relabel.symm v, by simp⟩

private theorem sum_on_embedding {V : Type*} [Fintype V] (e : Fin 6 ↪ V)
    (f : V → ℤ) (hout : ∀ y ∉ Set.range e, f y = 0) :
    ∑ y, f y = ∑ j, f (e j) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  apply hout
  simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hy

open Classical in
private theorem weight_on_embedding {V : Type} [Fintype V] (D : Digraph V)
    (e : Fin 6 ↪ V) (f : V → ℤ)
    (hout : ∀ y ∉ Set.range e, ∀ u, ¬ D.Adj y (e u) ∧ ¬ D.Adj (e u) y)
    (pos : Fin 6 ≃ Fin 6) (i : Fin 6) :
    weight D f (e (pos i)) =
      (∑ j, if D.Adj (e (pos j)) (e (pos i)) then f (e (pos j)) else 0) -
      (∑ j, if D.Adj (e (pos i)) (e (pos j)) then f (e (pos j)) else 0) := by
  classical
  rw [weight]
  simp only [Set.mem_ofPred_eq]
  rw [sum_on_embedding e _ (fun y hy => ite_eq_right (hout y hy (pos i)).1),
    sum_on_embedding e _ (fun y hy => ite_eq_right (hout y hy (pos i)).2)]
  congr 1 <;> exact (Fintype.sum_equiv pos _ _ (fun _ => rfl)).symm

private theorem eval_system_row {V : Type} [Fintype V] (D : Digraph V)
    (f : V → ℤ) (e : Fin 6 ↪ V) (g : Fin 8) (hrep : Represents D e g)
    (pos : Fin 6 ≃ Fin 6) (x : Row) (negative : Bool)
    (hlabel : ∀ j, (highForm j).eval x = f (e (pos j)))
    (hw : ∀ j, weight D f (e (pos j)) = (weightForm negative j).eval x) :
    ∀ u ∈ system (representative g) pos negative, u.eval x = 0 := by
  classical
  intro u hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  simp only [Row.eval_sub, eval_rowSum, apply_ite (fun v : Row => v.eval x),
    Row.eval_zero, hlabel, ← hrep.1]
  rw [← weight_on_embedding D e f hrep.2 pos, hw, sub_self]

private theorem positive_first_exclusion {V : Type} [Fintype V] (D : Digraph V)
    (e : Fin 6 ↪ V) (g : Fin 8) (hrep : Represents D e g)
    (f : V → ℤ) (pos : Fin 6 ≃ Fin 6) (a b : ℤ) (negative : Bool)
    (hlabel : BalancedTriples (f ∘ e ∘ pos))
    (hw : ∀ j, weight D f (e (pos j)) =
      tripleWeights a (if negative then -b else b) j)
    (hvalid : Function.Injective f ∧ (∀ y, f y ≠ 0) ∧
      (∀ j, f (e j) ≠ a ∧ f (e j) ≠ b) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) : False := by
  obtain ⟨pos, h01, h34, hlabel, hw⟩ :=
    sort_placement pos (f ∘ e) (weight D f ∘ e) a _ hlabel hw
  let x : Row := ⟨f (e (pos 0)), f (e (pos 1)), f (e (pos 3)), f (e (pos 4)), a, b⟩
  have hl : ∀ j, (highForm j).eval x = f (e (pos j)) := by
    intro j
    fin_cases j <;> simp [highForm, labelForm, Row.eval, x]
    · exact hlabel.1.symm
    · exact hlabel.2.symm
  have hfit : ∀ j, (weightForm negative j).eval x =
      tripleWeights a (if negative then -b else b) j := by
    intro j
    cases negative <;> fin_cases j <;>
      simp [weightForm, labelForm, Row.eval, Row.scale, x, tripleWeights]
  let sites : Fin 2 → ℤ := ![a, b]
  let labels : Fin (6 + 2) → ℤ := Fin.addCases (f ∘ e ∘ pos) sites
  have heval (j : Fin 8) : (labelForm j).eval x = labels j := by
    refine Fin.addCases (m := 6) (n := 2) (motive := fun j => (labelForm j).eval x = labels j)
      (fun i => ?_) (fun i => ?_) j
    · simpa only [labels, Fin.addCases_left, Function.comp_apply, highForm] using hl i
    · simp only [labels, Fin.addCases_right]
      fin_cases i <;> simp [sites, labelForm, Row.eval, x]
  obtain ⟨hinj, hnz, hsep, ha, hb, hab⟩ := hvalid
  refine excludes_sound _ x (checked_system g pos h01 h34 negative)
    (eval_system_row D f e g hrep pos x negative hl (fun j => (hw j).trans (hfit j).symm))
    ?_ ?_
  · simp only [heval]
    intro j
    refine Fin.addCases (m := 6) (n := 2) (motive := fun j => labels j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · simpa only [labels, Fin.addCases_left, Function.comp_apply] using hnz (e (pos i))
    · fin_cases i
      · exact ha
      · exact hb
  · intro j k
    simp only [heval]
    refine Fin.addCases (m := 6) (n := 2) (motive := fun j => labels j = labels k → j = k)
      (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (m := 6) (n := 2)
        (motive := fun k => labels (i.castAdd 2) = labels k → i.castAdd 2 = k)
        (fun j => ?_) (fun j => ?_) k
      · simp only [labels, Fin.addCases_left, Function.comp_apply]
        intro h
        exact congrArg (Fin.castAdd 2) (pos.injective (e.injective (hinj h)))
      · simp only [labels, Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
        fin_cases j
        · exact fun h => ((hsep (pos i)).1 h).elim
        · exact fun h => ((hsep (pos i)).2 h).elim
    · refine Fin.addCases (m := 6) (n := 2)
        (motive := fun k => labels (i.natAdd 6) = labels k → i.natAdd 6 = k)
        (fun j => ?_) (fun j => ?_) k
      · simp only [labels, Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
        fin_cases i
        · exact fun h => ((hsep (pos j)).1 h.symm).elim
        · exact fun h => ((hsep (pos j)).2 h.symm).elim
      · simp only [labels, Fin.addCases_right]
        fin_cases i <;> fin_cases j
        · exact fun _ => rfl
        · exact fun h => (hab h).elim
        · exact fun h => (hab h.symm).elim
        · exact fun _ => rfl

private def reversed {V : Type*} (D : Digraph V) : Digraph V :=
  ⟨fun u v => D.Adj v u⟩

private theorem weight_reversed {V : Type} [Fintype V] (D : Digraph V) (f : V → ℤ)
    (v : V) : weight (reversed D) f v = -weight D f v := by
  simp only [weight, reversed]
  exact (neg_sub _ _).symm

private theorem reverse_represents {V : Type*} (D : Digraph V) (e : Fin 6 ↪ V) (g : Fin 8)
    (h : Represents D e g) :
    Represents (reversed D) ((reverseEquiv g).toEmbedding.trans e) g := by
  constructor
  · intro u v
    exact (h.1 _ _).trans (reverse_mem g v u)
  · intro y hy u
    have hy' : y ∉ Set.range e := by
      rintro ⟨v, rfl⟩
      exact hy ⟨(reverseEquiv g).symm v, by simp⟩
    exact (h.2 y hy' _).symm

/-- A six-active two-site configuration supported on one of the eight
degree-three graph forms, with both balanced triples occupying all six vertices. -/
def claim : Prop :=
  ∃ (k : ℕ) (D : Digraph (Fin k)) (e : Fin 6 ↪ Fin k) (g : Fin 8)
    (f : Fin k → ℤ) (pos : Fin 6 ≃ Fin 6) (a b : ℤ),
    Represents D e g ∧ BalancedTriples (f ∘ e ∘ pos) ∧
    (∃ s t : Bool, ∀ j, weight D f (e (pos j)) =
      tripleWeights (if s then -a else a) (if t then -b else b) j) ∧
    Function.Injective f ∧ (∀ y, f y ≠ 0) ∧
    (∀ j, f (e j) ≠ a ∧ f (e j) ≠ b) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

/-- No representative supports the two prescribed balanced triples over distinct
nonzero integer labels and sites. The ambient graph can have any finite order. -/
theorem result : ¬ claim := by
  rintro ⟨k, D, e, g, f, pos, a, b, hrep, hlabel, ⟨s, t, hw⟩, hvalid⟩
  cases s
  · exact positive_first_exclusion D e g hrep f pos a b t hlabel hw hvalid
  · let e' := (reverseEquiv g).toEmbedding.trans e
    let pos' := pos.trans (reverseEquiv g).symm
    have hpos (j : Fin 6) : e' (pos' j) = e (pos j) := by simp [e', pos']
    refine positive_first_exclusion (reversed D) e' g (reverse_represents D e g hrep)
      f pos' a b (!t) ?_ ?_ ?_
    · simpa only [BalancedTriples, Function.comp_apply, hpos] using hlabel
    · intro j
      rw [hpos, weight_reversed, hw]
      cases t <;> fin_cases j <;> simp [tripleWeights]
    · exact ⟨hvalid.1, hvalid.2.1, fun j => hvalid.2.2.1 _, hvalid.2.2.2⟩

#print axioms checked_representative
#print axioms exists_represents_of_degree_three
#print axioms claim
#print axioms result

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.DegreeThree
