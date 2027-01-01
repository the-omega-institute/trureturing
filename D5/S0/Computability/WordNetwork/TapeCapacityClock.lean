/- GID: D5/S0/Computability/WordNetwork/TapeCapacityClock
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/TapeCapacityClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Computability/WordNetwork/TapeCapacityClock.assessment_spec; instance=D5/S0/Computability/WordNetwork/TapeCapacityClock.assess
   digest: Classify the original word machine run against an explicit tape-cell limit. -/

import D5.S0.Computability.WordNetwork.ResourceBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.TapeCapacityClock

open D5.S0.Computability.WordNetwork
open scoped BigOperators
inductive CheckResult where
  | over (offset cells : Nat)
  | observed (outcome : Option (Fault ⊕ (Bool × Tape)))

/-- Count the initial boundary and each continuing boundary reached by the original tick. -/
private def check {states : Nat} (p : Program states) (limit : Nat) :
    Nat → Nat → Config → CheckResult
  | fuel, offset, c =>
    if limit < c.tape.size then .over offset c.tape.size else
      match fuel with
      | 0 => .observed none
      | k + 1 =>
        match tick p c with
        | .next next => check p limit k (offset + 1) next
        | .halt b tape => .observed (some (.inr (b, tape)))
        | .invalid fault => .observed (some (.inl fault))

private def specification {states : Nat} (p : Program states)
    (limit fuel offset : Nat) (c : Config) : CheckResult → Prop
  | .over atTick cells =>
    ∃ k mid, k ≤ fuel ∧ atTick = offset + k ∧ cells = mid.tape.size ∧
      limit < cells ∧ Advances p k c mid ∧
      ∀ j < k, ∀ earlier, Advances p j c earlier → earlier.tape.size ≤ limit
  | .observed original =>
    original = run p fuel c ∧
      ∀ k ≤ fuel, ∀ mid, Advances p k c mid → mid.tape.size ≤ limit

private theorem check_spec {states : Nat} (p : Program states) (limit fuel offset : Nat)
    (c : Config) : specification p limit fuel offset c (check p limit fuel offset c) := by
  induction fuel generalizing offset c with
  | zero =>
    by_cases over : limit < c.tape.size
    · rw [check, ite_eq_left over]
      exact ⟨0, c, le_rfl, rfl, rfl, over, .zero _, fun j before _ _ =>
        (Nat.not_lt_zero j before).elim⟩
    · rw [check, ite_eq_right over]
      refine ⟨rfl, fun k within mid walk => ?_⟩
      have same : k = 0 := Nat.eq_zero_of_le_zero within
      subst k
      cases walk
      exact Nat.le_of_not_gt over
  | succ fuel ih =>
    by_cases over : limit < c.tape.size
    · rw [check, ite_eq_left over]
      exact ⟨0, c, Nat.zero_le _, rfl, rfl, over, .zero _, fun j before _ _ =>
        (Nat.not_lt_zero j before).elim⟩
    · have currentFits := Nat.le_of_not_gt over
      rw [check, ite_eq_right over]
      cases step : tick p c with
      | invalid fault =>
        refine ⟨by simp only [run, step], fun _ _ _ walk => ?_⟩
        cases walk with
        | zero => exact currentFits
        | more first _ => rw [step] at first; cases first
      | halt answer tape =>
        refine ⟨by simp only [run, step], fun _ _ _ walk => ?_⟩
        cases walk with
        | zero => exact currentFits
        | more first _ => rw [step] at first; cases first
      | next next =>
        simp only
        have following := ih (offset + 1) next
        cases result : check p limit fuel (offset + 1) next with
        | over atTick cells =>
          rw [result] at following
          obtain ⟨k, mid, timeFits, atEq, cellsEq, tooLarge, walk, earlierFits⟩ := following
          refine ⟨k + 1, mid, Nat.succ_le_succ timeFits, by omega, cellsEq, tooLarge,
            .more step walk, fun _ earlier _ other => ?_⟩
          cases other with
          | zero => exact currentFits
          | more step' tail =>
            rw [step] at step'
            cases step'
            exact earlierFits _ (by omega) _ tail
        | observed outcome =>
          rw [result] at following
          obtain ⟨same, allFit⟩ := following
          refine ⟨by simpa only [run, step] using same, fun _ when _ walk => ?_⟩
          cases walk with
          | zero => exact currentFits
          | more step' tail =>
            rw [step] at step'
            cases step'
            exact allFit _ (by omega) _ tail

private def checkFrom {states : Nat} (p : Program states) (limit fuel : Nat) (c : Config) :
    CheckResult :=
  check p limit fuel 0 c

private theorem first_overrun {states : Nat} (p : Program states)
    (limit fuel : Nat) (c : Config) :
    match checkFrom p limit fuel c with
    | .over atTick cells =>
      ∃ mid, atTick ≤ fuel ∧ cells = mid.tape.size ∧ limit < cells ∧
        Advances p atTick c mid ∧
        ∀ j < atTick, ∀ earlier, Advances p j c earlier → earlier.tape.size ≤ limit
    | .observed original =>
      original = run p fuel c ∧
        ∀ k ≤ fuel, ∀ mid, Advances p k c mid → mid.tape.size ≤ limit := by
  have inspected := check_spec p limit fuel 0 c
  change specification p limit fuel 0 c (checkFrom p limit fuel c) at inspected
  cases read : checkFrom p limit fuel c with
  | observed outcome =>
    rw [read] at inspected
    exact inspected
  | over atTick cells =>
    rw [read] at inspected
    obtain ⟨k, mid, within, atEq, cellsEq, huge, walk, before⟩ := inspected
    simp only [Nat.zero_add] at atEq
    exact ⟨mid, by omega, cellsEq, huge, atEq.symm ▸ walk,
      fun j earlier earlierCfg earlierPath => before j (by omega) earlierCfg earlierPath⟩

private theorem run_after_advances {states : Nat} {p : Program states} {n : Nat}
    {start last : Config} (path : Advances p n start last) (fuel : Nat) :
    run p (n + fuel) start = run p fuel last := by
  induction path with
  | zero => simp
  | more step _ ih => simpa only [Nat.succ_add, run, step] using ih

private theorem run_before_advances {states : Nat} {p : Program states} {n : Nat}
    {start last : Config} (path : Advances p n start last) {fuel : Nat} (early : fuel ≤ n) :
    run p fuel start = none := by
  induction path generalizing fuel with
  | zero =>
    have hf : fuel = 0 := Nat.eq_zero_of_le_zero early
    subst fuel
    rfl
  | more step _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel => simpa only [run, step] using ih (Nat.le_of_succ_le_succ early)

/-- On an original run that first halts at finite fuel, two comparable
continuing prefixes of distinct lengths have different full configurations. -/
private theorem different_full_boundaries {states : Nat} {p : Program states} {start a b : Config}
    {m n stop : Nat} {answer : Bool} {tape : Tape}
    (before : ∀ k < stop, run p k start = none)
    (halt : run p stop start = some (.inr (answer,tape)))
    (short : Advances p m start a) (long : Advances p n start b) (earlier : m < n) : a ≠ b := by
  have within : n < stop := by
    by_contra! early
    rw [run_before_advances long early] at halt
    cases halt
  let remainder := stop-n
  have whole : n+remainder = stop := Nat.add_sub_of_le (Nat.le_of_lt within)
  have eventually : run p remainder b = some (.inr (answer,tape)) := by
    rw [← run_after_advances long,whole]
    exact halt
  have notYet : run p remainder a = none := by
    rw [← run_after_advances short]
    exact before _ (by omega)
  intro same
  rw [same,eventually] at notYet
  cases notYet
/-- The state, explicit total length, split, and actual four-symbol cells.
The length keeps materialized trailing blanks distinct from absent cells. -/
private abbrev BoundaryCode (states limit : Nat) :=
  Fin states × (Σ width : Fin (limit + 1), Fin (width.val + 1) × (Fin width.val → Fin 4))

private def encode {states limit : Nat}
    (c : {c : Config // c.Valid states ∧ c.tape.size ≤ limit}) :
    BoundaryCode states limit :=
  let cells := c.val.tape.left ++ c.val.tape.right
  let width : Fin (limit + 1) := ⟨cells.length, by
    rw [List.length_append]
    exact Nat.lt_succ_of_le c.property.2⟩
  let split : Fin (width.val + 1) := ⟨c.val.tape.left.length, by
    dsimp [width, cells]
    rw [List.length_append]
    omega⟩
  let readCell := fun i : Fin width.val =>
    let w := cells.get i
    ⟨w.val, by
      have hc : w ∈ cells := List.get_mem cells i
      rcases List.mem_append.mp hc with hl | hr
      · exact c.property.1.2.1 w hl
      · exact c.property.1.2.2 w hr⟩
  ⟨⟨c.val.state.val, c.property.1.1⟩, ⟨width, split, readCell⟩⟩

private def decode {states limit : Nat} (code : BoundaryCode states limit) : Nat × List Nat × List Nat :=
  let cells := List.ofFn fun i => (code.2.2.2 i).val
  ⟨code.1.val, cells.take code.2.2.1.val, cells.drop code.2.2.1.val⟩

private theorem code_readback {states limit : Nat}
    (c : {c : Config // c.Valid states ∧ c.tape.size ≤ limit}) :
    decode (encode c) = ⟨c.val.state.val, c.val.tape.left.map Fin.val, c.val.tape.right.map Fin.val⟩ := by
  let cells := c.val.tape.left ++ c.val.tape.right
  have seq : (List.ofFn fun i => (cells.get i).val) = cells.map Fin.val := by
    change List.ofFn (Fin.val ∘ cells.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  change (c.val.state.val,
    (List.ofFn fun i => (cells.get i).val).take c.val.tape.left.length,
    (List.ofFn fun i => (cells.get i).val).drop c.val.tape.left.length) = _
  rw [seq, List.map_append]
  have length : c.val.tape.left.length = (c.val.tape.left.map Fin.val).length := by simp
  rw [length]
  simp

private theorem tape_lists_injective : Function.Injective (@List.map Word Nat Fin.val) :=
  List.map_injective_iff.mpr (fun _ _ => Fin.ext)

private theorem encode_injective {states limit : Nat} :
    Function.Injective (@encode states limit) := by
  rintro ⟨⟨s, ⟨l, r⟩⟩, h⟩ ⟨⟨s', ⟨l', r'⟩⟩, h'⟩ e
  have d := congrArg decode e
  rw [code_readback, code_readback] at d
  have same := Prod.mk.inj d
  have sides := Prod.mk.inj same.2
  have st : s = s' := Fin.ext same.1
  have ll : l = l' := tape_lists_injective sides.1
  have rr : r = r' := tape_lists_injective sides.2
  subst s'
  subst l'
  subst r'
  rfl

/-- Exact number of codes. Every reachable capped configuration has a
different code even when two scanned values happen to agree. -/
def capacity (states limit : Nat) : Nat :=
  states * ∑ k : Fin (limit + 1), (k.val + 1) * 4 ^ k.val

private theorem code_card (states limit : Nat) :
    Fintype.card (BoundaryCode states limit) = capacity states limit := by
  simp [BoundaryCode, capacity]

private theorem get_prefix {states : Nat} {p : Program states} {n : Nat} {c last : Config}
    (path : Advances p n c last) (k : Nat) (le : k ≤ n) :
    ∃ mid, Advances p k c mid := by
  induction path generalizing k with
  | zero c =>
    have zero : k = 0 := Nat.eq_zero_of_le_zero le
    subst k
    exact ⟨c, .zero c⟩
  | @more n c next last step tail ih =>
    cases k with
    | zero => exact ⟨c, .zero c⟩
    | succ k =>
      obtain ⟨mid, path⟩ := ih k (by omega)
      exact ⟨mid, .more step path⟩

/-- If the actual run is known to halt, the exact peak of that run bounds
its first successful scan budget through the number of distinct physical
configurations. The bound includes the final configuration before halt. -/
private theorem first_clock_from_peak {states : Nat} (p : Program states) {fuel : Nat}
    {start : Config} (valid : start.Valid states) {answer : Bool} {out : Tape}
    (returned : run p fuel start = some (.inr (answer,out))) :
    ∃ first, first ≤ capacity states out.size ∧
      ∀ k, run p k start = if first ≤ k then some (.inr (answer,out)) else none := by
  obtain ⟨writes, last, path, _, profile, _, peak⟩ := ResourceBounds.halt_cost p fuel start valid answer out returned
  have hit : run p (writes+1) start = some (.inr (answer,out)) := by
    rw [profile, ite_eq_left (by omega)]
  have misses (k : Nat) (less : k < writes+1) : run p k start = none := by
    rw [profile, ite_eq_right (by omega)]
  classical
  let atTick (k : Fin (writes+1)) : Config :=
    (get_prefix path k.val (by omega)).choose
  have actual (k : Fin (writes+1)) : Advances p k.val start (atTick k) :=
    (get_prefix path k.val (by omega)).choose_spec
  let capped (k : Fin (writes+1)) : {c : Config // c.Valid states ∧ c.tape.size ≤ out.size} :=
    ⟨atTick k, (advances_valid (actual k) valid).1, (peak k.val (atTick k) (actual k)).2⟩
  have injective : Function.Injective (fun k => encode (capped k)) := by
    intro i j eq
    have same : atTick i = atTick j := congrArg Subtype.val (encode_injective eq)
    apply Fin.ext
    by_contra notEqual
    rcases lt_or_gt_of_ne notEqual with earlier | later
    · exact (different_full_boundaries misses hit (actual i) (actual j) earlier) same
    · exact (different_full_boundaries misses hit (actual j) (actual i) later) same.symm
  have below := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_fin, code_card] at below
  refine ⟨writes+1, below, fun k => ?_⟩
  simpa only [Nat.succ_le_iff] using profile k

private theorem capacity_mono (s : Nat) : Monotone (capacity s) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold capacity
  apply Nat.mul_le_mul_left
  conv_rhs => rw [Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

private theorem append_path {states : Nat} {p : Program states} {first mid last : Config}
    {m n : Nat} (pre : Advances p m first mid) (suffix : Advances p n mid last) :
    Advances p (m + n) first last := by
  induction pre with
  | zero => simpa only [Nat.zero_add] using suffix
  | more step _ ih => simpa only [Nat.succ_add] using Advances.more step (ih suffix)

private theorem remaining_path {states : Nat} {p : Program states} {first mid last : Config}
    {offset steps : Nat}
    (pre : Advances p offset first mid) (whole : Advances p steps first last)
    (within : offset ≤ steps) : Advances p (steps - offset) mid last := by
  induction pre generalizing steps with
  | zero => simpa only [Nat.sub_zero] using whole
  | more step _ ih =>
    cases whole with
    | zero => omega
    | more step' suffix =>
      rw [step] at step'
      cases step'
      simpa only [Nat.succ_sub_succ_eq_sub] using ih suffix (by omega)

private theorem reuse_suffix {states : Nat} {p : Program states} {start mid last : Config}
    {a b steps : Nat}
    (earlier : Advances p a start mid) (later : Advances p b start mid)
    (whole : Advances p steps start last) (inside : b ≤ steps) :
    Advances p (a + (steps-b)) start last :=
  append_path earlier (remaining_path later whole inside)

/-- A first overrun has at most the number of legal capped boundaries as
its physical offset. It may happen at offset zero if loading exceeds cap. -/
private theorem overrun_within_clock {states : Nat} (p : Program states) (limit fuel atTick cells : Nat)
    (start : Config) (valid : start.Valid states)
    (found : checkFrom p limit fuel start = .over atTick cells) :
    atTick ≤ capacity states limit := by
  have spec := first_overrun p limit fuel start
  rw [found] at spec
  obtain ⟨last, _, exactSize, huge, path, earlier⟩ := spec
  classical
  let stateAtPrefix (i : Fin atTick) : Config :=
    (get_prefix path i.val i.isLt.le).choose
  have realPrefix (i : Fin atTick) : Advances p i.val start (stateAtPrefix i) :=
    (get_prefix path i.val i.isLt.le).choose_spec
  let bounded (i : Fin atTick) : {c : Config // c.Valid states ∧ c.tape.size ≤ limit} :=
    ⟨stateAtPrefix i, (advances_valid (realPrefix i) valid).1, earlier i.val i.isLt _ (realPrefix i)⟩
  have injective : Function.Injective (fun i => encode (bounded i)) := by
    intro i j coded
    have same : stateAtPrefix i = stateAtPrefix j :=
      congrArg Subtype.val (encode_injective coded)
    have noShortcut {short long : Fin atTick} (order : short.val < long.val)
        (equal : stateAtPrefix short = stateAtPrefix long) : False := by
      have shortcut := reuse_suffix (equal ▸ realPrefix short) (realPrefix long) path long.isLt.le
      have sooner : short.val + (atTick-long.val) < atTick := by omega
      exact (Nat.not_lt_of_ge (earlier _ sooner last shortcut)) (exactSize ▸ huge)
    apply Fin.ext
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with earlierTime | laterTime
    · exact noShortcut earlierTime same
    · exact noShortcut laterTime same.symm
  have count := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_fin, code_card] at count
  exact count

private theorem valid_cannot_fault {states : Nat} (p : Program states) (fuel : Nat)
    (start : Config) (valid : start.Valid states) (fault : Fault) :
    run p fuel start ≠ some (.inl fault) := by
  induction fuel generalizing start with
  | zero => simp [run]
  | succ k ih =>
    have safe := tick_valid p start valid
    cases step : tick p start with
    | next next =>
      rw [step] at safe
      simpa only [run, step] using ih next safe.1
    | halt _ _ => simp [run, step]
    | invalid _ =>
      rw [step] at safe
      exact safe.elim

/-- At the exact finite-state clock, exhaustion inside a cap proves the
same cap-respecting exhaustion at every future budget. No global termination
hypothesis is used; success, oversize, and bounded divergence remain distinct. -/
private theorem cap_exhaustion_persists {states : Nat} (p : Program states) (limit : Nat)
    (start : Config) (valid : start.Valid states)
    (ended : checkFrom p limit (capacity states limit) start = .observed none) :
    ∀ future, checkFrom p limit future start = .observed none := by
  have original := first_overrun p limit (capacity states limit) start
  rw [ended] at original
  obtain ⟨exhausted, allFit⟩ := original
  intro future
  have nextSpec := first_overrun p limit future start
  cases outcome : checkFrom p limit future start with
  | over atTick cells =>
    rw [outcome] at nextSpec
    obtain ⟨endState, _, exactSize, tooBig, walk, _⟩ := nextSpec
    have early := overrun_within_clock p limit future atTick cells start valid outcome
    exact (Nat.not_lt_of_ge (allFit atTick early endState walk) (exactSize ▸ tooBig)).elim
  | observed result =>
    rw [outcome] at nextSpec
    obtain ⟨same, prefixes⟩ := nextSpec
    cases result with
    | none => rfl
    | some read =>
      cases read with
      | inl fault => exact (valid_cannot_fault p future start valid fault same.symm).elim
      | inr pair =>
        obtain ⟨answer, out⟩ := pair
        obtain ⟨writes, last, path, halt, profile, _, _⟩ :=
          ResourceBounds.halt_cost p future start valid answer out same.symm
        have reached : writes < future := by
          by_contra h
          have failed := profile future
          rw [ite_eq_right h, ← same] at failed
          cases failed
        have validLast := (advances_valid path valid).1
        have still := tick_valid p last validLast
        rw [halt] at still
        have within : out.size ≤ limit := by
          rw [still]
          exact prefixes writes reached.le last path
        obtain ⟨first, clock, atBudget⟩ := first_clock_from_peak p valid same.symm
        have enough := clock.trans (capacity_mono states within)
        have expected := atBudget (capacity states limit)
        rw [ite_eq_left enough, ← exhausted] at expected
        cases expected

/-- Assess the start using the number of possible complete configurations within the limit. -/
def assess {states : Nat} (p : Program states) (limit : Nat) (start : Config) : CheckResult :=
  checkFrom p limit (capacity states limit) start

/-- The meaning of each result for a legal original configuration. -/
def IsCorrect {states : Nat} (p : Program states) (start : Config) (limit : Nat) :
    CheckResult → Prop
    | .over atTick cells =>
      ∃ mid, atTick ≤ capacity states limit ∧ cells = mid.tape.size ∧ limit < cells ∧
        Advances p atTick start mid ∧
        ∀ j < atTick, ∀ earlier, Advances p j start earlier → earlier.tape.size ≤ limit
    | .observed none =>
      ∀ fuel, run p fuel start = none ∧
        ∀ k ≤ fuel, ∀ mid, Advances p k start mid → mid.tape.size ≤ limit
    | .observed (some (.inr (answer, out))) =>
      run p (capacity states limit) start = some (.inr (answer, out)) ∧
        out.size ≤ limit
    | .observed (some (.inl _)) => False

/-- The finite check finds the first overrun, preserves the original complete halt
result, or establishes exhaustion within the limit for every future budget. -/
theorem assessment_spec {states : Nat} (p : Program states) (start : Config) (limit : Nat)
    (valid : start.Valid states) : IsCorrect p start limit (assess p limit start) := by
  have spec := first_overrun p limit (capacity states limit) start
  cases result : assess p limit start with
  | over atTick cells =>
    have checked : checkFrom p limit (capacity states limit) start = .over atTick cells := result
    rwa [checked] at spec
  | observed outcome =>
    have checked : checkFrom p limit (capacity states limit) start = .observed outcome := result
    rw [checked] at spec
    obtain ⟨original, allFit⟩ := spec
    cases outcome with
    | none =>
      intro fuel
      have stable := cap_exhaustion_persists p limit start valid checked fuel
      have future := first_overrun p limit fuel start
      rw [stable] at future
      exact ⟨future.1.symm, future.2⟩
    | some read =>
      cases read with
      | inl fault => exact valid_cannot_fault p _ start valid fault original.symm
      | inr returned =>
        obtain ⟨answer, tape⟩ := returned
        obtain ⟨n, last, path, halt, profile, _, _⟩ :=
          ResourceBounds.halt_cost p _ start valid answer tape original.symm
        have reached : n < capacity states limit := by
          by_contra h
          have failed := profile (capacity states limit)
          rw [ite_eq_right h, ← original] at failed
          cases failed
        have unchanged := tick_valid p last (advances_valid path valid).1
        rw [halt] at unchanged
        exact ⟨original.symm, unchanged ▸ allFit n reached.le last path⟩

end D5.S0.Computability.WordNetwork.TapeCapacityClock
