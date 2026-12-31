/- GID: D5/S0/Computability/WordNetwork/ResourceBounds
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/ResourceBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: Exact first-halt costs, executable length-wise fuel, and the initial mixed-rule tape footprint. -/

import D5.S0.Computability.WordNetwork.Simulation
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.ResourceBounds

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

private theorem halt_path {states : Nat} {p : Program states} {fuel : Nat} {start : Config}
    {answer : Bool} {out : Tape} (returned : run p fuel start = some (.inr (answer, out))) :
    ∃ writes last, Advances p writes start last ∧ tick p last = .halt answer out := by
  induction fuel generalizing start with
  | zero => cases returned
  | succ fuel ih =>
    cases step : tick p start with
    | next next =>
      have tail : run p fuel next = some (.inr (answer, out)) := by
        simpa only [run, step] using returned
      obtain ⟨writes, last, path, halt⟩ := ih tail
      exact ⟨writes + 1, last, .more step path, halt⟩
    | halt decision tape =>
      refine ⟨0, start, .zero _, ?_⟩
      simpa only [run, step, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Outcome.halt.injEq] using returned
    | invalid fault => simp only [run, step, Option.some.injEq, reduceCtorEq] at returned

private theorem prefix_size_le {states : Nat} {p : Program states} {n : Nat}
    {start last : Config} (path : Advances p n start last) (valid : start.Valid states)
    {answer : Bool} {out : Tape} (halt : tick p last = .halt answer out)
    {k : Nat} {mid : Config} (pre : Advances p k start mid) :
    k ≤ n ∧ mid.tape.size ≤ last.tape.size := by
  induction path generalizing k mid with
  | zero =>
    cases pre with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | more next _ => rw [halt] at next; cases next
  | more step path ih =>
    have checked := tick_valid p _ valid
    rw [step] at checked
    obtain ⟨nextValid, grows, _⟩ := checked
    cases pre with
    | zero =>
      have via := ih nextValid halt (.zero _)
      exact ⟨Nat.zero_le _, Nat.le_trans grows via.2⟩
    | more next pre =>
      rw [step] at next
      cases next
      obtain ⟨steps, size⟩ := ih nextValid halt pre
      exact ⟨Nat.succ_le_succ steps, size⟩

/-- Each continuing tick scans and overwrites one cell. The terminal tick
only scans. At the first halt the exact peak explicit tape size is reached,
including both sides of the head and any materialized blank cells. -/
theorem halt_cost {states : Nat} (p : Program states) (fuel : Nat) (start : Config)
    (valid : start.Valid states) (answer : Bool) (out : Tape)
    (returned : run p fuel start = some (.inr (answer, out))) :
    ∃ writes last, Advances p writes start last ∧ tick p last = .halt answer out ∧
      (∀ budget, run p budget start =
        if writes < budget then some (.inr (answer, out)) else none) ∧
      out.size ≤ start.tape.size + writes +
        (if start.tape.size = 0 ∧ writes ≠ 0 then 1 else 0) ∧
      ∀ k mid, Advances p k start mid → k ≤ writes ∧ mid.tape.size ≤ out.size := by
  obtain ⟨writes, last, path, halt⟩ := halt_path returned
  obtain ⟨lastValid, bound⟩ := advances_valid path valid
  have same := tick_valid p last lastValid
  rw [halt] at same
  refine ⟨writes, last, path, halt, ?_, same ▸ bound, ?_⟩
  · intro budget
    by_cases enough : writes < budget
    · obtain ⟨remaining, eqRemaining⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.sub_pos_of_lt enough))
      rw [ite_eq_left enough, ← Nat.add_sub_of_le (Nat.le_of_lt enough),
        run_after_advances path, eqRemaining, run, halt]
    · rw [ite_eq_right enough, run_before_advances path (Nat.le_of_not_gt enough)]
  · intro k mid pre
    rw [same]
    exact prefix_size_le path valid halt pre

private theorem run_persists {states : Nat} {p : Program states} {fuel : Nat} {start : Config}
    {result : Fault ⊕ (Bool × Tape)} (returned : run p fuel start = some result) (extra : Nat) :
    run p (fuel + extra) start = some result := by
  induction fuel generalizing start with
  | zero => cases returned
  | succ fuel ih =>
    rw [Nat.succ_add, run]
    cases step : tick p start with
    | next next =>
      exact ih (by simpa only [run, step] using returned)
    | halt decision tape => simpa only [run, step] using returned
    | invalid fault => simpa only [run, step] using returned

/-- Recognize a terminal decision with its tape. -/
def halted (result : Option (Fault ⊕ (Bool × Tape))) : Bool :=
  match result with
  | some (.inr _) => true
  | _ => false

private def batchReady {states : Nat} (p : Program states) (starts : List Config)
    (fuel : Nat) : Bool :=
  starts.all fun c => halted (run p fuel c)

private theorem batch_has_fuel {states : Nat} (p : Program states) (starts : List Config)
    (total : ∀ c ∈ starts, ∃ fuel answer out, run p fuel c = some (.inr (answer, out))) :
    ∃ fuel, batchReady p starts fuel = true := by
  induction starts with
  | nil => exact ⟨0, rfl⟩
  | cons c rest ih =>
    obtain ⟨first, answer, out, returned⟩ := total c (by simp)
    obtain ⟨second, restReady⟩ := ih (fun d hd => total d (List.mem_cons_of_mem c hd))
    refine ⟨first + second, ?_⟩
    simp only [batchReady, List.all_cons, Bool.and_eq_true, List.all_eq_true] at restReady ⊢
    constructor
    · simp only [run_persists returned second, halted]
    · intro d mem
      cases running : run p second d with
      | none =>
        have observed := restReady d mem
        simp only [running, halted, Bool.false_eq_true] at observed
      | some result =>
        rw [Nat.add_comm first second, run_persists running first]
        simpa only [running] using restReady d mem

/-- The least common tick budget of a concrete finite total batch. Search
tests the actual bounded run for each input and halts as soon as all have
reached a halt. Faults and exhaustion fail this check. -/
private def commonFuel {states : Nat} (p : Program states) (starts : List Config)
    (total : ∀ c ∈ starts, ∃ fuel answer out, run p fuel c = some (.inr (answer, out))) : Nat :=
  Nat.find (batch_has_fuel p starts total)

/-- The computed budget covers exactly the sufficient budgets of the batch.
Batch membership can be supplied by enumerating encodings of a fixed length
and keeping only the declared decidable input domain. -/
private theorem common_fuel_iff {states : Nat} (p : Program states) (starts : List Config)
    (total : ∀ c ∈ starts, ∃ fuel answer out, run p fuel c = some (.inr (answer, out))) (budget : Nat) :
    commonFuel p starts total ≤ budget ↔
      ∀ c ∈ starts, halted (run p budget c) = true := by
  constructor
  · intro enough c mem
    have ready : batchReady p starts (commonFuel p starts total) = true :=
      Nat.find_spec (batch_has_fuel p starts total)
    have seen := List.all_eq_true.mp ready c mem
    cases returned : run p (commonFuel p starts total) c with
    | none => simp only [returned, halted, Bool.false_eq_true] at seen
    | some result =>
      rw [← Nat.add_sub_of_le enough, run_persists returned]
      simpa only [returned] using seen
  · intro ready
    exact Nat.find_min' (batch_has_fuel p starts total) (List.all_eq_true.mpr ready)

private def inputsOfLength : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let shorter := inputsOfLength n
    shorter.map (false :: ·) ++ shorter.map (true :: ·)

private theorem mem_inputsOfLength (n : Nat) (bits : List Bool) :
    bits ∈ inputsOfLength n ↔ bits.length = n := by
  induction n generalizing bits with
  | zero => cases bits <;> simp [inputsOfLength]
  | succ n ih =>
    cases bits with
    | nil => simp [inputsOfLength]
    | cons b bits =>
      cases b <;> simp [inputsOfLength, ih]

private def lengthStarts (load : List Bool → Config) (admitted : List Bool → Bool)
    (n : Nat) : List Config :=
  ((inputsOfLength n).filter admitted).map load

private theorem length_batch_total {states : Nat} (p : Program states)
    (load : List Bool → Config) (admitted : List Bool → Bool) (n : Nat)
    (total : ∀ bits, bits.length = n → admitted bits = true →
      ∃ fuel answer out, run p fuel (load bits) = some (.inr (answer, out))) :
    ∀ c ∈ lengthStarts load admitted n, ∃ fuel answer out, run p fuel c = some (.inr (answer, out)) := by
  intro c member
  obtain ⟨bits, included, rfl⟩ := List.mem_map.mp member
  obtain ⟨within, yes⟩ := List.mem_filter.mp included
  exact total bits ((mem_inputsOfLength n bits).mp within) yes

/-- Search all encodings of length `n` in the declared domain. The loader
and program are fixed, and totality supplies only a proof of termination. -/
def lengthFuel {states : Nat} (p : Program states)
    (load : List Bool → Config) (admitted : List Bool → Bool) (n : Nat)
    (total : ∀ bits, bits.length = n → admitted bits = true →
      ∃ fuel answer out, run p fuel (load bits) = some (.inr (answer, out))) : Nat :=
  commonFuel p (lengthStarts load admitted n) (length_batch_total p load admitted n total)

/-- The finite enumeration gives the least fuel that suffices for all
admitted inputs of exactly that length, including the empty domain. -/
theorem length_fuel_iff {states : Nat} (p : Program states)
    (load : List Bool → Config) (admitted : List Bool → Bool) (n : Nat)
    (total : ∀ bits, bits.length = n → admitted bits = true →
      ∃ fuel answer out, run p fuel (load bits) = some (.inr (answer, out))) (budget : Nat) :
    lengthFuel p load admitted n total ≤ budget ↔
      ∀ bits, bits.length = n → admitted bits = true →
        halted (run p budget (load bits)) = true := by
  rw [lengthFuel, common_fuel_iff]
  constructor
  · intro all bits len yes
    exact all (load bits) (List.mem_map.mpr ⟨bits,
      List.mem_filter.mpr ⟨(mem_inputsOfLength n bits).mpr len, yes⟩, rfl⟩)
  · intro all c member
    obtain ⟨bits, included, rfl⟩ := List.mem_map.mp member
    obtain ⟨within, yes⟩ := List.mem_filter.mp included
    exact all bits ((mem_inputsOfLength n bits).mp within) yes

private theorem flatMap_size_lower {α β : Type} (encode : α → List β) (items : List α)
    (width : Nat) (each : ∀ a ∈ items, width ≤ (encode a).length) :
    width * items.length ≤ (items.flatMap encode).length := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have hfirst := each a (by simp)
    have hrest := ih (fun b hb => each b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_succ]
    omega

private theorem intercalate_size_lower {α : Type} (sep : List α) (blocks : List (List α))
    (width : Nat) (each : ∀ block ∈ blocks, width ≤ block.length) :
    width * blocks.length ≤ (sep.intercalate blocks).length := by
  induction blocks with
  | nil => simp
  | cons first rest ih =>
    have hfirst := each first (by simp)
    have hrest := ih (fun b hb => each b (List.mem_cons_of_mem _ hb))
    cases rest with
    | nil => simpa using hfirst
    | cons second rest =>
      simp only [List.intercalate_cons_cons, List.length_cons, List.length_append, Nat.mul_succ]
        at hrest ⊢
      omega

private theorem action_size_lower {q h : Nat} (rule : BiTagInput.Production q h) :
    12 * q ≤ (BiTagInput.actionRule rule).length := by
  cases rule with
  | one a tag =>
    have positive : 1 ≤ tag.val + 1 := by omega
    have bound := Nat.mul_le_mul_left (12 * q) positive
    simp only [BiTagInput.actionRule, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.mul_one] at bound ⊢
    omega
  | two a b tag =>
    have positive : 1 ≤ tag.val + 1 := by omega
    have bound := Nat.mul_le_mul_left (12 * q) positive
    simp only [BiTagInput.actionRule, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.mul_one] at bound ⊢
    omega

/-- The original loader materializes every mixed-rule row on the left.
Charge a minimum of `12 * q` cells per row even if many rows have identical
actions. The bound counts represented cells, including the fixed table,
before the first tick. -/
theorem load_program_cells {q h : Nat} (p : BiTagInput.Input q h) :
    (12 * q) * q * (h - 1) ≤
      (encodeConfig biTagReference (by decide) (BiTagInput.load p)).tape.left.length := by
  let letters := (List.finRange q).reverse
  let rows := (List.finRange (h - 1)).reverse
  let row := fun tag => letters.map fun letter => BiTagInput.actionRule (p.productions tag letter)
  let mixed := rows.flatMap row
  have mixedLength : q * (h - 1) ≤ mixed.length := by
    have bound := flatMap_size_lower row rows q (fun tag _ => by simp [row, letters])
    simpa only [rows, List.length_reverse, List.length_finRange] using bound
  have each : ∀ block ∈ mixed, 12 * q ≤ List.length block := by
    intro block included
    obtain ⟨tag, _, rowMem⟩ := List.mem_flatMap.mp included
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp rowMem
    exact action_size_lower (p.productions tag a)
  have lower := intercalate_size_lower [BiTagInput.sep] mixed (12 * q) each
  simp only [encodeConfig, encodeTape, BiTagInput.load, List.length_map, List.length_reverse,
    List.length_append, List.length_replicate]
  change _ ≤ ((([.blank, BiTagInput.g, BiTagInput.b, BiTagInput.sep, BiTagInput.sep] ++
    (List.intercalate [BiTagInput.sep, BiTagInput.sep] (letters.map BiTagInput.aRule) ++
      [BiTagInput.sep, BiTagInput.sep, BiTagInput.sep]) ++
    (if mixed.isEmpty then [] else [BiTagInput.sep].intercalate mixed ++
      [BiTagInput.sep, BiTagInput.sep])) ++ _).length + _)
  simp only [List.length_append]
  cases empty : mixed.isEmpty with
  | true =>
    have none := (List.isEmpty_iff_length_eq_zero).mp empty
    rw [none] at mixedLength
    rw [Nat.mul_assoc, Nat.eq_zero_of_le_zero mixedLength, Nat.mul_zero]
    exact Nat.zero_le _
  | false =>
    have count := Nat.le_trans (Nat.mul_le_mul_left (12 * q) mixedLength) lower
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil]
    rw [Nat.mul_assoc]
    omega

end D5.S0.Computability.WordNetwork.ResourceBounds
