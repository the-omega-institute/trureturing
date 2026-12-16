/- GID: D5/S3/Combinatorics/Probability/HePostGreedyQueue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/HePostGreedyQueue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-run states and last-empty renewal for the He–Post greedy binary queue. -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.Finite

/-! The finite-input queue of He and Post, arXiv:2512.12077v1, equation (2.1). -/

namespace D5.S3.Combinatorics.Probability.HePostGreedyQueue

/-- Read a bit, deleting a matching head or appending the bit at the tail. -/
def step : List Bool → Bool → List Bool
  | [], bit => [bit]
  | head :: tail, bit => if bit = head then tail else (head :: tail) ++ [bit]

/-- Process the finite input from an arbitrary initial queue, in input order. -/
def run (queue input : List Bool) : List Bool := input.foldl step queue

@[simp] theorem run_nil (queue : List Bool) : run queue [] = queue := rfl

@[simp] theorem run_cons (queue : List Bool) (bit : Bool) (input : List Bool) :
    run queue (bit :: input) = run (step queue bit) input := rfl

theorem run_append (queue first second : List Bool) :
    run queue (first ++ second) = run (run queue first) second :=
  List.foldl_append

/-- The word with a head run of length `a` and a complementary run of length `b`. -/
def twoRuns (bit : Bool) (a b : ℕ) : List Bool :=
  List.replicate a bit ++ List.replicate b (!bit)

private theorem twoRuns_succ (bit : Bool) (a b : ℕ) :
    twoRuns bit (a + 1) b = bit :: twoRuns bit a b := rfl

private theorem twoRuns_zero (bit : Bool) (b : ℕ) :
    twoRuns bit 0 b = twoRuns (!bit) b 0 := by
  simp [twoRuns]

/-- A match deletes one head bit. The zero-length head run is represented by
the previously accumulated complementary run. -/
theorem step_match (bit : Bool) (a b : ℕ) :
    step (twoRuns bit (a + 1) b) bit = twoRuns bit a b := by
  simp [twoRuns_succ, step]

/-- A mismatch increments the complementary run, including when it is initially empty. -/
theorem step_mismatch (bit : Bool) (a b : ℕ) :
    step (twoRuns bit (a + 1) b) (!bit) = twoRuns bit (a + 1) (b + 1) := by
  simp only [twoRuns_succ, step, ite_eq_right (by cases bit <;> decide : (!bit) ≠ bit)]
  simp [twoRuns, List.replicate_succ', List.append_assoc]

/-- The last match of a stage ends it with a monochromatic queue of the opposite
color, or with the empty queue when no mismatches were read. -/
theorem step_last_match (bit : Bool) (b : ℕ) :
    step (twoRuns bit 1 b) bit = twoRuns (!bit) b 0 := by
  rw [step_match, twoRuns_zero]

/-- Every reachable queue is empty or consists of a nonempty head run and at most
one complementary run. -/
theorem reachable_twoRuns (input : List Bool) :
    run [] input = [] ∨ ∃ bit a b, run [] input = twoRuns bit (a + 1) b := by
  induction input using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton input bit ih =>
    rw [run_append]
    rcases ih with he | ⟨head, a, b, h⟩
    · rw [he]
      exact Or.inr ⟨bit, 0, 0, rfl⟩
    · rw [h, run_cons, run_nil]
      by_cases hbit : bit = head
      · subst bit
        cases a with
        | zero =>
          rw [step_last_match]
          cases b with
          | zero => exact Or.inl rfl
          | succ b => exact Or.inr ⟨!head, b, 0, rfl⟩
        | succ a => exact Or.inr ⟨head, a, b, step_match head (a + 1) b⟩
      · have hb : bit = !head := by cases bit <;> cases head <;> simp_all
        subst bit
        exact Or.inr ⟨head, a, b + 1, step_mismatch head a b⟩

/-- The excess of input length over the resulting queue length is twice the
number of deletions when the initial queue is empty. -/
theorem length_run (input : List Bool) :
    ∃ deletions : ℕ, input.length = (run [] input).length + 2 * deletions := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨0, rfl⟩
  | append_singleton input bit ih =>
    obtain ⟨d, hd⟩ := ih
    rw [run_append, run_cons, run_nil]
    cases h : run [] input with
    | nil =>
      rw [h] at hd
      exact ⟨d, by simp [step] at hd ⊢; omega⟩
    | cons head tail =>
      rw [h] at hd
      by_cases hb : bit = head
      · exact ⟨d + 1, by simp [step, hb] at hd ⊢; omega⟩
      · exact ⟨d, by simp [step, hb] at hd ⊢; omega⟩

/-- No positive-length prefix of this input returns the initially empty queue
to the empty state. -/
def NoReturn (input : List Bool) : Prop :=
  ∀ ⦃pre : List Bool⦄, pre <+: input → pre ≠ [] → run [] pre ≠ []

private theorem exists_last_empty_split (input : List Bool) :
    ∃ first second, first ++ second = input ∧ run [] first = [] ∧ NoReturn second := by
  let times := (Finset.range (input.length + 1)).filter
    (fun k => run [] (input.take k) = [])
  have hzero : 0 ∈ times := by simp [times]
  let k := times.max' ⟨0, hzero⟩
  have hk : k ∈ times := Finset.max'_mem _ _
  have hmem : k ≤ input.length ∧ run [] (input.take k) = [] := by
    simpa [times, Nat.lt_succ_iff] using hk
  refine ⟨input.take k, input.drop k, List.take_append_drop _ _, hmem.2, ?_⟩
  intro pre hpre hpos he
  have hlen : (input.take k).length = k := List.length_take_of_le hmem.1
  have hcut : input.take (k + pre.length) = input.take k ++ pre := by
    conv_lhs => rw [← List.take_append_drop k input]
    rw [show k + pre.length = (input.take k).length + pre.length by rw [hlen],
      List.take_length_add_append, ← List.prefix_iff_eq_take.mp hpre]
  have hle : k + pre.length ≤ input.length := by
    have h := hpre.length_le
    simp only [List.length_drop] at h
    omega
  have hnew : k + pre.length ∈ times := by
    simp [times, hle, hcut, run_append, hmem.2, he]
  have hmax : k + pre.length ≤ k := Finset.le_max' _ _ hnew
  exact hpos (List.length_eq_zero_iff.mp (by omega))

private theorem last_empty_first_eq {first second first' second' : List Bool}
    (h : first ++ second = first' ++ second')
    (hf : run [] first = []) (hf' : run [] first' = [])
    (hs : NoReturn second) (hs' : NoReturn second') : first = first' := by
  have noProper {p q p' q' : List Bool} (he : p ++ q = p' ++ q')
      (hp : run [] p = []) (hp' : run [] p' = []) (hq : NoReturn q)
      (hin : p <+: p') : p = p' := by
    obtain ⟨extra, rfl⟩ := hin
    have hqeq : q = extra ++ q' := by
      apply List.append_right_injective p
      simpa [List.append_assoc] using he
    have hempty : run [] extra = [] := by simpa [run_append, hp] using hp'
    have hextra : extra = [] := by
      by_contra hn
      exact hq ⟨q', hqeq.symm⟩ hn hempty
    simp [hextra]
  have hprefix : first <+: first' ∨ first' <+: first :=
    List.prefix_or_prefix_of_prefix ⟨second, rfl⟩ ⟨second', h.symm⟩
  rcases hprefix with hp | hp
  · exact noProper h hf hf' hs hp
  · exact (noProper h.symm hf' hf hs' hp).symm

/-- Length-`n` inputs that end at the specified queue. -/
abbrev Ending (n : ℕ) (queue : List Bool) :=
  { input : List.Vector Bool n // run [] input.val = queue }

/-- Length-`n` inputs that reach the specified queue in the first excursion. -/
abbrev ExcursionEnding (n : ℕ) (queue : List Bool) :=
  { input : List.Vector Bool n // run [] input.val = queue ∧ NoReturn input.val }

private def joinAtLastEmpty (t : ℕ) (queue : List Bool) :
    (Σ j : Fin (t + 1), Ending (2 * (t - j.val)) [] ×
      ExcursionEnding (2 * j.val + queue.length) queue) →
    Ending (2 * t + queue.length) queue
  | ⟨j, first, second⟩ =>
    ⟨⟨first.val.val ++ second.val.val, by
      have hj := j.isLt
      rw [List.length_append, first.val.property, second.val.property]
      omega⟩, by
      rw [run_append, first.property, second.property.1]⟩

/-- Splitting at the last empty queue gives the exact finite convolution.
The suffix index counts pairs of input bits in excess of the final queue length. -/
theorem card_ending_renewal (t : ℕ) (queue : List Bool) :
    Nat.card (Ending (2 * t + queue.length) queue) =
      ∑ j : Fin (t + 1), Nat.card (Ending (2 * (t - j.val)) []) *
        Nat.card (ExcursionEnding (2 * j.val + queue.length) queue) := by
  classical
  have hinj : Function.Injective (joinAtLastEmpty t queue) := by
    rintro ⟨j, first, second⟩ ⟨j', first', second'⟩ h
    have he : first.val.val ++ second.val.val = first'.val.val ++ second'.val.val :=
      congrArg (fun x : Ending (2 * t + queue.length) queue => x.val.val) h
    have hfirst := last_empty_first_eq he first.property first'.property
      second.property.2 second'.property.2
    have hsecond : second.val.val = second'.val.val :=
      (List.append_right_inj first.val.val).mp (by simpa only [← hfirst] using he)
    have hidx : j = j' := by
      apply Fin.ext
      have hlen := congrArg List.length hsecond
      rw [second.val.property, second'.val.property] at hlen
      omega
    subst j'
    congr 1
    exact Prod.ext (Subtype.ext (Subtype.ext hfirst)) (Subtype.ext (Subtype.ext hsecond))
  have hsurj : Function.Surjective (joinAtLastEmpty t queue) := by
    intro input
    obtain ⟨first, second, he, hf, hs⟩ := exists_last_empty_split input.val.val
    have hsq : run [] second = queue := by
      have hq := input.property
      rwa [← he, run_append, hf] at hq
    obtain ⟨d, hd⟩ := length_run first
    obtain ⟨j, hj⟩ := length_run second
    rw [hf, List.length_nil, zero_add] at hd
    rw [hsq] at hj
    have hlen := input.val.property
    rw [← he, List.length_append, hd, hj] at hlen
    have hidx : j < t + 1 := by omega
    refine ⟨⟨⟨j, hidx⟩,
      ⟨⟨first, by change first.length = 2 * (t - j); omega⟩, hf⟩,
      ⟨⟨second, by change second.length = 2 * j + queue.length; omega⟩, hsq, hs⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem length_eq_counts (bit : Bool) (input : List Bool) :
    input.length = input.count bit + input.count (!bit) := by
  induction input with
  | nil => rfl
  | cons hd tl ih =>
    cases bit <;> cases hd <;> simp at ih ⊢ <;> omega

private theorem twoRuns_count_head (bit : Bool) (a b : ℕ) :
    (twoRuns bit a b).count bit = a := by
  cases bit <;> simp [twoRuns, List.count_replicate]

private theorem twoRuns_count_tail (bit : Bool) (a b : ℕ) :
    (twoRuns bit a b).count (!bit) = b := by
  cases bit <;> simp [twoRuns, List.count_replicate]

/-- An input stays in the half-open stage exactly when it has yet to use the
last matching deletion. The empty input is included for a positive head length. -/
def StageOpen (bit : Bool) (l : ℕ) (input : List Bool) : Prop :=
  ∀ ⦃pre : List Bool⦄, pre <+: input → pre.count bit < l

private theorem stageOpen_iff (bit : Bool) (l : ℕ) (input : List Bool) :
    StageOpen bit l input ↔ input.count bit < l := by
  refine ⟨fun h => h ⟨[], by simp⟩, ?_⟩
  intro h pre hp
  obtain ⟨rest, hrest⟩ := hp
  rw [← hrest, List.count_append] at h
  omega

/-- Within a stage, every occurrence of the head bit deletes one head bit
and every occurrence of its complement appends one trailing bit. -/
theorem run_within_stage (bit : Bool) (l b : ℕ) (input : List Bool)
    (h : StageOpen bit l input) :
    run (twoRuns bit l b) input =
      twoRuns bit (l - input.count bit) (b + input.count (!bit)) := by
  rw [stageOpen_iff] at h
  induction input generalizing l b with
  | nil => simp
  | cons hd tl ih =>
    cases l with
    | zero => omega
    | succ l =>
      by_cases he : hd = bit
      · subst hd
        have hc : (bit :: tl).count bit = tl.count bit + 1 := by simp
        have hn : (bit :: tl).count (!bit) = tl.count (!bit) := by cases bit <;> simp
        rw [run_cons, step_match, ih l b (by omega), hc, hn]
        congr 1
        omega
      · have hb : hd = !bit := by cases bit <;> cases hd <;> simp_all
        subst hd
        have hc : ((!bit) :: tl).count bit = tl.count bit := by cases bit <;> simp
        have hn : ((!bit) :: tl).count (!bit) = tl.count (!bit) + 1 := by simp
        rw [run_cons, step_mismatch, ih (l + 1) (b + 1) (by omega), hc, hn]
        congr 1
        omega

/-- Appending the last matching deletion switches the stage color, and the
length at the switch is exactly the number of preceding mismatches. -/
theorem run_stage_exit (bit : Bool) (l : ℕ) (input : List Bool)
    (h : input.count bit = l) :
    run (twoRuns bit (l + 1) 0) (input ++ [bit]) =
      twoRuns (!bit) (input.count (!bit)) 0 := by
  rw [run_append, run_within_stage bit (l + 1) 0 input
    ((stageOpen_iff _ _ _).mpr (by omega)), h]
  simpa using step_last_match bit (input.count (!bit))

private theorem card_inputs_with_count (bit : Bool) (n k : ℕ) :
    Nat.card {input : List.Vector Bool n // input.val.count bit = k} = n.choose k := by
  classical
  let f (input : {input : List.Vector Bool n // input.val.count bit = k}) :
      {s : Finset (Fin n) // s.card = k} :=
    ⟨Finset.univ.filter (fun i => input.val.get i = bit), by
      rw [Fin.card_filter_univ_eq_vector_get_eq_count]
      exact input.property⟩
  have hi : Function.Injective f := by
    intro w w' hw
    apply Subtype.ext
    apply List.Vector.ext
    intro i
    have hm (v : {input : List.Vector Bool n // input.val.count bit = k}) :
        i ∈ (f v).val ↔ v.val.get i = bit := by simp [f]
    have he := (hm w).symm.trans (hw ▸ hm w')
    generalize w.val.get i = x at he ⊢
    generalize w'.val.get i = y at he ⊢
    cases bit <;> cases x <;> cases y <;> simp_all
  have hs : Function.Surjective f := by
    intro s
    let v : List.Vector Bool n := List.Vector.ofFn (fun i => if i ∈ s.val then bit else !bit)
    have hv : Finset.univ.filter (fun i => v.get i = bit) = s.val := by
      ext i
      by_cases h : i ∈ s.val <;> cases bit <;> simp [v, h]
    refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
    change v.toList.count bit = k
    rw [← Fin.card_filter_univ_eq_vector_get_eq_count, hv]
    exact s.property
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_eq_fintype_card]
  simp [Fintype.card_finset_len]

/-- From a monochromatic stage of length `a+d`, an input of length `d+b`
visits the word with run lengths `a,b` in the same stage exactly when the
input contains `b` mismatches. This includes a visit at stage entry. -/
theorem stage_visit_iff (bit : Bool) (a d b : ℕ) (ha : 0 < a)
    (input : List.Vector Bool (d + b)) :
    (StageOpen bit (a + d) input.val ∧
      run (twoRuns bit (a + d) 0) input.val = twoRuns bit a b) ↔
    input.val.count (!bit) = b := by
  have hlen := length_eq_counts bit input.val
  rw [input.property] at hlen
  constructor
  · rintro ⟨ho, hq⟩
    rw [run_within_stage _ _ _ _ ho, zero_add] at hq
    simpa only [twoRuns_count_tail] using congrArg (List.count (!bit)) hq
  · intro hn
    have hc : input.val.count bit = d := by omega
    have ho := (stageOpen_iff bit (a + d) input.val).mpr (by omega)
    refine ⟨ho, ?_⟩
    rw [run_within_stage _ _ _ _ ho, hc, hn, zero_add]
    congr 1
    omega

/-- The stage-conditional finite visit law has `(d+b).choose b` equally
weighted input words of length `d+b`. -/
theorem card_stage_visit (bit : Bool) (a d b : ℕ) (ha : 0 < a) :
    Nat.card {input : List.Vector Bool (d + b) //
      StageOpen bit (a + d) input.val ∧
        run (twoRuns bit (a + d) 0) input.val = twoRuns bit a b} =
      (d + b).choose b := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (stage_visit_iff bit a d b ha))]
  exact card_inputs_with_count (!bit) _ _

/-- Any visit to the specified word within a stage occurs at a fixed time,
including time zero when the stage starts at that word. -/
theorem stage_visit_length (bit : Bool) (l a b : ℕ) (input : List Bool)
    (hopen : StageOpen bit l input)
    (hvisit : run (twoRuns bit l 0) input = twoRuns bit a b) :
    a ≤ l ∧ input.length = (l - a) + b := by
  rw [run_within_stage _ _ _ _ hopen, zero_add] at hvisit
  have ha := congrArg (List.count bit) hvisit
  have hb := congrArg (List.count (!bit)) hvisit
  simp only [twoRuns_count_head] at ha
  simp only [twoRuns_count_tail] at hb
  have hlen := length_eq_counts bit input
  rw [stageOpen_iff] at hopen
  omega

/-- A completed stage consists of a half-open prefix followed by the final
matching deletion. The prefix has exactly `l` matches and `k` mismatches when
the stage starts at length `l+1` and exits at length `k`. -/
def StageExit (bit : Bool) (l k : ℕ) (input : List Bool) : Prop :=
  ∃ pre : List Bool, pre ++ [bit] = input ∧
    pre.count bit = l ∧ pre.count (!bit) = k

/-- The input length of a completed stage is its matches plus its mismatches. -/
theorem stageExit_length {bit : Bool} {l k : ℕ} {input : List Bool}
    (h : StageExit bit l k input) : input.length = l + k + 1 := by
  obtain ⟨pre, rfl, hm, hk⟩ := h
  simp [length_eq_counts bit pre, hm, hk]

/-- The queue at a completed stage has the opposite color and the specified
exit length. Exit length zero terminates the excursion. -/
theorem stage_exit_outcome {bit : Bool} {l k : ℕ} {input : List Bool}
    (h : StageExit bit l k input) :
    run (twoRuns bit (l + 1) 0) input = twoRuns (!bit) k 0 := by
  obtain ⟨pre, rfl, hm, hk⟩ := h
  rw [run_stage_exit _ _ _ hm, hk]

/-- The exact number of input words for the transition from stage length
`l+1` to length `k`. The final deletion is forced. -/
theorem card_stage_exit (bit : Bool) (l k : ℕ) :
    Nat.card {input : List.Vector Bool (l + k + 1) // StageExit bit l k input.val} =
      (l + k).choose k := by
  let appendMatch (x : {pre : List.Vector Bool (l + k) // pre.val.count (!bit) = k}) :
      {input : List.Vector Bool (l + k + 1) // StageExit bit l k input.val} :=
    ⟨⟨x.val.val ++ [bit], by simp [x.val.property]⟩, by
      have hl := length_eq_counts bit x.val.val
      have hn := x.val.property
      have hk := x.property
      exact ⟨x.val.val, rfl, by omega, hk⟩⟩
  have hi : Function.Injective appendMatch := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact (List.append_left_inj [bit]).mp
      (congrArg (fun w : {input : List.Vector Bool (l + k + 1) //
        StageExit bit l k input.val} => w.val.val) h)
  have hs : Function.Surjective appendMatch := by
    intro x
    obtain ⟨pre, hp, _, hk⟩ := x.property
    have hl := x.val.property
    rw [← hp, List.length_append] at hl
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hl
    refine ⟨⟨⟨pre, by omega⟩, hk⟩, Subtype.ext (Subtype.ext hp)⟩
  rw [← Nat.card_congr (Equiv.ofBijective appendMatch ⟨hi, hs⟩)]
  exact card_inputs_with_count (!bit) _ _

/-- A prefix before the last matching deletion belongs to the half-open stage. -/
theorem stageOpen_of_proper_prefix_exit {bit : Bool} {l k : ℕ} {pre input : List Bool}
    (hexit : StageExit bit l k input) (hpre : pre <+: input) (hlt : pre.length < input.length) :
    StageOpen bit (l + 1) pre := by
  obtain ⟨before, rfl, hm, _⟩ := hexit
  have hlen : pre.length ≤ before.length := by simp at hlt; omega
  have hprefix : pre <+: before := by
    rw [List.prefix_iff_eq_take] at hpre ⊢
    simpa only [List.take_append_of_le_length hlen] using hpre
  apply (stageOpen_iff _ _ _).mpr
  obtain ⟨rest, hrest⟩ := hprefix
  rw [← hrest, List.count_append] at hm
  omega

/-- Once the input consumes the last head bit, it splits at the first completed
stage. The completed part contains at least one bit. -/
theorem exists_stageExit_of_not_stageOpen (bit : Bool) (l : ℕ) (input : List Bool)
    (h : ¬ StageOpen bit (l + 1) input) :
    ∃ k pre rest, pre ++ rest = input ∧ StageExit bit l k pre := by
  induction input using List.reverseRecOn with
  | nil => simp [stageOpen_iff] at h
  | append_singleton input next ih =>
    by_cases ho : StageOpen bit (l + 1) input
    · rw [stageOpen_iff] at h ho
      rw [List.count_append] at h
      by_cases hb : next = bit
      · subst next
        simp at h
        exact ⟨input.count (!bit), input ++ [bit], [], by simp,
          input, rfl, by omega, rfl⟩
      · have hzero : [next].count bit = 0 := by simp [hb]
        omega
    · obtain ⟨k, pre, rest, rfl, hex⟩ := ih ho
      exact ⟨k, pre, rest ++ [next], by simp [List.append_assoc], hex⟩

/-- Two stage exits from the same entry state cannot occur at different
prefixes of one input. -/
theorem stageExit_prefix_unique {bit : Bool} {l k k' : ℕ} {pre pre' input : List Bool}
    (he : StageExit bit l k pre) (he' : StageExit bit l k' pre')
    (hp : pre <+: input) (hp' : pre' <+: input) : pre = pre' := by
  have not_open {m : ℕ} {w : List Bool} (hw : StageExit bit l m w) :
      ¬ StageOpen bit (l + 1) w := by
    obtain ⟨before, rfl, hm, _⟩ := hw
    simp [stageOpen_iff, hm]
  have eq_of_prefix {m m' : ℕ} {w w' : List Bool}
      (h₁ : StageExit bit l m w) (h₂ : StageExit bit l m' w') (h : w <+: w') : w = w' := by
    by_contra hn
    have hlt : w.length < w'.length := lt_of_le_of_ne h.length_le
      (fun heq => hn (h.eq_of_length heq))
    exact not_open h₁ (stageOpen_of_proper_prefix_exit h₂ h hlt)
  rcases List.prefix_or_prefix_of_prefix hp hp' with h | h
  · exact eq_of_prefix he he' h
  · exact (eq_of_prefix he' he h).symm

private def walkStep (position : ℤ) (up : Bool) : ℤ :=
  if up then position + 1 else position - 1

private def walkEnd (position : ℤ) (input : List Bool) : ℤ :=
  position + (input.count true : ℤ) - (input.count false : ℤ)

private theorem walkEnd_cons (position : ℤ) (bit : Bool) (input : List Bool) :
    walkEnd position (bit :: input) = walkEnd (walkStep position bit) input := by
  cases bit <;> simp [walkEnd, walkStep] <;> omega

/-- Choose the signed-walk step away from zero for a queue append and toward
zero for a deletion. At zero the incoming bit chooses between the two signs. -/
private def signedBit (queue : List Bool) (position : ℤ) (bit : Bool) : Bool :=
  match queue with
  | [] => bit
  | head :: _ => if (if position < 0 then !head else head) then !bit else bit

private theorem signedBit_involutive (queue : List Bool) (position : ℤ) :
    Function.Involutive (signedBit queue position) := by
  cases queue with
  | nil => intro bit; rfl
  | cons head tail =>
    intro bit
    by_cases h : position < 0 <;> cases head <;> simp [signedBit, h]

private def encodeWalk (queue : List Bool) (position : ℤ) : List Bool → List Bool
  | [] => []
  | bit :: input =>
    let up := signedBit queue position bit
    up :: encodeWalk (step queue bit) (walkStep position up) input

private def decodeWalk (queue : List Bool) (position : ℤ) : List Bool → List Bool
  | [] => []
  | up :: input =>
    let bit := signedBit queue position up
    bit :: decodeWalk (step queue bit) (walkStep position up) input

private theorem decode_encode_walk (queue : List Bool) (position : ℤ) (input : List Bool) :
    decodeWalk queue position (encodeWalk queue position input) = input := by
  induction input generalizing queue position with
  | nil => rfl
  | cons bit input ih =>
    simp [encodeWalk, decodeWalk, signedBit_involutive queue position bit, ih]

private theorem encode_decode_walk (queue : List Bool) (position : ℤ) (input : List Bool) :
    encodeWalk queue position (decodeWalk queue position input) = input := by
  induction input generalizing queue position with
  | nil => rfl
  | cons bit input ih =>
    simp [encodeWalk, decodeWalk, signedBit_involutive queue position bit, ih]

private theorem length_encodeWalk (queue : List Bool) (position : ℤ) (input : List Bool) :
    (encodeWalk queue position input).length = input.length := by
  induction input generalizing queue position with
  | nil => rfl
  | cons bit input ih => simp [encodeWalk, ih]

private theorem length_decodeWalk (queue : List Bool) (position : ℤ) (input : List Bool) :
    (decodeWalk queue position input).length = input.length := by
  rw [← length_encodeWalk queue position (decodeWalk queue position input), encode_decode_walk]

private theorem signedBit_step (queue : List Bool) (position : ℤ) (bit : Bool)
    (h : position.natAbs = queue.length) :
    (walkStep position (signedBit queue position bit)).natAbs = (step queue bit).length := by
  cases queue with
  | nil =>
    simp at h
    subst position
    cases bit <;> decide
  | cons head tail =>
    have hne : position ≠ 0 := by
      intro he
      simp [he] at h
    change position.natAbs = tail.length + 1 at h
    by_cases hsign : position < 0 <;> cases head <;> cases bit <;>
      simp [signedBit, hsign, walkStep, step, List.length_append] <;> omega

private theorem encodeWalk_end (queue : List Bool) (position : ℤ) (input : List Bool)
    (h : position.natAbs = queue.length) :
    (walkEnd position (encodeWalk queue position input)).natAbs = (run queue input).length := by
  induction input generalizing queue position with
  | nil => simpa [encodeWalk, walkEnd] using h
  | cons bit input ih =>
    rw [encodeWalk, walkEnd_cons, run_cons]
    exact ih _ _ (signedBit_step queue position bit h)

private theorem empty_iff_encoded_count (t : ℕ) (input : List.Vector Bool (2 * t)) :
    run [] input.val = [] ↔ (encodeWalk [] 0 input.val).count true = t := by
  have he := encodeWalk_end [] 0 input.val rfl
  have hl := length_eq_counts true (encodeWalk [] 0 input.val)
  rw [length_encodeWalk, input.property] at hl
  simp only [Bool.not_true] at hl
  have hg : (run [] input.val).length = 0 ↔
      walkEnd 0 (encodeWalk [] 0 input.val) = 0 := by
    rw [← he, Int.natAbs_eq_zero]
  rw [← List.length_eq_zero_iff, hg]
  simp only [walkEnd, zero_add]
  omega

/-- The signed walk obtained by encoding the successive bits has magnitude
equal to the queue length. Its balanced sign sequences count the empty visits. -/
theorem card_ending_empty (t : ℕ) :
    Nat.card (Ending (2 * t) []) = (2 * t).choose t := by
  let f (x : Ending (2 * t) []) :
      {v : List.Vector Bool (2 * t) // v.val.count true = t} :=
    ⟨⟨encodeWalk [] 0 x.val.val,
      (length_encodeWalk [] 0 x.val.val).trans x.val.property⟩,
      (empty_iff_encoded_count t x.val).mp x.property⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun w : {v : List.Vector Bool (2 * t) // v.val.count true = t} =>
      decodeWalk [] 0 w.val.val) h
    simpa only [f, decode_encode_walk] using he
  have hs : Function.Surjective f := by
    intro x
    let input : List.Vector Bool (2 * t) :=
      ⟨decodeWalk [] 0 x.val.val, (length_decodeWalk [] 0 x.val.val).trans x.val.property⟩
    have h : run [] input.val = [] := by
      apply (empty_iff_encoded_count t input).mpr
      simpa only [input, encode_decode_walk] using x.property
    exact ⟨⟨input, h⟩, Subtype.ext (Subtype.ext (encode_decode_walk [] 0 x.val.val))⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)]
  exact card_inputs_with_count true _ _

private def walkHitsZero (position : ℤ) : List Bool → Prop
  | [] => position = 0
  | bit :: input => position = 0 ∨ walkHitsZero (walkStep position bit) input

private def queueHitsEmpty (queue : List Bool) : List Bool → Prop
  | [] => queue = []
  | bit :: input => queue = [] ∨ queueHitsEmpty (step queue bit) input

private theorem queueHitsEmpty_iff (queue input : List Bool) :
    queueHitsEmpty queue input ↔ ∃ pre : List Bool, pre <+: input ∧ run queue pre = [] := by
  induction input generalizing queue with
  | nil => simp [queueHitsEmpty]
  | cons bit input ih =>
    simp only [queueHitsEmpty, ih, List.prefix_cons_iff]
    constructor
    · rintro (h | ⟨pre, hp, he⟩)
      · exact ⟨[], Or.inl rfl, h⟩
      · exact ⟨bit :: pre, Or.inr ⟨pre, rfl, hp⟩, he⟩
    · rintro ⟨_, rfl | ⟨pre, rfl, hp⟩, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨pre, hp, he⟩

private theorem walkHitsZero_encode (queue : List Bool) (position : ℤ) (input : List Bool)
    (h : position.natAbs = queue.length) :
    walkHitsZero position (encodeWalk queue position input) ↔ queueHitsEmpty queue input := by
  have zero_iff (q : List Bool) (z : ℤ) (hz : z.natAbs = q.length) :
      z = 0 ↔ q = [] := by rw [← Int.natAbs_eq_zero, hz, List.length_eq_zero_iff]
  induction input generalizing queue position with
  | nil => exact zero_iff queue position h
  | cons bit input ih =>
    simp only [encodeWalk, walkHitsZero, queueHitsEmpty, zero_iff queue position h]
    exact or_congr Iff.rfl (ih _ _ (signedBit_step queue position bit h))

private theorem not_walkHitsZero_pos (position : ℤ) (input : List Bool)
    (hp : 0 < position) (hs : ¬ walkHitsZero position input) :
    0 < walkEnd position input := by
  induction input generalizing position with
  | nil => simpa [walkEnd] using hp
  | cons bit input ih =>
    rw [walkEnd_cons]
    have hn : ¬ walkHitsZero (walkStep position bit) input :=
      fun he => hs (Or.inr he)
    have hne (z : ℤ) (w : List Bool) : ¬ walkHitsZero z w → z ≠ 0 := by
      cases w <;> simp [walkHitsZero] <;> tauto
    apply ih _ _ hn
    have hnonzero := hne _ _ hn
    cases bit <;> simp [walkStep] at hnonzero ⊢ <;> omega

private theorem walkHitsZero_of_nonpos_of_pos (position : ℤ) (input : List Bool)
    (hp : position ≤ 0) (he : 0 < walkEnd position input) :
    walkHitsZero position input := by
  induction input generalizing position with
  | nil => simp [walkEnd] at he; omega
  | cons bit input ih =>
    rw [walkEnd_cons] at he
    by_cases hz : position = 0
    · exact Or.inl hz
    · apply Or.inr
      apply ih _ _ he
      cases bit <;> simp [walkStep] <;> omega

private def reflectToZero (position : ℤ) : List Bool → List Bool
  | [] => []
  | bit :: input =>
    if position = 0 then bit :: input
    else (!bit) :: reflectToZero (walkStep position bit) input

private theorem walkStep_neg (position : ℤ) (bit : Bool) :
    walkStep (-position) (!bit) = -(walkStep position bit) := by
  cases bit <;> simp [walkStep] <;> omega

private theorem length_reflectToZero (position : ℤ) (input : List Bool) :
    (reflectToZero position input).length = input.length := by
  induction input generalizing position with
  | nil => rfl
  | cons bit input ih =>
    by_cases h : position = 0 <;> simp [reflectToZero, h, ih]

private theorem reflectToZero_twice (position : ℤ) (input : List Bool) :
    reflectToZero (-position) (reflectToZero position input) = input := by
  induction input generalizing position with
  | nil => rfl
  | cons bit input ih =>
    by_cases h : position = 0
    · simp [reflectToZero, h]
    · simp [reflectToZero, h, walkStep_neg, ih]

private theorem walkEnd_reflectToZero (position : ℤ) (input : List Bool)
    (h : walkHitsZero position input) :
    walkEnd (-position) (reflectToZero position input) = walkEnd position input := by
  induction input generalizing position with
  | nil => simp [walkHitsZero] at h; simp [h, walkEnd, reflectToZero]
  | cons bit input ih =>
    by_cases hz : position = 0
    · simp [reflectToZero, hz]
    · have ht : walkHitsZero (walkStep position bit) input := h.resolve_left hz
      simpa only [reflectToZero, ite_eq_right hz, walkEnd_cons, walkStep_neg] using ih _ ht

private theorem walkHitsZero_reflectToZero (position : ℤ) (input : List Bool) :
    walkHitsZero (-position) (reflectToZero position input) ↔ walkHitsZero position input := by
  induction input generalizing position with
  | nil => simp [reflectToZero, walkHitsZero]
  | cons bit input ih =>
    by_cases hz : position = 0
    · simp [reflectToZero, walkHitsZero, hz]
    · simp [reflectToZero, walkHitsZero, hz, walkStep_neg, ih]

private abbrev WalkEnding (n : ℕ) (start finish : ℤ) :=
  {input : List.Vector Bool n // walkEnd start input.val = finish}

private theorem card_no_hit_walk (n : ℕ) (finish : ℤ) (hf : 0 < finish) :
    Nat.card {w : WalkEnding n 1 finish // ¬ walkHitsZero 1 w.val.val} =
      Nat.card (WalkEnding n 1 finish) - Nat.card (WalkEnding n (-1) finish) := by
  classical
  have eqv : {w : WalkEnding n 1 finish // walkHitsZero 1 w.val.val} ≃ WalkEnding n (-1) finish :=
    { toFun := fun w => ⟨⟨reflectToZero 1 w.val.val.val,
        (length_reflectToZero _ _).trans w.val.val.property⟩,
        (walkEnd_reflectToZero _ _ w.property).trans w.val.property⟩
      invFun := fun w =>
        have hh := walkHitsZero_of_nonpos_of_pos (-1) w.val.val (by decide) (by rw [w.property]; exact hf)
        have he := (walkEnd_reflectToZero _ _ hh).trans w.property
        ⟨⟨⟨reflectToZero (-1) w.val.val,
          (length_reflectToZero _ _).trans w.val.property⟩, he⟩,
          (walkHitsZero_reflectToZero (-1) w.val.val).mpr hh
        ⟩
      left_inv := by
        intro w
        exact Subtype.ext (Subtype.ext (Subtype.ext (reflectToZero_twice 1 w.val.val.val)))
      right_inv := by
        intro w
        apply Subtype.ext
        apply Subtype.ext
        change reflectToZero 1 (reflectToZero (-1) w.val.val) = w.val.val
        simpa using reflectToZero_twice (-1) w.val.val }
  have h := Nat.card_congr (Equiv.sumCompl (fun w : WalkEnding n 1 finish => walkHitsZero 1 w.val.val))
  rw [Nat.card_sum, Nat.card_congr eqv] at h
  omega

private def excursionWalk (n : ℕ) (queue : List Bool) :
    ExcursionEnding (n + 1) queue →
      Bool × {w : WalkEnding n 1 (queue.length : ℤ) // ¬ walkHitsZero 1 w.val.val}
  | ⟨⟨bit :: input, hlen⟩, hend, hstay⟩ =>
    have hno : ¬ walkHitsZero 1 (encodeWalk [bit] 1 input) := by
      rw [walkHitsZero_encode [bit] 1 input rfl, queueHitsEmpty_iff]
      rintro ⟨pre, hp, he⟩
      exact hstay (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (List.cons_ne_nil _ _) he
    have hpos := not_walkHitsZero_pos 1 (encodeWalk [bit] 1 input) (by decide) hno
    have he : run [bit] input = queue := hend
    have habs : (walkEnd 1 (encodeWalk [bit] 1 input)).natAbs = queue.length :=
      (encodeWalk_end [bit] 1 input rfl).trans (congrArg List.length he)
    ⟨bit, ⟨⟨⟨encodeWalk [bit] 1 input, by rw [length_encodeWalk]; exact Nat.succ.inj hlen⟩,
      by
        change walkEnd 1 (encodeWalk [bit] 1 input) = (queue.length : ℤ)
        have hcast := Int.natAbs_of_nonneg hpos.le
        rw [habs] at hcast
        exact hcast.symm⟩, hno⟩⟩

/-- The first-excursion count is bounded by twice the ballot count for the
length walk from one. The factor two accounts for the two initial bits. -/
theorem card_excursionEnding_le_ballot (j : ℕ) (queue : List Bool) (h : queue ≠ []) :
    Nat.card (ExcursionEnding (2 * j + queue.length) queue) ≤
      2 * ((2 * j + (queue.length - 1)).choose j -
        (2 * j + (queue.length - 1)).choose (j + queue.length)) := by
  let n := 2 * j + (queue.length - 1)
  have hpos : 0 < queue.length := List.length_pos_iff.mpr h
  have hlen : 2 * j + queue.length = n + 1 := by dsimp [n]; omega
  rw [hlen]
  have hi : Function.Injective (excursionWalk n queue) := by
    rintro ⟨⟨input, hn⟩, he, hp⟩ ⟨⟨input', hn'⟩, he', hp'⟩ hh
    rcases input with _ | ⟨bit, input⟩
    · simp at hn
    rcases input' with _ | ⟨bit', input'⟩
    · simp at hn'
    · have hbit := congrArg Prod.fst hh
      change bit = bit' at hbit
      subst bit'
      have htail := congrArg (fun x : Bool ×
          {w : WalkEnding n 1 (queue.length : ℤ) // ¬ walkHitsZero 1 w.val.val} =>
          decodeWalk [bit] 1 x.2.val.val.val) hh
      have ht : input = input' := by
        simpa only [excursionWalk, decode_encode_walk] using htail
      exact Subtype.ext (Subtype.ext (congrArg (List.cons bit) ht))
  have hb := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod, card_no_hit_walk _ _ (by omega)] at hb
  have hfirst (w : List.Vector Bool n) :
      walkEnd 1 w.val = (queue.length : ℤ) ↔ w.val.count false = j := by
    have hl := length_eq_counts true w.val
    rw [w.property] at hl
    simp only [Bool.not_true] at hl
    dsimp [n] at hl
    unfold walkEnd
    omega
  have hsecond (w : List.Vector Bool n) :
      walkEnd (-1) w.val = (queue.length : ℤ) ↔ w.val.count true = j + queue.length := by
    have hl := length_eq_counts true w.val
    rw [w.property] at hl
    simp only [Bool.not_true] at hl
    dsimp [n] at hl
    unfold walkEnd
    omega
  have hBool : Nat.card Bool = 2 := by simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfirst), card_inputs_with_count,
    Nat.card_congr (Equiv.subtypeEquivRight hsecond), card_inputs_with_count,
    hBool] at hb
  exact hb

end D5.S3.Combinatorics.Probability.HePostGreedyQueue
