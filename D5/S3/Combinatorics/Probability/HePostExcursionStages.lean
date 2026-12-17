/- GID: D5/S3/Combinatorics/Probability/HePostExcursionStages
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/HePostExcursionStages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The stage decomposition of visits in the first He–Post queue excursion. -/

import D5.S3.Combinatorics.Probability.HePostRenewalLimit
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Finite visits are decomposed at each final matching deletion. -/

namespace D5.S3.Combinatorics.Probability.HePostGreedyQueue

open Filter
open scoped ENNReal Topology

private def StaysNonempty (start input : List Bool) : Prop :=
  ∀ ⦃pre : List Bool⦄, pre <+: input → run start pre ≠ []

private theorem stays_append (start first second : List Bool) :
    StaysNonempty start (first ++ second) ↔
      StaysNonempty start first ∧ StaysNonempty (run start first) second := by
  constructor
  · intro h
    constructor
    · intro pre hp
      exact h (hp.trans ⟨second, rfl⟩)
    · intro pre hp
      obtain ⟨rest, hrest⟩ := hp
      rw [← run_append]
      exact h ⟨rest, by rw [List.append_assoc, hrest]⟩
  · rintro ⟨hf, hs⟩ pre hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append _ _) with h | h
    · exact hf h
    · obtain ⟨tail, rfl⟩ := h
      obtain ⟨rest, hrest⟩ := hp
      have htail : tail <+: second := by
        refine ⟨rest, (List.append_right_inj first).mp ?_⟩
        simpa only [List.append_assoc] using hrest
      rw [run_append]
      exact hs htail

private theorem open_safe {bit : Bool} {l : ℕ} {input : List Bool}
    (h : StageOpen bit l input) : StaysNonempty (twoRuns bit l 0) input := by
  intro pre hp
  have ho : StageOpen bit l pre := fun _ hpre => h (hpre.trans hp)
  have hcount := h hp
  rw [run_within_stage _ _ _ _ ho]
  intro he
  have hlen := congrArg List.length he
  simp only [twoRuns, List.length_append, List.length_replicate, List.length_nil] at hlen
  omega

private theorem exit_safe {bit : Bool} {l k : ℕ} {input : List Bool}
    (h : StageExit bit l (k + 1) input) :
    StaysNonempty (twoRuns bit (l + 1) 0) input := by
  intro pre hp
  by_cases hlen : pre.length < input.length
  · exact open_safe (stageOpen_of_proper_prefix_exit h hp hlen) ⟨[], by simp⟩
  · rw [hp.eq_of_length_le (by omega), stage_exit_outcome h]
    simp [twoRuns, List.replicate_succ]

private abbrev ExitWords (bit : Bool) (l k : ℕ) :=
  {v : List.Vector Bool (l + k + 1) // StageExit bit l k v.val}

private def VisitTrace (target : List Bool) : ℕ → Bool → ℕ → Type
  | 0, bit, l => {s : List Bool // StageOpen bit (l + 1) s ∧ run (twoRuns bit (l + 1) 0) s = target}
  | h + 1, bit, l => Σ k : ℕ, ExitWords bit l (k + 1) × VisitTrace target h (!bit) k

private def traceInput (target : List Bool) :
    (h : ℕ) → (bit : Bool) → (l : ℕ) → VisitTrace target h bit l → List Bool
  | 0, _, _, s => s.val
  | h + 1, bit, _, ⟨k, pre, tail⟩ => pre.val.val ++ traceInput target h (!bit) k tail

private theorem trace_valid (target : List Bool) (h : ℕ) (bit : Bool) (l : ℕ)
    (x : VisitTrace target h bit l) :
    StaysNonempty (twoRuns bit (l + 1) 0) (traceInput target h bit l x) ∧
      run (twoRuns bit (l + 1) 0) (traceInput target h bit l x) = target := by
  induction h generalizing bit l with
  | zero =>
    change StaysNonempty (twoRuns bit (l + 1) 0) x.val ∧
      run (twoRuns bit (l + 1) 0) x.val = target
    exact ⟨open_safe x.property.1, x.property.2⟩
  | succ h ih =>
    rcases x with ⟨k, pre, tail⟩
    simp only [traceInput, stays_append, run_append, stage_exit_outcome pre.property]
    exact ⟨⟨exit_safe pre.property, (ih _ _ tail).1⟩, (ih _ _ tail).2⟩

private theorem exists_trace (target : List Bool) (bit : Bool) (l : ℕ) (input : List Bool)
    (hs : StaysNonempty (twoRuns bit (l + 1) 0) input)
    (he : run (twoRuns bit (l + 1) 0) input = target) :
    ∃ h, ∃ tr : VisitTrace target h bit l, traceInput target h bit l tr = input := by
  generalize hl : input.length = n
  induction n using Nat.strong_induction_on generalizing bit l input with
  | h n ih =>
    by_cases ho : StageOpen bit (l + 1) input
    · exact ⟨0, ⟨input, ho, he⟩, rfl⟩
    · obtain ⟨k, pre, tail, rfl, hx⟩ := exists_stageExit_of_not_stageOpen bit l input ho
      have hshift := stage_exit_outcome hx
      have hlen := stageExit_length hx
      have hk : k ≠ 0 := by
        intro hk
        apply hs (List.prefix_append _ _)
        rw [hshift, hk]
        rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [stays_append, hshift] at hs
      rw [run_append, hshift] at he
      have hlt : tail.length < n := by rw [List.length_append] at hl; omega
      obtain ⟨h, tr, ht⟩ := ih tail.length hlt (!bit) k tail hs.2 he rfl
      exact ⟨h + 1, ⟨k, ⟨⟨pre, hlen⟩, hx⟩, tr⟩, by simp [traceInput, ht]⟩

private theorem stageExit_not_open {bit : Bool} {l k : ℕ} {pre : List Bool}
    (h : StageExit bit l k pre) : ¬ StageOpen bit (l + 1) pre := by
  obtain ⟨before, rfl, hm, _⟩ := h
  intro ho
  have hc := ho (List.prefix_rfl : before ++ [bit] <+: before ++ [bit])
  simp [hm] at hc

private theorem trace_injective (target : List Bool) (bit : Bool) (l : ℕ) :
    Function.Injective (fun x : Σ h, VisitTrace target h bit l =>
      traceInput target x.1 bit l x.2) := by
  have aux (h h' : ℕ) (bit : Bool) (l : ℕ)
      (x : VisitTrace target h bit l) (y : VisitTrace target h' bit l)
      (he : traceInput target h bit l x = traceInput target h' bit l y) :
      (⟨h, x⟩ : Σ h, VisitTrace target h bit l) = ⟨h', y⟩ := by
    induction h generalizing h' bit l with
    | zero =>
      cases h' with
      | zero =>
        have hx : x = y := Subtype.ext he
        rw [hx]
      | succ h' =>
        rcases y with ⟨k, pre, tail⟩
        have hp : pre.val.val <+: x.val := ⟨traceInput target h' (!bit) k tail, he.symm⟩
        exact False.elim (stageExit_not_open pre.property fun _ h => x.property.1 (h.trans hp))
    | succ h ih =>
      rcases x with ⟨k, pre, tail⟩
      cases h' with
      | zero =>
        have hp : pre.val.val <+: y.val := ⟨traceInput target h (!bit) k tail, he⟩
        exact False.elim (stageExit_not_open pre.property fun _ h => y.property.1 (h.trans hp))
      | succ h' =>
        rcases y with ⟨k', pre', tail'⟩
        change pre.val.val ++ traceInput target h (!bit) k tail =
          pre'.val.val ++ traceInput target h' (!bit) k' tail' at he
        have hpre := stageExit_prefix_unique pre.property pre'.property
          (List.prefix_append _ _) ⟨_, he.symm⟩
        have hk : k = k' := by
          have hl := congrArg List.length hpre
          rw [pre.val.property, pre'.val.property] at hl
          omega
        subst k'
        have hp : pre = pre' := Subtype.ext (Subtype.ext hpre)
        subst pre'
        have ht := ih h' (!bit) k tail tail' ((List.append_right_inj _).mp he)
        cases ht
        rfl
  intro x y he
  exact aux x.1 y.1 bit l x.2 y.2 he

private abbrev ExcursionWord (target : List Bool) :=
  {input : List Bool // run [] input = target ∧ NoReturn input}

private theorem noReturn_cons (bit : Bool) (input : List Bool) :
    NoReturn (bit :: input) ↔ StaysNonempty [bit] input := by
  constructor
  · intro h pre hp
    exact h (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (List.cons_ne_nil _ _)
  · intro h pre hp hn
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨tail, rfl, ht⟩
    · exact False.elim (hn rfl)
    · exact h ht

private noncomputable def excursionTraceEquiv (target : List Bool) (hn : target ≠ []) :
    (Σ bit : Bool, Σ h : ℕ, VisitTrace target h bit 0) ≃ ExcursionWord target :=
  Equiv.ofBijective (fun x =>
    have h := trace_valid target x.2.1 x.1 0 x.2.2
    ⟨x.1 :: traceInput target x.2.1 x.1 0 x.2.2, h.2, (noReturn_cons _ _).mpr h.1⟩) (by
    constructor
    · rintro ⟨bit, x⟩ ⟨bit', y⟩ h
      have he := congrArg Subtype.val h
      injection he with hb ht
      change bit = bit' at hb
      subst bit'
      have hxy : x = y := trace_injective target bit 0 ht
      subst y
      rfl
    · rintro ⟨_ | ⟨bit, input⟩, he, hs⟩
      · exact False.elim (hn he.symm)
      · obtain ⟨h, tr, htr⟩ := exists_trace target bit 0 input ((noReturn_cons _ _).mp hs) he
        exact ⟨⟨bit, h, tr⟩, Subtype.ext (congrArg (List.cons bit) htr)⟩)

private noncomputable def excursionLengthEquiv (target : List Bool) :
    (Σ j : ℕ, ExcursionEnding (2 * j + target.length) target) ≃ ExcursionWord target :=
  Equiv.ofBijective (fun x => ⟨x.2.val.val, x.2.property⟩) (by
    constructor
    · rintro ⟨j, x⟩ ⟨j', y⟩ he
      have hbits : x.val.val = y.val.val := congrArg Subtype.val he
      have hn := congrArg List.length hbits
      rw [x.val.property, y.val.property] at hn
      obtain rfl : j = j' := by omega
      obtain rfl : x = y := Subtype.ext (Subtype.ext hbits)
      rfl
    · intro x
      obtain ⟨j, hj⟩ := length_run x.val
      rw [x.property.1] at hj
      exact ⟨⟨j, ⟨⟨x.val, by omega⟩, x.property⟩⟩, rfl⟩)

private noncomputable def bitWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 : ℝ) ^ n)

private theorem bitWeight_add (m n : ℕ) : bitWeight (m + n) = bitWeight m * bitWeight n := by
  rw [bitWeight, bitWeight, bitWeight, pow_add, ← one_div_mul_one_div,
    ENNReal.ofReal_mul (by positivity)]

private theorem tsum_vector_weight (n : ℕ) (p : List.Vector Bool n → Prop) :
    (∑' _ : {input // p input}, bitWeight n) =
      ENNReal.ofReal (Nat.card {input // p input} / (2 : ℝ) ^ n) := by
  classical
  let : Fintype {input // p input} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_eq_nat_card, bitWeight, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), mul_one_div]

private theorem tsum_r_ofReal (target : List Bool) :
    (∑' input : ExcursionWord target, bitWeight input.val.length) =
      ∑' j, ENNReal.ofReal (r j target) := by
  rw [← (excursionLengthEquiv target).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro j
  change (∑' input : ExcursionEnding (2 * j + target.length) target,
    bitWeight input.val.val.length) = _
  calc
    _ = ∑' _ : ExcursionEnding (2 * j + target.length) target,
        bitWeight (2 * j + target.length) := by
      exact tsum_congr fun input => congrArg bitWeight input.val.property
    _ = _ := tsum_vector_weight _ _

private noncomputable def traceWeight (target : List Bool) (h : ℕ) (bit : Bool) (l : ℕ) : ℝ≥0∞ :=
  ∑' tr : VisitTrace target h bit l, bitWeight (traceInput target h bit l tr).length

private noncomputable def stageOperator (f : Bool → ℕ → ℝ≥0∞) (bit : Bool) (l : ℕ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (exitMass l (k + 1)) * f (!bit) k

private theorem traceWeight_succ (target : List Bool) (h : ℕ) (bit : Bool) (l : ℕ) :
    traceWeight target (h + 1) bit l = stageOperator (traceWeight target h) bit l := by
  unfold traceWeight stageOperator
  change (∑' tr : Σ k : ℕ, ExitWords bit l (k + 1) × VisitTrace target h (!bit) k, _) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  rw [ENNReal.tsum_prod']
  change (∑' pre : ExitWords bit l (k + 1), ∑' tr : VisitTrace target h (!bit) k,
    bitWeight ((pre.val.val ++ traceInput target h (!bit) k tr).length)) = _
  simp only [List.length_append, bitWeight_add, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 1
  calc
    _ = ∑' _ : ExitWords bit l (k + 1), bitWeight (l + (k + 1) + 1) :=
      tsum_congr fun input => congrArg bitWeight input.val.property
    _ = _ := by rw [tsum_vector_weight, exitMass_eq_count bit l (k + 1)]

private noncomputable def startMass (h l : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2 : ℝ) * lengthMass h l)

private noncomputable def stageAverage (h : ℕ) (f : Bool → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' bit : Bool, ∑' l, startMass h l * f bit l

private theorem startMass_succ (h k : ℕ) :
    (∑' l, startMass h l * ENNReal.ofReal (exitMass l (k + 1))) = startMass (h + 1) k := by
  have hs := (hasSum_lengthMass_mul_exitMass h k).mul_left (1 / 2 : ℝ)
  have hp (l : ℕ) : 0 ≤ (1 / 2 : ℝ) * lengthMass h l := by unfold lengthMass; positivity
  simp_rw [startMass, ← ENNReal.ofReal_mul (hp _), mul_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by unfold lengthMass exitMass; positivity)
    hs.summable, hs.tsum_eq]

private theorem stageAverage_step (h : ℕ) (f : Bool → ℕ → ℝ≥0∞) :
    stageAverage h (stageOperator f) = stageAverage (h + 1) f := by
  unfold stageAverage stageOperator
  calc
    _ = ∑' bit : Bool, ∑' k, ∑' l,
        (startMass h l * ENNReal.ofReal (exitMass l (k + 1))) * f (!bit) k := by
      apply tsum_congr
      intro bit
      simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
      exact ENNReal.tsum_comm
    _ = ∑' bit : Bool, ∑' k, startMass (h + 1) k * f (!bit) k := by
      simp_rw [ENNReal.tsum_mul_right, startMass_succ]
    _ = _ := by
      exact Equiv.tsum_eq Equiv.boolNot (fun bit => ∑' k, startMass (h + 1) k * f bit k)

private theorem stageAverage_trace (target : List Bool) (h e : ℕ) :
    stageAverage e (traceWeight target h) = stageAverage (e + h) (traceWeight target 0) := by
  induction h generalizing e with
  | zero => simp
  | succ h ih =>
    have he : traceWeight target (h + 1) = stageOperator (traceWeight target h) := by
      funext bit l
      exact traceWeight_succ target h bit l
    rw [he, stageAverage_step, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem stageAverage_zero (f : Bool → ℕ → ℝ≥0∞) :
    stageAverage 0 f = ∑' bit : Bool, bitWeight 1 * f bit 0 := by
  unfold stageAverage
  apply tsum_congr
  intro bit
  rw [tsum_eq_single 0]
  · norm_num [startMass, lengthMass, bitWeight]
  · intro l hl
    simp [startMass, lengthMass, zero_pow hl]

private theorem tsum_excursion_eq_stageAverage (target : List Bool) (hn : target ≠ []) :
    (∑' j, ENNReal.ofReal (r j target)) =
      ∑' h, stageAverage h (traceWeight target 0) := by
  rw [← tsum_r_ofReal, ← (excursionTraceEquiv target hn).tsum_eq, ENNReal.tsum_sigma']
  change (∑' bit : Bool, ∑' x : Σ h, VisitTrace target h bit 0,
    bitWeight ((bit :: traceInput target x.1 bit 0 x.2).length)) = _
  simp only [List.length_cons, ENNReal.tsum_sigma']
  calc
    _ = ∑' bit : Bool, ∑' h, bitWeight 1 * traceWeight target h bit 0 := by
      simp only [Nat.add_comm _ (1 : ℕ), bitWeight_add,
        ENNReal.tsum_mul_left, traceWeight]
    _ = ∑' h, ∑' bit : Bool, bitWeight 1 * traceWeight target h bit 0 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro h
      rw [← stageAverage_zero, stageAverage_trace, Nat.zero_add]

private theorem head_twoRuns (bit : Bool) (a b : ℕ) (ha : 0 < a) :
    (twoRuns bit a b).head? = some bit := by
  cases a with
  | zero => omega
  | succ a => simp [twoRuns, List.replicate_succ]

private theorem traceWeight_wrong_color (bit color : Bool) (a b l : ℕ)
    (ha : 0 < a) (hc : color ≠ bit) :
    traceWeight (twoRuns bit a b) 0 color l = 0 := by
  have : IsEmpty (VisitTrace (twoRuns bit a b) 0 color l) := ⟨fun x => by
    have hn := x.property.1 (List.prefix_rfl : x.val <+: x.val)
    have hq := (run_within_stage color (l + 1) 0 x.val x.property.1).symm.trans x.property.2
    have hh := congrArg List.head? hq
    rw [head_twoRuns _ _ _ (by omega), head_twoRuns _ _ _ ha] at hh
    exact hc (Option.some.inj hh)⟩
  simp [traceWeight]

private theorem traceWeight_short (bit : Bool) (a b l : ℕ) (hl : l + 1 < a) :
    traceWeight (twoRuns bit a b) 0 bit l = 0 := by
  have : IsEmpty (VisitTrace (twoRuns bit a b) 0 bit l) := ⟨fun x => by
    have hp := (stage_visit_length bit (l + 1) a b x.val x.property.1 x.property.2).1
    omega⟩
  simp [traceWeight]

private theorem traceWeight_visit (bit : Bool) (a b d : ℕ) (ha : 0 < a) :
    traceWeight (twoRuns bit a b) 0 bit (a - 1 + d) = ENNReal.ofReal (visitMass d b) := by
  let p (x : List Bool) := StageOpen bit (a + d) x ∧ run (twoRuns bit (a + d) 0) x = twoRuns bit a b
  have hlen {x : List Bool} (hx : p x) : x.length = d + b := by
    have h := (stage_visit_length bit (a + d) a b x hx.1 hx.2).2
    omega
  let e : {x : List.Vector Bool (d + b) // p x.val} ≃ {x : List Bool // p x} :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hlen x.property⟩, x.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  unfold traceWeight
  simp only [VisitTrace, traceInput]
  rw [show a - 1 + d + 1 = a + d by omega]
  change (∑' x : {x : List Bool // p x}, bitWeight x.val.length) = _
  rw [← e.tsum_eq]
  calc
    _ = ∑' _ : {x : List.Vector Bool (d + b) // p x.val}, bitWeight (d + b) :=
      tsum_congr fun x => congrArg bitWeight x.val.property
    _ = _ := by rw [tsum_vector_weight, visitMass_eq_count bit a d b ha]

private theorem stageAverage_visit (bit : Bool) (h a b : ℕ) (ha : 0 < a) :
    stageAverage h (traceWeight (twoRuns bit a b) 0) = ENNReal.ofReal (stageContribution h a b) := by
  unfold stageAverage
  rw [tsum_eq_single bit]
  · let f := fun l => startMass h l * traceWeight (twoRuns bit a b) 0 bit l
    change (∑' l, f l) = _
    have hshort : ∑ l : Fin (a - 1), f l.val = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have hs := l.isLt
      simp [f, traceWeight_short bit a b l.val (by omega)]
    rw [← Equiv.tsum_eq (finSumNatEquiv (a - 1)) f,
      Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [finSumNatEquiv_apply_left, finSumNatEquiv_apply_right,
      tsum_fintype, hshort, zero_add]
    have hs := hasSum_lengthMass_mul_visitMass h a b ha
    have hf (d : ℕ) : f (a - 1 + d) =
        ENNReal.ofReal ((1 / 2 : ℝ) * lengthMass h (a - 1 + d) * visitMass d b) := by
      unfold f
      rw [traceWeight_visit bit a b d ha, startMass]
      have hm : 0 ≤ (1 / 2 : ℝ) * lengthMass h (a - 1 + d) := by
        unfold lengthMass
        positivity
      exact (ENNReal.ofReal_mul hm).symm
    simp_rw [hf]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by unfold lengthMass visitMass; positivity)
      hs.summable, hs.tsum_eq]
  · intro color hc
    simp_rw [traceWeight_wrong_color bit color a b _ ha hc, mul_zero, tsum_zero]

private theorem summable_stageContribution (a b : ℕ) (ha : 0 < a) :
    Summable (fun h => stageContribution h a b) := by
  have hs : Summable (fun h : ℕ => 1 / ((h : ℝ) + 1) ^ (2 : ℕ)) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    have hp (h : ℕ) : 0 < (h : ℝ) + 1 := by positivity
    simpa only [abs_of_pos (hp _), show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast] using hs
  refine hs.of_nonneg_of_le (fun h => by unfold stageContribution; positivity) (fun h => ?_)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold stageContribution
  simp only [Nat.add_one_sub_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, pow_succ ((h : ℝ) + 1) a, pow_succ ((h : ℝ) + 2) b]
  calc
    _ ≤ ((h : ℝ) + 1) ^ a * ((h : ℝ) + 2) ^ b * (((h : ℝ) + 1) * ((h : ℝ) + 2)) := by
      gcongr <;> nlinarith [Nat.cast_nonneg (α := ℝ) h]
    _ = _ := by ring

/-- The first-excursion visit sum is the series of stage contributions for
every positive head run and every complementary run, including length zero. -/
theorem tsum_excursion_twoRuns (bit : Bool) (a b : ℕ) (ha : 0 < a) :
    (∑' j, r j (twoRuns bit a b)) = ∑' h, stageContribution h a b := by
  let word := twoRuns bit a b
  have hn : word ≠ [] := by
    intro he
    simpa [word, he] using head_twoRuns bit a b ha
  have hr (j : ℕ) : 0 ≤ r j word := by unfold r; positivity
  have hs (h : ℕ) : 0 ≤ stageContribution h a b := by unfold stageContribution; positivity
  have h := tsum_excursion_eq_stageAverage word hn
  simp_rw [word, stageAverage_visit bit _ a b ha] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg hr (summable_r word hn),
    ← ENNReal.ofReal_tsum_of_nonneg hs (summable_stageContribution a b ha)] at h
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg hr), ENNReal.toReal_ofReal (tsum_nonneg hs)]
    using congrArg ENNReal.toReal h

/-- The exact He–Post limit in the fixed-word normalization for either head
bit, including the monochromatic case. -/
theorem tendsto_twoRuns (bit : Bool) (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun t : ℕ => q (2 * t + a + b) (twoRuns bit a b) / q (2 * t) []) atTop
      (𝓝 (∑' h : ℕ, (h : ℝ) ^ (a - 1) * ((h : ℝ) + 1) ^ b /
        (((h : ℝ) + 1) ^ a * ((h : ℝ) + 2) ^ (b + 1)))) := by
  have hne : twoRuns bit a b ≠ [] := by
    intro he
    have hh := head_twoRuns bit a b ha
    simp [he] at hh
  have ht := tendsto_normalized_queue (twoRuns bit a b) hne
  rw [tsum_excursion_twoRuns bit a b ha] at ht
  simpa only [twoRuns, List.length_append, List.length_replicate, ← Nat.add_assoc, u,
    stageContribution] using ht

end D5.S3.Combinatorics.Probability.HePostGreedyQueue
