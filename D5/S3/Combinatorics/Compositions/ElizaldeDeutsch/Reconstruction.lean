/- GID: D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Reconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/ElizaldeDeutsch/Reconstruction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A weight-preserving bijection for unimodal compositions and positive peeling data. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Foundations
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
Finite carriers for the size coefficients of unimodal compositions. Additional
conditions on a coefficient can be imposed by filtering these carriers and using
`Fintype.subtype` and `Fintype.card_of_subtype`.
-/

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Finiteness

/-- The lists of positive natural numbers with total sum `n`. -/
def positiveLists (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Composition n)).image Composition.blocks

/-- The length bound follows from the positivity of the parts. -/
theorem mem_positiveLists {n : ℕ} {xs : List ℕ} :
    xs ∈ positiveLists n ↔ xs.sum = n ∧ (∀ x ∈ xs, 0 < x) ∧ xs.length ≤ n := by
  unfold positiveLists
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨c.blocks_sum, fun _ hx => c.blocks_pos hx, c.length_le⟩
  · rintro ⟨hsum, hpos, _⟩
    let c : Composition n := ⟨xs, fun hx => hpos _ hx, hsum⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩

/-- Total weight counting both coordinates of each pair. -/
def pairSum (pairs : List (ℕ × ℕ)) : ℕ :=
  (pairs.map (fun p => p.1 + p.2)).sum

/-- Enumerate the positive splits of each prescribed pair weight. -/
private def pairListsOfWeights : List ℕ → Finset (List (ℕ × ℕ))
  | [] => {[]}
  | w :: weights =>
      (Finset.range (w - 1)).biUnion fun i =>
        (pairListsOfWeights weights).image (List.cons (i + 1, w - (i + 1)))

private theorem mem_pairListsOfWeights {weights : List ℕ} {pairs : List (ℕ × ℕ)} :
    pairs ∈ pairListsOfWeights weights ↔
      pairs.map (fun p => p.1 + p.2) = weights ∧
        ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2 := by
  induction weights generalizing pairs with
  | nil =>
      cases pairs <;> simp [pairListsOfWeights]
  | cons w weights ih =>
      simp only [pairListsOfWeights, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, tail, htail, rfl⟩
        have hindex := Finset.mem_range.mp hi
        obtain ⟨hmap, hpos⟩ := (@ih tail).mp htail
        have hweight : i + 1 + (w - (i + 1)) = w := by omega
        refine ⟨?_, ?_⟩
        · change (i + 1 + (w - (i + 1))) :: tail.map (fun p => p.1 + p.2) = w :: weights
          rw [hweight, hmap]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · change 0 < i + 1 ∧ 0 < w - (i + 1)
            constructor <;> omega
          · exact hpos p hp
      · rintro ⟨hmap, hpos⟩
        cases pairs with
        | nil => simp at hmap
        | cons p tail =>
            simp only [List.map_cons] at hmap
            obtain ⟨hweight, htail⟩ := List.cons.inj hmap
            change p.1 + p.2 = w at hweight
            obtain ⟨hfirst, hsecond⟩ := hpos p List.mem_cons_self
            have hindex : p.1 - 1 < w - 1 := by omega
            have hsplit : (p.1 - 1 + 1, w - (p.1 - 1 + 1)) = p := by
              apply Prod.ext <;> dsimp <;> omega
            refine ⟨p.1 - 1, Finset.mem_range.mpr hindex, tail, ?_, ?_⟩
            · exact (@ih tail).mpr ⟨htail, fun q hq => hpos q (List.mem_cons_of_mem p hq)⟩
            · rw [hsplit]

/-- The lists of positive pairs whose coordinate sums total `n`. -/
def positivePairLists (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (positiveLists n).biUnion pairListsOfWeights

theorem mem_positivePairLists {n : ℕ} {pairs : List (ℕ × ℕ)} :
    pairs ∈ positivePairLists n ↔
      pairSum pairs = n ∧ ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2 := by
  unfold positivePairLists
  constructor
  · intro h
    obtain ⟨weights, hweights, hpairs⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hmap, hpos⟩ := mem_pairListsOfWeights.mp hpairs
    exact ⟨(congrArg List.sum hmap).trans (mem_positiveLists.mp hweights).1, hpos⟩
  · rintro ⟨hsum, hpos⟩
    let weights := pairs.map (fun p => p.1 + p.2)
    have hweight_pos : ∀ w ∈ weights, 0 < w := by
      intro w hw
      change w ∈ pairs.map (fun p => p.1 + p.2) at hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have hfirst := (hpos p hp).1
      omega
    let c : Composition n := ⟨weights, fun hw => hweight_pos _ hw, hsum⟩
    exact Finset.mem_biUnion.mpr
      ⟨weights, mem_positiveLists.mpr ⟨hsum, hweight_pos, c.length_le⟩,
        mem_pairListsOfWeights.mpr ⟨rfl, hpos⟩⟩

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Finiteness

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

variable {α : Type*} [LinearOrder α]

private theorem surround_endpoints (a b : α) (middle : List α) :
    (surround a b middle).head? = some a ∧ (surround a b middle).getLast? = some b := by
  refine ⟨rfl, List.getLast?_eq_some_iff.mpr ?_⟩
  exact ⟨a :: middle, rfl⟩

private theorem canPeel_iff_of_endpoints {a b first last : α} {middle : List α}
    (ends : middle.head? = some first ∧ middle.getLast? = some last) :
    CanPeel a b middle ↔ a ≤ first ∧ b ≤ last := by
  constructor
  · rintro ⟨x, y, tail, init, hx, hy, ha, hb⟩
    have hfirst := Option.some.inj ((List.head?_eq_some_iff.mpr ⟨tail, hx⟩).symm.trans ends.1)
    have hlast := Option.some.inj ((List.getLast?_eq_some_iff.mpr ⟨init, hy⟩).symm.trans ends.2)
    exact ⟨hfirst ▸ ha, hlast ▸ hb⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp ends.1
    obtain ⟨init, hi⟩ := List.getLast?_eq_some_iff.mp ends.2
    exact ⟨first, last, tail, init, ht, hi, ha, hb⟩

private theorem boundedPairs_cons_iff {a b first last : α} {pairs : List (α × α)}
    {residual : List α}
    (ends : residual.head? = some first ∧ residual.getLast? = some last) :
    BoundedPairs first last ((a, b) :: pairs) ↔
      CanPeel a b (rebuild pairs residual) ∧ BoundedPairs first last pairs := by
  constructor
  · rintro ⟨hsorted, hbounds⟩
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    refine ⟨?_, ⟨htail, fun p hp => hbounds p (List.mem_cons_of_mem _ hp)⟩⟩
    cases pairs with
    | nil => exact (canPeel_iff_of_endpoints ends).mpr (hbounds (a, b) (by simp))
    | cons p pairs =>
        obtain ⟨x, y⟩ := p
        exact (canPeel_iff_of_endpoints (surround_endpoints x y _)).mpr
          (hhead (x, y) (by simp))
  · rintro ⟨hpeel, htail, hbounds⟩
    have hhead : (∀ p ∈ pairs, a ≤ p.1 ∧ b ≤ p.2) ∧ a ≤ first ∧ b ≤ last := by
      cases pairs with
      | nil => exact ⟨by simp, (canPeel_iff_of_endpoints ends).mp hpeel⟩
      | cons p pairs =>
          obtain ⟨x, y⟩ := p
          have hle := (canPeel_iff_of_endpoints
            (surround_endpoints x y (rebuild pairs residual))).mp hpeel
          have hbound := hbounds (x, y) (by simp)
          refine ⟨?_, hle.1.trans hbound.1, hle.2.trans hbound.2⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hle
          · obtain ⟨hx, hy⟩ := (List.pairwise_cons.mp htail).1 p hp
            exact ⟨hle.1.trans hx, hle.2.trans hy⟩
    refine ⟨List.pairwise_cons.mpr ⟨hhead.1, htail⟩, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hhead.2
    · exact hbounds p hp

private theorem PeelTrace.terminal_and_bounded {l : List α} {pairs : List (α × α)}
    {residual : List α} (trace : PeelTrace l pairs residual) :
    PeelTrace residual [] residual ∧
      ∀ {first last : α}, residual.head? = some first ∧ residual.getLast? = some last →
        BoundedPairs first last pairs := by
  induction trace with
  | singleton a => exact ⟨.singleton a, fun _ => by simp [BoundedPairs]⟩
  | stopped a b middle hstop =>
      exact ⟨.stopped a b middle hstop, fun _ => by simp [BoundedPairs]⟩
  | peel a b middle hpeel inner ih =>
      refine ⟨ih.1, fun ends => (boundedPairs_cons_iff ends).mpr ⟨?_, ih.2 ends⟩⟩
      rw [inner.rebuild_eq]
      exact hpeel

/-- For a residual with known endpoints, a trace exists exactly when the input is
the reconstruction, the residual is terminal, and the pairs satisfy its endpoint bounds. -/
theorem peelTrace_iff {l : List α} {pairs : List (α × α)} {residual : List α}
    {first last : α}
    (ends : residual.head? = some first ∧ residual.getLast? = some last) :
    PeelTrace l pairs residual ↔
      l = rebuild pairs residual ∧ PeelTrace residual [] residual ∧
        BoundedPairs first last pairs := by
  constructor
  · intro trace
    exact ⟨trace.rebuild_eq.symm, trace.terminal_and_bounded.1,
      trace.terminal_and_bounded.2 ends⟩
  · rintro ⟨rfl, hstop, hbounds⟩
    induction pairs with
    | nil => exact hstop
    | cons p pairs ih =>
        obtain ⟨a, b⟩ := p
        obtain ⟨hpeel, htail⟩ := (boundedPairs_cons_iff ends).mp hbounds
        exact .peel a b (rebuild pairs residual) hpeel (ih htail)

/-- The four terminal unimodal shapes, indexed by their first and last entries. -/
inductive TerminalResidual : α → α → List α → Prop
  | singleton (a : α) : TerminalResidual a a [a]
  | equal (a : α) : TerminalResidual a a (surround a a [])
  | increasing (a b : α) (middle : List α) (hab : a < b)
      (h : BoundedMiddle a b middle) : TerminalResidual a b (surround a b middle)
  | decreasing (a b : α) (middle : List α) (hba : b < a)
      (h : middle.SortedGE ∧ ∀ x ∈ middle, b ≤ x ∧ x < a) :
      TerminalResidual a b (surround a b middle)

private theorem TerminalResidual.endpoints {a b : α} {residual : List α}
    (h : TerminalResidual a b residual) :
    residual.head? = some a ∧ residual.getLast? = some b := by
  cases h with
  | singleton => exact ⟨rfl, rfl⟩
  | equal => exact surround_endpoints a a []
  | increasing a middle _ _ => exact surround_endpoints a b middle
  | decreasing a middle _ _ => exact surround_endpoints a b middle

private theorem TerminalResidual.unimodal_and_stop {a b : α} {residual : List α}
    (h : TerminalResidual a b residual) : Unimodal residual ∧ PeelTrace residual [] residual := by
  cases h with
  | singleton =>
      exact ⟨⟨[], a, [], rfl,
        List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩,
        List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩⟩, .singleton a⟩
  | equal =>
      obtain ⟨hu, hstop⟩ := (stopped_equal_iff (a := a) (middle := [])).mpr rfl
      exact ⟨hu, .stopped a a [] hstop⟩
  | increasing a middle hab h =>
      obtain ⟨hu, hstop⟩ := (stopped_increasing_iff hab).mpr h
      exact ⟨hu, .stopped a b middle hstop⟩
  | decreasing a middle hba h =>
      obtain ⟨hu, hstop⟩ := (stopped_decreasing_iff hba).mpr h
      exact ⟨hu, .stopped a b middle hstop⟩

private theorem terminalResidual_of_stop {residual : List α}
    (stop : PeelTrace residual [] residual) (hu : Unimodal residual) :
    ∃ a b, TerminalResidual a b residual := by
  cases stop with
  | singleton a => exact ⟨a, a, .singleton a⟩
  | stopped a b middle hstop =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨a, b, .increasing a b middle hab ((stopped_increasing_iff hab).mp ⟨hu, hstop⟩)⟩
      · have hnil := stopped_equal_iff.mp ⟨hu, hstop⟩
        subst middle
        exact ⟨a, a, .equal a⟩
      · exact ⟨a, b, .decreasing a b middle hba ((stopped_decreasing_iff hba).mp ⟨hu, hstop⟩)⟩

/-- A pair list and residual are admissible when the residual has a terminal shape
and the pairs form a coordinatewise chain bounded by its endpoints. -/
def AdmissibleReconstruction (data : List (α × α) × List α) : Prop :=
  ∃ a b, TerminalResidual a b data.2 ∧ BoundedPairs a b data.1

/-- Unimodal traces are exactly the reconstructions from admissible data. -/
theorem peelTrace_unimodal_iff {l : List α} {pairs : List (α × α)} {residual : List α} :
    (PeelTrace l pairs residual ∧ Unimodal l) ↔
      l = rebuild pairs residual ∧ AdmissibleReconstruction (pairs, residual) := by
  constructor
  · rintro ⟨trace, hu⟩
    obtain ⟨hstop, hbounds⟩ := trace.terminal_and_bounded
    obtain ⟨a, b, hterminal⟩ := terminalResidual_of_stop hstop (trace.unimodal_iff.mp hu)
    exact ⟨trace.rebuild_eq.symm, a, b, hterminal, hbounds hterminal.endpoints⟩
  · rintro ⟨hinput, a, b, hterminal, hbounds⟩
    obtain ⟨hu, hstop⟩ := hterminal.unimodal_and_stop
    have trace := (peelTrace_iff hterminal.endpoints).mpr ⟨hinput, hstop, hbounds⟩
    exact ⟨trace, trace.unimodal_iff.mpr hu⟩

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

private theorem positive_surround_iff (a b : Nat) (middle : List Nat) :
    (∀ x ∈ surround a b middle, 0 < x) ↔
      (0 < a ∧ 0 < b) ∧ ∀ x ∈ middle, 0 < x := by
  constructor
  · intro h
    refine ⟨⟨h a (by simp [surround]), h b (by simp [surround])⟩, ?_⟩
    intro x hx
    exact h x (by simp [surround, hx])
  · rintro ⟨⟨ha, hb⟩, hmiddle⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_append.mp hx with hx | hx
      · exact hmiddle x hx
      · have hxb : x = b := by simpa only [List.mem_singleton] using hx
        subst x
        exact hb

/-- Rebuilding preserves positivity exactly when the residual and both coordinates
of every peeled pair are positive. -/
theorem positive_rebuild_iff (pairs : List (Nat × Nat)) (residual : List Nat) :
    (∀ x ∈ rebuild pairs residual, 0 < x) ↔
      (∀ x ∈ residual, 0 < x) ∧ ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2 := by
  induction pairs with
  | nil => simp [rebuild]
  | cons p pairs ih =>
      obtain ⟨a, b⟩ := p
      rw [rebuild, positive_surround_iff, ih]
      constructor
      · rintro ⟨hab, hres, hpairs⟩
        refine ⟨hres, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hab
        · exact hpairs p hp
      · rintro ⟨hres, hpairs⟩
        exact ⟨hpairs (a, b) (by simp), hres,
          fun p hp => hpairs p (List.mem_cons_of_mem _ hp)⟩

/-- Reflection exchanges the two surrounding entries. -/
theorem reverse_surround {α : Type*} (a b : α) (middle : List α) :
    (surround a b middle).reverse = surround b a middle.reverse := by
  simp only [surround, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.nil_append, List.cons_append]

/-- Reflection swaps the two coordinates of each pair and reverses the residual. -/
theorem reverse_rebuild {α : Type*} (pairs : List (α × α)) (residual : List α) :
    (rebuild pairs residual).reverse = rebuild (pairs.map Prod.swap) residual.reverse := by
  induction pairs with
  | nil => rfl
  | cons p pairs ih =>
      obtain ⟨a, b⟩ := p
      simp only [rebuild, reverse_surround, ih, List.map_cons, Prod.swap]

/-- The size of a composition is invariant under reversal. -/
theorem sum_reverse_nat (l : List Nat) : l.reverse.sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a tail ih =>
      simp only [List.reverse_cons, List.sum_append_nat, List.sum_cons,
        List.sum_nil, Nat.add_zero, ih, Nat.add_comm]

private theorem mismatch_swap (a b : Nat) : mismatch b a = mismatch a b := by
  by_cases h : a = b
  · subst b
    rfl
  · have h' : b ≠ a := Ne.symm h
    simp [mismatch, h, h']

/-- Reversal preserves the number of unequal mirrored pairs. -/
theorem degreeOfAsymmetry_reverse (l : List Nat) :
    degreeOfAsymmetry l.reverse = degreeOfAsymmetry l := by
  suffices ∀ n (xs : List Nat), xs.length = n →
      degreeOfAsymmetry xs.reverse = degreeOfAsymmetry xs from this l.length l rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih xs hlength
  cases xs with
  | nil => rfl
  | cons a tail =>
      rcases List.eq_nil_or_concat' tail with rfl | ⟨middle, b, rfl⟩
      · rfl
      · have hshort : middle.length < k := by
          rw [← hlength]
          simp only [List.length_cons, List.length_append, List.length_nil]
          omega
        change degreeOfAsymmetry (surround a b middle).reverse =
          degreeOfAsymmetry (surround a b middle)
        simp only [reverse_surround, degreeOfAsymmetry_surround, mismatch_swap a b,
          ih middle.length hshort middle rfl]

/-- Each reflected list contributes to the same size and asymmetry coefficient. -/
theorem coefficientWeight_reverse (l : List Nat) :
    (l.reverse.sum, degreeOfAsymmetry l.reverse) = (l.sum, degreeOfAsymmetry l) :=
  Prod.ext (sum_reverse_nat l) (degreeOfAsymmetry_reverse l)

/-- A positive bounded pair chain is a reconstruction chain with positive coordinates. -/
theorem positive_boundedPairs_iff {a b : Nat} {pairs : List (Nat × Nat)} :
    PairChains.IsBounded a b pairs ↔
      BoundedPairs a b pairs ∧ ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2 := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun p hp => ?_⟩, fun p hp => ?_⟩
    · have hb := h.2 p hp
      exact ⟨hb.1.2, hb.2.2⟩
    · have hb := h.2 p hp
      exact ⟨hb.1.1, hb.2.1⟩
  · rintro ⟨⟨hchain, hb⟩, hpos⟩
    exact ⟨hchain, fun p hp => ⟨⟨(hpos p hp).1, (hb p hp).1⟩,
      ⟨(hpos p hp).2, (hb p hp).2⟩⟩⟩

/-- Swapping the coordinates twice restores the pair chain. -/
@[simp] theorem map_swap_map_swap (pairs : List (Nat × Nat)) :
    (pairs.map Prod.swap).map Prod.swap = pairs := by
  induction pairs with
  | nil => rfl
  | cons p pairs ih =>
      obtain ⟨a, b⟩ := p
      simp only [List.map_cons, Prod.swap, ih]

/-- Reflection interchanges the two positive coordinate bounds. -/
theorem PairChains.IsBounded.swap {a b : Nat} {pairs : List (Nat × Nat)}
    (h : PairChains.IsBounded a b pairs) : PairChains.IsBounded b a (pairs.map Prod.swap) := by
  constructor
  · change (pairs.map Prod.swap).Pairwise PairChains.CoordLE
    rw [List.pairwise_map]
    exact h.1.imp (fun hle => ⟨hle.2, hle.1⟩)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(h.2 q hq).2, (h.2 q hq).1⟩

/-- The half-open middle used by the trace is the positive closed-interval
middle used by the coefficient enumeration. -/
theorem boundedMiddle_iff_mem_M_pred {a b : Nat} {middle : List Nat}
    (ha : 0 < a) (hab : a < b) :
    BoundedMiddle a b middle ↔ middle ∈ BoundedMonotone.M a (b - 1) := by
  constructor
  · rintro ⟨hs, hbounds⟩
    refine ⟨hs, fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := hbounds x hx
    exact ⟨lt_of_lt_of_le ha hlo, hlo, Nat.le_sub_one_of_lt hhi⟩
  · rintro ⟨hs, hbounds⟩
    refine ⟨hs, fun x hx => ?_⟩
    obtain ⟨_, hlo, hhi⟩ := hbounds x hx
    exact ⟨hlo, Nat.lt_of_le_sub_one (lt_trans ha hab) hhi⟩

/-- The four terminal branches of positive unimodal reconstruction. -/
inductive CoefficientShape where
  | singleton
  | equal
  | increasing
  | decreasing
  deriving DecidableEq

/-- The strict branches have the same parameters. The decreasing branch
reflects the increasing middle and swaps the two coordinates of each pair. -/
inductive CoefficientShape.Matches : CoefficientShape → List (Nat × Nat) → List Nat → Prop
  | singleton (a : Nat) (pairs : List (Nat × Nat)) (ha : 0 < a)
      (chain : PairChains.IsBounded a a pairs) : Matches .singleton pairs [a]
  | equal (a : Nat) (pairs : List (Nat × Nat)) (ha : 0 < a)
      (chain : PairChains.IsBounded a a pairs) : Matches .equal pairs (surround a a [])
  | increasing (a b : Nat) (middle : List Nat) (pairs : List (Nat × Nat))
      (ha : 0 < a) (hab : a < b) (chain : PairChains.IsBounded a b pairs)
      (bounded : middle ∈ BoundedMonotone.M a (b - 1)) :
      Matches .increasing pairs (surround a b middle)
  | decreasing (a b : Nat) (middle : List Nat) (pairs : List (Nat × Nat))
      (ha : 0 < a) (hab : a < b) (chain : PairChains.IsBounded a b pairs)
      (bounded : middle ∈ BoundedMonotone.M a (b - 1)) :
      Matches .decreasing (pairs.map Prod.swap) (surround b a middle.reverse)

/-- On a terminal residual, the length and endpoint comparison determine the branch. -/
def CoefficientShape.ofResidual (residual : List Nat) : CoefficientShape :=
  if residual.length = 1 then .singleton
  else if residual.head?.getD 0 < residual.getLast?.getD 0 then .increasing
  else if residual.getLast?.getD 0 < residual.head?.getD 0 then .decreasing
  else .equal

private theorem shape_surround (a b : Nat) (middle : List Nat) :
    CoefficientShape.ofResidual (surround a b middle) =
      if a < b then .increasing else if b < a then .decreasing else .equal := by
  have hlength : (surround a b middle).length ≠ 1 := by
    simp only [surround, List.length_cons, List.length_append, List.length_nil]
    omega
  have hhead : (surround a b middle).head? = some a := rfl
  have hlast : (surround a b middle).getLast? = some b :=
    List.getLast?_eq_some_iff.mpr ⟨a :: middle, rfl⟩
  rw [CoefficientShape.ofResidual, if_neg hlength, hhead, hlast] <;> rfl

/-- Two matching branches for the same residual have equal tags. -/
theorem CoefficientShape.Matches.shape_eq {shape : CoefficientShape}
    {pairs : List (Nat × Nat)} {residual : List Nat} (h : shape.Matches pairs residual) :
    CoefficientShape.ofResidual residual = shape := by
  cases h with
  | singleton => rfl
  | equal => simp only [shape_surround, lt_irrefl, if_false]
  | increasing a b middle pairs ha hab _ _ => rw [shape_surround, if_pos hab]
  | decreasing a b middle pairs ha hab _ _ =>
      rw [shape_surround, if_neg (not_lt_of_ge hab.le), if_pos hab]

theorem CoefficientShape.Matches.admissible_and_positive {shape : CoefficientShape}
    {pairs : List (Nat × Nat)} {residual : List Nat} (h : shape.Matches pairs residual) :
    AdmissibleReconstruction (pairs, residual) ∧ (∀ x ∈ rebuild pairs residual, 0 < x) := by
  rw [positive_rebuild_iff]
  cases h with
  | singleton a pairs ha chain =>
      obtain ⟨bounds, positive⟩ := positive_boundedPairs_iff.mp chain
      exact ⟨⟨a, a, .singleton a, bounds⟩, by simpa using ha, positive⟩
  | equal a pairs ha chain =>
      obtain ⟨bounds, positive⟩ := positive_boundedPairs_iff.mp chain
      exact ⟨⟨a, a, .equal a, bounds⟩,
        (positive_surround_iff a a []).mpr ⟨⟨ha, ha⟩, by simp⟩, positive⟩
  | increasing a b middle pairs ha hab chain bounded =>
      obtain ⟨bounds, positive⟩ := positive_boundedPairs_iff.mp chain
      have hmiddle := (boundedMiddle_iff_mem_M_pred ha hab).mpr bounded
      exact ⟨⟨a, b, .increasing a b middle hab hmiddle, bounds⟩,
        (positive_surround_iff a b middle).mpr
          ⟨⟨ha, lt_trans ha hab⟩, fun x hx => (bounded.2 x hx).1⟩, positive⟩
  | decreasing a b middle pairs ha hab chain bounded =>
      obtain ⟨bounds, positive⟩ := positive_boundedPairs_iff.mp chain.swap
      have hmiddle := (boundedMiddle_iff_mem_M_pred ha hab).mpr bounded
      have hreverse : middle.reverse.SortedGE ∧ ∀ x ∈ middle.reverse, a ≤ x ∧ x < b :=
        ⟨List.sortedGE_reverse.mpr hmiddle.1,
          fun x hx => hmiddle.2 x (List.mem_reverse.mp hx)⟩
      exact ⟨⟨b, a, .decreasing b a middle.reverse hab hreverse, bounds⟩,
        (positive_surround_iff b a middle.reverse).mpr
          ⟨⟨lt_trans ha hab, ha⟩, fun x hx => (bounded.2 x (List.mem_reverse.mp hx)).1⟩,
        positive⟩

/-- Positive admissible reconstruction data belong to exactly one terminal branch. -/
theorem positive_admissibleReconstruction_iff_existsUnique_shape
    {pairs : List (Nat × Nat)} {residual : List Nat} :
    (AdmissibleReconstruction (pairs, residual) ∧ (∀ x ∈ rebuild pairs residual, 0 < x)) ↔
      ∃! shape : CoefficientShape, shape.Matches pairs residual := by
  constructor
  · rintro ⟨⟨a, b, terminal, bounds⟩, positive⟩
    obtain ⟨residualPositive, pairPositive⟩ := (positive_rebuild_iff pairs residual).mp positive
    have chain := positive_boundedPairs_iff.mpr ⟨bounds, pairPositive⟩
    have hex : ∃ shape : CoefficientShape, shape.Matches pairs residual := by
      cases terminal with
      | singleton =>
          exact ⟨.singleton, .singleton a pairs (residualPositive a (by simp)) chain⟩
      | equal =>
          exact ⟨.equal, .equal a pairs (residualPositive a (by simp)) chain⟩
      | increasing a middle hab hmiddle =>
          have ha := (positive_surround_iff a b middle).mp residualPositive |>.1.1
          exact ⟨.increasing, .increasing a b middle pairs ha hab chain
            ((boundedMiddle_iff_mem_M_pred ha hab).mp hmiddle)⟩
      | decreasing a middle hba hmiddle =>
          have hb := (positive_surround_iff a b middle).mp residualPositive |>.1.2
          have hreverse : BoundedMiddle b a middle.reverse :=
            ⟨List.sortedLE_reverse.mpr hmiddle.1,
              fun x hx => hmiddle.2 x (List.mem_reverse.mp hx)⟩
          have hmatch := CoefficientShape.Matches.decreasing b a middle.reverse
            (pairs.map Prod.swap) hb hba chain.swap
            ((boundedMiddle_iff_mem_M_pred hb hba).mp hreverse)
          exact ⟨.decreasing, by
            simpa only [map_swap_map_swap, List.reverse_reverse, surround] using hmatch⟩
    obtain ⟨shape, hshape⟩ := hex
    exact ⟨shape, hshape, fun other hother => hother.shape_eq.symm.trans hshape.shape_eq⟩
  · rintro ⟨shape, hshape, _⟩
    exact hshape.admissible_and_positive

/-- The singleton contributes its endpoint to the size and zero to the degree. -/
theorem rebuild_singleton_coefficientWeight (pairs : List (Nat × Nat)) (a : Nat) :
    ((rebuild pairs [a]).sum, degreeOfAsymmetry (rebuild pairs [a])) =
      (pairSum pairs + a, pairAsymmetry pairs) := by
  obtain ⟨hsum, hdegree⟩ := rebuild_weight pairs [a]
  have hzero : degreeOfAsymmetry [a] = 0 := by simp [degreeOfAsymmetry]
  exact Prod.ext (by simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using hsum)
    (by simpa only [hzero, Nat.add_zero] using hdegree)

/-- The equal pair contributes both endpoint weights and zero degree. -/
theorem rebuild_equal_coefficientWeight (pairs : List (Nat × Nat)) (a : Nat) :
    ((rebuild pairs (surround a a [])).sum,
      degreeOfAsymmetry (rebuild pairs (surround a a []))) =
      (pairSum pairs + (a + a), pairAsymmetry pairs) := by
  obtain ⟨hsum, hdegree⟩ := rebuild_weight pairs (surround a a [])
  have hzero : degreeOfAsymmetry ([] : List Nat) = 0 := rfl
  exact Prod.ext (by simpa only [sum_surround, List.sum_nil, Nat.add_zero] using hsum)
    (by simpa [degreeOfAsymmetry_surround, mismatch, hzero] using hdegree)

/-- A strict endpoint pair contributes both endpoint weights and one unit of degree. -/
theorem rebuild_increasing_coefficientWeight (pairs : List (Nat × Nat))
    (a b : Nat) (middle : List Nat) (hab : a < b) :
    ((rebuild pairs (surround a b middle)).sum,
      degreeOfAsymmetry (rebuild pairs (surround a b middle))) =
      (pairSum pairs + (a + b + middle.sum),
        pairAsymmetry pairs + (1 + degreeOfAsymmetry middle)) := by
  obtain ⟨hsum, hdegree⟩ := rebuild_weight pairs (surround a b middle)
  exact Prod.ext (by simpa only [sum_surround] using hsum)
    (by simpa [degreeOfAsymmetry_surround, mismatch, ne_of_lt hab] using hdegree)

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

private def boundedWeight {α : Type*} [DecidableEq α] (fibers : ℕ → Finset α) (n : ℕ) :
    Finset α :=
  (Finset.range (n + 1)).biUnion fibers

/-- Positive unimodal compositions of size `n` and degree of asymmetry `k`. -/
noncomputable def unimodalFiber (n k : ℕ) : Finset (List ℕ) := by
  classical
  exact (Finiteness.positiveLists n).filter fun l =>
    Unimodal l ∧ degreeOfAsymmetry l = k

/-- Admissible pair lists and residuals whose total size is `n` and degree is `k`. -/
noncomputable def dataFiber (n k : ℕ) : Finset (List (ℕ × ℕ) × List ℕ) := by
  classical
  exact ((boundedWeight Finiteness.positivePairLists n).product
    (boundedWeight Finiteness.positiveLists n)).filter fun data =>
      AdmissibleReconstruction data ∧
        pairSum data.1 + data.2.sum = n ∧
        pairAsymmetry data.1 + degreeOfAsymmetry data.2 = k

private theorem mem_boundedWeight {α : Type*} [DecidableEq α] {fibers : ℕ → Finset α}
    {n : ℕ} {x : α} : x ∈ boundedWeight fibers n ↔ ∃ w ≤ n, x ∈ fibers w := by
  simp only [boundedWeight, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

private theorem positiveLists_of_sum {n : ℕ} {l : List ℕ} (hsum : l.sum = n)
    (hpos : ∀ x ∈ l, 0 < x) : l ∈ Finiteness.positiveLists n := by
  let composition : Composition n := ⟨l, fun hx => hpos _ hx, hsum⟩
  exact Finiteness.mem_positiveLists.mpr ⟨hsum, hpos, composition.length_le⟩

private theorem mem_unimodalFiber {n k : ℕ} {l : List ℕ} :
    l ∈ unimodalFiber n k ↔
      l ∈ Finiteness.positiveLists n ∧ Unimodal l ∧ degreeOfAsymmetry l = k := by
  classical
  simp only [unimodalFiber, Finset.mem_filter]

theorem mem_dataFiber {n k : ℕ} {data : List (ℕ × ℕ) × List ℕ} :
    data ∈ dataFiber n k ↔
      AdmissibleReconstruction data ∧
        pairSum data.1 + data.2.sum = n ∧
        pairAsymmetry data.1 + degreeOfAsymmetry data.2 = k ∧
        (∀ p ∈ data.1, 0 < p.1 ∧ 0 < p.2) ∧
        (∀ x ∈ data.2, 0 < x) := by
  simp only [dataFiber, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    mem_boundedWeight]
  constructor
  · rintro ⟨⟨⟨m, _, hpairs⟩, ⟨r, _, hresidual⟩⟩, hadmissible, hsum, hdegree⟩
    exact ⟨hadmissible, hsum, hdegree, (Finiteness.mem_positivePairLists.mp hpairs).2,
      (Finiteness.mem_positiveLists.mp hresidual).2.1⟩
  · rintro ⟨hadmissible, hsum, hdegree, hpairs, hresidual⟩
    have hpairs_le : pairSum data.1 ≤ n := by omega
    have hresidual_le : data.2.sum ≤ n := by omega
    refine ⟨⟨⟨pairSum data.1, hpairs_le, ?_⟩, ⟨data.2.sum, hresidual_le, ?_⟩⟩,
      hadmissible, hsum, hdegree⟩
    · exact Finiteness.mem_positivePairLists.mpr ⟨rfl, hpairs⟩
    · exact positiveLists_of_sum rfl hresidual

/-- Rebuilding gives a bijection on each fixed size and asymmetry degree. -/
theorem card_unimodalFiber_eq_card_dataFiber (n k : ℕ) :
    (unimodalFiber n k).card = (dataFiber n k).card := by
  symm
  refine Finset.card_bij (s := dataFiber n k) (t := unimodalFiber n k)
    (fun data _ => rebuild data.1 data.2) ?_ ?_ ?_
  · intro data hdata
    obtain ⟨hadmissible, hsum, hdegree, hpairs, hresidual⟩ := mem_dataFiber.mp hdata
    obtain ⟨hsum_rebuild, hdegree_rebuild⟩ := rebuild_weight data.1 data.2
    have hu : Unimodal (rebuild data.1 data.2) :=
      (peelTrace_unimodal_iff.mpr ⟨rfl, hadmissible⟩).2
    exact mem_unimodalFiber.mpr
      ⟨positiveLists_of_sum (hsum_rebuild.trans hsum)
        ((positive_rebuild_iff data.1 data.2).mpr ⟨hresidual, hpairs⟩),
        hu, hdegree_rebuild.trans hdegree⟩
  · intro x hx y hy heq
    have hx_trace : PeelTrace (rebuild x.1 x.2) x.1 x.2 :=
      (peelTrace_unimodal_iff.mpr ⟨rfl, (mem_dataFiber.mp hx).1⟩).1
    have hy_trace : PeelTrace (rebuild x.1 x.2) y.1 y.2 :=
      (peelTrace_unimodal_iff.mpr ⟨heq, (mem_dataFiber.mp hy).1⟩).1
    obtain ⟨hpairs, hresidual⟩ := hx_trace.unique hy_trace
    exact Prod.ext hpairs hresidual
  · intro l hl
    obtain ⟨hpositive, hu, hdegree⟩ := mem_unimodalFiber.mp hl
    obtain ⟨hsum, hpos, _⟩ := Finiteness.mem_positiveLists.mp hpositive
    have hne : l ≠ [] := by
      obtain ⟨left, peak, right, hshape, _, _⟩ := hu
      simp [hshape]
    obtain ⟨pairs, residual, trace⟩ := PeelTrace.exists_of_ne_nil l hne
    obtain ⟨hsum_trace, hdegree_trace⟩ := trace.weight_factorization
    have hpos_rebuild : ∀ x ∈ rebuild pairs residual, 0 < x := by
      simpa only [trace.rebuild_eq] using hpos
    obtain ⟨hresidual, hpairs⟩ := (positive_rebuild_iff pairs residual).mp hpos_rebuild
    refine ⟨(pairs, residual), mem_dataFiber.mpr ⟨?_, ?_, ?_, hpairs, hresidual⟩,
      trace.rebuild_eq⟩
    · exact (peelTrace_unimodal_iff.mp ⟨trace, hu⟩).2
    · exact hsum_trace.symm.trans hsum
    · exact hdegree_trace.symm.trans hdegree

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch
