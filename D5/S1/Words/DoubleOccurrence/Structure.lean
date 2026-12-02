/- GID: D5/S1/Words/DoubleOccurrence/Structure
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Structure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeat and return reductions and the mate involution of a double occurrence word. -/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation

namespace DoubleOccurrence

/-- Source §2: each letter that occurs in the list occurs exactly twice. -/
def OccursTwice [DecidableEq α] (word : List α) : Prop :=
  ∀ a ∈ word, word.count a = 2

/-- Source §2: remove two disjoint, nonempty contiguous blocks in either orientation. -/
def Reduces (word remainder : List α) : Prop :=
  ∃ u first v second z : List α,
    first ≠ [] ∧ (second = first ∨ second = first.reverse) ∧
      word = u ++ first ++ v ++ second ++ z ∧ remainder = u ++ v ++ z

/-- The length-two condition for source Definition 2.1. -/
def IndexTwo (word : List α) : Prop :=
  ¬ Reduces word [] ∧ ∃ remainder, Reduces word remainder ∧ Reduces remainder []

/-- The word itself consists of the two blocks of a repeat or a return. -/
def WholePattern (word : List α) : Prop :=
  ∃ first : List α, first ≠ [] ∧
    (word = first ++ first ∨ word = first ++ first.reverse)

theorem reduces_nil_iff {word : List α} : Reduces word [] ↔ WholePattern word := by
  constructor
  · rintro ⟨u, first, v, second, z, hn, hs, rfl, hr⟩
    have empty : u = [] ∧ v = [] ∧ z = [] := by simpa using hr.symm
    rcases empty with ⟨rfl, rfl, rfl⟩
    refine ⟨first, hn, ?_⟩
    rcases hs with rfl | rfl <;> simp
  · rintro ⟨first, hn, rfl | rfl⟩
    · exact ⟨[], first, [], first, [], hn, Or.inl rfl, by simp, rfl⟩
    · exact ⟨[], first, [], first.reverse, [], hn, Or.inr rfl, by simp, rfl⟩

/-- Deleting letters from a whole repeat or return preserves a whole pattern
whenever the filtered word is nonempty. -/
theorem wholePattern_filter {word : List α} (h : WholePattern word) (keep : α → Bool)
    (hn : word.filter keep ≠ []) : WholePattern (word.filter keep) := by
  rcases h with ⟨first, -, rfl | rfl⟩
  · simp only [List.filter_append] at hn ⊢
    exact ⟨first.filter keep, fun h => hn (by simp [h]), Or.inl rfl⟩
  · simp only [List.filter_append, List.filter_reverse] at hn ⊢
    exact ⟨first.filter keep, fun h => hn (by simp [h]), Or.inr rfl⟩

/-- A first reduction can be enlarged if the additional deletions just filter its
old remainder. The new remainder cannot be empty when the source word has index two. -/
theorem enlarged_first_step {word remainder largerRemainder : List α} (h : IndexTwo word)
    (hsecond : Reduces remainder []) (keep : α → Bool)
    (henlarge : Reduces word largerRemainder)
    (hfilter : largerRemainder = remainder.filter keep) : Reduces largerRemainder [] := by
  have hn : largerRemainder ≠ [] := fun e => h.1 (e ▸ henlarge)
  apply reduces_nil_iff.mpr
  rw [hfilter] at hn ⊢
  exact wholePattern_filter (reduces_nil_iff.mp hsecond) keep hn

/-- The mate map on the positions of a double occurrence word. -/
structure Mate (n : ℕ) where
  toFun : Fin n → Fin n
  involutive : Function.Involutive toFun
  ne_self : ∀ i, toFun i ≠ i

namespace Mate

instance : CoeFun (Mate n) (fun _ => Fin n → Fin n) := ⟨toFun⟩

@[simp] theorem apply_apply (mate : Mate n) (i : Fin n) : mate (mate i) = i :=
  mate.involutive i

/-- The position matching has exactly the equality classes of the source word. -/
def Realizes (word : List α) (mate : Mate word.length) : Prop :=
  ∀ i j : Fin word.length, word[i] = word[j] ↔ i = j ∨ mate i = j

private theorem count_position_list [DecidableEq α] (word : List α) (a : α) :
    ((List.finRange word.length).filter (fun i => word.get i == a)).length = word.count a := by
  rw [← List.countP_eq_length_filter]
  change List.countP ((· == a) ∘ word.get) (List.finRange word.length) = word.count a
  rw [← List.countP_map, List.map_get_finRange]
  rfl

private theorem existsUnique_other [DecidableEq α] {word : List α} (h : OccursTwice word)
    (i : Fin word.length) : ∃! j : Fin word.length, j ≠ i ∧ word.get j = word.get i := by
  let positions := (List.finRange word.length).filter (fun j => word.get j == word.get i)
  have mem_positions (j : Fin word.length) : j ∈ positions ↔ word.get j = word.get i := by
    simp [positions]
  have hl : positions.length = 2 :=
    (count_position_list word (word.get i)).trans (h _ (List.get_mem word i))
  have hn : positions.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨x, y, hp⟩ := List.length_eq_two.mp hl
  rw [hp] at hn
  have hxy : x ≠ y := by simpa using hn
  have hixy : i = x ∨ i = y := by
    have hi := (mem_positions i).mpr rfl
    simpa [hp] using hi
  have hxy_class (j : Fin word.length) : word.get j = word.get i ↔ j = x ∨ j = y := by
    rw [← mem_positions, hp]
    simp
  rcases hixy with rfl | rfl
  · exact ⟨y, ⟨hxy.symm, (hxy_class _).mpr (Or.inr rfl)⟩,
      fun j hj => ((hxy_class j).mp hj.2).resolve_left hj.1⟩
  · exact ⟨x, ⟨hxy, (hxy_class _).mpr (Or.inl rfl)⟩,
      fun j hj => ((hxy_class j).mp hj.2).resolve_right hj.1⟩

/-- Every source word has a fixed-point-free positional involution, obtained by
choosing the unique other position in each two-element equality class. -/
theorem exists_realizing_mate [DecidableEq α] {word : List α} (h : OccursTwice word) :
    ∃ mate : Mate word.length, Realizes word mate := by
  classical
  let p (i : Fin word.length) := Classical.choose (existsUnique_other h i)
  have spec (i : Fin word.length) :=
    Classical.choose_spec (existsUnique_other h i)
  have other (i : Fin word.length) : p i ≠ i ∧ word.get (p i) = word.get i :=
    (spec i).1
  have unique (i j : Fin word.length) (hne : j ≠ i)
      (heq : word.get j = word.get i) : j = p i :=
    (spec i).2 j ⟨hne, heq⟩
  have pinv : Function.Involutive p :=
    fun i => (unique (p i) i (other i).1.symm (other i).2.symm).symm
  refine ⟨⟨p, pinv, fun i => (other i).1⟩, fun i j => ?_⟩
  change word.get i = word.get j ↔ i = j ∨ p i = j
  constructor
  · intro heq
    by_cases hne : j = i
    · exact Or.inl hne.symm
    · exact Or.inr (unique i j hne heq.symm).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (other i).2.symm

/-- The choice of a realizing mate map has no effect on positional computations. -/
theorem realizing_mate_apply_eq {word : List α} {p q : Mate word.length}
    (hp : Realizes word p) (hq : Realizes word q) (i : Fin word.length) : p i = q i := by
  have hm := (hq i (p i)).mp ((hp i (p i)).mpr (Or.inr rfl))
  exact (hm.resolve_left (p.ne_self i).symm).symm

/-- Neighboring positions in the linear order of the word. -/
def Adjacent (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Two neighboring positions admit a simultaneous step in their mate block. -/
def Joined (mate : Mate n) (i j : Fin n) : Prop :=
  Adjacent i j ∧ Adjacent (mate i) (mate j) ∧ mate i ≠ j

/-- Runs of positions linked by the repeat and return adjacency test. -/
def SameBlock (mate : Mate n) : Fin n → Fin n → Prop :=
  Relation.EqvGen mate.Joined

theorem joined_symm {mate : Mate n} {i j : Fin n} (h : mate.Joined i j) :
    mate.Joined j i := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  intro hij
  apply h.2.2
  simpa only [apply_apply] using (congrArg (fun x => mate x) hij).symm

theorem joined_mate {mate : Mate n} {i j : Fin n} (h : mate.Joined i j) :
    mate.Joined (mate i) (mate j) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · simpa only [apply_apply] using h.1
  · intro hij
    have : i = mate j := (mate.involutive i).symm.trans hij
    apply h.2.2
    simpa only [apply_apply] using congrArg (fun x => mate x) this

/-- Two joined steps with distinct outer endpoints cannot turn at the middle mate. -/
theorem joined_no_turn {mate : Mate n} {i j k : Fin n}
    (hij : mate.Joined i j) (hjk : mate.Joined j k) (hik : i ≠ k) :
    (mate i < mate j) ↔ (mate j < mate k) := by
  have hi := hij.2.1
  have hk := hjk.2.1
  have hne : (mate i).val ≠ (mate k).val :=
    fun e => hik (mate.involutive.injective (Fin.ext e))
  unfold Adjacent at hi hk
  change (mate i).val < (mate j).val ↔ (mate j).val < (mate k).val
  omega

/-- Along a joined adjacency either both positions precede their mates or both
follow their mates. A change of side would make the positions each other's mates. -/
theorem joined_same_side {mate : Mate n} {i j : Fin n} (h : mate.Joined i j) :
    i < mate i ↔ j < mate j := by
  have hi : (mate i).val ≠ i.val := fun e => mate.ne_self i (Fin.ext e)
  have hj : (mate j).val ≠ j.val := fun e => mate.ne_self j (Fin.ext e)
  have hij : (mate i).val ≠ j.val := fun e => h.2.2 (Fin.ext e)
  have hji : (mate j).val ≠ i.val := fun e => (joined_symm h).2.2 (Fin.ext e)
  change i.val < (mate i).val ↔ j.val < (mate j).val
  have adj := h.1
  have madj := h.2.1
  unfold Adjacent at adj madj
  omega

theorem sameBlock_same_side {mate : Mate n} {i j : Fin n} (h : mate.SameBlock i j) :
    i < mate i ↔ j < mate j := by
  induction h with
  | rel _ _ edge => exact joined_same_side edge
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sameBlock_mate {mate : Mate n} {i j : Fin n} (h : mate.SameBlock i j) :
    mate.SameBlock (mate i) (mate j) := by
  induction h with
  | rel _ _ edge => exact Relation.EqvGen.rel _ _ (joined_mate edge)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem sameBlock_mate_iff {mate : Mate n} {i j : Fin n} :
    mate.SameBlock (mate i) (mate j) ↔ mate.SameBlock i j := by
  refine ⟨fun h => ?_, sameBlock_mate⟩
  simpa only [apply_apply] using sameBlock_mate h

/-- A run and its mate run are distinct, including the singleton case. -/
theorem not_sameBlock_mate (mate : Mate n) (i : Fin n) : ¬ mate.SameBlock i (mate i) := by
  intro h
  have hside := sameBlock_same_side h
  rw [mate.involutive] at hside
  have hi : (mate i).val ≠ i.val := fun e => mate.ne_self i (Fin.ext e)
  change i.val < (mate i).val ↔ (mate i).val < i.val at hside
  omega

/-- The join across the cut between positions `k` and `k+1`, if both exist. -/
def JoinAt (mate : Mate n) (k : ℕ) : Prop :=
  ∃ i j : Fin n, i.val = k ∧ j.val = k + 1 ∧ mate.Joined i j

theorem sameBlock_same_side_of_not_joinAt {mate : Mate n} {i j : Fin n} {k : ℕ}
    (hcut : ¬ mate.JoinAt k) (h : mate.SameBlock i j) :
    i.val ≤ k ↔ j.val ≤ k := by
  induction h with
  | rel i j edge =>
    have adj := edge.1
    unfold Adjacent at adj
    constructor
    · intro hi
      by_contra hj
      exact hcut ⟨i, j, by omega, by omega, edge⟩
    · intro hj
      by_contra hi
      exact hcut ⟨j, i, by omega, by omega, joined_symm edge⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The equivalence classes of joined positions are precisely the maximal
intervals of consecutive joins. -/
theorem sameBlock_iff_joinAt {mate : Mate n} {i j : Fin n} (hij : i ≤ j) :
    mate.SameBlock i j ↔ ∀ k : ℕ, i.val ≤ k → k < j.val → mate.JoinAt k := by
  constructor
  · intro h k hi hj
    by_contra hcut
    have := (sameBlock_same_side_of_not_joinAt hcut h).mp hi
    omega
  · intro h
    have reach : ∀ t : ℕ, i.val ≤ t → t ≤ j.val →
        ∀ p : Fin n, p.val = t → mate.SameBlock i p := by
      intro t
      induction t with
      | zero =>
        intro hi _ p hp
        have hip : i = p := Fin.ext (by omega)
        subst p
        exact Relation.EqvGen.refl _
      | succ t ih =>
        intro hi hj p hp
        by_cases ht : i.val ≤ t
        · obtain ⟨a, b, ha, hb, hab⟩ := h t ht (by omega)
          have hbp : b = p := Fin.ext (by omega)
          subst b
          exact Relation.EqvGen.trans _ _ _ (ih ht (by omega) a ha)
            (Relation.EqvGen.rel _ _ hab)
        · have hip : i = p := Fin.ext (by omega)
          subst p
          exact Relation.EqvGen.refl _
    exact reach j.val hij (Nat.le_refl _) j rfl

theorem sameBlock_convex {mate : Mate n} {i j k : Fin n} (h : mate.SameBlock i k)
    (hij : i ≤ j) (hjk : j ≤ k) : mate.SameBlock i j ∧ mate.SameBlock j k := by
  have joined := (sameBlock_iff_joinAt (Nat.le_trans hij hjk)).mp h
  exact ⟨(sameBlock_iff_joinAt hij).mpr (fun t hi ht =>
      joined t hi (Nat.lt_of_lt_of_le ht hjk)),
    (sameBlock_iff_joinAt hjk).mpr (fun t hj ht =>
      joined t (Nat.le_trans hij hj) ht)⟩

/-- The mate of a cut, with its endpoints in increasing order. -/
def mateCut (mate : Mate n) (cut : Fin n × Fin n) : Fin n × Fin n :=
  if mate cut.1 < mate cut.2 then (mate cut.1, mate cut.2) else (mate cut.2, mate cut.1)

private theorem mateCut_ordered {mate : Mate n} {cut : Fin n × Fin n}
    (hcut : cut.1 < cut.2) : (mate.mateCut cut).1 < (mate.mateCut cut).2 := by
  have hne : mate cut.1 ≠ mate cut.2 :=
    fun h => Fin.ne_of_lt hcut (mate.involutive.injective h)
  have hval : (mate cut.1).val ≠ (mate cut.2).val := fun h => hne (Fin.ext h)
  by_cases h : mate cut.1 < mate cut.2
  · simpa only [mateCut, ite_eq_left h] using h
  · have hswap : mate cut.2 < mate cut.1 := by
      change ¬ (mate cut.1).val < (mate cut.2).val at h
      change (mate cut.2).val < (mate cut.1).val
      omega
    simpa only [mateCut, ite_eq_right h] using hswap

private theorem mateCut_mateCut {mate : Mate n} {cut : Fin n × Fin n}
    (hcut : cut.1 < cut.2) : mate.mateCut (mate.mateCut cut) = cut := by
  rcases cut with ⟨i, j⟩
  change i < j at hcut
  unfold mateCut
  split
  · simp [hcut]
  · have hrev : ¬ j < i := by
      change i.val < j.val at hcut
      change ¬ j.val < i.val
      omega
    simp [hrev]

/-- Removing two intervals gives at most two new positional cuts. Each such cut
determines the start of an omitted interval by moving one position past its left endpoint. -/
theorem new_cuts_le_two (keep : Fin m ↪ Fin n)
    (ordered : ∀ i j, i < j → keep i < keep j) (a b c d : ℕ)
    (coverage : ∀ x : Fin n, (∃ i, keep i = x) ↔
      ¬ (a ≤ x.val ∧ x.val < b) ∧ ¬ (c ≤ x.val ∧ x.val < d))
    (cuts : Finset (Fin m × Fin m))
    (hcuts : ∀ cut ∈ cuts, cut.1 < cut.2 ∧ Adjacent cut.1 cut.2 ∧
      ¬ Adjacent (keep cut.1) (keep cut.2)) : cuts.card ≤ 2 := by
  let start (cut : Fin m × Fin m) := (keep cut.1).val + 1
  have step (cut : Fin m × Fin m) (hc : cut ∈ cuts) : cut.1.val + 1 = cut.2.val := by
    obtain ⟨ho, hj, -⟩ := hcuts cut hc
    change cut.1.val < cut.2.val at ho
    unfold Adjacent at hj
    omega
  have reflect_order {i j : Fin m} (h : (keep i).val < (keep j).val) :
      i.val < j.val := by
    by_contra hn
    have hle : j.val ≤ i.val := by omega
    rcases Nat.eq_or_lt_of_le hle with eq | lt
    · have equal : j = i := Fin.ext eq
      rw [equal] at h
      omega
    · have bound := ordered j i lt
      change (keep j).val < (keep i).val at bound
      omega
  have start_mem : Set.MapsTo start cuts ({a, c} : Finset ℕ) := by
    intro cut hc
    obtain ⟨ho, -, hold⟩ := hcuts cut hc
    have hkept := ordered _ _ ho
    change (keep cut.1).val < (keep cut.2).val at hkept
    have hgap : start cut < (keep cut.2).val := by
      have hmissing : (keep cut.1).val + 1 ≠ (keep cut.2).val :=
        fun equal => hold (Or.inl equal)
      change (keep cut.1).val + 1 < (keep cut.2).val
      omega
    let x : Fin n := ⟨start cut, Nat.lt_trans hgap (keep cut.2).isLt⟩
    have hx : ¬ ∃ i, keep i = x := by
      rintro ⟨i, hi⟩
      have hiv : (keep i).val = (keep cut.1).val + 1 := congrArg Fin.val hi
      have hright : (keep i).val < (keep cut.2).val := hi ▸ hgap
      have ihigh := reflect_order hright
      have ilow := reflect_order (i := cut.1) (j := i) (by omega)
      have hstep := step cut hc
      omega
    have hdel : ¬ (¬ (a ≤ x.val ∧ x.val < b) ∧ ¬ (c ≤ x.val ∧ x.val < d)) :=
      fun h => hx ((coverage x).mpr h)
    have kept := (coverage (keep cut.1)).mp ⟨cut.1, rfl⟩
    change ¬ (¬ (a ≤ (keep cut.1).val + 1 ∧ (keep cut.1).val + 1 < b) ∧
      ¬ (c ≤ (keep cut.1).val + 1 ∧ (keep cut.1).val + 1 < d)) at hdel
    have : start cut = a ∨ start cut = c := by
      change (keep cut.1).val + 1 = a ∨ (keep cut.1).val + 1 = c
      omega
    simpa using this
  have hinj : Set.InjOn start cuts := by
    intro x hx y hy hxy
    change (keep x.1).val + 1 = (keep y.1).val + 1 at hxy
    have left : x.1 = y.1 := keep.injective (Fin.ext (by omega))
    have right : x.2 = y.2 := Fin.ext (by
      rw [← step x hx, ← step y hy, left])
    exact Prod.ext left right
  have bound := Finset.card_le_card_of_injOn start start_mem hinj
  rcases Finset.card_pair_eq_one_or_two (a := a) (b := c) with h | h <;> omega

/-- Charge each newly joined cut pair to a new positional cut. A cut pair with
both cuts already adjacent would already have joined in the original word. -/
theorem new_join_pairs_le_new_cuts {old : Mate n} {rest : Mate m}
    (keep : Fin m ↪ Fin n) (commute : ∀ i, old (keep i) = keep (rest i))
    (newCuts representatives : Finset (Fin m × Fin m))
    (hnew : ∀ cut : Fin m × Fin m, cut.1 < cut.2 → Adjacent cut.1 cut.2 →
      ¬ Adjacent (keep cut.1) (keep cut.2) → cut ∈ newCuts)
    (hreps : ∀ cut ∈ representatives, cut.1 < cut.2 ∧ rest.Joined cut.1 cut.2 ∧
      ¬ old.Joined (keep cut.1) (keep cut.2) ∧ rest.mateCut cut ∉ representatives) :
    representatives.card ≤ newCuts.card := by
  classical
  let charge (cut : Fin m × Fin m) :=
    if Adjacent (keep cut.1) (keep cut.2) then rest.mateCut cut else cut
  apply Finset.card_le_card_of_injOn charge
  · intro cut hc
    change charge cut ∈ newCuts
    obtain ⟨ordered, joined, notOld, -⟩ := hreps cut hc
    by_cases adjacent : Adjacent (keep cut.1) (keep cut.2)
    · have mateNotAdjacent : ¬ Adjacent (keep (rest cut.1)) (keep (rest cut.2)) := by
        intro h
        apply notOld
        refine ⟨adjacent, ?_, ?_⟩
        · simpa only [commute] using h
        · rw [commute]
          exact fun heq => joined.2.2 (keep.injective heq)
      have hm := hnew (rest.mateCut cut) (mateCut_ordered ordered)
      simp only [charge, ite_eq_left adjacent]
      by_cases orderedMate : rest cut.1 < rest cut.2
      · simp only [mateCut, ite_eq_left orderedMate] at hm ⊢
        exact hm joined.2.1 mateNotAdjacent
      · simp only [mateCut, ite_eq_right orderedMate] at hm ⊢
        exact hm joined.2.1.symm (fun h => mateNotAdjacent h.symm)
    · simpa only [charge, ite_eq_right adjacent] using hnew cut ordered joined.1 adjacent
  · intro x hx y hy hxy
    by_cases h₁ : Adjacent (keep x.1) (keep x.2)
    · by_cases h₂ : Adjacent (keep y.1) (keep y.2)
      · have eqMate : rest.mateCut x = rest.mateCut y := by
          simpa only [charge, ite_eq_left h₁, ite_eq_left h₂] using hxy
        simpa only [mateCut_mateCut (hreps x hx).1, mateCut_mateCut (hreps y hy).1] using
          congrArg rest.mateCut eqMate
      · have eqMate : rest.mateCut x = y := by
          simpa only [charge, ite_eq_left h₁, ite_eq_right h₂] using hxy
        exact False.elim ((hreps x hx).2.2.2 (eqMate.symm ▸ hy))
    · by_cases h₂ : Adjacent (keep y.1) (keep y.2)
      · have eqMate : x = rest.mateCut y := by
          simpa only [charge, ite_eq_right h₁, ite_eq_left h₂] using hxy
        exact False.elim ((hreps y hy).2.2.2 (eqMate ▸ hx))
      · simpa only [charge, ite_eq_right h₁, ite_eq_right h₂] using hxy

end Mate

end DoubleOccurrence
