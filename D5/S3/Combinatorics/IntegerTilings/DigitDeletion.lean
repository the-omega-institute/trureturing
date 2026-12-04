/- GID: D5/S3/Combinatorics/IntegerTilings/DigitDeletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/DigitDeletion
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Delete an unused digit depth while scaling the independence number by the alphabet size. -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod

/-!
# Digit deletion in prefix graphs

The old vertex type splits into one slice per deleted digit. Each slice induces the
reduced graph. The projection sends each old edge to a reduced edge, which makes the
full preimage of a reduced independent set independent even across slices.
-/

namespace DigitDeletion

open scoped BigOperators

/-- If each label slice induces `G` and every edge projects to a `G` edge, the
independence number scales by the number of labels. -/
theorem indepNum_eq_card_mul {L V W : Type*} [Fintype L] [Finite V]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : W ≃ L × V)
    (withinSlice : ∀ ⦃x y : W⦄, (e x).1 = (e y).1 → G.Adj (e x).2 (e y).2 → H.Adj x y)
    (projectsEdge : ∀ ⦃x y : W⦄, H.Adj x y → G.Adj (e x).2 (e y).2) :
    H.indepNum = Fintype.card L * G.indepNum := by
  classical
  let : Finite W := Finite.of_injective e e.injective
  apply le_antisymm
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    let slice (a : L) := s.filter fun x => (e x).1 = a
    have slice_le (a : L) : (slice a).card ≤ G.indepNum := by
      let project (x : W) : V := (e x).2
      have injectiveOn : Set.InjOn project (slice a : Set W) := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp (show x ∈ slice a from hx)).2
        have hy' := (Finset.mem_filter.mp (show y ∈ slice a from hy)).2
        exact e.injective (Prod.ext (hx'.trans hy'.symm) hxy)
      have independent : G.IsIndepSet ((slice a).image project : Finset V) := by
        intro v hv w hw hvw edge
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show v ∈ (slice a).image project from hv)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (show w ∈ (slice a).image project from hw)
        obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp hx
        obtain ⟨hys, hya⟩ := Finset.mem_filter.mp hy
        exact hs.isIndepSet hxs hys (fun h => hvw (congrArg project h))
          (withinSlice (hxa.trans hya.symm) edge)
      rw [← Finset.card_image_of_injOn injectiveOn]
      exact independent.card_le_indepNum
    calc
      H.indepNum = s.card := hs.card_eq.symm
      _ = ∑ a : L, (slice a).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _a : L, G.indepNum := Finset.sum_le_sum fun a _ => slice_le a
      _ = Fintype.card L * G.indepNum := by simp
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    let lift := ((Finset.univ : Finset L).product s).map e.symm.toEmbedding
    have independent : H.IsIndepSet lift := by
      intro x hx y hy _ edge
      have hx' : e x ∈ (Finset.univ : Finset L).product s := Finset.mem_map_equiv.mp hx
      have hy' : e y ∈ (Finset.univ : Finset L).product s := Finset.mem_map_equiv.mp hy
      have projected := projectsEdge edge
      exact hs.isIndepSet (Finset.mem_product.mp hx').2
        (Finset.mem_product.mp hy').2 projected.ne projected
    calc
      Fintype.card L * G.indepNum = lift.card := by
        simp [lift, Finset.card_product, hs.card_eq]
      _ ≤ H.indepNum := independent.card_le_indepNum

private def PrefixStops {L : Type*} {n : ℕ} (x y : Fin n → L) (d : ℕ) : Prop :=
  n ≤ d ∨ ∃ i : Fin n, i.val = d ∧ x i ≠ y i

/-- The index of the first unequal digit, or the string length when all digits agree. -/
noncomputable def commonPrefixLength {L : Type*} {n : ℕ} (x y : Fin n → L) : ℕ := by
  classical
  exact Nat.find (show ∃ d, PrefixStops x y d from ⟨n, Or.inl le_rfl⟩)

theorem commonPrefixLength_eq_iff {L : Type*} {n d : ℕ} {x y : Fin n → L} :
    commonPrefixLength x y = d ↔
      d ≤ n ∧ (∀ i : Fin n, i.val < d → x i = y i) ∧
        (∀ i : Fin n, i.val = d → x i ≠ y i) := by
  classical
  let existsStop : ∃ k, PrefixStops x y k := ⟨n, Or.inl le_rfl⟩
  change Nat.find existsStop = d ↔ _
  constructor
  · rintro rfl
    refine ⟨Nat.find_min' _ (Or.inl le_rfl : PrefixStops x y n), ?_, ?_⟩
    · intro i hi
      by_contra hne
      exact Nat.find_min existsStop hi (Or.inr ⟨i, rfl, hne⟩)
    · intro i hi
      rcases Nat.find_spec existsStop with h | ⟨k, hk, hne⟩
      · exact (Nat.not_le_of_lt i.isLt (h.trans_eq hi.symm)).elim
      · have : i = k := Fin.ext (hi.trans hk.symm)
        simpa only [this] using hne
  · rintro ⟨hd, agrees, differs⟩
    apply le_antisymm
    · apply Nat.find_min'
      rcases hd.lt_or_eq with h | rfl
      · exact Or.inr ⟨⟨d, h⟩, rfl, differs ⟨d, h⟩ rfl⟩
      · exact Or.inl le_rfl
    · by_contra! h
      rcases Nat.find_spec existsStop with hn | ⟨i, hi, hne⟩
      · exact (Nat.not_lt_of_le (hd.trans hn) h).elim
      · exact hne (agrees i (hi.trans_lt h))

/-- Common prefix length is symmetric in the two strings. -/
theorem commonPrefixLength_comm {L : Type*} {n : ℕ} (x y : Fin n → L) :
    commonPrefixLength x y = commonPrefixLength y x := by
  rw [commonPrefixLength_eq_iff]
  obtain ⟨bound, agrees, differs⟩ := commonPrefixLength_eq_iff.mp
    (rfl : commonPrefixLength y x = commonPrefixLength y x)
  exact ⟨bound, fun i hi => (agrees i hi).symm, fun i hi => Ne.symm (differs i hi)⟩

private theorem commonPrefixLength_self {L : Type*} {n : ℕ} (x : Fin n → L) :
    commonPrefixLength x x = n :=
  commonPrefixLength_eq_iff.mpr ⟨le_rfl, fun _ _ => rfl, fun i h => (i.isLt.ne h).elim⟩

/-- The old depth corresponding to a reduced depth. This also restores the full length. -/
def restoreDepth (j d : ℕ) : ℕ := if d < j then d else d + 1

private theorem restoreDepth_strictMono (j : ℕ) : StrictMono (restoreDepth j) := by
  intro a b hab
  unfold restoreDepth
  split <;> split <;> omega

private theorem restoreDepth_ne (j d : ℕ) : restoreDepth j d ≠ j := by
  unfold restoreDepth
  split <;> omega

private theorem restoreDepth_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.succAbove i).val = restoreDepth j.val i.val := by
  unfold Fin.succAbove restoreDepth
  change (if i.val < j.val then i.castSucc else i.succ).val = _
  split <;> simp_all

/-- A retained depth is the first old difference exactly when it is the first reduced
difference and any earlier deleted digit agrees. Full-length comparisons are included. -/
theorem commonPrefixLength_eq_restoreDepth_iff {L : Type*} {n d : ℕ}
    (j : Fin (n + 1)) (x y : Fin (n + 1) → L) (hd : d ≤ n) :
    commonPrefixLength x y = restoreDepth j.val d ↔
      commonPrefixLength (j.removeNth x) (j.removeNth y) = d ∧ (d < j.val ∨ x j = y j) := by
  have mono := restoreDepth_strictMono j.val
  rw [commonPrefixLength_eq_iff, commonPrefixLength_eq_iff]
  constructor
  · rintro ⟨_, agrees, differs⟩
    refine ⟨⟨hd, ?_, ?_⟩, ?_⟩
    · intro i hi
      exact agrees (j.succAbove i) (by rw [restoreDepth_succAbove]; exact mono hi)
    · intro i hi
      exact differs (j.succAbove i) (by rw [restoreDepth_succAbove, hi])
    · by_cases h : d < j.val
      · exact Or.inl h
      · exact Or.inr (agrees j (by simp [restoreDepth, h]; omega))
  · rintro ⟨⟨_, agrees, differs⟩, compatible⟩
    refine ⟨by unfold restoreDepth; split <;> omega, ?_, ?_⟩
    · intro k hk
      rcases j.eq_self_or_eq_succAbove k with same | ⟨i, rfl⟩
      · subst k
        refine compatible.resolve_left ?_
        intro h
        exact (Nat.not_lt_of_ge (Nat.le_of_lt h)) (by simpa [restoreDepth, h] using hk)
      · rw [restoreDepth_succAbove] at hk
        exact agrees i (mono.lt_iff_lt.mp hk)
    · intro k hk
      rcases j.eq_self_or_eq_succAbove k with same | ⟨i, rfl⟩
      · subst k
        exact (restoreDepth_ne j.val d hk.symm).elim
      · rw [restoreDepth_succAbove] at hk
        exact differs i (mono.injective hk)

private theorem exists_restoreDepth {n : ℕ} (j : Fin (n + 1)) {d : ℕ}
    (h : d ≤ n + 1) (hne : d ≠ j.val) : ∃ k ≤ n, d = restoreDepth j.val k := by
  by_cases hlt : d < j.val
  · exact ⟨d, by omega, by simp [restoreDepth, hlt]⟩
  · have hk : ¬d - 1 < j.val := by omega
    exact ⟨d - 1, by omega, by simp [restoreDepth, hk]; omega⟩

open scoped Classical in
/-- Recover the old prefix length from the reduced words and the two deleted digits.
The prefix ends at the deleted position precisely when the words agree up to that
position and their deleted digits differ. -/
theorem commonPrefixLength_removeNth {L : Type*} {n : ℕ}
    (j : Fin (n + 1)) (x y : Fin (n + 1) → L) :
    commonPrefixLength x y =
      if commonPrefixLength (j.removeNth x) (j.removeNth y) < j.val ∨ x j = y j then
        restoreDepth j.val (commonPrefixLength (j.removeNth x) (j.removeNth y))
      else j.val := by
  classical
  split
  · next compatible =>
    have bound : commonPrefixLength (j.removeNth x) (j.removeNth y) ≤ n :=
      (commonPrefixLength_eq_iff.mp rfl).1
    exact (commonPrefixLength_eq_restoreDepth_iff j x y bound).mpr ⟨rfl, compatible⟩
  · next incompatible =>
    by_contra retained
    have bound : commonPrefixLength x y ≤ n + 1 := (commonPrefixLength_eq_iff.mp rfl).1
    obtain ⟨d, hd, restore⟩ := exists_restoreDepth j bound retained
    obtain ⟨length, compatible⟩ := (commonPrefixLength_eq_restoreDepth_iff j x y hd).mp restore
    exact incompatible (length.symm ▸ compatible)

/-- A prefix graph for one selected string coordinate and an arbitrary context of other
coordinates. For a product of strings, put the other strings in the context and test
the entire vector of prefix lengths in `forbidden`. -/
noncomputable def prefixGraph {C L : Type*} {n : ℕ} (forbidden : C → C → ℕ → Prop)
    (symmetric : ∀ d ⦃c c'⦄, forbidden c c' d → forbidden c' c d) :
    SimpleGraph (C × (Fin n → L)) where
  Adj x y := x ≠ y ∧ forbidden x.1 y.1 (commonPrefixLength x.2 y.2)
  symm.symm x y := by
    rintro ⟨hne, edge⟩
    exact ⟨hne.symm, commonPrefixLength_comm x.2 y.2 ▸ symmetric _ edge⟩
  loopless.irrefl _ edge := edge.1 rfl

/-- The old vertex type is the product of the deleted digit and the reduced vertex type. -/
def deleteDigitEquiv {C L : Type*} {n : ℕ} (j : Fin (n + 1)) :
    (C × (Fin (n + 1) → L)) ≃ L × (C × (Fin n → L)) where
  toFun x := (x.2 j, x.1, j.removeNth x.2)
  invFun x := (x.2.1, j.insertNth x.1 x.2.2)
  left_inv x := Prod.ext rfl (Fin.insertNth_self_removeNth j x.2)
  right_inv x := by simp

/-- Exact adjacency under deletion. When digits differ, a reduced edge survives precisely
when the first difference was before the deleted position. -/
theorem adj_deleteDigit_iff {C L : Type*} {n : ℕ} (j : Fin (n + 1))
    (forbidden : C → C → ℕ → Prop)
    (symmetric : ∀ d ⦃c c'⦄, forbidden c c' d → forbidden c' c d)
    (absent : ∀ c c', ¬forbidden c c' j.val)
    (x y : C × (Fin (n + 1) → L)) :
    (prefixGraph forbidden symmetric).Adj x y ↔
      (prefixGraph (fun c c' d => forbidden c c' (restoreDepth j.val d))
        (fun d => symmetric (restoreDepth j.val d))).Adj
          ((deleteDigitEquiv j) x).2 ((deleteDigitEquiv j) y).2 ∧
      (commonPrefixLength (j.removeNth x.2) (j.removeNth y.2) < j.val ∨ x.2 j = y.2 j) := by
  change (x ≠ y ∧ forbidden x.1 y.1 (commonPrefixLength x.2 y.2)) ↔
    (((deleteDigitEquiv j) x).2 ≠ ((deleteDigitEquiv j) y).2 ∧
      forbidden x.1 y.1
        (restoreDepth j.val (commonPrefixLength (j.removeNth x.2) (j.removeNth y.2)))) ∧ _
  classical
  rw [commonPrefixLength_removeNth j x.2 y.2]
  by_cases compatible : commonPrefixLength (j.removeNth x.2) (j.removeNth y.2) < j.val ∨
      x.2 j = y.2 j
  · simp only [compatible, and_true]
    constructor
    · rintro ⟨hne, edge⟩
      refine ⟨?_, edge⟩
      intro sameReduced
      have sameWord : j.removeNth x.2 = j.removeNth y.2 := congrArg Prod.snd sameReduced
      have sameDigit : x.2 j = y.2 j := compatible.resolve_left (by
        rw [sameWord, commonPrefixLength_self]
        exact Nat.not_lt_of_ge (Nat.le_of_lt_succ j.isLt))
      exact hne ((deleteDigitEquiv j).injective (Prod.ext sameDigit sameReduced))
    · rintro ⟨hne, edge⟩
      exact ⟨fun h => hne (congrArg (fun z => ((deleteDigitEquiv j) z).2) h), edge⟩
  · simp [compatible, absent]

/-- Deleting an unused digit divides the independence number by the alphabet size,
expressed as a multiplication identity. -/
theorem indepNum_deleteDigit {C L : Type*} [Finite C] [Fintype L] {n : ℕ}
    (j : Fin (n + 1)) (forbidden : C → C → ℕ → Prop)
    (symmetric : ∀ d ⦃c c'⦄, forbidden c c' d → forbidden c' c d)
    (absent : ∀ c c', ¬forbidden c c' j.val) :
    (prefixGraph (n := n + 1) (L := L) forbidden symmetric).indepNum =
      Fintype.card L *
        (prefixGraph (n := n) (L := L) (fun c c' d => forbidden c c' (restoreDepth j.val d))
          (fun d => symmetric (restoreDepth j.val d))).indepNum := by
  apply indepNum_eq_card_mul _ _ (deleteDigitEquiv j)
  · intro x y sameDigit edge
    exact (adj_deleteDigit_iff j forbidden symmetric absent x y).mpr ⟨edge, Or.inr sameDigit⟩
  · intro x y edge
    exact ((adj_deleteDigit_iff j forbidden symmetric absent x y).mp edge).1

end DigitDeletion
