/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A high-degree vertex reduces the octagon Ramsey bound to finite bipartite and marked cases. -/

import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.PiLex
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

/-! A seven-vertex path can close at a vertex of high degree. The complementary
cycle alternative retains the vertices adjacent to that vertex as marks. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Set YoshidaTargetRamsey
open scoped Classical

section Copies

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private theorem copy_of_external_neighbors (f : Fin 8 ↪ V)
    (hf : ∀ i : Fin 8, G.Adj (f i) (f (i + 1))) (i : Fin 8)
    (h : 5 ≤ (G.neighborSet (f i) \ range f).ncard) : target ⊑ G := by
  obtain ⟨leaves, hleaves⟩ := vertices_in h
  let rotated : Fin 8 ↪ V :=
    ⟨fun j => f (i + j), fun _ _ he => add_left_cancel (f.injective he)⟩
  refine copy_of_cycle rotated (fun j => ?_) leaves (fun j => ?_) ?_
  · change G.Adj (f (i + j)) (f (i + (j + 1)))
    simpa only [add_assoc] using hf (i + j)
  · change G.Adj (f (i + 0)) (leaves j)
    simpa only [add_zero, mem_neighborSet] using (hleaves j).1
  · intro j k he
    exact (hleaves k).2 ⟨i + j, he⟩

private theorem copy_of_seven_path {v : V} (p : Fin 7 ↪ V) (hv : v ∉ range p)
    (hp : ∀ i : Fin 6, G.Adj (p i.castSucc) (p i.succ))
    (h₀ : G.Adj v (p 0)) (h₆ : G.Adj v (p 6))
    (hleaves : 5 ≤ (G.neighborSet v \ range p).ncard) : target ⊑ G := by
  let f : Fin 8 ↪ V := ⟨Fin.cons v p, Fin.cons_injective_of_injective hv p.injective⟩
  have hset : G.neighborSet v \ range f = G.neighborSet v \ range p := by
    change G.neighborSet v \ range (Fin.cons v p) = _
    rw [Fin.range_cons]
    ext x
    by_cases hx : x = v
    · subst x
      simp [mem_neighborSet]
    · simp [hx]
  refine copy_of_external_neighbors f (fun i => ?_) 0 ?_
  · fin_cases i
    exacts [h₀, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5, h₆.symm]
  · change 5 ≤ (G.neighborSet v \ range f).ncard
    rwa [hset]

end Copies

/-- A red path on seven distinct vertices, starting and ending on the eight-vertex side. -/
def RedPathSeven (red : Fin 8 → Fin 6 → Bool) : Prop :=
  ∃ (a : Fin 4 ↪ Fin 8) (b : Fin 3 ↪ Fin 6),
    ∀ i : Fin 3, red (a i.castSucc) (b i) = true ∧ red (a i.succ) (b i) = true

/-- A blue octagon alternating between the two sides of the bipartition. -/
def BlueCycleEight (red : Fin 8 → Fin 6 → Bool) : Prop :=
  ∃ (a : Fin 4 ↪ Fin 8) (b : Fin 4 ↪ Fin 6),
    ∀ i : Fin 4, red (a i) (b i) = false ∧ red (a (i + 1)) (b i) = false

/-- The finite bipartite forcing statement for an eight-by-six crossing. -/
def BipartiteAlternative : Prop :=
  ∀ red : Fin 8 → Fin 6 → Bool, RedPathSeven red ∨ BlueCycleEight red

/-- The allowable counts of red marks on the blue cycle and off it. -/
def MarkCounts (a b : ℕ) : Prop :=
  (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7) ∨ (a = 5 ∧ b = 6) ∨
    (4 ≤ a ∧ a ≤ 8 ∧ a + b = 12)

/-- The cycle sits in the complement of red. Its marked vertices are precisely
the red neighbors of the center on the cycle, together with the selected
red neighbors off the cycle. -/
structure MarkedBlueCycle (R : SimpleGraph (Fin 17)) (v : Fin 17) (cycle : Fin 8 ↪ Fin 17)
    (offCycleMarks : Set (Fin 17)) : Prop where
  cyclic : ∀ i : Fin 8, Rᶜ.Adj (cycle i) (cycle (i + 1))
  center_off_cycle : v ∉ range cycle
  offCycleMarks_subset : offCycleMarks ⊆ R.neighborSet v \ range cycle
  markCounts : MarkCounts (R.neighborSet v ∩ range cycle).ncard offCycleMarks.ncard

private noncomputable def redPathOrder : Fin 7 ≃ Fin 4 ⊕ Fin 3 :=
  (Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1,
    Sum.inl 2, Sum.inr 2, Sum.inl 3] : Fin 7 → Fin 4 ⊕ Fin 3) (by decide))

private noncomputable def blueCycleOrder : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
  (Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1,
    Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3] : Fin 8 → Fin 4 ⊕ Fin 4) (by decide))

private theorem split_mark_counts {R : SimpleGraph (Fin 17)} {v : Fin 17}
    {C A : Set (Fin 17)} (hsize : C.ncard = 8) (hA : A ⊆ R.neighborSet v)
    (ha : A.ncard = min (R.neighborSet v).ncard 10) (hCA : (C ∩ A).ncard = 4)
    (hv : 9 ≤ (R.neighborSet v).ncard) :
    ∃ M ⊆ R.neighborSet v \ C, MarkCounts (R.neighborSet v ∩ C).ncard M.ncard := by
  let d := (R.neighborSet v).ncard
  let a := (R.neighborSet v ∩ C).ncard
  have hale : a ≤ 8 := (ncard_le_ncard inter_subset_right).trans_eq hsize
  have hage : 4 ≤ a := by
    rw [← hCA]
    exact ncard_le_ncard (fun x hx => ⟨hA hx.2, hx.1⟩)
  have harem : a ≤ 4 + (d - A.ncard) := by
    have h : (R.neighborSet v ∩ C) \ A ⊆ R.neighborSet v \ A :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    have h' := ncard_le_ncard h
    rw [ncard_sdiff hA] at h'
    have eq : (R.neighborSet v ∩ C) ∩ A = C ∩ A := by
      ext x
      exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨hA hx.2, hx.1⟩, hx.2⟩⟩
    have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard (R.neighborSet v ∩ C) A
    rw [eq, hCA] at hsplit
    change _ = a at hsplit
    change _ ≤ d - A.ncard at h'
    omega
  have hcount : a + (R.neighborSet v \ C).ncard = d :=
    ncard_inter_add_ncard_sdiff_eq_ncard _ _
  change 9 ≤ d at hv
  change A.ncard = min d 10 at ha
  by_cases hd : d ≤ 11
  · refine ⟨_, Subset.rfl, ?_⟩
    change MarkCounts a _
    unfold MarkCounts
    omega
  · obtain ⟨M, hsub, hM⟩ := exists_subset_card_eq
      (show 12 - a ≤ (R.neighborSet v \ C).ncard by omega)
    exact ⟨M, hsub, Or.inr (Or.inr (Or.inr (Or.inr ⟨hage, hale, by omega⟩)))⟩

private def combine {X Y V : Type*} (f : X ↪ V) (g : Y ↪ V)
    (h : Disjoint (range f) (range g)) : X ⊕ Y ↪ V where
  toFun := Sum.elim f g
  inj' := Sum.elim_injective.mpr ⟨f.injective, g.injective, fun x y he =>
    Set.disjoint_left.mp h ⟨x, rfl⟩ ⟨y, he.symm⟩⟩

private theorem range_combine {X Y V : Type*} {f : X ↪ V} {g : Y ↪ V}
    (h : Disjoint (range f) (range g)) : range (combine f g h) = range f ∪ range g := by
  ext v
  constructor
  · rintro ⟨x | y, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩

private theorem range_reindex {U W V : Type*} (e : U ≃ W) (f : W ↪ V) :
    range (e.toEmbedding.trans f) = range f := e.surjective.range_comp f

/-- Assuming the bipartite forcing statement, every vertex with at least nine red
neighbors yields a red target or a blue octagon with one of the marked partitions. -/
theorem copy_or_marked_cycle (bipartite : BipartiteAlternative)
    {R : SimpleGraph (Fin 17)} {v : Fin 17} (hv : 9 ≤ (R.neighborSet v).ncard) :
    target ⊑ R ∨ ∃ (cycle : Fin 8 ↪ Fin 17) (marks : Set (Fin 17)), MarkedBlueCycle R v cycle marks := by
  classical
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (Nat.min_le_left (R.neighborSet v).ncard 10)
  have hAv : v ∉ A := fun h => R.irrefl (hA h)
  let B := (insert v A)ᶜ
  have hb : B.ncard + A.ncard + 1 = 17 := by
    have h := ncard_compl_add_ncard (insert v A)
    rw [ncard_insert_of_notMem hAv, Nat.card_fin] at h
    change B.ncard + (A.ncard + 1) = 17 at h
    omega
  have hDis : Disjoint A B := Set.disjoint_left.mpr (fun _ h h' => h' (mem_insert_of_mem _ h))
  obtain ⟨a, ha'⟩ := vertices_in (s := A) (show 8 ≤ A.ncard by omega)
  obtain ⟨b, hb'⟩ := vertices_in (s := B) (show 6 ≤ B.ncard by omega)
  let red : Fin 8 → Fin 6 → Bool := fun i j => decide (R.Adj (a i) (b j))
  have red_iff (i j) : red i j = true ↔ R.Adj (a i) (b j) := by simp [red]
  have blue_of (i j) (h : red i j = false) : Rᶜ.Adj (a i) (b j) := by
    refine ⟨fun he => Set.disjoint_left.mp hDis (ha' i) (he.symm ▸ hb' j), ?_⟩
    exact fun h' => Bool.false_ne_true (h.symm.trans ((red_iff i j).mpr h'))
  have dis {k l : ℕ} (a' : Fin k ↪ Fin 8) (b' : Fin l ↪ Fin 6) :
      Disjoint (range (a'.trans a)) (range (b'.trans b)) :=
    hDis.mono (range_subset_iff.mpr fun i => ha' (a' i)) (range_subset_iff.mpr fun j => hb' (b' j))
  rcases bipartite red with ⟨a', b', hp⟩ | ⟨a', b', hc⟩
  · left
    let p := redPathOrder.toEmbedding.trans (combine (a'.trans a) (b'.trans b) (dis a' b'))
    have hrange : range p = range (a'.trans a) ∪ range (b'.trans b) :=
      (range_reindex _ _).trans (range_combine (dis a' b'))
    have hvp : v ∉ range p := by
      rw [hrange]
      rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact hAv (hi ▸ ha' (a' i))
      · exact (hj ▸ hb' (b' j) : v ∈ B) (mem_insert _ _)
    have hpath (i : Fin 6) : R.Adj (p i.castSucc) (p i.succ) := by
      have h₀ := (red_iff _ _).mp (hp 0).1
      have h₁ := ((red_iff _ _).mp (hp 0).2).symm
      have h₂ := (red_iff _ _).mp (hp 1).1
      have h₃ := ((red_iff _ _).mp (hp 1).2).symm
      have h₄ := (red_iff _ _).mp (hp 2).1
      have h₅ := ((red_iff _ _).mp (hp 2).2).symm
      fin_cases i
      exacts [h₀, h₁, h₂, h₃, h₄, h₅]
    have hleft : R.Adj v (p 0) := hA (ha' (a' 0))
    have hright : R.Adj v (p 6) := hA (ha' (a' 3))
    have hsub : A \ range (a'.trans a) ⊆ R.neighborSet v \ range p := by
      rw [hrange]
      rintro u ⟨hu, hnot⟩
      exact ⟨hA hu, fun h => h.elim hnot (fun ⟨j, hj⟩ =>
        Set.disjoint_left.mp hDis hu (hj ▸ hb' (b' j)))⟩
    have hcard : (range (a'.trans a)).ncard = 4 := by
      rw [ncard_range_of_injective (a'.trans a).injective, Nat.card_fin]
    have hn := ncard_le_ncard hsub
    have hsubset : range (a'.trans a) ⊆ A := range_subset_iff.mpr fun i => ha' (a' i)
    rw [ncard_sdiff hsubset, hcard] at hn
    exact copy_of_seven_path p hvp hpath hleft hright (by omega)
  · right
    let cycle := blueCycleOrder.toEmbedding.trans (combine (a'.trans a) (b'.trans b) (dis a' b'))
    have hrange : range cycle = range (a'.trans a) ∪ range (b'.trans b) :=
      (range_reindex _ _).trans (range_combine (dis a' b'))
    have hsub : range cycle ∩ A = range (a'.trans a) := by
      rw [hrange]
      ext u
      refine ⟨fun ⟨hu, huA⟩ => hu.elim id (fun ⟨j, hj⟩ =>
        (Set.disjoint_left.mp hDis huA (hj ▸ hb' (b' j))).elim), ?_⟩
      rintro ⟨i, rfl⟩
      exact ⟨Or.inl ⟨i, rfl⟩, ha' (a' i)⟩
    have hCA : (range cycle ∩ A).ncard = 4 := by
      rw [hsub, ncard_range_of_injective (a'.trans a).injective, Nat.card_fin]
    have hcycle : (range cycle).ncard = 8 := by
      rw [ncard_range_of_injective cycle.injective, Nat.card_fin]
    obtain ⟨M, hM, hcounts⟩ := split_mark_counts hcycle hA ha hCA hv
    refine ⟨cycle, M, ⟨?_, ?_, hM, hcounts⟩⟩
    · intro i
      have h₀ (j : Fin 4) := blue_of _ _ (hc j).1
      have h₁ (j : Fin 4) := (blue_of _ _ (hc j).2).symm
      fin_cases i
      exacts [h₀ 0, h₁ 0, h₀ 1, h₁ 1, h₀ 2, h₁ 2, h₀ 3, h₁ 3]
    · rw [hrange]
      rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact hAv (hi ▸ ha' (a' i))
      · exact (hj ▸ hb' (b' j) : v ∈ B) (mem_insert _ _)

/-- A marked cycle partitions the other vertices into the cycle and eight off-cycle vertices. -/
theorem off_cycle_card {v : Fin 17} {cycle : Fin 8 ↪ Fin 17} (hv : v ∉ range cycle) :
    ((insert v (range cycle))ᶜ : Set (Fin 17)).ncard = 8 := by
  rw [ncard_compl, Nat.card_fin, ncard_insert_of_notMem hv,
    ncard_range_of_injective cycle.injective, Nat.card_fin]

/-- The positive crossing clauses. For a marked row every five off-cycle
vertices include a red neighbor. For an unmarked row four suffice, because the
center can serve as a fifth blue leaf. -/
theorem MarkedBlueCycle.red_neighbor_in_row {R : SimpleGraph (Fin 17)} {v : Fin 17}
    {cycle : Fin 8 ↪ Fin 17} {M : Set (Fin 17)} (hc : MarkedBlueCycle R v cycle M)
    (havoid : ¬ target ⊑ Rᶜ) (i : Fin 8) {S : Set (Fin 17)}
    (hS : S ⊆ (insert v (range cycle))ᶜ)
    (hcard : if R.Adj v (cycle i) then 5 ≤ S.ncard else 4 ≤ S.ncard) :
    ∃ x ∈ S, R.Adj (cycle i) x := by
  classical
  by_contra! h
  have hBlue (x : Fin 17) (hx : x ∈ S) : x ∈ Rᶜ.neighborSet (cycle i) \ range cycle := by
    have hout := hS hx
    have hnot : x ∉ range cycle := fun hm => hout (mem_insert_of_mem _ hm)
    exact ⟨⟨fun he => hnot ⟨i, he⟩, h x hx⟩, hnot⟩
  apply havoid
  apply copy_of_external_neighbors cycle hc.cyclic i
  split at hcard
  · exact hcard.trans (ncard_le_ncard hBlue)
  · rename_i hRed
    have hvS : v ∉ S := fun hv => hS hv (mem_insert _ _)
    have hsub : insert v S ⊆ Rᶜ.neighborSet (cycle i) \ range cycle := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨⟨fun e => hc.center_off_cycle ⟨i, e⟩, fun ha => hRed ha.symm⟩, hc.center_off_cycle⟩
      · exact hBlue x hx
    have hle := ncard_le_ncard hsub
    rw [ncard_insert_of_notMem hvS] at hle
    omega

/-- The all-negative path clauses. Under avoidance, every seven-vertex path
candidate with marked ends and five unused marks has a blue consecutive edge. -/
theorem MarkedBlueCycle.blue_edge_on_path {R : SimpleGraph (Fin 17)} {v : Fin 17}
    {cycle : Fin 8 ↪ Fin 17} {M : Set (Fin 17)} (hc : MarkedBlueCycle R v cycle M)
    (havoid : ¬ target ⊑ R) (path : Fin 7 ↪ Fin 17) (hv : v ∉ range path)
    (hstart : path 0 ∈ (R.neighborSet v ∩ range cycle) ∪ M)
    (hend : path 6 ∈ (R.neighborSet v ∩ range cycle) ∪ M)
    (hleaves : 5 ≤ (((R.neighborSet v ∩ range cycle) ∪ M) \ range path).ncard) :
    ∃ i : Fin 6, Rᶜ.Adj (path i.castSucc) (path i.succ) := by
  have hmarks : (R.neighborSet v ∩ range cycle) ∪ M ⊆ R.neighborSet v :=
    union_subset inter_subset_left (hc.offCycleMarks_subset.trans sdiff_subset)
  by_contra! h
  have hp (i : Fin 6) : R.Adj (path i.castSucc) (path i.succ) := by
    by_contra hn
    exact h i ⟨path.injective.ne (Fin.castSucc_lt_succ (i := i)).ne, hn⟩
  exact havoid (copy_of_seven_path path hv hp (hmarks hstart) (hmarks hend)
    (hleaves.trans (ncard_le_ncard (sdiff_subset_sdiff_left hmarks))))

/-- The finite obligations for the unconditional upper bound consist of the
bipartite alternative and exclusion of an avoiding coloring in each marked case. -/
theorem ordinaryForces_seventeen_of_cases (bipartite : BipartiteAlternative)
    (marked : ∀ (R : SimpleGraph (Fin 17)) (v : Fin 17) (cycle : Fin 8 ↪ Fin 17)
      (M : Set (Fin 17)), MarkedBlueCycle R v cycle M → ∃ b, target ⊑ colorGraph R b) :
    OrdinaryForces target 17 := by
  intro R
  by_cases hb : ∀ v, (R.neighborSet v).ncard = 8
  · exact balanced_forces R hb
  push Not at hb
  obtain ⟨v, hv⟩ := hb
  have hc : (R.neighborSet v).ncard + (Rᶜ.neighborSet v).ncard = 16 := by
    have hdis : Disjoint (R.neighborSet v) (Rᶜ.neighborSet v) :=
      Set.disjoint_left.mpr fun _ h h' => h'.2 h
    have hu : R.neighborSet v ∪ Rᶜ.neighborSet v = (univ \ {v} : Set (Fin 17)) := by
      ext x
      by_cases h : v = x
      · subst x
        simp [mem_neighborSet]
      · simp [mem_neighborSet, compl_adj, h, Ne.symm h, or_not]
    rw [← ncard_union_eq hdis, hu, ncard_sdiff_singleton_of_mem (mem_univ v), ncard_univ, Nat.card_fin]
  have solve (G : SimpleGraph (Fin 17)) (hdeg : 9 ≤ (G.neighborSet v).ncard) :
      ∃ b, target ⊑ colorGraph G b := by
    rcases copy_or_marked_cycle bipartite hdeg with h | ⟨f, M, h⟩
    · exact ⟨true, h⟩
    · exact marked G v f M h
  by_cases hr : 9 ≤ (R.neighborSet v).ncard
  · exact solve R hr
  obtain ⟨b, h⟩ := solve Rᶜ (by omega)
  cases b with
  | true => exact ⟨false, h⟩
  | false => exact ⟨true, by simpa [colorGraph] using h⟩

section Matrix

variable {m n : ℕ}

/-- Relabelings may permute indices within each of the marked and unmarked blocks. -/
private def PreservesMarks (k : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (p i).val < k ↔ i.val < k

private theorem PreservesMarks.trans {k : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : PreservesMarks k p) (hq : PreservesMarks k q) : PreservesMarks k (p.trans q) :=
  fun i => (hq (p i)).trans (hp i)

private theorem preservesMarks_swap {k : ℕ} {i j : Fin n}
    (h : i.val < k ↔ j.val < k) : PreservesMarks k (Equiv.swap i j) := by
  intro x
  by_cases hi : x = i
  · subst x
    simpa using h.symm
  by_cases hj : x = j
  · subst x
    simpa using h
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Within each block, a row above another row cannot first differ by a zero
above a one. -/
def RowsDecreasing (a : ℕ) (red : Fin m → Fin n → Bool) : Prop :=
  ∀ i j : Fin m, i < j → (i.val < a ↔ j.val < a) →
    ∀ k, (∀ l < k, red i l = red j l) → ¬(red i k = false ∧ red j k = true)

/-- Within each block, a column to the left of another column cannot first
differ by a zero to the left of a one. -/
def ColumnsDecreasing (b : ℕ) (red : Fin m → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → (i.val < b ↔ j.val < b) →
    ∀ k, (∀ l < k, red l i = red l j) → ¬(red k i = false ∧ red k j = true)

/-- Permuting rows and columns within the marked and unmarked blocks gives a
rectangular matrix in which both axes decrease lexicographically. -/
theorem lex_relabel (a b : ℕ) (red : Fin m → Fin n → Bool) :
    ∃ (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)),
      (∀ i, (p i).val < a ↔ i.val < a) ∧ (∀ j, (q j).val < b ↔ j.val < b) ∧
      RowsDecreasing a (fun i j => red (p i) (q j)) ∧
      ColumnsDecreasing b (fun i j => red (p i) (q j)) := by
  classical
  let admissible := (Finset.univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin n))).filter
    (fun pq => PreservesMarks a pq.1 ∧ PreservesMarks b pq.2)
  let matrix (pq : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
      Lex (Fin m → Lex (Fin n → Bool)) :=
    toLex fun i => toLex fun j => red (pq.1 i) (pq.2 j)
  have hne : admissible.Nonempty :=
    ⟨(Equiv.refl _, Equiv.refl _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Iff.rfl,
      fun _ => Iff.rfl⟩⟩
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := Finset.exists_max_image admissible matrix hne
  obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp hpq).2
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · intro i j hij hmark k hbefore hbad
    let swap := Equiv.swap i j
    have hmem : (swap.trans p, q) ∈ admissible :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (preservesMarks_swap hmark).trans hp, hq⟩
    have hlt : matrix (p, q) < matrix (swap.trans p, q) := by
      refine ⟨i, ?_, k, ?_, ?_⟩
      · intro r hr
        have hi : r ≠ i := hr.ne
        have hj : r ≠ j := (hr.trans hij).ne
        simp [matrix, swap, Equiv.swap_apply_of_ne_of_ne hi hj]
      · intro l hl
        simpa [matrix, swap] using hbefore l hl
      · change red (p i) (q k) < red (p (swap i)) (q k)
        simp [swap, hbad.1, hbad.2]
    exact (not_lt_of_ge (hmax _ hmem)) hlt
  · intro i j hij hmark k hbefore hbad
    let swap := Equiv.swap i j
    have hmem : (p, swap.trans q) ∈ admissible :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, (preservesMarks_swap hmark).trans hq⟩
    have hlt : matrix (p, q) < matrix (p, swap.trans q) := by
      refine ⟨k, ?_, i, ?_, ?_⟩
      · intro r hr
        change toLex (fun c => red (p r) (q c)) = toLex (fun c => red (p r) (q (swap c)))
        congr 1
        funext c
        by_cases hi : c = i
        · subst c
          simpa [swap] using hbefore r hr
        by_cases hj : c = j
        · subst c
          simpa [swap] using (hbefore r hr).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      · intro c hci
        change red (p k) (q c) = red (p k) (q (swap c))
        have he : swap c = c := Equiv.swap_apply_of_ne_of_ne hci.ne (hci.trans hij).ne
        rw [he]
      · change red (p k) (q i) < red (p k) (q (swap i))
        simp [swap, hbad.1, hbad.2]
    exact (not_lt_of_ge (hmax _ hmem)) hlt

private theorem enumerate_marked {s t : Set (Fin 17)} (ht : t ⊆ s) (hs : s.ncard = 8) :
    ∃ f : Fin 8 ↪ Fin 17, range f = s ∧ ∀ i, f i ∈ t ↔ i.val < t.ncard := by
  obtain ⟨marked, hm⟩ := vertices_in (s := t) le_rfl
  obtain ⟨unmarked, hu⟩ := vertices_in (s := s \ t) le_rfl
  have hmarks : range marked = t :=
    eq_of_subset_of_ncard_le (range_subset_iff.mpr hm) (by
      rw [ncard_range_of_injective marked.injective, Nat.card_fin])
  have hunmarks : range unmarked = s \ t :=
    eq_of_subset_of_ncard_le (range_subset_iff.mpr hu) (by
      rw [ncard_range_of_injective unmarked.injective, Nat.card_fin])
  have hdis : Disjoint (range marked) (range unmarked) := by
    rw [hmarks, hunmarks]
    exact disjoint_sdiff_right
  have hcard : t.ncard + (s \ t).ncard = 8 := by
    rw [add_comm, ncard_sdiff_add_ncard_of_subset ht, hs]
  let order := finSumFinEquiv.trans (finCongr hcard)
  let f := order.symm.toEmbedding.trans (combine marked unmarked hdis)
  refine ⟨f, ?_, ?_⟩
  · rw [show range f = range (combine marked unmarked hdis) from range_reindex _ _,
      range_combine, hmarks, hunmarks, union_sdiff_cancel ht]
  · intro i
    obtain ⟨i | i, rfl⟩ := order.surjective i
    · change combine marked unmarked hdis (order.symm (order (.inl i))) ∈ t ↔ _
      rw [Equiv.symm_apply_apply]
      change marked i ∈ t ↔ i.val < t.ncard
      exact iff_of_true (hm i) i.isLt
    · change combine marked unmarked hdis (order.symm (order (.inr i))) ∈ t ↔ _
      rw [Equiv.symm_apply_apply]
      change unmarked i ∈ t ↔ t.ncard + i.val < t.ncard
      exact iff_of_false (hu i).2 (by omega)

/-- The disjoint sides of a crossing, with the cycle on the left. -/
abbrev MatrixVertex := Fin 8 ⊕ Fin 8

/-- Red crossing edges can be read in either direction. -/
def RedCross (red : Fin 8 → Fin 8 → Bool) : MatrixVertex → MatrixVertex → Prop
  | .inl i, .inr j => red i j = true
  | .inr j, .inl i => red i j = true
  | .inl _, .inl _ | .inr _, .inr _ => False

/-- Marked matrix indices are the indicated initial segment of each side. -/
def IsMarked (a b : ℕ) : MatrixVertex → Prop
  | .inl i => i.val < a
  | .inr j => j.val < b

/-- The crossing constraints imposed by avoiding both colors of the target.
The row and path constraints express the geometric exclusions. The remaining
fields specify the order within the two blocks of each side. -/
structure AvoidingMatrix (a b : ℕ) (red : Fin 8 → Fin 8 → Bool) : Prop where
  rows : ∀ (i : Fin 8) (s : Set (Fin 8)),
    (if i.val < a then 5 ≤ s.ncard else 4 ≤ s.ncard) → ∃ j ∈ s, red i j = true
  paths : ∀ p : Fin 7 ↪ MatrixVertex, IsMarked a b (p 0) → IsMarked a b (p 6) →
    5 ≤ ({w | IsMarked a b w} \ range p).ncard →
    ∃ i : Fin 6, ¬ RedCross red (p i.castSucc) (p i.succ)
  rowOrder : RowsDecreasing a red
  columnOrder : ColumnsDecreasing b red

/-- Every avoiding coloring containing a marked blue cycle gives an avoiding
matrix after indexing the marks first and reordering within blocks. -/
theorem MarkedBlueCycle.exists_avoidingMatrix {R : SimpleGraph (Fin 17)} {v : Fin 17}
    {cycle : Fin 8 ↪ Fin 17} {M : Set (Fin 17)} (hc : MarkedBlueCycle R v cycle M)
    (hred : ¬ target ⊑ R) (hblue : ¬ target ⊑ Rᶜ) :
    ∃ (a b : ℕ) (red : Fin 8 → Fin 8 → Bool), MarkCounts a b ∧ AvoidingMatrix a b red := by
  classical
  let C := range cycle
  let D := (insert v C)ᶜ
  let markedC := R.neighborSet v ∩ C
  let a := markedC.ncard
  let b := M.ncard
  have hC : C.ncard = 8 := by rw [show C = range cycle from rfl,
    ncard_range_of_injective cycle.injective, Nat.card_fin]
  have hMD : M ⊆ D := by
    intro x hx
    obtain ⟨hr, hnot⟩ := hc.offCycleMarks_subset hx
    rintro (rfl | hC)
    · exact R.irrefl hr
    · exact hnot hC
  have hD : D.ncard = 8 := off_cycle_card hc.center_off_cycle
  obtain ⟨row, hrange, hrow⟩ := enumerate_marked inter_subset_right hC
  obtain ⟨col, crange, hcol⟩ := enumerate_marked hMD hD
  let original : Fin 8 → Fin 8 → Bool := fun i j => decide (R.Adj (row i) (col j))
  obtain ⟨p, q, hp, hq, hrows, hcols⟩ := lex_relabel a b original
  let ri := p.toEmbedding.trans row
  let cj := q.toEmbedding.trans col
  have hri : range ri = C := (range_reindex _ _).trans hrange
  have hcj : range cj = D := (range_reindex _ _).trans crange
  have hri_mark (i : Fin 8) : ri i ∈ markedC ↔ i.val < a := (hrow (p i)).trans (hp i)
  have hcj_mark (j : Fin 8) : cj j ∈ M ↔ j.val < b := (hcol (q j)).trans (hq j)
  have hriC (i : Fin 8) : ri i ∈ C := hri ▸ mem_range_self i
  have hcjD (j : Fin 8) : cj j ∈ D := hcj ▸ mem_range_self j
  have hdis : Disjoint (range ri) (range cj) := by
    rw [hri, hcj]
    exact Set.disjoint_left.mpr (fun _ hi hj => hj (mem_insert_of_mem _ hi))
  let host := combine ri cj hdis
  let red : Fin 8 → Fin 8 → Bool := fun i j => original (p i) (q j)
  have red_iff (i j) : red i j = true ↔ R.Adj (ri i) (cj j) := by simp [red, original, ri, cj]
  have hcross {x y : MatrixVertex} : RedCross red x y → R.Adj (host x) (host y) := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim
      | inr j => exact (red_iff i j).mp
    | inr j =>
      cases y with
      | inl i => exact fun h => ((red_iff i j).mp h).symm
      | inr i => exact False.elim
  have hmark {x : MatrixVertex} (hx : IsMarked a b x) : host x ∈ markedC ∪ M := by
    cases x with
    | inl i => exact Or.inl ((hri_mark i).mpr hx)
    | inr j => exact Or.inr ((hcj_mark j).mpr hx)
  refine ⟨a, b, red, hc.markCounts, ⟨?_, ?_, hrows, hcols⟩⟩
  · intro i s hs
    let S := cj '' s
    have hS : S ⊆ D := fun _ ⟨j, _, hj⟩ => hj ▸ hcjD j
    have he : S.ncard = s.ncard := ncard_image_of_injective s cj.injective
    obtain ⟨k, hk⟩ := hriC i
    have htest : R.Adj v (cycle k) ↔ i.val < a := by
      rw [hk, ← hri_mark i]
      exact ⟨fun h => ⟨h, hriC i⟩, And.left⟩
    have hs' : if R.Adj v (cycle k) then 5 ≤ S.ncard else 4 ≤ S.ncard := by
      rw [he]
      by_cases h : R.Adj v (cycle k)
      · simpa only [ite_eq_left h] using (show 5 ≤ s.ncard from by
          simpa only [ite_eq_left (htest.mp h)] using hs)
      · simpa only [ite_eq_right h] using (show 4 ≤ s.ncard from by
          simpa only [ite_eq_right (mt htest.mpr h)] using hs)
    obtain ⟨x, ⟨j, hj, rfl⟩, hx⟩ := hc.red_neighbor_in_row hblue k hS hs'
    exact ⟨j, hj, (red_iff i j).mpr (hk ▸ hx)⟩
  · intro path hf ht hleaves
    let hpath := path.trans host
    have hroot : v ∉ range hpath := by
      rintro ⟨i, hi⟩
      cases h : path i with
      | inl j =>
        have he : ri j = v := by simpa [hpath, host, combine, h] using hi
        exact hc.center_off_cycle (he ▸ hriC j)
      | inr j =>
        have he : cj j = v := by simpa [hpath, host, combine, h] using hi
        exact (he ▸ hcjD j : v ∈ D) (mem_insert _ _)
    have hsub : host '' ({w | IsMarked a b w} \ range path) ⊆
        (markedC ∪ M) \ range hpath := by
      rintro x ⟨w, ⟨hw, hn⟩, rfl⟩
      exact ⟨hmark hw, fun ⟨i, hi⟩ => hn ⟨i, host.injective hi⟩⟩
    have hcard := ncard_le_ncard hsub
    rw [ncard_image_of_injective _ host.injective] at hcard
    obtain ⟨j, hj⟩ := hc.blue_edge_on_path hred hpath hroot (hmark hf) (hmark ht) (hleaves.trans hcard)
    exact ⟨j, fun h => hj.2 (hcross h)⟩

/-- The finite marked-matrix obligation used with the bipartite alternative. -/
def MarkedMatricesImpossible : Prop :=
  ∀ a b (red : Fin 8 → Fin 8 → Bool), MarkCounts a b → ¬ AvoidingMatrix a b red

/-- The bipartite alternative and the nine matrix exclusions suffice for
the exact first case of Shah's question. -/
theorem ramsey_seventeen_of_certificates (bipartite : BipartiteAlternative)
    (matrices : MarkedMatricesImpossible) :
    IsLeast {n | 0 < n ∧ OrdinaryForces target n} 17 := by
  have hupper : OrdinaryForces target 17 := by
    apply ordinaryForces_seventeen_of_cases bipartite
    intro R v cycle M hc
    by_contra h
    have hred : ¬ target ⊑ R := fun hr => h ⟨true, hr⟩
    have hblue : ¬ target ⊑ Rᶜ := fun hb => h ⟨false, hb⟩
    obtain ⟨a, b, red, hab, hmatrix⟩ := hc.exists_avoidingMatrix hred hblue
    exact matrices a b red hab hmatrix
  refine ⟨⟨by decide, hupper⟩, ?_⟩
  intro n hn
  by_contra hnlt
  exact not_ordinaryForces_of_le_sixteen (by omega : n ≤ 16) hn.2

end Matrix

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
