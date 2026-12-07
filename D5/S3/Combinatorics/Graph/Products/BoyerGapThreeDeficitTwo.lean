/- GID: D5/S3/Combinatorics/Graph/Products/BoyerGapThreeDeficitTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Products/BoyerGapThreeDeficitTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex]
   utility: none
   digest: Let G be a finite simple graph and let a1 and a2 be natural numbers with a1 ≥ 4. If every inclusion-maximal independent set has at least a1 vertices, every inclusion-maximal vertex set inducing a bipartite subgraph has order a2 = a1 + 3 (first gap three), and G has order a2 + 2 (a two-vertex deficit), then G has a vertex of degree at most one. -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The two-vertex deficit in the first-gap-three slice of the well-hued graph classification. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private abbrev Bipartite (G : SimpleGraph V) (S : Finset V) :=
  (G.induce (S : Set V)).Colorable 2

private theorem colorable_of_colors {S : Finset V} {C : V → Bool}
    (hC : ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → C x ≠ C y) : Bipartite G S := by
  let coloring : (G.induce (S : Set V)).Coloring Bool :=
    Coloring.mk (fun x => C x.val) (fun {x y} h => hC x.property y.property h)
  simpa using coloring.colorable

private theorem exists_colors {S : Finset V} (hS : Bipartite G S) :
    ∃ C : V → Bool, ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → C x ≠ C y := by
  classical
  let coloring : (G.induce (S : Set V)).Coloring Bool := hS.toColoring (by simp)
  refine ⟨fun v => if hv : v ∈ S then coloring ⟨v, hv⟩ else false, ?_⟩
  intro x y hx hy hxy
  simpa [hx, hy] using coloring.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy

private theorem colorable_insert [DecidableEq V] {S : Finset V} {x : V} {C : V → Bool}
    {b : Bool} (hx : x ∉ S)
    (hC : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → C u ≠ C v)
    (hb : ∀ y ∈ S, G.Adj x y → b ≠ C y) : Bipartite G (insert x S) := by
  apply colorable_of_colors (C := fun y => if y = x then b else C y)
  intro u v hu hv huv
  rcases mem_insert.mp hu with rfl | huS
  · have hv' : v ≠ u := (G.ne_of_adj huv).symm
    exact by simpa [hv'] using hb v ((mem_insert.mp hv).resolve_left hv') huv
  · have hu' : u ≠ x := fun h => hx (h ▸ huS)
    rcases mem_insert.mp hv with rfl | hvS
    · simpa [hu'] using (hb u huS huv.symm).symm
    · have hv' : v ≠ x := fun h => hx (h ▸ hvS)
      simpa [hu', hv'] using hC huS hvS huv

private noncomputable def witnesses (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun v => ∀ w ∈ S, ¬ G.Adj v w)

private theorem mem_witnesses {S : Finset V} {x : V} :
    x ∈ witnesses G S ↔ x ∈ S ∧ ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  simp [witnesses]

private theorem maximalIndep_of_dominates {I : Finset V}
    (hI : ∀ ⦃x y⦄, x ∈ I → y ∈ I → ¬ G.Adj x y)
    (hdom : ∀ x ∉ I, ∃ y ∈ I, G.Adj x y) :
    Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I := by
  refine ⟨fun _ hx _ hy _ => hI hx hy, ?_⟩
  intro T hT hIT x hx
  by_contra hi
  obtain ⟨y, hy, hxy⟩ := hdom x hi
  exact hT hx (hIT hy) (G.ne_of_adj hxy) hxy

private theorem maximal_side [DecidableEq V] {S : Finset V}
    (hS : Maximal (Bipartite G) S) {C : V → Bool}
    (hC : ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → C x ≠ C y) (b : Bool) :
    Maximal (fun T : Finset V => G.IsIndepSet (T : Set V))
      ((S \ witnesses G S).filter (fun v => C v = b) ∪ witnesses G S) := by
  classical
  let W := witnesses G S
  let A := (S \ W).filter (fun v => C v = b)
  change Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) (A ∪ W)
  have memA {x : V} : x ∈ A ↔ (x ∈ S ∧ x ∉ W) ∧ C x = b := by simp [A]
  have subS {x : V} (hx : x ∈ A ∪ W) : x ∈ S :=
    (mem_union.mp hx).elim (fun h => (memA.mp h).1.1) (fun h => (mem_witnesses.mp h).1)
  apply maximalIndep_of_dominates
  · intro x y hx hy hxy
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hy with hy | hy
      · exact hC (memA.mp hx).1.1 (memA.mp hy).1.1 hxy ((memA.mp hx).2.trans (memA.mp hy).2.symm)
      · exact (mem_witnesses.mp hy).2 x (memA.mp hx).1.1 hxy.symm
    · exact (mem_witnesses.mp hx).2 y (subS hy) hxy
  · intro x hx
    have hxW : x ∉ W := fun h => hx (mem_union_right _ h)
    by_cases hxS : x ∈ S
    · have hxb : C x ≠ b := fun h => hx (mem_union_left _ (memA.mpr ⟨⟨hxS, hxW⟩, h⟩))
      obtain ⟨y, hyS, hxy⟩ : ∃ y ∈ S, G.Adj x y := by
        by_contra! h
        exact hxW (mem_witnesses.mpr ⟨hxS, h⟩)
      have hyW : y ∉ W := fun h => (mem_witnesses.mp h).2 x hxS hxy.symm
      have hyb : C y = b := by
        have hn := hC hxS hyS hxy
        revert hxb hn
        cases b <;> cases C x <;> cases C y <;> simp
      exact ⟨y, mem_union_left _ (memA.mpr ⟨⟨hyS, hyW⟩, hyb⟩), hxy⟩
    · by_contra! h
      let recolor (y : V) : Bool := if y ∈ W then !b else C y
      have hproper : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → recolor u ≠ recolor v := by
        intro u v hu hv huv
        have huW : u ∉ W := fun huW => (mem_witnesses.mp huW).2 v hv huv
        have hvW : v ∉ W := fun hvW => (mem_witnesses.mp hvW).2 u hu huv.symm
        simpa [recolor, huW, hvW] using hC hu hv huv
      have hnew (y : V) (hy : y ∈ S) (hxy : G.Adj x y) : b ≠ recolor y := by
        by_cases hyW : y ∈ W
        · cases b <;> simp [recolor, hyW]
        · intro heq
          have hyb : C y = b := by simpa [recolor, hyW] using heq.symm
          exact h y (mem_union_left _ (memA.mpr ⟨⟨hy, hyW⟩, hyb⟩)) hxy
      exact hxS (hS.2 (colorable_insert hxS hproper hnew) (subset_insert _ _) (mem_insert_self _ _))


private theorem le_card_witnesses {S : Finset V} (hS : Maximal (Bipartite G) S)
    {a₁ a₂ : ℕ} (hgap : a₂ = a₁ + 3) (hcard : S.card = a₂)
    (h₁ : ∀ I : Finset V, Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I →
      a₁ ≤ I.card) :
    a₁ - 3 ≤ (witnesses G S).card := by
  classical
  obtain ⟨C, hC⟩ := exists_colors hS.1
  let W := witnesses G S
  let A := (S \ W).filter (fun v => C v = false)
  let B := (S \ W).filter (fun v => C v = true)
  have hws : W ⊆ S := fun _ h => (mem_witnesses.mp h).1
  have hdA : Disjoint A W := by
    exact disjoint_left.mpr fun x hx hw => (mem_sdiff.mp (mem_filter.mp hx).1).2 hw
  have hdB : Disjoint B W := by
    exact disjoint_left.mpr fun x hx hw => (mem_sdiff.mp (mem_filter.mp hx).1).2 hw
  have hdAB : Disjoint A B := disjoint_left.mpr fun x ha hb => by
    have ha' : C x = false := (mem_filter.mp ha).2
    have hb' : C x = true := (mem_filter.mp hb).2
    simp [ha'] at hb'
  have hAB : A ∪ B = S \ W := by
    ext x
    simp only [A, B, mem_union, mem_filter]
    cases C x <;> simp
  have hcA : a₁ ≤ A.card + W.card :=
    (h₁ _ (maximal_side hS hC false)).trans_eq (card_union_of_disjoint hdA)
  have hcB : a₁ ≤ B.card + W.card :=
    (h₁ _ (maximal_side hS hC true)).trans_eq (card_union_of_disjoint hdB)
  have hsum := card_sdiff_add_card_eq_card hws
  rw [← hAB, card_union_of_disjoint hdAB] at hsum
  change a₁ - 3 ≤ W.card
  omega

open scoped Classical in
private theorem neighborFinset_eq_compl [Fintype V] {S : Finset V}
    (hpair : Sᶜ.card = 2) (hdeg : ∀ v, 2 ≤ G.degree v)
    {x : V} (hx : x ∈ witnesses G S) :
    G.neighborFinset x = Sᶜ := by
  classical
  apply eq_of_subset_of_card_le
  · intro y hy
    exact mem_compl.mpr fun h => (mem_witnesses.mp hx).2 y h ((G.mem_neighborFinset x y).mp hy)
  · rw [hpair, card_neighborFinset_eq_degree]
    exact hdeg x

private theorem pair_eq_with_mem [DecidableEq V] {P : Finset V} {x : V}
    (hP : P.card = 2) (hx : x ∈ P) : ∃ y ∈ P, y ≠ x ∧ P = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨v, by simp, huv.symm, rfl⟩
  · have heq := mem_singleton.mp hx
    subst x
    exact ⟨u, by simp, huv, pair_comm _ _⟩

open scoped Classical in
private theorem witnesses_disjoint_other_pair [Fintype V] {S T : Finset V}
    (hS : Maximal (Bipartite G) S) (hpairS : Sᶜ.card = 2) (hpairT : Tᶜ.card = 2)
    (hdeg : ∀ v, 2 ≤ G.degree v) (hT : (witnesses G T).Nonempty) :
    Disjoint (witnesses G S) Tᶜ := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hzT
  obtain ⟨w, hw⟩ := hT
  have hwN := neighborFinset_eq_compl hpairT hdeg hw
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (hwN ▸ hzT)
  have hwS' : w ∈ Sᶜ := by
    rw [← neighborFinset_eq_compl hpairS hdeg hz]
    exact (G.mem_neighborFinset z w).mpr hwz.symm
  have hwS : w ∉ S := mem_compl.mp hwS'
  obtain ⟨y, _, _, hpair⟩ := pair_eq_with_mem hpairT hzT
  obtain ⟨C, hC⟩ := exists_colors hS.1
  let recolor (v : V) : Bool := if v = z then C y else C v
  have hproper : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → recolor u ≠ recolor v := by
    intro u v hu hv huv
    have huz : u ≠ z := fun h => (mem_witnesses.mp hz).2 v hv (h ▸ huv)
    have hvz : v ≠ z := fun h => (mem_witnesses.mp hz).2 u hu (h ▸ huv.symm)
    simpa [recolor, huz, hvz] using hC hu hv huv
  have hnew (v : V) (_hv : v ∈ S) (hwv : G.Adj w v) : (!C y) ≠ recolor v := by
    have hv : v ∈ Tᶜ := hwN ▸ (G.mem_neighborFinset w v).mpr hwv
    rw [hpair] at hv
    rcases mem_insert.mp hv with rfl | hv
    · simp [recolor]
    · have hvy := mem_singleton.mp hv
      subst v
      simp [recolor]
  exact hwS (hS.2 (colorable_insert hwS hproper hnew) (subset_insert _ _) (mem_insert_self _ _))


open scoped Classical in
private theorem no_three_coloring [Fintype V] {a₁ : ℕ} (ha₁ : 4 ≤ a₁)
    (hn : Fintype.card V = a₁ + 5) (hdeg : ∀ v, 2 ≤ G.degree v)
    (h₁ : ∀ I : Finset V, Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I →
      a₁ ≤ I.card)
    (hpair : ∀ S : Finset V, Maximal (Bipartite G) S → Sᶜ.card = 2)
    (hW : ∀ S : Finset V, Maximal (Bipartite G) S → a₁ - 3 ≤ (witnesses G S).card) :
    ¬ G.Colorable 3 := by
  classical
  rintro ⟨C⟩
  have seed (i : Fin 3) : ∃ S : Finset V, Maximal (Bipartite G) S ∧
      ∀ x, x ∈ Sᶜ → C x = i := by
    let U := univ.filter (fun x => C x ≠ i)
    let colors := (univ : Finset (Fin 3)).erase i
    have hU : Bipartite G U := by
      let coloring : (G.induce (U : Set V)).Coloring colors :=
        Coloring.mk
          (fun v => ⟨C v.val, mem_erase.mpr ⟨(mem_filter.mp v.property).2, mem_univ _⟩⟩)
          (fun {u v} h heq => C.valid (v := u.val) (w := v.val) h (congrArg Subtype.val heq))
      have hc : Fintype.card colors = 2 := by simp [colors]
      simpa only [hc] using coloring.colorable
    obtain ⟨S, hUS, hS⟩ := Finite.exists_le_maximal hU
    refine ⟨S, hS, fun x hx => ?_⟩
    by_contra h
    exact mem_compl.mp hx (hUS (mem_filter.mpr ⟨mem_univ _, h⟩))
  choose S hS hcolor using seed
  let P (i : Fin 3) := (S i)ᶜ
  let W (i : Fin 3) := witnesses G (S i)
  have hcardP (i : Fin 3) : (P i).card = 2 := hpair _ (hS i)
  have hcardW (i : Fin 3) : a₁ - 3 ≤ (W i).card := hW _ (hS i)
  have hWne (i : Fin 3) : (W i).Nonempty := card_pos.mp (by have := hcardW i; omega)
  have hN {i : Fin 3} {x : V} (hx : x ∈ W i) : G.neighborFinset x = P i :=
    neighborFinset_eq_compl (hcardP i) hdeg hx
  have hdP : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    exact Finset.disjoint_left.mpr fun x hx hy => hij ((hcolor i x hx).symm.trans (hcolor j x hy))
  have hdW : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have heq : P i = P j := (hN hxi).symm.trans (hN hxj)
    have hne : (P i).Nonempty := card_pos.mp (by rw [hcardP]; decide)
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp (hdP hij) hv (heq ▸ hv)
  have hdWP (i j : Fin 3) : Disjoint (W i) (P j) :=
    witnesses_disjoint_other_pair (hS i) (hcardP i) (hcardP j) hdeg (hWne j)
  let pairs := univ.biUnion P
  let I := univ.biUnion W
  have hdp : Disjoint I pairs := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hdWP i j) hi hj
  have hp : pairs.card = 6 := by
    rw [card_biUnion (fun _ _ _ _ h => hdP h)]
    simp [hcardP]
  have hi : 3 * (a₁ - 3) ≤ I.card := by
    rw [card_biUnion (fun _ _ _ _ h => hdW h)]
    calc
      3 * (a₁ - 3) = ∑ _i : Fin 3, (a₁ - 3) := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin 3, (W i).card := sum_le_sum fun i _ => hcardW i
  have hsum : (I ∪ pairs).card = I.card + pairs.card := card_union_of_disjoint hdp
  have hle := card_le_univ (I ∪ pairs)
  have ha₁eq : a₁ = 4 := by omega
  have hthree : I.card = 3 := by omega
  have hcover : I ∪ pairs = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    omega
  have hI : Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I := by
    apply maximalIndep_of_dominates
    · intro x y hx hy hxy
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      have hyp : y ∈ P i := hN hxi ▸ (G.mem_neighborFinset x y).mpr hxy
      exact Finset.disjoint_left.mp hdp hy (mem_biUnion.mpr ⟨i, mem_univ _, hyp⟩)
    · intro x hx
      have hxall : x ∈ I ∪ pairs := hcover.symm ▸ mem_univ x
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp ((mem_union.mp hxall).resolve_left hx)
      obtain ⟨y, hy⟩ := hWne i
      exact ⟨y, mem_biUnion.mpr ⟨i, mem_univ _, hy⟩,
        ((G.mem_neighborFinset y x).mp (hN hy ▸ hxi)).symm⟩
  have := h₁ I hI
  omega

open scoped Classical in
private theorem colorable_three_of_indep_compl [Fintype V] {S : Finset V}
    (hS : Bipartite G S) (hP : G.IsIndepSet ((Sᶜ : Finset V) : Set V)) : G.Colorable 3 := by
  classical
  obtain ⟨C, hC⟩ := exists_colors hS
  let c (v : V) : Fin 3 := if v ∈ S then (if C v then 1 else 0) else 2
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have h := hC hu hv huv
    cases huC : C u <;> cases hvC : C v <;> simp_all [c]
  · cases huC : C u <;> simp [c, hu, hv, huC]
  · cases hvC : C v <;> simp [c, hu, hv, hvC]
  · exact (hP (mem_compl.mpr hu) (mem_compl.mpr hv) (G.ne_of_adj huv) huv).elim

open scoped Classical in
private theorem adj_of_compl_eq_pair [Fintype V] {S : Finset V} {u v : V}
    (h₃ : ¬ G.Colorable 3) (hS : Bipartite G S) (hP : Sᶜ = {u, v}) : G.Adj u v := by
  classical
  by_contra huv
  apply h₃ (colorable_three_of_indep_compl hS ?_)
  rw [hP]
  intro x hx y hy hxy
  change x ∈ ({u, v} : Finset V) at hx
  change y ∈ ({u, v} : Finset V) at hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact huv
  · exact fun h => huv h.symm
  · exact (hxy rfl).elim

open scoped Classical in
/-- A lower bound on maximal independent orders, a uniform maximal induced bipartite
order three larger, and a bipartite deficit of two force a vertex of degree at most one. -/
theorem result [Fintype V] (G : SimpleGraph V) (a₁ a₂ : ℕ) (ha₁ : 4 ≤ a₁)
    (hgap : a₂ = a₁ + 3) (hn : Fintype.card V = a₂ + 2)
    (h₁ : ∀ I : Finset V, Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I →
      a₁ ≤ I.card)
    (h₂ : ∀ S : Finset V, Maximal (fun T : Finset V =>
      (G.induce (T : Set V)).Colorable 2) S → S.card = a₂) :
    ∃ v, G.degree v ≤ 1 := by
  classical
  by_contra! hdeg'
  have hdeg (v : V) : 2 ≤ G.degree v := hdeg' v
  have hpair (S : Finset V) (hS : Maximal (Bipartite G) S) : Sᶜ.card = 2 := by
    rw [card_compl, h₂ S hS, hn]
    omega
  have hW (S : Finset V) (hS : Maximal (Bipartite G) S) :
      a₁ - 3 ≤ (witnesses G S).card := le_card_witnesses hS hgap (h₂ S hS) h₁
  have h₃ := no_three_coloring ha₁ (by omega) hdeg h₁ hpair hW
  have hempty : Bipartite G ∅ := colorable_of_colors (C := fun _ => false) (by simp)
  obtain ⟨S, _, hS⟩ := Finite.exists_le_maximal hempty
  obtain ⟨u, v, huv, hP⟩ : ∃ u v : V, u ≠ v ∧ Sᶜ = {u, v} := by
    exact card_eq_two.mp (hpair S hS)
  have hadj := adj_of_compl_eq_pair h₃ hS.1 hP
  have hedge : Bipartite G ({u, v} : Finset V) := by
    apply colorable_of_colors (C := fun x => decide (x = u))
    intro x y hx hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (G.irrefl hxy).elim
    · simp [huv.symm]
    · simp [huv.symm]
    · exact (G.irrefl hxy).elim
  obtain ⟨T, hedgeT, hT⟩ := Finite.exists_le_maximal hedge
  obtain ⟨w, hw⟩ : (witnesses G S).Nonempty := card_pos.mp (by have := hW S hS; omega)
  have hwN : G.neighborFinset w = {u, v} := (neighborFinset_eq_compl (hpair S hS) hdeg hw).trans hP
  have hwQ : w ∈ Tᶜ := by
    apply mem_compl.mpr
    intro hwT
    obtain ⟨C, hC⟩ := exists_colors hT.1
    have huT : u ∈ T := hedgeT (by simp)
    have hvT : v ∈ T := hedgeT (by simp)
    have hwu : G.Adj w u :=
      (G.mem_neighborFinset w u).mp (hwN.symm ▸ (by simp : u ∈ ({u, v} : Finset V)))
    have hwv : G.Adj w v :=
      (G.mem_neighborFinset w v).mp (hwN.symm ▸ (by simp : v ∈ ({u, v} : Finset V)))
    have h₁' := hC huT hvT hadj
    have h₂' := hC hwT huT hwu
    have h₃' := hC hwT hvT hwv
    cases huC : C u <;> cases hvC : C v <;> cases hwC : C w <;>
      simp [huC, hvC, hwC] at h₁' h₂' h₃'
  obtain ⟨z, hzQ, _, hQ⟩ := pair_eq_with_mem (hpair T hT) hwQ
  have hwz := adj_of_compl_eq_pair h₃ hT.1 hQ
  have hzP : z ∈ ({u, v} : Finset V) := hwN ▸ (G.mem_neighborFinset w z).mpr hwz
  exact mem_compl.mp hzQ (hedgeT hzP)

#print axioms result

end D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo
