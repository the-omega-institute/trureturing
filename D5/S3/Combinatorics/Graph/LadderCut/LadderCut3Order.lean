/- GID: D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/LadderCut3Order
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A lexicographic order gives ridge exchanges among complements of disconnected triples. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort

/-!
# Ordered exchange for disconnected triples

The order groups triples by their least vertex. Within each block it puts
nonneighbors before neighbors, with one vertex promoted in the block of
the exceptional triple. The exceptional triple comes last.
-/

set_option autoImplicit false

noncomputable section

namespace LadderCut3Order

variable {V : Type*}

/-- The induced graph has no two distinct edges sharing an endpoint. On three
vertices this is the condition that the induced graph has at most one edge. -/
private def Sparse (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ ⦃u x y⦄, u ∈ T → x ∈ T → y ∈ T → G.Adj u x → G.Adj u y → x = y

/-- Three vertices inducing a disconnected subgraph. -/
abbrev DisconnectedTriple (G : SimpleGraph V) :=
  {T : Finset V // T.card = 3 ∧ ¬ (G.induce (↑T : Set V)).Connected}

/-- On three vertices, disconnectedness is equivalent to having at most one
edge, expressed by the absence of two edges sharing a vertex. -/
private theorem sparse_iff_induce_disconnected (G : SimpleGraph V) {T : Finset V}
    (hT : T.card = 3) : Sparse G T ↔ ¬ (G.induce (↑T : Set V)).Connected := by
  classical
  constructor
  · intro hSparse
    obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp hT
    have ha : a ∈ T := by rw [hEq]; simp
    have hb : b ∈ T := by rw [hEq]; simp
    have hc : c ∈ T := by rw [hEq]; simp
    have hCases (w : V) (hw : w ∈ T) : w = a ∨ w = b ∨ w = c := by
      simpa only [hEq, Finset.mem_insert, Finset.mem_singleton] using hw
    have isolated {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
        (hIso : ∀ w ∈ T, ¬ G.Adj u w) : ¬ (G.induce (↑T : Set V)).Connected := by
      intro hConn
      let u' : (↑T : Set V) := ⟨u, hu⟩
      let v' : (↑T : Set V) := ⟨v, hv⟩
      have hne : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
      obtain ⟨w, hw⟩ := (hConn u' v').nonempty_neighborSet_left hne
      exact hIso w.val w.property (show G.Adj u w.val from hw)
    by_cases hAB : G.Adj a b
    · refine isolated hc ha hac.symm ?_
      intro w hw
      rcases hCases w hw with rfl | rfl | rfl
      · exact fun h => hbc (hSparse ha hb hc hAB h.symm)
      · exact fun h => hac (hSparse hb ha hc hAB.symm h.symm)
      · exact G.irrefl
    · by_cases hAC : G.Adj a c
      · refine isolated hb ha hab.symm ?_
        intro w hw
        rcases hCases w hw with rfl | rfl | rfl
        · exact fun h => hAB h.symm
        · exact G.irrefl
        · exact fun h => hab (hSparse hc ha hb hAC.symm h.symm)
      · refine isolated ha hb hab ?_
        intro w hw
        rcases hCases w hw with rfl | rfl | rfl
        · exact G.irrefl
        · exact hAB
        · exact hAC
  · intro hDisconnected u x y hu hx hy hux huy
    by_contra hxy
    have hCard : ({u, x, y} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, x, y, hux.ne, huy.ne, hxy, rfl⟩
    have hSub : ({u, x, y} : Finset V) ⊆ T := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hu
      · exact hx
      · exact hy
    have hEq : ({u, x, y} : Finset V) = T :=
      Finset.eq_of_subset_of_card_le hSub (by rw [hT, hCard])
    let u' : (↑T : Set V) := ⟨u, hu⟩
    let x' : (↑T : Set V) := ⟨x, hx⟩
    let y' : (↑T : Set V) := ⟨y, hy⟩
    have hux' : (G.induce (↑T : Set V)).Adj u' x' := SimpleGraph.induce_adj.mpr hux
    have huy' : (G.induce (↑T : Set V)).Adj u' y' := SimpleGraph.induce_adj.mpr huy
    have hReach (w : (↑T : Set V)) : (G.induce (↑T : Set V)).Reachable u' w := by
      have hw : w.val = u ∨ w.val = x ∨ w.val = y := by
        have hwTriple : w.val ∈ ({u, x, y} : Finset V) :=
          hEq.symm ▸ (show w.val ∈ T from w.property)
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hwTriple
      rcases hw with hw | hw | hw
      · have he : w = u' := Subtype.ext hw
        exact he.symm ▸ SimpleGraph.Reachable.refl u'
      · have he : w = x' := Subtype.ext hw
        exact he.symm ▸ hux'.reachable
      · have he : w = y' := Subtype.ext hw
        exact he.symm ▸ huy'.reachable
    exact hDisconnected
      { preconnected := fun v w => (hReach v).symm.trans (hReach w)
        nonempty := ⟨u'⟩ }

variable [LinearOrder V]

/-- The three possible edges on the displayed vertices are pairwise exclusive. -/
private def PairAllowed (G : SimpleGraph V) (u x y : V) : Prop :=
  (G.Adj u x → ¬ G.Adj u y) ∧
  (G.Adj u x → ¬ G.Adj x y) ∧
  (G.Adj u y → ¬ G.Adj x y)

private theorem sparse_triple_iff (G : SimpleGraph V) {u x y : V}
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    Sparse G {u, x, y} ↔ PairAllowed G u x y := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro h₁ h₂
      exact hxy (h (by simp) (by simp) (by simp) h₁ h₂)
    · intro h₁ h₂
      exact huy (h (by simp) (by simp) (by simp) h₁.symm h₂)
    · intro h₁ h₂
      exact hux (h (by simp) (by simp) (by simp) h₁.symm h₂.symm)
  · rintro ⟨hu, hx, hy⟩ a b c ha hb hc hab hac
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
      | rfl
      | exact (G.irrefl hab).elim
      | exact (G.irrefl hac).elim
      | exact (hu hab hac).elim
      | exact (hu hac hab).elim
      | exact (hx hab.symm hac).elim
      | exact (hx hac.symm hab).elim
      | exact (hy hab.symm hac.symm).elim
      | exact (hy hac.symm hab.symm).elim

private abbrev Triple (G : SimpleGraph V) :=
  {T : Finset V // T.card = 3 ∧ Sparse G T}

private def mkTriple {G : SimpleGraph V} {u x y : V}
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (h : PairAllowed G u x y) : Triple G :=
  ⟨{u, x, y}, Finset.card_eq_three.mpr ⟨u, x, y, hux, huy, hxy, rfl⟩,
    (sparse_triple_iff G hux huy hxy).mpr h⟩

variable {G : SimpleGraph V}

/-- The least vertex in the given vertex order. -/
private def least (T : Triple G) : V :=
  T.val.min' (Finset.card_pos.mp (by rw [T.property.1]; decide))

private theorem least_mem (T : Triple G) : least T ∈ T.val :=
  Finset.min'_mem _ _

private theorem least_le (T : Triple G) {x : V} (hx : x ∈ T.val) : least T ≤ x :=
  Finset.min'_le _ _ hx

private theorem least_eq_of_triple {T : Triple G} {u x y : V}
    (hT : T.val = {u, x, y}) (hx : u < x) (hy : u < y) : least T = u := by
  apply (Finset.min'_eq_iff T.val _ u).2
  rw [hT]
  refine ⟨by simp, ?_⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact le_rfl
  · exact hx.le
  · exact hy.le

private theorem erase_least_card (T : Triple G) : (T.val.erase (least T)).card = 2 := by
  rw [Finset.card_erase_of_mem (least_mem T), T.property.1]

private def pairTier (G : SimpleGraph V) (block promoted u x : V) : ℕ := by
  classical
  exact if u = block ∧ x = promoted then 0 else if G.Adj u x then 2 else 1

/-- Priority within the block for `u`, with ties in vertex order. -/
private def pairRank (G : SimpleGraph V) (block promoted u x : V) : ℕ ×ₗ V :=
  toLex (pairTier G block promoted u x, x)

private theorem pairRank_injective (block promoted u : V) :
    Function.Injective (pairRank G block promoted u) := by
  intro x y h
  exact congrArg (fun k : ℕ ×ₗ V => (ofLex k).2) h

private theorem pairTier_le_of_rank_lt {block promoted u x y : V}
    (h : pairRank G block promoted u x < pairRank G block promoted u y) :
    pairTier G block promoted u x ≤ pairTier G block promoted u y := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨h, _⟩
  · exact h.le
  · exact le_of_eq h

private theorem exists_ordered_pair (block promoted : V) (T : Triple G) :
    ∃ x y, T.val = {least T, x, y} ∧ least T < x ∧ least T < y ∧
      pairRank G block promoted (least T) x < pairRank G block promoted (least T) y := by
  obtain ⟨x, y, hxy, htail⟩ := Finset.card_eq_two.mp (erase_least_card T)
  have hx : x ∈ T.val.erase (least T) := by rw [htail]; simp
  have hy : y ∈ T.val.erase (least T) := by rw [htail]; simp
  have hux := lt_of_le_of_ne (least_le T (Finset.mem_erase.mp hx).2)
    (Finset.mem_erase.mp hx).1.symm
  have huy := lt_of_le_of_ne (least_le T (Finset.mem_erase.mp hy).2)
    (Finset.mem_erase.mp hy).1.symm
  have hT := (Finset.insert_erase (least_mem T)).symm
  rw [htail] at hT
  have hkeys : pairRank G block promoted (least T) x ≠ pairRank G block promoted (least T) y :=
    fun h => hxy (pairRank_injective block promoted (least T) h)
  rcases lt_or_gt_of_ne hkeys with h | h
  · exact ⟨x, y, hT, hux, huy, h⟩
  · refine ⟨y, x, ?_, huy, hux, h⟩
    rw [← Finset.pair_comm x y]
    exact hT

private def rankedTail (block promoted : V) (T : Triple G) : Finset (ℕ ×ₗ V) :=
  (T.val.erase (least T)).image (pairRank G block promoted (least T))

private theorem rankedTail_nonempty (block promoted : V) (T : Triple G) :
    (rankedTail block promoted T).Nonempty := by
  have htail : (T.val.erase (least T)).Nonempty :=
    Finset.card_pos.mp (by rw [erase_least_card T]; decide)
  exact htail.image _

private def blockKey (block promoted : V) (T : Triple G) : V ×ₗ ((ℕ ×ₗ V) ×ₗ (ℕ ×ₗ V)) :=
  toLex (least T, toLex ((rankedTail block promoted T).min' (rankedTail_nonempty block promoted T),
    (rankedTail block promoted T).max' (rankedTail_nonempty block promoted T)))

private theorem blockKey_eq {block promoted u x y : V} {T : Triple G}
    (hT : T.val = {u, x, y}) (hx : u < x) (hy : u < y)
    (hxy : pairRank G block promoted u x < pairRank G block promoted u y) :
    blockKey block promoted T =
      toLex (u, toLex (pairRank G block promoted u x, pairRank G block promoted u y)) := by
  have hu := least_eq_of_triple hT hx hy
  have hr : rankedTail block promoted T =
      {pairRank G block promoted u x, pairRank G block promoted u y} := by
    have he : ({u, x, y} : Finset V).erase u = {x, y} :=
      Finset.erase_insert (by simp [hx.ne, hy.ne])
    rw [rankedTail, hu, hT, he, Finset.image_insert, Finset.image_singleton]
  have hmin : (rankedTail block promoted T).min' (rankedTail_nonempty block promoted T) =
      pairRank G block promoted u x := by
    apply (Finset.min'_eq_iff _ _ _).2
    rw [hr]
    refine ⟨by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact hxy.le
  have hmax : (rankedTail block promoted T).max' (rankedTail_nonempty block promoted T) =
      pairRank G block promoted u y := by
    apply (Finset.max'_eq_iff _ _ _).2
    rw [hr]
    refine ⟨by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxy.le
    · exact le_rfl
  simp only [blockKey, hu, hmin, hmax]

private theorem blockKey_injective (block promoted : V) :
    Function.Injective (blockKey (G := G) block promoted) := by
  intro S T h
  obtain ⟨x, y, hS, hx, hy, hxy⟩ := exists_ordered_pair block promoted S
  obtain ⟨a, b, hT, ha, hb, hab⟩ := exists_ordered_pair block promoted T
  rw [blockKey_eq hS hx hy hxy, blockKey_eq hT ha hb hab] at h
  have hprod := toLex.injective h
  have hu : least S = least T := congrArg Prod.fst hprod
  have htail :
      (pairRank G block promoted (least S) x, pairRank G block promoted (least S) y) =
      (pairRank G block promoted (least T) a, pairRank G block promoted (least T) b) :=
    toLex.injective (congrArg Prod.snd hprod)
  rw [← hu] at htail
  have hxa := pairRank_injective block promoted (least S) (congrArg Prod.fst htail)
  have hyb := pairRank_injective block promoted (least S) (congrArg Prod.snd htail)
  exact Subtype.ext (by rw [hS, hT, hu, hxa, hyb])

private def orderKey (E : Finset V) (block promoted : V) (T : Triple G) :
    ℕ ×ₗ (V ×ₗ ((ℕ ×ₗ V) ×ₗ (ℕ ×ₗ V))) :=
  toLex (if T.val = E then 1 else 0, blockKey block promoted T)

/-- The strict order on admissible deleted triples. -/
private def Before (E : Finset V) (block promoted : V) (S T : Triple G) : Prop :=
  orderKey E block promoted S < orderKey E block promoted T

/-- Use locally with `Fintype.orderIsoFinOfCardEq` to enumerate the triples. -/
@[instance_reducible] private def tripleOrder (G : SimpleGraph V) (E : Finset V) (block promoted : V) :
    LinearOrder (Triple G) :=
  LinearOrder.lift' (orderKey E block promoted) fun _ _ h =>
    blockKey_injective block promoted (congrArg Prod.snd (toLex.injective h))

private theorem before_iff_lt (E : Finset V) (block promoted : V) (S T : Triple G) :
    Before E block promoted S T ↔ @LT.lt _ (tripleOrder G E block promoted).toLT S T := by
  rfl

variable {E : Finset V} {block promoted : V} {S T : Triple G}

private theorem before_ordinary_iff (hS : S.val ≠ E) (hT : T.val ≠ E) :
    Before E block promoted S T ↔ blockKey block promoted S < blockKey block promoted T := by
  unfold Before orderKey
  rw [Prod.Lex.toLex_lt_toLex]
  simp [hS, hT]

private theorem before_of_lt_least (hS : S.val ≠ E) (hT : T.val ≠ E) (h : least S < least T) :
    Before E block promoted S T :=
  (before_ordinary_iff hS hT).2 (Prod.Lex.lt_iff.mpr (Or.inl h))

private theorem before_exceptional_iff (hT : T.val = E) :
    Before E block promoted S T ↔ S.val ≠ E := by
  by_cases hS : S.val = E
  · have h : S = T := Subtype.ext (hS.trans hT.symm)
    simp [h, Before, hT]
  · unfold Before orderKey
    rw [Prod.Lex.toLex_lt_toLex]
    simp [hS, hT]

/-- Graph and vertex-order properties needed for the exchanges. For the
ladders, `first` is a₀, `block` is a₁, `promoted` is the seam neighbor of
a₀, and `E` is the neighborhood of a₀. The degree bound is supplied as a
finset covering each vertex's neighbors. -/
structure LocalFacts (G : SimpleGraph V) (first block promoted : V) (E : Finset V) : Prop where
  exceptional_card : E.card = 3
  exceptional_neighbors : ∀ x, x ∈ E ↔ G.Adj first x
  exceptional_independent : ∀ ⦃x y⦄, x ∈ E → y ∈ E → ¬ G.Adj x y
  exceptional_least : IsLeast (↑E : Set V) block
  promoted_mem : promoted ∈ E
  promoted_ne_block : promoted ≠ block
  promoted_misses : ∀ ⦃x⦄, block < x → G.Adj block x → ¬ G.Adj promoted x
  neighbors_cover : ∀ u, ∃ N : Finset V, N.card ≤ 3 ∧ ∀ x, G.Adj u x → x ∈ N
  earlier_neighbor : ∀ ⦃u⦄, u ≠ first → ∃ x < u, G.Adj u x
  unique_full_neighbor : ∀ ⦃u⦄, (∀ x ∈ E, G.Adj u x) → u = first

private theorem pair_subset {x y : V} {A : Finset V} (hx : x ∈ A) (hy : y ∈ A) :
    ({x, y} : Finset V) ⊆ A := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

private theorem triple_sdiff {w x y : V} {A : Finset V}
    (hw : w ∉ A) (hx : x ∈ A) (hy : y ∈ A) : ({w, x, y} : Finset V) \ A = {w} := by
  rw [Finset.insert_sdiff_of_notMem _ hw, Finset.sdiff_eq_empty_iff_subset.mpr (pair_subset hx hy)]
  simp

private theorem notMem_of_lt_least {u : V} (h : u < least T) : u ∉ T.val :=
  fun hu => (not_lt_of_ge (least_le T hu)) h

private theorem all_gt_of_lt_least {u x : V} (h : u < least T) (hx : x ∈ T.val) : u < x :=
  h.trans_le (least_le T hx)

variable {first : V}

/-- The last triple belongs to the same subtype as the ordinary triples. -/
private def LocalFacts.exceptionalTriple (facts : LocalFacts G first block promoted E) : Triple G :=
  ⟨E, facts.exceptional_card, by
    intro u x y hu hx _ hux _
    exact (facts.exceptional_independent hu hx hux).elim⟩

private theorem later_forbidden_clique (facts : LocalFacts G first block promoted E)
    {u w a b : V} (hwa : pairRank G block promoted u w < pairRank G block promoted u a)
    (hwb : pairRank G block promoted u w < pairRank G block promoted u b)
    (haw : u < w) (haa : u < a) (hab : u < b) (hne : a ≠ b)
    (hfa : ¬ (PairAllowed G u w a ∧ ({u, w, a} : Finset V) ≠ E))
    (hfb : ¬ (PairAllowed G u w b ∧ ({u, w, b} : Finset V) ≠ E)) :
    ¬ PairAllowed G u a b := by
  classical
  have hta := pairTier_le_of_rank_lt hwa
  have htb := pairTier_le_of_rank_lt hwb
  by_cases hw : u = block ∧ w = promoted
  · obtain ⟨hblock, hpromoted⟩ := hw
    subst u
    subst w
    have hpair {x : V} (hx : block < x) : PairAllowed G block promoted x := by
      have hp := facts.exceptional_independent facts.exceptional_least.1 facts.promoted_mem
      exact ⟨fun h => (hp h).elim, fun h => (hp h).elim, facts.promoted_misses hx⟩
    have hEa : ({block, promoted, a} : Finset V) = E := by
      by_contra h
      exact hfa ⟨hpair haa, h⟩
    have hEb : ({block, promoted, b} : Finset V) = E := by
      by_contra h
      exact hfb ⟨hpair hab, h⟩
    have hpa : a ≠ promoted := fun h =>
      (ne_of_lt hwa) (congrArg (pairRank G block promoted block) h.symm)
    have ham : a ∈ ({block, promoted, b} : Finset V) := by
      rw [hEb, ← hEa]
      simp
    simp [haa.ne.symm, hpa, hne] at ham
  · have no_special {x : V} (hx : u < x)
        (hwx : pairRank G block promoted u w < pairRank G block promoted u x) :
        ({u, w, x} : Finset V) ≠ E := by
      intro he
      have hu : u = block := by
        apply le_antisymm
        · have hm := facts.exceptional_least.1
          change block ∈ E at hm
          rw [← he] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact le_of_eq h.symm
          · rw [h]
            exact haw.le
          · rw [h]
            exact hx.le
        · apply facts.exceptional_least.2
          change u ∈ E
          rw [← he]
          simp
      have hp := facts.promoted_mem
      rw [← he] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h | h
      · exact facts.promoted_ne_block (h.trans hu)
      · exact hw ⟨hu, h.symm⟩
      · have hle := pairTier_le_of_rank_lt hwx
        have htx : pairTier G block promoted u x = 0 := by simp [pairTier, hu, h]
        rw [htx] at hle
        by_cases hadj : G.Adj u w <;> simp [pairTier, hw, hadj] at hle
    have hpa : ¬ PairAllowed G u w a := fun h => hfa ⟨h, no_special haa hwa⟩
    have hpb : ¬ PairAllowed G u w b := fun h => hfb ⟨h, no_special hab hwb⟩
    have neighbor {x : V} (h : ¬ PairAllowed G u w x)
        (hle : pairTier G block promoted u w ≤ pairTier G block promoted u x) :
        G.Adj u x := by
      by_contra hn
      by_cases hadj : G.Adj u w
      · have htw : pairTier G block promoted u w = 2 := by
          simp only [pairTier, ite_eq_right hw, ite_eq_left hadj]
        rw [htw] at hle
        by_cases hp : u = block ∧ x = promoted
        · rw [pairTier, ite_eq_left hp] at hle
          exact (by decide : ¬ (2 : ℕ) ≤ 0) hle
        · rw [pairTier, ite_eq_right hp, ite_eq_right hn] at hle
          exact (by decide : ¬ (2 : ℕ) ≤ 1) hle
      · exact h ⟨fun ha => (hadj ha).elim, fun ha => (hadj ha).elim, fun ha => (hn ha).elim⟩
    exact fun h => h.1 (neighbor hpa hta) (neighbor hpb htb)

/-- Exchange for two ordinary triples in the same minimum-vertex block. -/
private theorem exchange_same_block (facts : LocalFacts G first block promoted E)
    (hS : S.val ≠ E) (hT : T.val ≠ E) (hmin : least S = least T)
    (hst : Before E block promoted S T) :
    ∃ U : Triple G, Before E block promoted U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  classical
  obtain ⟨x, y, hs, hx, hy, hxy⟩ := exists_ordered_pair block promoted S
  obtain ⟨a, b, ht, ha, hb, hab⟩ := exists_ordered_pair block promoted T
  rw [← hmin] at ht ha hb hab
  have hxS : x ∈ S.val := by rw [hs]; simp
  have hyS : y ∈ S.val := by rw [hs]; simp
  have huT : least S ∈ T.val := by rw [ht]; simp
  have haT : a ∈ T.val := by rw [ht]; simp
  have hbT : b ∈ T.val := by rw [ht]; simp
  have hne {v w : V} (h : pairRank G block promoted (least S) v <
      pairRank G block promoted (least S) w) : v ≠ w :=
    fun e => (ne_of_lt h) (congrArg (pairRank G block promoted (least S)) e)
  by_cases hxT : x ∈ T.val
  · have hyT : y ∉ T.val := by
      intro hm
      have hsub : S.val ⊆ T.val := by
        rw [hs]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact huT
        · exact pair_subset hxT hm hz
      have heq : S = T := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [S.property.1, T.property.1]))
      exact (lt_irrefl (orderKey E block promoted T)) (heq ▸ hst)
    refine ⟨S, hst, y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩, ?_⟩
    rw [hs, Finset.pair_comm x y, Finset.insert_comm (least S) y {x}]
    exact triple_sdiff hyT huT hxT
  · by_cases hyT : y ∈ T.val
    · refine ⟨S, hst, x, Finset.mem_sdiff.mpr ⟨hxS, hxT⟩, ?_⟩
      rw [hs, Finset.insert_comm (least S) x {y}]
      exact triple_sdiff hxT huT hyT
    · have hkeys := (before_ordinary_iff hS hT).1 hst
      rw [blockKey_eq hs hx hy hxy, blockKey_eq ht ha hb hab] at hkeys
      have hpairs := ((Prod.Lex.toLex_lt_toLex.mp hkeys).resolve_left (lt_irrefl _)).2
      have hxa : pairRank G block promoted (least S) x <
          pairRank G block promoted (least S) a := by
        rcases Prod.Lex.toLex_lt_toLex.mp hpairs with h | ⟨h, _⟩
        · exact h
        · exact (hxT ((pairRank_injective block promoted (least S) h).symm ▸ haT)).elim
      have hxb := hxa.trans hab
      have make_exchange {z : V} (hz : least S < z) (hzT : z ∈ T.val)
          (hxz : pairRank G block promoted (least S) x < pairRank G block promoted (least S) z)
          (hok : PairAllowed G (least S) x z ∧ ({least S, x, z} : Finset V) ≠ E) :
          ∃ U : Triple G, Before E block promoted U T ∧
            ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
        let U := mkTriple hx.ne hz.ne (hne hxz) hok.1
        have hu : U.val = {least S, x, z} := rfl
        have hUE : U.val ≠ E := by rw [hu]; exact hok.2
        refine ⟨U, (before_ordinary_iff hUE hT).2 ?_,
          x, Finset.mem_sdiff.mpr ⟨hxS, hxT⟩, ?_⟩
        · rw [blockKey_eq hu hx hz hxz, blockKey_eq ht ha hb hab]
          exact Prod.Lex.toLex_lt_toLex.mpr
            (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxa)⟩)
        · rw [hu, Finset.insert_comm (least S) x {z}]
          exact triple_sdiff hxT huT hzT
      by_cases hxaok : PairAllowed G (least S) x a ∧ ({least S, x, a} : Finset V) ≠ E
      · exact make_exchange ha haT hxa hxaok
      · by_cases hxbok : PairAllowed G (least S) x b ∧ ({least S, x, b} : Finset V) ≠ E
        · exact make_exchange hb hbT hxb hxbok
        · have hSparse : Sparse G {least S, a, b} := by rw [← ht]; exact T.property.2
          have hok := (sparse_triple_iff G ha.ne hb.ne (hne hab)).mp hSparse
          exact (later_forbidden_clique facts hxa hxb hx ha hb (hne hab) hxaok hxbok hok).elim

/-- If the inserted vertex misses one member of the later triple, two vertices
can be retained while avoiding a designated independent triple. -/
private theorem exists_replacement (T : Triple G) {w : V} (hw : w ∉ T.val)
    (hmiss : ∃ c ∈ T.val, ¬ G.Adj w c)
    (hind : ∀ ⦃x y⦄, x ∈ E → y ∈ E → ¬ G.Adj x y) :
    ∃ a ∈ T.val, ∃ b ∈ T.val, ∃ U : Triple G, U.val = {w, a, b} ∧ U.val ≠ E := by
  classical
  obtain ⟨c, hc, hwc⟩ := hmiss
  have hcard : (T.val.erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc, T.property.1]
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
  have ha' : a ∈ T.val.erase c := by rw [hpair]; simp
  have hb' : b ∈ T.val.erase c := by rw [hpair]; simp
  obtain ⟨hac, ha⟩ := Finset.mem_erase.mp ha'
  obtain ⟨hbc, hb⟩ := Finset.mem_erase.mp hb'
  have hT := (Finset.insert_erase hc).symm
  rw [hpair] at hT
  have hSparse : Sparse G {c, a, b} := by rw [← hT]; exact T.property.2
  have hAllowed := (sparse_triple_iff G hac.symm hbc.symm hab).mp hSparse
  have outside {x : V} (hx : x ∈ T.val) : w ≠ x := fun h => hw (h.symm ▸ hx)
  have with_edge {x y : V} (hx : x ∈ T.val) (hy : y ∈ T.val) (hxy : x ≠ y)
      (hok : PairAllowed G w x y) (hedge : G.Adj w x ∨ G.Adj w y) :
      ∃ U : Triple G, U.val = {w, x, y} ∧ U.val ≠ E := by
    let U := mkTriple (outside hx) (outside hy) hxy hok
    refine ⟨U, rfl, ?_⟩
    intro hE
    have hE' : ({w, x, y} : Finset V) = E := hE
    have hwE : w ∈ E := by rw [← hE']; simp
    rcases hedge with he | he
    · exact hind hwE (by rw [← hE']; simp) he
    · exact hind hwE (by rw [← hE']; simp) he
  have with_missed {x : V} (h : G.Adj w x → ¬ G.Adj x c) : PairAllowed G w x c :=
    ⟨fun _ => hwc, h, fun he => (hwc he).elim⟩
  rcases hAllowed with ⟨hca_cb, hca_ab, hcb_ab⟩
  by_cases hwa : G.Adj w a
  · by_cases hacEdge : G.Adj a c
    · by_cases hwb : G.Adj w b
      · have hNoBC : ¬ G.Adj b c := fun he => hca_cb hacEdge.symm he.symm
        exact ⟨b, hb, c, hc, with_edge hb hc hbc (with_missed fun _ => hNoBC) (Or.inl hwb)⟩
      · have hAllowAB : PairAllowed G w a b :=
          ⟨fun _ => hwb, fun _ => hca_ab hacEdge.symm, fun he => (hwb he).elim⟩
        exact ⟨a, ha, b, hb, with_edge ha hb hab hAllowAB (Or.inl hwa)⟩
    · exact ⟨a, ha, c, hc, with_edge ha hc hac (with_missed fun _ => hacEdge) (Or.inl hwa)⟩
  · by_cases hwb : G.Adj w b
    · by_cases hbcEdge : G.Adj b c
      · have hAllowAB : PairAllowed G w a b :=
          ⟨fun he => (hwa he).elim, fun he => (hwa he).elim, fun _ => hcb_ab hbcEdge.symm⟩
        exact ⟨a, ha, b, hb, with_edge ha hb hab hAllowAB (Or.inr hwb)⟩
      · exact ⟨b, hb, c, hc, with_edge hb hc hbc (with_missed fun _ => hbcEdge) (Or.inl hwb)⟩
    · let A := mkTriple (outside ha) (outside hc) hac (with_missed fun he => (hwa he).elim)
      let B := mkTriple (outside hb) (outside hc) hbc (with_missed fun he => (hwb he).elim)
      by_cases hE : A.val = E
      · refine ⟨b, hb, c, hc, B, rfl, ?_⟩
        intro hE'
        have hm : a ∈ B.val := by
          rw [hE', ← hE]
          change a ∈ ({w, a, c} : Finset V)
          simp
        change a ∈ ({w, b, c} : Finset V) at hm
        simp [Finset.mem_insert, Finset.mem_singleton, (outside ha).symm, hab, hac] at hm
      · exact ⟨a, ha, c, hc, A, rfl, hE⟩

private theorem missing_from_later_block (facts : LocalFacts G first block promoted E)
    (hT : T.val ≠ E) {u : V} (hu : u < least T) : ∃ c ∈ T.val, ¬ G.Adj u c := by
  classical
  by_contra hmiss
  have hall (x : V) (hx : x ∈ T.val) : G.Adj u x := by
    by_contra hn
    exact hmiss ⟨x, hx, hn⟩
  by_cases h : u = first
  · subst u
    have hsub : T.val ⊆ E := fun x hx => (facts.exceptional_neighbors x).2 (hall x hx)
    exact hT (Finset.eq_of_subset_of_card_le hsub (by rw [facts.exceptional_card, T.property.1]))
  · obtain ⟨x, hx, hadj⟩ := facts.earlier_neighbor h
    obtain ⟨N, hcard, hcover⟩ := facts.neighbors_cover u
    have hsub : T.val ⊆ N := fun y hy => hcover y (hall y hy)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [T.property.1]; exact hcard)
    exact (notMem_of_lt_least (hx.trans hu)) (heq.symm ▸ hcover x hadj)

/-- Exchange from an ordinary triple with strictly earlier minimum. -/
private theorem exchange_earlier_minimum (facts : LocalFacts G first block promoted E)
    (hT : T.val ≠ E) (hmin : least S < least T) :
    ∃ U : Triple G, Before E block promoted U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  have hw := notMem_of_lt_least hmin
  obtain ⟨a, ha, b, hb, U, hU, hUNE⟩ :=
    exists_replacement T hw (missing_from_later_block facts hT hmin) facts.exceptional_independent
  have hu := least_eq_of_triple hU (all_gt_of_lt_least hmin ha) (all_gt_of_lt_least hmin hb)
  refine ⟨U, before_of_lt_least hUNE hT (by rw [hu]; exact hmin),
    least S, Finset.mem_sdiff.mpr ⟨least_mem S, hw⟩, ?_⟩
  rw [hU]
  exact triple_sdiff hw ha hb

private theorem vertex_outside_exceptional (facts : LocalFacts G first block promoted E)
    (hS : S.val ≠ E) : ∃ w ∈ S.val, w ∉ E ∧ w ≠ first := by
  classical
  by_contra h
  have hmem {w : V} (hw : w ∈ S.val) (hwfirst : w ≠ first) : w ∈ E := by
    by_contra hn
    exact h ⟨w, hw, hn, hwfirst⟩
  by_cases hf : first ∈ S.val
  · have hcard : (S.val.erase first).card = 2 := by
      rw [Finset.card_erase_of_mem hf, S.property.1]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ S.val.erase first := by rw [hpair]; simp
    have hb : b ∈ S.val.erase first := by rw [hpair]; simp
    obtain ⟨haf, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbf, hbS⟩ := Finset.mem_erase.mp hb
    exact hab (S.property.2 hf haS hbS
      ((facts.exceptional_neighbors a).1 (hmem haS haf))
      ((facts.exceptional_neighbors b).1 (hmem hbS hbf)))
  · apply hS
    have hsub : S.val ⊆ E := fun w hw => hmem hw (fun he => hf (he ▸ hw))
    exact Finset.eq_of_subset_of_card_le hsub (by rw [facts.exceptional_card, S.property.1])

/-- Exchange when the later triple is the exceptional last triple. -/
private theorem exchange_exceptional (facts : LocalFacts G first block promoted E)
    (hS : S.val ≠ E) (hT : T.val = E) :
    ∃ U : Triple G, Before E block promoted U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  classical
  obtain ⟨w, hwS, hwE, hwfirst⟩ := vertex_outside_exceptional facts hS
  have hw : w ∉ T.val := by rw [hT]; exact hwE
  have hmiss : ∃ c ∈ T.val, ¬ G.Adj w c := by
    rw [hT]
    by_contra h
    apply hwfirst
    apply facts.unique_full_neighbor
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  obtain ⟨a, ha, b, hb, U, hU, hUNE⟩ :=
    exists_replacement T hw hmiss facts.exceptional_independent
  refine ⟨U, (before_exceptional_iff hT).2 hUNE, w, Finset.mem_sdiff.mpr ⟨hwS, hw⟩, ?_⟩
  rw [hU]
  exact triple_sdiff hw ha hb

/-- The ordered exchange property on deleted triples. -/
private theorem exchange (facts : LocalFacts G first block promoted E)
    (hst : Before E block promoted S T) :
    ∃ U : Triple G, Before E block promoted U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  classical
  by_cases hT : T.val = E
  · exact exchange_exceptional facts ((before_exceptional_iff hT).1 hst) hT
  · have hS : S.val ≠ E := by
      intro he
      unfold Before orderKey at hst
      rw [Prod.Lex.toLex_lt_toLex] at hst
      simp [he, hT] at hst
    have h := (before_ordinary_iff hS hT).1 hst
    rcases Prod.Lex.lt_iff.mp h with hlt | ⟨heq, _⟩
    · exact exchange_earlier_minimum facts hT hlt
    · exact exchange_same_block facts hS hT heq hst

/-- Shelling's ridge exchange on the complementary facets. -/
private theorem complement_exchange [Fintype V] (facts : LocalFacts G first block promoted E)
    (hst : Before E block promoted S T) :
    ∃ U : Triple G, Before E block promoted U T ∧
      ∃ w ∈ T.valᶜ \ S.valᶜ, T.valᶜ \ U.valᶜ = {w} := by
  simpa only [compl_sdiff_compl] using exchange facts hst

/-- The sparse triples and the disconnected induced triples have the same underlying sets. -/
private def disconnectedTripleEquiv (G : SimpleGraph V) :
    Triple G ≃ DisconnectedTriple G where
  toFun T := ⟨T.val, T.property.1, (sparse_iff_induce_disconnected G T.property.1).mp T.property.2⟩
  invFun T := ⟨T.val, T.property.1, (sparse_iff_induce_disconnected G T.property.1).mpr T.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate the disconnected triples so that their complements satisfy ridge exchange. -/
theorem exists_ordered_disconnected_triples [Fintype V]
    (facts : LocalFacts G first block promoted E) :
    ∃ (length : ℕ) (triples : Fin length ≃ DisconnectedTriple G), 0 < length ∧
      ∀ ⦃i j : Fin length⦄, i < j →
        ∃ l < j, ∃ w ∈ (triples j).valᶜ \ (triples i).valᶜ,
          (triples j).valᶜ \ (triples l).valᶜ = {w} := by
  let order := tripleOrder G E block promoted
  -- Use the lifted order's relations throughout the order isomorphism.
  let : LinearOrder (Triple G) := order
  let : Preorder (Triple G) := order.toPartialOrder.toPreorder
  let : LE (Triple G) := order.toLE
  let : Fintype (Triple G) := Fintype.ofFinite _
  let enumerate : Fin (Fintype.card (Triple G)) ≃o Triple G :=
    Fintype.orderIsoFinOfCardEq (Triple G) rfl
  refine ⟨_, enumerate.toEquiv.trans (disconnectedTripleEquiv G),
    Fintype.card_pos_iff.mpr ⟨facts.exceptionalTriple⟩, ?_⟩
  intro i j hij
  have hBefore : Before E block promoted (enumerate i) (enumerate j) :=
    (before_iff_lt E block promoted _ _).mpr (enumerate.lt_iff_lt.mpr hij)
  obtain ⟨U, hU, w, hw, hRidge⟩ := complement_exchange facts hBefore
  let l := enumerate.symm U
  have hl : enumerate l = U := enumerate.apply_symm_apply U
  have hlj : l < j := enumerate.lt_iff_lt.mp (by
    rw [hl]
    exact (before_iff_lt E block promoted _ _).mp hU)
  refine ⟨l, hlj, w, hw, ?_⟩
  change (enumerate j).valᶜ \ (enumerate l).valᶜ = {w}
  simpa only [hl] using hRidge

end LadderCut3Order

end
