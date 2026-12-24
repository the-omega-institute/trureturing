/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion
   mirror-E: none(waiver:structural-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Triangle multiplicity bounds the number of deletions preserving connectivity. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Connectivity-preserving deletions for triangle families -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicTriangleDeletion

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [Finite V] [DecidableEq V]

/-- The triangles in the family that contain the given edge. -/
def through (T : Finset (Finset V)) (e : Sym2 V) : Finset (Finset V) :=
  T.filter (e.toFinset ⊆ ·)

private def remaining (T : Finset (Finset V)) (e : Sym2 V) : Finset (Finset V) :=
  T \ through T e

omit [Finite V] in
private theorem drop_edge (G : SimpleGraph V)
    {S : Finset V} (hS : S.card = 3)
    (hclique : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → G.Adj v w)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hsub : e.toFinset ⊆ S) :
    (G.deleteEdges {e}).Reachable = G.Reachable := by
  classical
  revert he hsub
  refine e.inductionOn ?_
  intro a b he hsub
  have hab : a ≠ b := (G.mem_edgeSet.mp he).ne
  rw [Sym2.toFinset_mk_eq] at hsub
  have hlt : ({a, b} : Finset V).card < S.card := by simp [hab, hS]
  obtain ⟨c, hcS, hc⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun heq => (ne_of_lt hlt) (congrArg Finset.card heq)⟩)
  have hca : c ≠ a := (show c ≠ a ∧ c ≠ b from by simpa using hc).1
  have hcb : c ≠ b := (show c ≠ a ∧ c ≠ b from by simpa using hc).2
  have hac := hclique a (hsub (by simp)) c hcS hca.symm
  have hcb' := hclique c hcS b (hsub (by simp)) hcb
  have ha : (G.deleteEdges {s(a, b)}).Adj a c :=
    deleteEdges_adj.mpr ⟨hac, by simp [hcb, hca]⟩
  have hb : (G.deleteEdges {s(a, b)}).Adj c b :=
    deleteEdges_adj.mpr ⟨hcb', by simp [hcb, hca]⟩
  have hbridge : ¬ G.IsBridge s(a, b) :=
    fun h => (isBridge_iff.mp h) (ha.reachable.trans hb.reachable)
  funext u v
  exact propext ⟨fun h => h.mono (deleteEdges_le _),
    Reachable.reachable_deleteEdges_of_not_isBridge hbridge⟩

private theorem step (G : SimpleGraph V)
    (T : Finset (Finset V))
    (hT : ∀ S ∈ T, S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)
    (e : Sym2 V) (he : ¬ e.IsDiag) (hne : (through T e).Nonempty) :
    let G' := G.deleteEdges {e}
    let T' := remaining T e
    G'.Reachable = G.Reachable ∧
      Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet ∧
      T'.card + (through T e).card = T.card ∧
      (∀ S ∈ T', S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G'.Adj a b) ∧
      T' ⊆ T := by
  classical
  obtain ⟨S, hS⟩ := hne
  obtain ⟨hST, hse⟩ := mem_filter.mp hS
  have heG : e ∈ G.edgeSet := by
    revert he hse
    refine e.inductionOn ?_
    intro a b hne hsub
    rw [Sym2.toFinset_mk_eq] at hsub
    exact G.mem_edgeSet.mpr ((hT S hST).2 a (hsub (by simp)) b (hsub (by simp))
      (by simpa using hne))
  refine ⟨drop_edge G (hT S hST).1 (hT S hST).2 heG hse, ?_, ?_, ?_, sdiff_subset⟩
  · let := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
    have hd : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
      ext f
      simp only [mem_edgeFinset, mem_erase, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact and_comm
    rw [hd]
    exact card_erase_add_one (by simpa using heG)
  · exact card_sdiff_add_card_eq_card (filter_subset _ _)
  · intro U hU
    obtain ⟨hu, hnot⟩ := mem_sdiff.mp hU
    refine ⟨(hT U hu).1, fun a ha b hb hab => deleteEdges_adj.mpr
      ⟨(hT U hu).2 a ha b hb hab, ?_⟩⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    exact hnot (mem_filter.mpr ⟨hu, by
      rw [← heq, Sym2.toFinset_mk_eq]
      exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩)

omit [Finite V] in
private theorem through_mono {T U : Finset (Finset V)} (h : T ⊆ U) (e : Sym2 V) :
    through T e ⊆ through U e := fun _ hm =>
  mem_filter.mpr ⟨h (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩

omit [Finite V] in
private theorem partners {T : Finset (Finset V)} {S : Finset V} (hS : S ∈ T)
    {e : Sym2 V} (he : e.toFinset ⊆ S) (hcard : (through T e).card = 2) :
    ∃ U ∈ T, U ≠ S ∧ e.toFinset ⊆ U ∧ through T e = {S, U} := by
  have hmem : S ∈ through T e := mem_filter.mpr ⟨hS, he⟩
  obtain ⟨a, b, hab, h⟩ := card_eq_two.mp hcard
  rw [h, mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · obtain ⟨hb, heb⟩ := mem_filter.mp (show b ∈ through T e by simp [h])
    exact ⟨b, hb, hab.symm, heb, h⟩
  · obtain ⟨ha, hea⟩ := mem_filter.mp (show a ∈ through T e by simp [h])
    exact ⟨a, ha, hab, hea, h.trans (pair_comm _ _)⟩

omit [Finite V] in
private theorem triangle_of_pair_subsets {S : Finset V} (hS : S.card = 3)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : s(a, b).toFinset ⊆ S) (h₂ : s(a, c).toFinset ⊆ S) : S = {a, b, c} := by
  rw [Sym2.toFinset_mk_eq] at h₁ h₂
  exact (eq_of_subset_of_card_le (insert_subset_iff.mpr
    ⟨h₁ (by simp), insert_subset_iff.mpr ⟨h₁ (by simp),
      singleton_subset_iff.mpr (h₂ (by simp))⟩⟩) (by simp [hab, hac, hbc, hS])).symm

/-- If no edge belongs to a single triangle, one can delete three edges and remove
four triangles. The first edge removes two and the next two remove one each. -/
private theorem three_deletions (G : SimpleGraph V)
    (T : Finset (Finset V)) (hn : T.Nonempty)
    (hT : ∀ S ∈ T, S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)
    (hm : ∀ e : Sym2 V, ¬ e.IsDiag → (through T e).card ≤ 2)
    (hsingle : ∀ e : Sym2 V, ¬ e.IsDiag → (through T e).card ≠ 1) :
    ∃ (G' : SimpleGraph V) (U : Finset (Finset V)),
      G' ≤ G ∧ G'.Reachable = G.Reachable ∧ Nat.card G'.edgeSet + 3 = Nat.card G.edgeSet ∧
      U.card + 4 = T.card ∧ U ⊆ T ∧
      (∀ S ∈ U, S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G'.Adj a b) := by
  classical
  obtain ⟨S, hS⟩ := hn
  obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := card_eq_three.mp (hT S hS).1
  let e₀ := s(a, b)
  let e₁ := s(a, c)
  let e₂ := s(b, c)
  have hm₀ : e₀.toFinset ⊆ S := by simp [e₀, hSabc, Sym2.toFinset_mk_eq, insert_subset_iff]
  have hm₁ : e₁.toFinset ⊆ S := by simp [e₁, hSabc, Sym2.toFinset_mk_eq, insert_subset_iff]
  have hm₂ : e₂.toFinset ⊆ S := by simp [e₂, hSabc, Sym2.toFinset_mk_eq]
  have htwo (e : Sym2 V) (hd : ¬ e.IsDiag) (he : e.toFinset ⊆ S) : (through T e).card = 2 := by
    have hp : 0 < (through T e).card := card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, he⟩⟩
    have := hm e hd
    have := hsingle e hd
    omega
  obtain ⟨A, hA, hAs, hAe, he₀⟩ := partners hS hm₀ (htwo e₀ (by simpa [e₀] using hab) hm₀)
  obtain ⟨B, hB, hBs, hBe, he₁⟩ := partners hS hm₁ (htwo e₁ (by simpa [e₁] using hac) hm₁)
  obtain ⟨D, hD, hDs, hDe, he₂⟩ := partners hS hm₂ (htwo e₂ (by simpa [e₂] using hbc) hm₂)
  have hAB : A ≠ B := fun h => hAs
    ((triangle_of_pair_subsets (hT A hA).1 hab hac hbc hAe (h ▸ hBe)).trans hSabc.symm)
  have hAD : A ≠ D := by
    intro h
    have ht := triangle_of_pair_subsets (hT A hA).1 hab.symm hbc hac
      (a := b) (b := a) (c := c) (by simpa [e₀, Sym2.eq_swap] using hAe) (h ▸ hDe)
    exact hAs (ht.trans (by rw [hSabc]; ext v; simp [or_left_comm]))
  have hBD : B ≠ D := by
    intro h
    have ht := triangle_of_pair_subsets (hT B hB).1 hac.symm hbc.symm hab
      (a := c) (b := a) (c := b) (by simpa [e₁, Sym2.eq_swap] using hBe)
      (by simpa [e₂, Sym2.eq_swap] using (show e₂.toFinset ⊆ B from h ▸ hDe))
    exact hBs (ht.trans (by rw [hSabc]; ext v; simp [or_comm, or_left_comm]))
  let G₁ := G.deleteEdges {e₀}
  let T₁ := remaining T e₀
  obtain ⟨hr₁, hg₁, ht₁, hc₁, hs₁⟩ := step G T hT e₀ (by simpa [e₀] using hab)
    ⟨S, mem_filter.mpr ⟨hS, hm₀⟩⟩
  have hB₁ : B ∈ T₁ := by simp [T₁, remaining, he₀, hB, hBs, hAB.symm]
  have hfilter₁ : through T₁ e₁ = {B} := by
    ext W
    constructor
    · intro hw
      have h := through_mono hs₁ e₁ hw
      rw [he₁, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp hw).1).2
          (mem_filter.mpr ⟨hS, hm₀⟩))
      · exact mem_singleton_self _
    · intro hw
      obtain rfl := mem_singleton.mp hw
      exact mem_filter.mpr ⟨hB₁, hBe⟩
  let G₂ := G₁.deleteEdges {e₁}
  let T₂ := remaining T₁ e₁
  obtain ⟨hr₂, hg₂, ht₂, hc₂, hs₂⟩ := step G₁ T₁ hc₁ e₁ (by simpa [e₁] using hac)
    ⟨B, mem_filter.mpr ⟨hB₁, hBe⟩⟩
  have hD₂ : D ∈ T₂ := by
    change D ∈ T₁ \ through T₁ e₁
    rw [hfilter₁]
    simp [T₁, remaining, he₀, hD, hDs, hAD.symm, hBD.symm]
  have hfilter₂ : through T₂ e₂ = {D} := by
    ext W
    constructor
    · intro hw
      have h := through_mono (hs₂.trans hs₁) e₂ hw
      rw [he₂, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact False.elim ((mem_sdiff.mp (hs₂ (mem_filter.mp hw).1)).2
          (mem_filter.mpr ⟨hS, hm₀⟩))
      · exact mem_singleton_self _
    · intro hw
      obtain rfl := mem_singleton.mp hw
      exact mem_filter.mpr ⟨hD₂, hDe⟩
  obtain ⟨hr₃, hg₃, ht₃, hc₃, hs₃⟩ := step G₂ T₂ hc₂ e₂ (by simpa [e₂] using hbc)
    ⟨D, mem_filter.mpr ⟨hD₂, hDe⟩⟩
  refine ⟨G₂.deleteEdges {e₂}, remaining T₂ e₂,
    (deleteEdges_le _).trans ((deleteEdges_le _).trans (deleteEdges_le _)),
    hr₃.trans (hr₂.trans hr₁), ?_, ?_,
    hs₃.trans (hs₂.trans hs₁), hc₃⟩
  · change Nat.card G₁.edgeSet + 1 = Nat.card G.edgeSet at hg₁
    change Nat.card G₂.edgeSet + 1 = Nat.card G₁.edgeSet at hg₂
    omega
  · rw [show through T e₀ = {S, A} from he₀, card_pair hAs.symm] at ht₁
    rw [hfilter₁, card_singleton] at ht₂
    rw [hfilter₂, card_singleton] at ht₃
    change T₁.card + 2 = T.card at ht₁
    change T₂.card + 1 = T₁.card at ht₂
    omega

/-- In a finite graph, a family of triangles with edge multiplicity at most two permits
the deletion of at least three edges per four triangles while preserving reachability. -/
theorem triangle_deletions (G : SimpleGraph V)
    (T : Finset (Finset V))
    (hT : ∀ S ∈ T, S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)
    (hm : ∀ e : Sym2 V, ¬ e.IsDiag → (through T e).card ≤ 2) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Reachable = G.Reachable ∧
      4 * Nat.card G'.edgeSet + 3 * T.card ≤ 4 * Nat.card G.edgeSet := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing G T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · by_cases hsingle : ∃ e : Sym2 V, ¬ e.IsDiag ∧ (through T e).card = 1
      · obtain ⟨e, he, hcard⟩ := hsingle
        obtain ⟨hr, hg, ht, hc, hs⟩ := step G T hT e he (card_pos.mp (by omega))
        obtain ⟨G', hle, heq, hcount⟩ := ih (remaining T e).card (by omega)
          (G.deleteEdges {e}) (remaining T e) hc
          (fun e' he' => (card_le_card (through_mono hs e')).trans (hm e' he')) rfl
        exact ⟨G', hle.trans (deleteEdges_le _), heq.trans hr, by omega⟩
      · obtain ⟨G₁, U, hle₁, hr, hg, ht, hs, hc⟩ := three_deletions G T hne hT hm
          (fun e he h => hsingle ⟨e, he, h⟩)
        obtain ⟨G', hle, heq, hcount⟩ := ih U.card (by omega) G₁ U hc
          (fun e' he' => (card_le_card (through_mono hs e')).trans (hm e' he')) rfl
        exact ⟨G', hle.trans hle₁, heq.trans hr, by omega⟩
    · have hz : n = 0 := by simpa [not_nonempty_iff_eq_empty.mp hne] using hn.symm
      exact ⟨G, le_rfl, rfl, by simp [hz]⟩

#print axioms triangle_deletions

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicTriangleDeletion
