/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Finite]
   utility: none
   digest: A positive unbounded domatic bound for split graphs excluding an induced balanced double star. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.Sort

/-! The affirmative answer to Chuet et al., arXiv:2606.02030v1, Problem 3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette (DoubleStarVertices doubleStar)

/-- Cardinality order forces the small difference to be on the smaller set's side. -/
private theorem smaller_sdiff_card_lt {V : Type*} [DecidableEq V] (A B : Finset V) (r : ℕ)
    (hcard : B.card ≤ A.card) (hforbid : ¬ (r ≤ (A \ B).card ∧ r ≤ (B \ A).card)) :
    (B \ A).card < r := by
  have hsmall : (B \ A).card ≤ (A \ B).card := by
    rw [card_sdiff, card_sdiff, inter_comm A B]
    exact Nat.sub_le_sub_right hcard _
  exact lt_of_not_ge fun hlarge => hforbid ⟨hlarge.trans hsmall, hlarge⟩

/-- Finite witness lists with lower size at least their positive maximum incidence admit
distinct representatives, including when different requirements have identical lists. -/
private theorem exists_injective_of_bounded_incidence {ι α : Type*} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) {d : ℕ} (hd : 0 < d) (hsize : ∀ i, d ≤ (L i).card)
    (hincidence : ∀ a, (univ.filter fun i => a ∈ L i).card ≤ d) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro S
  let T := S.biUnion L
  let R := fun (i : ι) (a : α) => a ∈ L i
  have hleft (i) (hi : i ∈ S) : d ≤ (T.bipartiteAbove R i).card := by
    refine (hsize i).trans (card_le_card ?_)
    intro a ha
    change a ∈ T.filter (R i)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, ha⟩, ha⟩
  have hright (a) (_ : a ∈ T) : (S.bipartiteBelow R a).card ≤ d := by
    refine (card_le_card ?_).trans (hincidence a)
    intro i hi
    change i ∈ S.filter (fun j => R j a) at hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  exact Nat.le_of_mul_le_mul_right (card_mul_le_card_mul R hleft hright) hd

section GraphBridges

variable {V : Type*}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbors of a vertex on the independent side of the split partition. -/
private def independentNeighbors (I : Finset V) (v : V) : Finset V :=
  I.filter (G.Adj v)

private theorem mem_independentNeighbors {I : Finset V} {v x : V} :
    x ∈ independentNeighbors G I v ↔ x ∈ I ∧ G.Adj v x :=
  mem_filter

variable [DecidableEq V]

/-- Opposing differences at two adjacent clique vertices give an induced double star. -/
private theorem induced_doubleStar_of_differences {C I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hdisj : Disjoint C I)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : G.Adj a b) {r : ℕ}
    (hA : r ≤ (independentNeighbors G I a \ independentNeighbors G I b).card)
    (hB : r ≤ (independentNeighbors G I b \ independentNeighbors G I a).card) :
    Nonempty (doubleStar r r ↪g G) := by
  obtain ⟨X, hX, hXcard⟩ := exists_subset_card_eq hA
  obtain ⟨Y, hY, hYcard⟩ := exists_subset_card_eq hB
  let left := (Finset.equivFinOfCardEq hXcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let right := (Finset.equivFinOfCardEq hYcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hleft (i : Fin r) : left i ∈ I ∧ G.Adj a (left i) ∧ ¬ G.Adj b (left i) := by
    have hi := mem_sdiff.mp (hX ((Finset.equivFinOfCardEq hXcard).symm i).property)
    obtain ⟨hm, hn⟩ := (mem_independentNeighbors G).mp hi.1
    exact ⟨hm, hn, fun h => hi.2 ((mem_independentNeighbors G).mpr ⟨hm, h⟩)⟩
  have hright (i : Fin r) : right i ∈ I ∧ G.Adj b (right i) ∧ ¬ G.Adj a (right i) := by
    have hi := mem_sdiff.mp (hY ((Finset.equivFinOfCardEq hYcard).symm i).property)
    obtain ⟨hm, hn⟩ := (mem_independentNeighbors G).mp hi.1
    exact ⟨hm, hn, fun h => hi.2 ((mem_independentNeighbors G).mpr ⟨hm, h⟩)⟩
  let centers : Bool ↪ V := ⟨fun c => if c then b else a, by
    intro c d h
    cases c <;> cases d <;> simp_all [hab.ne, hab.ne.symm]⟩
  let leaves : Fin r ⊕ Fin r ↪ V := ⟨Sum.elim left right,
    left.injective.sumElim right.injective (fun i j he =>
      (hright j).2.2 (he ▸ (hleft i).2.1))⟩
  have hleaf (i : Fin r ⊕ Fin r) : leaves i ∈ I := by
    cases i with
    | inl i => exact (hleft i).1
    | inr i => exact (hright i).1
  let f : DoubleStarVertices r r ↪ V := ⟨Sum.elim centers leaves,
    centers.injective.sumElim leaves.injective (by
      intro c i he
      have hc : centers c ∈ C := by cases c <;> assumption
      exact disjoint_left.mp hdisj hc (he.symm ▸ hleaf i))⟩
  have hnonadj (i j : Fin r ⊕ Fin r) : ¬ G.Adj (leaves i) (leaves j) := by
    intro h
    exact hI (hleaf i) (hleaf j) h.ne h
  refine ⟨{ toEmbedding := f, map_rel_iff' := ?_ }⟩
  intro u v
  rcases u with (c | i) <;> rcases v with (d | j)
  · cases c <;> cases d
    · exact iff_of_false (G.irrefl) (fun h => h rfl)
    · exact iff_of_true hab (by simp [doubleStar])
    · exact iff_of_true hab.symm (by simp [doubleStar])
    · exact iff_of_false (G.irrefl) (fun h => h rfl)
  · cases c <;> cases j
    · exact iff_of_true (hleft _).2.1 rfl
    · exact iff_of_false (hright _).2.2 (by simp [doubleStar])
    · exact iff_of_false (hleft _).2.2 (by simp [doubleStar])
    · exact iff_of_true (hright _).2.1 rfl
  · cases d <;> cases i
    · exact iff_of_true (hleft _).2.1.symm rfl
    · exact iff_of_false (fun h => (hright _).2.2 h.symm) (by simp [doubleStar])
    · exact iff_of_false (fun h => (hleft _).2.2 h.symm) (by simp [doubleStar])
    · exact iff_of_true (hright _).2.1.symm rfl
  · exact iff_of_false (hnonadj i j) (by simp [doubleStar])

variable [Fintype V]

/-- A coloring is domatic when every color occurs in every closed neighborhood. -/
def IsDomatic {k : ℕ} (color : V → Fin k) : Prop :=
  ∀ v j, ∃ w ∈ insert v (G.neighborFinset v), color w = j

private theorem isDomatic_iff {k : ℕ} {color : V → Fin k} :
    IsDomatic G color ↔ ∀ v j, ∃ w, (w = v ∨ G.Adj v w) ∧ color w = j := by
  simp only [IsDomatic, mem_insert, mem_neighborFinset]

end GraphBridges

section Coloring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The first `t` entries of a decreasing score ordering, with arbitrary tie breaks. -/
private theorem exists_top_vertices (s : Finset V) (score : V → ℕ) {t : ℕ}
    (ht : t ≤ s.card) :
    ∃ a : Fin t ↪ V, (∀ j, a j ∈ s) ∧
      ∀ b ∈ s, (∀ j, a j ≠ b) → ∀ j, score b ≤ score (a j) := by
  let compare := fun a b => decide (score b ≤ score a)
  let ordered := s.toList.mergeSort compare
  have hperm : ordered.Perm s.toList := List.mergeSort_perm _ _
  have hlen : ordered.length = s.card := hperm.length_eq.trans (length_toList s)
  have hnodup : ordered.Nodup := hperm.nodup_iff.mpr (nodup_toList s)
  have hsorted : ordered.Pairwise (fun a b => score b ≤ score a) := by
    simpa only [compare, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := compare)
        (fun a b c hab hbc => by
          simp only [compare, decide_eq_true_eq] at *
          exact hbc.trans hab)
        (fun a b => by
          simpa only [compare, Bool.or_eq_true, decide_eq_true_eq] using le_total (score b) (score a))
        s.toList)
  let index : Fin t ↪ Fin ordered.length := Fin.castLEEmb (by simpa only [hlen] using ht)
  let a : Fin t ↪ V := ⟨fun j => ordered.get (index j),
    fun _ _ h => index.injective (hnodup.get_inj_iff.mp h)⟩
  refine ⟨a, fun j => mem_toList.mp (hperm.mem_iff.mp (List.get_mem ordered (index j))), ?_⟩
  intro b hb hnot j
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hperm.mem_iff.mpr (mem_toList.mpr hb))
  have hti : t ≤ i.val := by
    by_contra! h
    exact hnot ⟨i.val, h⟩ (by
      change ordered.get (index ⟨i.val, h⟩) = b
      rw [show index ⟨i.val, h⟩ = i from Fin.ext rfl]
      exact hi)
  rw [← hi]
  exact hsorted.rel_get_of_lt (show (index j).val < i.val from j.isLt.trans_le hti)

private theorem color_clique [Nonempty V] (hC : G.IsClique (Set.univ : Set V))
    {k : ℕ} (hk : k ≤ G.minDegree + 1) (hpos : 0 < k) :
    ∃ color : V → Fin k, IsDomatic G color := by
  classical
  have hcard : k ≤ (univ : Finset V).card := by
    have v : V := Classical.choice inferInstance
    rw [card_univ]
    exact hk.trans (Nat.succ_le_of_lt ((G.minDegree_le_degree v).trans_lt (G.degree_lt_card_verts v)))
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hcard
  let e := (Finset.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let color := Function.extend e id (fun _ => (⟨0, hpos⟩ : Fin k))
  refine ⟨color, (isDomatic_iff G).mpr ?_⟩
  intro v j
  refine ⟨e j, ?_, e.injective.extend_apply id _ j⟩
  by_cases h : e j = v
  · exact Or.inl h
  · exact Or.inr (hC (Set.mem_univ v) (Set.mem_univ (e j)) (Ne.symm h))

/-- The Hall construction when the independent side and the first palette are nonempty. -/
private theorem color_split_of_nonempty_independent
    {C I : Finset V} (hC : G.IsClique (C : Set V)) (hI : G.IsIndepSet (I : Set V))
    (hcover : C ∪ I = univ) (hdisj : Disjoint C I) (hInonempty : I.Nonempty)
    {r t : ℕ} (hr : 1 ≤ r) (ht : 0 < t)
    (hfree : ¬ Nonempty (doubleStar r r ↪g G))
    (hdegree : t ≤ G.minDegree) (hthreshold : r * t ≤ G.minDegree + 1) :
    ∃ color : V → Fin (t + 1), IsDomatic G color := by
  classical
  have cover (v : V) : v ∈ C ∨ v ∈ I := mem_union.mp (by rw [hcover]; exact mem_univ v)
  have neighbor_clique {x b : V} (hx : x ∈ I) (hadj : G.Adj x b) : b ∈ C := by
    rcases cover b with hb | hb
    · exact hb
    · exact (hI hx hb hadj.ne hadj).elim
  let A := independentNeighbors G I
  let eligible := C.filter (fun b => (A b).Nonempty)
  have neighbor_eligible {x b : V} (hx : x ∈ I) (hadj : G.Adj x b) : b ∈ eligible := by
    exact mem_filter.mpr ⟨neighbor_clique hx hadj,
      ⟨x, (mem_independentNeighbors G).mpr ⟨hx, hadj.symm⟩⟩⟩
  have heligible : t ≤ eligible.card := by
    obtain ⟨x, hx⟩ := hInonempty
    refine hdegree.trans ((G.minDegree_le_degree x).trans ?_)
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun _ hb => neighbor_eligible hx ((G.mem_neighborFinset _ _).mp hb)
  obtain ⟨a, ha, htop⟩ := exists_top_vertices eligible (fun b => (A b).card) heligible
  let chosen := (univ : Finset (Fin t)).map a
  have hchosen (b : V) : b ∈ chosen ↔ ∃ j, a j = b := by simp [chosen]
  have hchosen_card : chosen.card = t := by simp [chosen]
  have hdifference {b : V} (hb : b ∈ eligible) (hnot : b ∉ chosen) (j : Fin t) :
      (A b \ A (a j)).card ≤ r - 1 := by
    have hne (i : Fin t) : a i ≠ b := fun he => hnot ((hchosen b).mpr ⟨i, he⟩)
    have haj := (mem_filter.mp (ha j)).1
    have hbC := (mem_filter.mp hb).1
    have hadj := hC haj hbC (hne j)
    exact Nat.le_pred_of_lt (smaller_sdiff_card_lt (A (a j)) (A b) r
      (htop b hb hne j) fun h =>
        hfree (induced_doubleStar_of_differences G hI hdisj haj hbC hadj h.1 h.2))
  let Demand := {p : V × Fin t // p.1 ∈ I ∧ ¬ G.Adj p.1 (a p.2)}
  let L : Demand → Finset V := fun p => G.neighborFinset p.val.1 \ chosen
  let d := max 1 (t * (r - 1))
  have hproduct : t * (r - 1) + t = r * t := by
    have hs : (r - 1).succ = r := by omega
    rw [Nat.mul_comm t (r - 1), ← Nat.succ_mul, hs]
  have hsize (p : Demand) : d ≤ (L p).card := by
    have hja : a p.val.2 ∈ chosen := (hchosen _).mpr ⟨_, rfl⟩
    have hcuts : (chosen ∩ G.neighborFinset p.val.1).card ≤ t - 1 := by
      calc
        _ ≤ (chosen.erase (a p.val.2)).card := by
          apply card_le_card
          intro b hb
          obtain ⟨hch, hn⟩ := mem_inter.mp hb
          exact mem_erase.mpr ⟨fun he => p.property.2 (he ▸ (G.mem_neighborFinset _ _).mp hn), hch⟩
        _ = t - 1 := (card_erase_of_mem hja).trans (congrArg (fun n : ℕ => n - 1) hchosen_card)
    have hdeg := hdegree.trans (G.minDegree_le_degree p.val.1)
    have hth := hthreshold.trans (Nat.add_le_add_right (G.minDegree_le_degree p.val.1) 1)
    change d ≤ (G.neighborFinset p.val.1 \ chosen).card
    rw [card_sdiff, G.card_neighborFinset_eq_degree]
    exact max_le (by omega) (by omega)
  have hincidence (b : V) : (univ.filter fun p : Demand => b ∈ L p).card ≤ d := by
    by_cases hb : b ∈ eligible ∧ b ∉ chosen
    · let places : Fin t → Finset (V × Fin t) :=
        fun j => (A b \ A (a j)).image (fun x => (x, j))
      have hbound (j : Fin t) : (places j).card ≤ r - 1 :=
        card_image_le.trans (hdifference hb.1 hb.2 j)
      calc
        _ ≤ (univ.biUnion places).card := by
          refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
          intro p hp
          have hadj : G.Adj p.val.1 b :=
            (G.mem_neighborFinset _ _).mp (mem_sdiff.mp ((mem_filter.mp hp).2)).1
          refine mem_biUnion.mpr ⟨p.val.2, mem_univ _, mem_image.mpr ⟨p.val.1, ?_, rfl⟩⟩
          refine mem_sdiff.mpr ⟨(mem_independentNeighbors G).mpr ⟨p.property.1, hadj.symm⟩, ?_⟩
          exact fun h => p.property.2 ((mem_independentNeighbors G).mp h).2.symm
        _ ≤ t * (r - 1) := by
          simpa using card_biUnion_le_card_mul univ places (r - 1) (fun j _ => hbound j)
        _ ≤ d := le_max_right _ _
    · have hempty : (univ.filter fun p : Demand => b ∈ L p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hn, hc⟩ := mem_sdiff.mp (mem_filter.mp hp).2
        exact hb ⟨neighbor_eligible p.property.1 ((G.mem_neighborFinset _ _).mp hn), hc⟩
      simp [hempty]
  obtain ⟨matched, hinj, hmatched⟩ :=
    exists_injective_of_bounded_incidence L (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      hsize hincidence
  have hmatched_adj (p : Demand) : G.Adj p.val.1 (matched p) :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hmatched p)).1
  have hmatched_eligible (p : Demand) : matched p ∈ eligible :=
    neighbor_eligible p.property.1 (hmatched_adj p)
  let assigned : Fin t ⊕ Demand → V := Sum.elim a matched
  have hassigned : Function.Injective assigned := a.injective.sumElim hinj (by
    intro j p he
    exact (mem_sdiff.mp (hmatched p)).2 ((hchosen _).mpr ⟨j, he⟩))
  let labels : Fin t ⊕ Demand → Fin (t + 1) :=
    Sum.elim Fin.castSucc (fun p => p.val.2.castSucc)
  let color := Function.extend assigned labels (fun _ => Fin.last t)
  have hlast {b : V} (hb : b ∉ eligible) : color b = Fin.last t := by
    apply Function.extend_apply'
    rintro ⟨j | p, rfl⟩
    · exact hb (ha j)
    · exact hb (hmatched_eligible p)
  have hlast_I {x : V} (hx : x ∈ I) : color x = Fin.last t :=
    hlast (fun h => disjoint_left.mp hdisj (mem_filter.mp h).1 hx)
  have hfirst (j : Fin t) : color (a j) = j.castSucc :=
    hassigned.extend_apply labels _ (.inl j)
  have hwitness (p : Demand) : color (matched p) = p.val.2.castSucc :=
    hassigned.extend_apply labels _ (.inr p)
  refine ⟨color, (isDomatic_iff G).mpr ?_⟩
  intro v j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rcases cover v with hv | hv
    · by_cases he : v ∈ eligible
      · obtain ⟨x, hx⟩ := (mem_filter.mp he).2
        have h := (mem_independentNeighbors G).mp hx
        exact ⟨x, Or.inr h.2, hlast_I h.1⟩
      · exact ⟨v, Or.inl rfl, hlast he⟩
    · exact ⟨v, Or.inl rfl, hlast_I hv⟩
  · rcases cover v with hv | hv
    · refine ⟨a j, ?_, hfirst j⟩
      by_cases he : a j = v
      · exact Or.inl he
      · exact Or.inr (hC hv (mem_filter.mp (ha j)).1 (Ne.symm he))
    · by_cases hadj : G.Adj v (a j)
      · exact ⟨a j, Or.inr hadj, hfirst j⟩
      · let p : Demand := ⟨(v, j), hv, hadj⟩
        exact ⟨matched p, Or.inr (hmatched_adj p), hwitness p⟩

/-- Chuet et al., arXiv:2606.02030v1, Problem 3, with the degree threshold from
the top-clique-vertices and Hall construction. -/
private theorem exists_domatic_coloring [Nonempty V]
    {C I : Finset V} (hC : G.IsClique (C : Set V)) (hI : G.IsIndepSet (I : Set V))
    (hcover : C ∪ I = univ) (hdisj : Disjoint C I)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ Nonempty (doubleStar r r ↪g G))
    (hdegree : k - 1 ≤ G.minDegree) (hthreshold : r * (k - 1) ≤ G.minDegree + 1) :
    ∃ color : V → Fin k, IsDomatic G color := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one] at hdegree hthreshold
  by_cases ht : t = 0
  · subst t
    exact ⟨fun _ => 0, (isDomatic_iff G).mpr fun v j =>
      ⟨v, Or.inl rfl, Subsingleton.elim _ _⟩⟩
  by_cases hi : I.Nonempty
  · exact color_split_of_nonempty_independent G hC hI hcover hdisj hi hr
      (Nat.pos_of_ne_zero ht) hfree hdegree hthreshold
  · have hIempty := not_nonempty_iff_eq_empty.mp hi
    have hCall : C = univ := by simpa [hIempty] using hcover
    exact color_clique G (by simpa [hCall] using hC) (Nat.succ_le_succ hdegree) (Nat.succ_pos _)

/-- A positive binding function for the class excluding the induced double star. -/
def binding (r δ : ℕ) : ℕ := min (δ + 1) ((δ + 1) / r + 1)

private theorem binding_pos (r δ : ℕ) : 0 < binding r δ := by
  exact lt_min (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

private theorem binding_unbounded {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ d, ∀ δ ≥ d, k ≤ binding r δ := by
  refine ⟨k * r, fun δ hd => le_min ?_ ?_⟩
  · have h : k ≤ k * r := by simpa using Nat.mul_le_mul_left k hr
    exact h.trans (hd.trans (Nat.le_succ _))
  · have h := (Nat.le_div_iff_mul_le hr).mpr (hd.trans (Nat.le_succ δ))
    exact h.trans (Nat.le_succ _)

/-- The explicit binding function supplies a domatic coloring of every graph in the class. -/
private theorem exists_binding_coloring [Nonempty V]
    {C I : Finset V} (hC : G.IsClique (C : Set V)) (hI : G.IsIndepSet (I : Set V))
    (hcover : C ∪ I = univ) (hdisj : Disjoint C I)
    {r : ℕ} (hr : 1 ≤ r) (hfree : ¬ Nonempty (doubleStar r r ↪g G)) :
    ∃ color : V → Fin (binding r G.minDegree), IsDomatic G color := by
  have h₁ : binding r G.minDegree ≤ G.minDegree + 1 := min_le_left _ _
  have h₂ : binding r G.minDegree ≤ (G.minDegree + 1) / r + 1 := min_le_right _ _
  have h₃ : binding r G.minDegree - 1 ≤ (G.minDegree + 1) / r := by
    simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right h₂ 1
  apply exists_domatic_coloring G hC hI hcover hdisj hr (binding_pos _ _) hfree
  · omega
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hr).mp h₃

end Coloring

universe u

/-- The explicit function is positive and tends to infinity. Every graph in the class
admits that many colors, and also any positive palette satisfying the two degree bounds. -/
theorem result (r : ℕ) (hr : 1 ≤ r) :
    (∀ δ : ℕ, 0 < binding r δ) ∧
    (∀ k : ℕ, ∃ d : ℕ, ∀ δ ≥ d, k ≤ binding r δ) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {C I : Finset V},
      G.IsClique (C : Set V) → G.IsIndepSet (I : Set V) →
      C ∪ I = univ → Disjoint C I → (¬ Nonempty (doubleStar r r ↪g G)) →
      (∃ color : V → Fin (binding r G.minDegree), IsDomatic G color) ∧
      (∀ k : ℕ, 1 ≤ k → k - 1 ≤ G.minDegree → r * (k - 1) ≤ G.minDegree + 1 →
        ∃ color : V → Fin k, IsDomatic G color)) := by
  refine ⟨binding_pos r, binding_unbounded hr, ?_⟩
  intro V _ _ _ G _ C I hC hI hcover hdisj hfree
  exact ⟨exists_binding_coloring G hC hI hcover hdisj hr hfree,
    fun _ hk hdegree hthreshold =>
      exists_domatic_coloring G hC hI hcover hdisj hr hk hfree hdegree hthreshold⟩

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic
