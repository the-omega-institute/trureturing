/- GID: D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/ApexTwoLeaves
   mirror-E: none(waiver:symbolic-proof-with-in-source-certificates)
   anchors: []
   utility: none
   digest: An apex with two leaves adds one to each of the three fort parameters. -/

import D5.S3.Combinatorics.Graph.Forts.FortParameters
import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61LPAttainment
import D5.S3.Combinatorics.Graph.PStability.Join
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option

/-! Adding a universal apex with two private leaves preserves the old minimal forts and adds
exactly the two-leaf fort when the old graph has no isolated vertices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.ApexTwoLeaves

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (zeroForcingNumber)
open MojallalQuestion61 (FeasibleWeight fractionalZeroForcing)
open scoped BigOperators

variable {V : Type*}

abbrev Vertex (V : Type*) := Option (V ⊕ Bool)

def old : V ↪ Vertex V := Function.Embedding.inl.trans Function.Embedding.some

def leaf (b : Bool) : Vertex V := some (.inr b)

def leafPair [DecidableEq V] : Finset (Vertex V) :=
  {leaf false, leaf true}

def graph (G : SimpleGraph V) : SimpleGraph (Vertex V) :=
  (PStableJoin.universalJoin (W := PUnit.{1}) (G.sum (⊥ : SimpleGraph Bool))).comap
    (Equiv.optionEquivSumPUnit.{0} (V ⊕ Bool))

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (graph G).Adj := by
  intro x y
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    dsimp [graph, SimpleGraph.comap, PStableJoin.universalJoin, SimpleGraph.sum,
      Equiv.optionEquivSumPUnit] <;> infer_instance

private theorem adj_leaf_iff_eq_none (G : SimpleGraph V) (v : Vertex V) (b : Bool) :
    (graph G).Adj v (leaf b) ↔ v = none := by
  rcases v with _ | (_ | _) <;>
    simp [graph, leaf, PStableJoin.universalJoin, SimpleGraph.sum]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem mem_leafPair {v : Vertex V} :
    v ∈ (leafPair : Finset (Vertex V)) ↔ v = leaf false ∨ v = leaf true := by
  simp [leafPair]

omit [Fintype V] in
private theorem leaf_mem_leafPair (b : Bool) :
    leaf b ∈ (leafPair : Finset (Vertex V)) := by
  cases b <;> simp [leafPair]

omit [Fintype V] [DecidableEq V] in
private theorem leaf_notMem_map_old (b : Bool) (F : Finset V) :
    leaf b ∉ F.map old := by
  simp [Finset.mem_map, old, leaf]

theorem leafPair_isFort : IsFort (graph G) (leafPair : Finset (Vertex V)) := by
  apply (isFort_iff (graph G) _).mpr
  refine ⟨⟨leaf false, leaf_mem_leafPair false⟩, ?_⟩
  intro v hv x hx hax
  rcases mem_leafPair.mp hx with rfl | rfl
  · have heq := (adj_leaf_iff_eq_none G v false).mp hax
    subst v
    exact ⟨leaf true, leaf_mem_leafPair true, trivial, by simp [leaf]⟩
  · have heq := (adj_leaf_iff_eq_none G v true).mp hax
    subst v
    exact ⟨leaf false, leaf_mem_leafPair false, trivial, by simp [leaf]⟩

theorem not_isFort_singleton {F : Finset V}
    (h : ∀ v : V, ∃ u, G.Adj v u) (hF : IsFort G F) (x : V) (hx : x ∈ F) :
    ∃ y ∈ F, y ≠ x := by
  by_contra hnone
  obtain ⟨v, hxv⟩ := h x
  have hv : v ∉ F := fun hv => hnone ⟨v, hv, (G.ne_of_adj hxv).symm⟩
  obtain ⟨y, hy, _, hyx⟩ := (isFort_iff G F).mp hF |>.2 v hv x hx hxv.symm
  exact hnone ⟨y, hy, hyx⟩

theorem map_old_isFort (h : ∀ v : V, ∃ u, G.Adj v u) {F : Finset V}
    (hF : IsFort G F) : IsFort (graph G) (F.map old) := by
  apply (isFort_iff (graph G) _).mpr
  obtain ⟨x₀, hx₀⟩ := hF.1
  refine ⟨⟨old x₀, Finset.mem_map_of_mem old hx₀⟩, ?_⟩
  intro v hv z hz hvz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
  rcases v with _ | (v | b)
  · obtain ⟨y, hy, hyx⟩ := not_isFort_singleton G h hF x hx
    exact ⟨old y, Finset.mem_map_of_mem old hy, trivial, fun he => hyx (old.injective he)⟩
  · obtain ⟨y, hy, hay, hyx⟩ :=
      (isFort_iff G F).mp hF |>.2 v (fun hv' => hv (Finset.mem_map_of_mem old hv')) x hx hvz
    exact ⟨old y, Finset.mem_map_of_mem old hy, hay, fun he => hyx (old.injective he)⟩
  · have heq := (adj_leaf_iff_eq_none G (old x) b).mp hvz.symm
    exact (Option.some_ne_none _ heq).elim

/-- Every fort of the extension contains the leaf pair or an embedded old fort. -/
theorem fort_contains_leafPair_or_old {F : Finset (Vertex V)} (hF : IsFort (graph G) F) :
    leafPair ⊆ F ∨ ∃ T : Finset V, IsFort G T ∧ T.map old ⊆ F := by
  have hsecond := ((isFort_iff (graph G) F).mp hF).2
  by_cases ha : (none : Vertex V) ∈ F
  · left
    intro v hv
    have hleaf (b : Bool) : leaf b ∈ F := by
      by_contra hn
      obtain ⟨y, _, hay, hy⟩ := hsecond (leaf b) hn none ha trivial
      cases y with
      | none => exact hy rfl
      | some y =>
        exact Option.some_ne_none y ((adj_leaf_iff_eq_none G (some y) b).mp hay.symm)
    rcases mem_leafPair.mp hv with rfl | rfl
    · exact hleaf false
    · exact hleaf true
  · let T := Finset.univ.filter fun x : V => old x ∈ F
    have hT (x : V) : x ∈ T ↔ old x ∈ F := by simp [T]
    by_cases hne : T.Nonempty
    · right
      refine ⟨T, (isFort_iff G T).mpr ⟨hne, ?_⟩, ?_⟩
      · intro v hv x hx hvx
        obtain ⟨y, hy, hvy, hyx⟩ :=
          hsecond (old v) (fun hv' => hv ((hT v).mpr hv')) (old x) ((hT x).mp hx) hvx
        rcases y with _ | (y | b)
        · exact (ha hy).elim
        · exact ⟨y, (hT y).mpr hy, hvy, fun he => hyx (congrArg old he)⟩
        · have heq := (adj_leaf_iff_eq_none G (old v) b).mp hvy
          exact (Option.some_ne_none _ heq).elim
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (hT x).mp hx
    · left
      have hmem (y : Vertex V) (hy : y ∈ F) : y ∈ leafPair := by
        rcases y with _ | (y | b)
        · exact (ha hy).elim
        · exact (hne ⟨y, (hT y).mpr hy⟩).elim
        · exact leaf_mem_leafPair b
      obtain ⟨x, hx⟩ := hF.1
      have hax : (graph G).Adj none x := by
        cases x with
        | none => exact (ha hx).elim
        | some x => trivial
      obtain ⟨y, hy, _, hyx⟩ := hsecond none ha x hx hax
      intro w hw
      have hw' := mem_leafPair.mp hw
      have hx' := mem_leafPair.mp (hmem x hx)
      have hy' := mem_leafPair.mp (hmem y hy)
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact (hyx (hy'.trans hx'.symm)).elim
      · rcases hw' with rfl | rfl
        · exact hx' ▸ hx
        · exact hy' ▸ hy
      · rcases hw' with rfl | rfl
        · exact hy' ▸ hy
        · exact hx' ▸ hx
      · exact (hyx (hy'.trans hx'.symm)).elim

omit [Fintype V] in
private theorem disjoint_leafPair_map (T : Finset V) : Disjoint leafPair (T.map old) := by
  apply Finset.disjoint_left.mpr
  intro v hv hT
  rcases mem_leafPair.mp hv with rfl | rfl
  · exact leaf_notMem_map_old false T hT
  · exact leaf_notMem_map_old true T hT

theorem fortPackingNumber_graph (h : ∀ v : V, ∃ u, G.Adj v u) :
    fortPackingNumber (graph G) = fortPackingNumber G + 1 := by
  classical
  apply le_antisymm
  · apply fortPackingNumber_le
    intro P hP
    let A := P.filter fun F => leafPair ⊆ F
    let B := P.filter fun F => ¬ leafPair ⊆ F
    have hA : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro F hF T hT
      obtain ⟨hFP, hFl⟩ := Finset.mem_filter.mp hF
      obtain ⟨hTP, hTl⟩ := Finset.mem_filter.mp hT
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2 hFP hTP hne)
        (hFl (leaf_mem_leafPair false)) (hTl (leaf_mem_leafPair false))
    have hbasis (F : Finset (Vertex V)) (hF : F ∈ B) :
        ∃ T : Finset V, IsFort G T ∧ T.map old ⊆ F :=
      (fort_contains_leafPair_or_old G (hP.1 F (Finset.mem_filter.mp hF).1)).resolve_left
        (Finset.mem_filter.mp hF).2
    let select (F : Finset (Vertex V)) : Finset V :=
      if hF : F ∈ B then (hbasis F hF).choose else ∅
    have hs (F : Finset (Vertex V)) (hF : F ∈ B) :
        IsFort G (select F) ∧ (select F).map old ⊆ F := by
      simpa only [select, dite_eq_left hF] using (hbasis F hF).choose_spec
    have hd (F : Finset (Vertex V)) (hF : F ∈ B)
        (T : Finset (Vertex V)) (hT : T ∈ B) (hne : F ≠ T) :
        Disjoint (select F) (select T) := by
      apply Finset.disjoint_left.mpr
      intro v hvF hvT
      exact Finset.disjoint_left.mp
        (hP.2 (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hT).1 hne)
        ((hs F hF).2 (Finset.mem_map_of_mem old hvF))
        ((hs T hT).2 (Finset.mem_map_of_mem old hvT))
    have hinj : (B : Set (Finset (Vertex V))).InjOn select := by
      intro F hF T hT heq
      by_contra hne
      obtain ⟨v, hv⟩ := (hs F hF).1.1
      exact Finset.disjoint_left.mp (hd F hF T hT hne) hv (heq ▸ hv)
    have hpack : IsFortPacking G (B.image select) := by
      constructor
      · intro T hT
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
        exact (hs F hF).1
      · intro S hS T hT hne
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
        exact hd F hF U hU (fun he => hne (congrArg select he))
    have hB := packing_card_le_fortPackingNumber G hpack
    rw [Finset.card_image_of_injOn hinj] at hB
    have hcard : A.card + B.card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) fun F => leafPair ⊆ F
    omega
  · obtain ⟨P, hP, hc⟩ := exists_maximum_packing G
    let e : Finset V ↪ Finset (Vertex V) := ⟨Finset.map old, Finset.map_injective old⟩
    have hnew : leafPair ∉ P.map e := by
      intro hm
      obtain ⟨T, _, hT⟩ := Finset.mem_map.mp hm
      change T.map old = leafPair at hT
      apply leaf_notMem_map_old false T
      rw [hT]
      exact leaf_mem_leafPair false
    have hpack : IsFortPacking (graph G) (insert leafPair (P.map e)) := by
      constructor
      · intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hF
        · exact leafPair_isFort G
        · obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hF
          exact map_old_isFort G h (hP.1 T hT)
      · intro F hF T hT hne
        rcases Finset.mem_insert.mp hF with rfl | hF
        · rcases Finset.mem_insert.mp hT with rfl | hT
          · exact (hne rfl).elim
          · obtain ⟨U, _, rfl⟩ := Finset.mem_map.mp hT
            exact disjoint_leafPair_map U
        · obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hF
          rcases Finset.mem_insert.mp hT with rfl | hT
          · exact (disjoint_leafPair_map S).symm
          · obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hT
            exact (Finset.disjoint_map old).mpr (hP.2 hS hU (fun he => hne (congrArg e he)))
    have hbound := packing_card_le_fortPackingNumber (graph G) hpack
    simpa [Finset.card_insert_of_notMem hnew, hc] using hbound

theorem zeroForcingNumber_graph (h : ∀ v : V, ∃ u, G.Adj v u) :
    zeroForcingNumber (graph G) = zeroForcingNumber G + 1 := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_minimum_transversal G
    have hhit : IsFortTransversal (graph G) (insert (leaf false) (S.map old)) := by
      intro F hF
      rcases fort_contains_leafPair_or_old G hF with hl | ⟨T, hT, hTF⟩
      · exact ⟨leaf false, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
          hl (leaf_mem_leafPair false)⟩⟩
      · obtain ⟨v, hv⟩ := hS hT
        exact ⟨old v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem old (Finset.mem_inter.mp hv).1),
           hTF (Finset.mem_map_of_mem old (Finset.mem_inter.mp hv).2)⟩⟩
    have hbound := zeroForcingNumber_le_transversal_card (graph G) hhit
    simpa [Finset.card_insert_of_notMem (leaf_notMem_map_old false S), hc] using hbound
  · obtain ⟨T, hT, hc⟩ := exists_minimum_transversal (graph G)
    let S := Finset.univ.filter fun v : V => old v ∈ T
    have hm (v : V) : v ∈ S ↔ old v ∈ T := by simp [S]
    have hS : IsFortTransversal G S := by
      intro F hF
      obtain ⟨x, hx⟩ := hT (map_old_isFort G h hF)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).2
      exact ⟨v, Finset.mem_inter.mpr ⟨(hm v).mpr (Finset.mem_inter.mp hx).1, hv⟩⟩
    obtain ⟨l, hl⟩ := hT (leafPair_isFort G)
    have hnl : l ∉ S.map old := by
      rcases mem_leafPair.mp (Finset.mem_inter.mp hl).2 with rfl | rfl
      · exact leaf_notMem_map_old false S
      · exact leaf_notMem_map_old true S
    have hsub : insert l (S.map old) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Finset.mem_inter.mp hl).1
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        exact (hm v).mp hv
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnl, Finset.card_map, hc] at hcard
    exact (Nat.add_le_add_right (zeroForcingNumber_le_transversal_card G hS) 1).trans hcard

omit [DecidableEq V] in
private theorem sum_vertices (w : Vertex V → ℝ) :
    (∑ x, w x) = w none + ((∑ v, w (old v)) + (w (leaf true) + w (leaf false))) := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_bool]
  rfl


theorem fractionalZeroForcingNumber_graph (h : ∀ v : V, ∃ u, G.Adj v u) :
    fractionalZeroForcing (graph G) = fractionalZeroForcing G + 1 := by
  classical
  apply le_antisymm
  · obtain ⟨w, hw, hcost⟩ := MojallalQuestion61.fractionalZeroForcing_attained G
    let u : Vertex V → ℝ
      | some (.inl v) => w v
      | some (.inr true) => 1
      | _ => 0
    have hnonneg (x : Vertex V) : 0 ≤ u x := by
      rcases x with _ | (v | b)
      · exact le_rfl
      · exact hw.1 v
      · cases b <;> norm_num [u]
    have hcover : FeasibleWeight (graph G) u := by
      refine ⟨hnonneg, ?_⟩
      intro F hF
      rcases fort_contains_leafPair_or_old G hF with hl | ⟨T, hT, hTF⟩
      · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := u) hl (fun x _ _ => hnonneg x)
        have hleaf : (∑ x ∈ (leafPair : Finset (Vertex V)), u x) = 1 := by
          simp [leafPair, leaf, Finset.sum_insert, u]
        exact hleaf ▸ hsum
      · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := u) hTF (fun x _ _ => hnonneg x)
        rw [Finset.sum_map] at hsum
        exact (hw.2 T hT).trans hsum
    have htotal := fractionalZeroForcingNumber_le_cover_cost (graph G) hcover
    rw [sum_vertices] at htotal
    change fractionalZeroForcing (graph G) ≤ 0 + ((∑ v, w v) + (1 + 0)) at htotal
    rw [hcost] at htotal
    simpa only [zero_add, add_zero] using htotal
  · apply le_fractionalZeroForcingNumber
    intro w hw
    have hcover : FeasibleWeight G (fun v => w (old v)) := by
      refine ⟨fun v => hw.1 (old v), ?_⟩
      intro F hF
      simpa only [Finset.sum_map] using hw.2 _ (map_old_isFort G h hF)
    have hold := fractionalZeroForcingNumber_le_cover_cost G hcover
    have hleaf := hw.2 _ (leafPair_isFort G)
    have hne : (leaf false : Vertex V) ∉ ({leaf true} : Finset (Vertex V)) := by simp [leaf]
    rw [leafPair, Finset.sum_insert hne, Finset.sum_singleton] at hleaf
    rw [sum_vertices]
    linarith [hw.1 none]

end D5.S3.Combinatorics.Graph.Forts.ApexTwoLeaves
