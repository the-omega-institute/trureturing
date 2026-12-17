/- GID: D5/S3/Combinatorics/Graph/Conductance/LowerInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Conductance/LowerInterval
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Conductance/LowerInterval.classify_no_goodLowerCut_of_order_le_six; instance=D5/S3/Combinatorics/Graph/Conductance/LowerInterval.checkBlock_four_one_zero
   digest: Minimum rational conductance with positive degrees avoids (2/3, 5/7). -/

import D5.S3.Combinatorics.Graph.Conductance.LowerCertificate
import D5.S3.Combinatorics.Graph.Conductance.LowerStructure
import Mathlib.Data.List.Sublists

/-! Leaf removal and the exceptional cores for the lower conductance interval. -/

namespace ConductanceLower

open Finset SimpleGraph ConductanceUpper
open scoped Sym2

section SmallCore

private def LowerCoreException {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Fintype.card V = 3 ∧ G = ⊤) ∨ (Fintype.card V = 5 ∧ 9 ≤ G.edgeFinset.card)

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

private theorem goodLowerCut_map (e : G ≃g H) {S : Finset V} (hS : GoodLowerCut G S) :
    GoodLowerCut H (S.map e.toEquiv.toEmbedding) := by
  let f := e.toEquiv.toEmbedding
  have hcompl : (S.map f)ᶜ = Sᶜ.map f := by
    ext w
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    simp [f]
  have hvol (T : Finset V) : volume H (T.map f) = volume G T := by
    simp [volume, f, e.degree_eq]
  have hcross : crossing H (S.map f) = crossing G S := by
    unfold crossing
    rw [hcompl, ← prodMap_map_product, filter_map, card_map]
    congr 1
    ext ⟨a, b⟩
    simp [f, Function.comp_def, e.map_adj_iff]
  change GoodLowerCut H (S.map f)
  unfold GoodLowerCut
  rw [hcompl, hcross, hvol, hvol]
  exact ⟨hS.1.map, hS.2.1.map, hS.2.2⟩

private def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n) ×ˢ List.finRange n).filter fun p => p.1 < p.2

private theorem orderedPairs_nodup (n : ℕ) : (orderedPairs n).Nodup :=
  (List.nodup_finRange n).product (List.nodup_finRange n) |>.filter _

private def missingGraph {n : ℕ} (missing : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (min x y, max x y) ∉ missing
  symm := ⟨by intro x y h; simpa only [ne_comm, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n : ℕ} (missing : List (Fin n × Fin n)) :
    DecidableRel (missingGraph missing).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (min x y, max x y) ∉ missing))

private def adjacency {n : ℕ} (missing : List (Fin n × Fin n)) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ (min x y, max x y) ∉ missing)

private def degreeCount {n : ℕ} (missing : List (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (List.finRange n).countP (adjacency missing x)

private def cutCheck {n : ℕ} (missing : List (Fin n × Fin n)) (side : List (Fin n)) : Bool :=
  let outside := (List.finRange n).filter fun x => !side.contains x
  let vol := fun vertices : List (Fin n) => (vertices.map (degreeCount missing)).sum
  let cross := (side ×ˢ outside).countP fun p => adjacency missing p.1 p.2
  decide (3 * cross ≤ 2 * min (vol side) (vol outside))

/-- It suffices to search sides of size two or three. -/
private def checkMissing (n : ℕ) (missing : List (Fin n × Fin n)) : Bool :=
  let vertices := List.finRange n
  let sides := vertices.sublistsLen 2 ++ (if n = 6 then vertices.sublistsLen 3 else [])
  !vertices.all (fun x => decide (2 ≤ degreeCount missing x)) ||
    sides.any (cutCheck missing)

private def missingLists (n k : ℕ) : List (List (Fin n × Fin n)) :=
  (orderedPairs n).sublistsLen k

private def checkBlock (n k block : ℕ) : Bool :=
  (((missingLists n k).drop (32 * block)).take 32).all (checkMissing n)

private theorem checkMissing_of_blocks {n k} {missing : List (Fin n × Fin n)}
    (hmem : missing ∈ missingLists n k)
    (hblock : ∀ block, 32 * block < (missingLists n k).length → checkBlock n k block = true) :
    checkMissing n missing = true := by
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
  let j := i / 32
  let r := i % 32
  have hj : 32 * j < (missingLists n k).length := by dsimp [j]; omega
  have hr : r < (((missingLists n k).drop (32 * j)).take 32).length := by
    simp only [List.length_take, List.length_drop]
    dsimp [r, j]
    omega
  apply List.all_eq_true.mp (hblock j hj)
  refine List.mem_iff_getElem.mpr ⟨r, hr, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  have he : 32 * j + r = i := by dsimp [j, r]; omega
  simpa only [he] using hval

private theorem degreeCount_eq {n : ℕ} (missing : List (Fin n × Fin n)) (x : Fin n) :
    degreeCount missing x = (missingGraph missing).degree x := by
  change (List.finRange n).countP (fun y => decide ((missingGraph missing).Adj x y)) = _
  rw [← List.Nodup.card_eq_countP (P := (missingGraph missing).Adj x) (List.nodup_finRange n)]
  congr 1
  ext y
  simp

private theorem cutCheck_sound {n : ℕ} (missing : List (Fin n × Fin n))
    {side : List (Fin n)} (hsub : side.Sublist (List.finRange n))
    (hne : 0 < side.length) (hlt : side.length < n) (h : cutCheck missing side = true) :
    GoodLowerCut (missingGraph missing) side.toFinset := by
  let outside := (List.finRange n).filter fun x => !side.contains x
  have hside := (List.nodup_finRange n).sublist hsub
  have hout : outside.Nodup := (List.nodup_finRange n).filter _
  have heq : outside.toFinset = side.toFinsetᶜ := by
    ext x
    simp [outside]
  have hvol (l : List (Fin n)) (hl : l.Nodup) :
      (l.map (degreeCount missing)).sum = volume (missingGraph missing) l.toFinset := by
    simp only [volume]
    rw [show degreeCount missing = (fun x => (missingGraph missing).degree x) from
      funext (degreeCount_eq missing)]
    have hval := Multiset.dedup_eq_self.mpr (show (l : Multiset (Fin n)).Nodup from hl)
    change ((l : Multiset (Fin n)).map (fun x => (missingGraph missing).degree x)).sum =
      (l.toFinset.val.map (fun x => (missingGraph missing).degree x)).sum
    rw [List.toFinset, Multiset.toFinset_val, hval]
  have hcross : ((side ×ˢ outside).countP fun p => adjacency missing p.1 p.2) =
      crossing (missingGraph missing) side.toFinset := by
    change ((side ×ˢ outside).countP fun p =>
      decide ((missingGraph missing).Adj p.1 p.2)) = _
    rw [← List.Nodup.card_eq_countP (P := fun p : Fin n × Fin n =>
      (missingGraph missing).Adj p.1 p.2) (hside.product hout)]
    congr 1
    ext ⟨a, b⟩
    simp [← heq, List.mem_product]
  have hc : side.toFinset.card = side.length := List.toFinset_card_of_nodup hside
  refine ⟨card_pos.mp (by omega), card_pos.mp ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, hc]
    omega
  · have hh := of_decide_eq_true h
    change 3 * ((side ×ˢ outside).countP fun p => adjacency missing p.1 p.2) ≤
      2 * min ((side.map (degreeCount missing)).sum) ((outside.map (degreeCount missing)).sum) at hh
    rwa [hcross, hvol side hside, hvol outside hout, heq] at hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the block containing all six single-edge deletions at order four.
private theorem checkBlock_four_one_zero : checkBlock 4 1 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Check bounded lists of missing edges in blocks of 32 to limit kernel memory.
private theorem check_small (n k block : ℕ)
    (h : (n = 4 ∧ k ≤ 1) ∨ (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k ≤ 4))
    (hblock : 32 * block < (missingLists n k).length) :
    checkBlock n k block = true := by
  rcases h with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hk⟩
  · interval_cases k
    · have hlen : (missingLists 4 0).length = 1 := by decide
      rw [hlen] at hblock
      have hb : block = 0 := by omega
      subst block
      decide +kernel
    · have hlen : (missingLists 4 1).length = 6 := by decide
      rw [hlen] at hblock
      have hb : block = 0 := by omega
      subst block
      exact checkBlock_four_one_zero
  · have hlen : (missingLists 5 2).length = 45 := by decide
    rw [hlen] at hblock
    have hb : block < 2 := by omega
    interval_cases block <;> decide +kernel
  · interval_cases k
    · have hlen : (missingLists 6 0).length = 1 := by decide
      rw [hlen] at hblock
      have hb : block = 0 := by omega
      subst block
      decide +kernel
    · have hlen : (missingLists 6 1).length = 15 := by decide
      rw [hlen] at hblock
      have hb : block = 0 := by omega
      subst block
      decide +kernel
    · have hlen : (missingLists 6 2).length = 105 := by decide
      rw [hlen] at hblock
      have hb : block < 4 := by omega
      interval_cases block <;> decide +kernel
    · have hlen : (missingLists 6 3).length = 455 := by decide
      rw [hlen] at hblock
      have hb : block < 15 := by omega
      interval_cases block <;> decide +kernel
    · have hlen : (missingLists 6 4).length = 1365 := by decide
      rw [hlen] at hblock
      have hb : block < 43 := by omega
      interval_cases block <;> decide +kernel

private theorem cut_of_check {n k : ℕ} (hn : 4 ≤ n)
    (hcheck : ∀ block, 32 * block < (missingLists n k).length → checkBlock n k block = true)
    (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hdeg : ∀ v, 2 ≤ K.degree v) (hm : k = n.choose 2 - K.edgeFinset.card) :
    ∃ S, GoodLowerCut K S := by
  let missing := (orderedPairs n).filter fun p => ¬ K.Adj p.1 p.2
  have hmem (p : Fin n × Fin n) :
      p ∈ missing ↔ p.1 < p.2 ∧ ¬ K.Adj p.1 p.2 := by
    rcases p with ⟨x, y⟩
    simp [missing, orderedPairs, and_comm]
  have hK : missingGraph missing = K := by
    ext x y
    change (x ≠ y ∧ (min x y, max x y) ∉ missing) ↔ K.Adj x y
    rw [hmem]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simp [min_eq_left hxy.le, max_eq_right hxy.le, hxy, hxy.ne]
    · simp
    · simp [min_eq_right hyx.le, max_eq_left hyx.le, hyx, hyx.ne.symm, K.adj_comm]
  let e : missingGraph missing ≃g K :=
    { Equiv.refl (Fin n) with
      map_rel_iff' := fun {x y} => by rw [hK]; rfl }
  have hcard : missing.toFinset.card =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset \ K.edgeFinset).card := by
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · intro p hp
      have h := (hmem p).1 (List.mem_toFinset.mp hp)
      simp [h.1.ne, h.2]
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
      have hp' := ((hmem (a, b)).1 (List.mem_toFinset.mp hp)).1
      have hq' := ((hmem (c, d)).1 (List.mem_toFinset.mp hq)).1
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (lt_asymm hp' hq').elim
    · intro e
      induction e using Sym2.ind with
      | h x y =>
        intro he
        have he' : x ≠ y ∧ ¬ K.Adj x y := by simpa using he
        rcases lt_or_gt_of_ne he'.1 with hxy | hyx
        · exact ⟨(x, y), List.mem_toFinset.mpr ((hmem _).2 ⟨hxy, he'.2⟩), rfl⟩
        · exact ⟨(y, x), List.mem_toFinset.mpr ((hmem _).2
            ⟨hyx, fun h => he'.2 h.symm⟩), Sym2.eq_swap⟩
  have hnodup : missing.Nodup := (orderedPairs_nodup n).filter _
  rw [List.toFinset_card_of_nodup hnodup, card_sdiff_of_subset (edgeFinset_mono le_top),
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, ← hm] at hcard
  have hlisted : missing ∈ (orderedPairs n).sublistsLen k :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hcard⟩
  have h := checkMissing_of_blocks hlisted hcheck
  dsimp only [checkMissing] at h
  have hall : (List.finRange n).all (fun x => decide (2 ≤ degreeCount missing x)) = true := by
    apply List.all_eq_true.mpr
    intro x _
    apply decide_eq_true
    rw [degreeCount_eq, ← e.degree_eq x]
    exact hdeg x
  rw [hall, Bool.not_true, Bool.false_or] at h
  obtain ⟨side, hs, hv⟩ := List.any_eq_true.mp h
  have hcases : side ∈ (List.finRange n).sublistsLen 2 ∨
      side ∈ (List.finRange n).sublistsLen 3 := by
    by_cases hn6 : n = 6
    · simpa [hn6] using hs
    · exact Or.inl (by simpa [hn6] using hs)
  have hsub : side.Sublist (List.finRange n) :=
    hcases.elim (fun h => (List.mem_sublistsLen.mp h).1) (fun h => (List.mem_sublistsLen.mp h).1)
  have hsize : side.length = 2 ∨ side.length = 3 :=
    hcases.imp List.length_of_sublistsLen List.length_of_sublistsLen
  exact ⟨_, goodLowerCut_map e (cutCheck_sound missing hsub (by omega) (by omega) hv)⟩

/-- The minimum-degree-two exceptions at orders two through six. -/
private theorem classify_no_goodLowerCut_of_order_le_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (htwo : 2 ≤ Fintype.card V) (hsix : Fintype.card V ≤ 6)
    (hdeg : ∀ x, 2 ≤ G.degree x) (hbad : ¬ ∃ S, GoodLowerCut G S) :
    LowerCoreException G := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := G.degree_lt_card_verts v
  have hdv := hdeg v
  by_cases hthree : Fintype.card V = 3
  · left
    refine ⟨hthree, SimpleGraph.ext ?_⟩
    funext x y
    have hx := G.degree_lt_card_verts x
    have hd := hdeg x
    change G.Adj x y = (x ≠ y)
    exact propext ⟨fun h => h.ne, fun h => (G.degree_eq_card_sub_one x).mp (by omega) h⟩
  by_cases hfive : Fintype.card V = 5 ∧ 9 ≤ G.edgeFinset.card
  · exact Or.inr hfive
  exfalso
  have hdensity := twice_edges_ge_half_volume_density G hbad hdeg
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  let n := Fintype.card V
  let k := n.choose 2 - G.edgeFinset.card
  have hcases : (n = 4 ∧ k ≤ 1) ∨ (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k ≤ 4) := by
    have hn : n = 4 ∨ n = 5 ∨ n = 6 := by dsimp [n]; omega
    rcases hn with hn | hn | hn
    · left
      refine ⟨hn, ?_⟩
      have he : (Fintype.card V).choose 2 = 6 := by change n.choose 2 = _; rw [hn]; decide
      change (Fintype.card V).choose 2 - _ ≤ _
      change Fintype.card V = 4 at hn
      omega
    · right; left
      refine ⟨hn, ?_⟩
      have he : (Fintype.card V).choose 2 = 10 := by change n.choose 2 = _; rw [hn]; decide
      change (Fintype.card V).choose 2 - _ = _
      change Fintype.card V = 5 at hn
      omega
    · right; right
      refine ⟨hn, ?_⟩
      have he : (Fintype.card V).choose 2 = 15 := by change n.choose 2 = _; rw [hn]; decide
      change (Fintype.card V).choose 2 - _ ≤ _
      change Fintype.card V = 6 at hn
      omega
  let e : G ≃g G.map (Fintype.equivFin V) := SimpleGraph.Iso.map (Fintype.equivFin V) G
  have hd (v : Fin n) : 2 ≤ (G.map (Fintype.equivFin V)).degree v := by
    simpa using hdeg (e.symm v)
  have he : (G.map (Fintype.equivFin V)).edgeFinset.card = G.edgeFinset.card := by
    exact e.symm.card_edgeFinset_eq
  have hn : 4 ≤ n := by dsimp [n]; omega
  obtain ⟨S, hS⟩ := cut_of_check hn (fun block => check_small n k block hcases)
    (G.map (Fintype.equivFin V)) hd (by rw [he])
  exact hbad ⟨_, goodLowerCut_map e.symm hS⟩

end SmallCore

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [adjDec : DecidableRel G.Adj]

private theorem cut_lift_of_degree_eq_one {a : V} (ha : G.degree a = 1) (p q : ℕ)
    (hcut : ∃ S : Finset (Without a), S.Nonempty ∧ Sᶜ.Nonempty ∧
      p * crossing (G.induce ({a}ᶜ : Set V)) S ≤
        q * min (volume (G.induce ({a}ᶜ : Set V)) S)
          (volume (G.induce ({a}ᶜ : Set V)) Sᶜ)) :
    ∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧
      p * crossing G T ≤ q * min (volume G T) (volume G Tᶜ) := by
  classical
  obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  let e : Without a ↪ V := Function.Embedding.subtype (· ∈ ({a}ᶜ : Set V))
  obtain ⟨S, hs, hsc, hcut, hb⟩ :
      ∃ S : Finset (Without a), S.Nonempty ∧ Sᶜ.Nonempty ∧
        p * crossing H S ≤ q * min (volume H S) (volume H Sᶜ) ∧ b' ∉ S := by
    obtain ⟨S, hs, hsc, hcut⟩ := hcut
    by_cases hb : b' ∈ S
    · refine ⟨Sᶜ, hsc, by simpa only [compl_compl] using hs, ?_,
        fun h => mem_compl.mp h hb⟩
      rw [crossing_compl, compl_compl, min_comm]
      exact hcut
    · exact ⟨S, hs, hsc, hcut, hb⟩
  let T := S.map e
  have hmem (x : Without a) : x.val ∈ T ↔ x ∈ S := mem_map' e
  have hleaf : a ∉ T := by
    rintro h
    obtain ⟨x, _, hxa⟩ := mem_map.mp h
    exact x.property hxa
  have hvol : volume G T = volume H S := by
    rw [volume, sum_map, volume]
    apply sum_congr rfl
    intro x hx
    have hxb : x.val ≠ b := by
      intro h
      have hxb' : x = b' := Subtype.ext h
      exact hb (hxb' ▸ hx)
    change G.degree x.val = H.degree x
    rw [degree_induce_without_leaf G hab hunique x, ite_eq_right hxb, Nat.add_zero]
  have hind : internal H S = internal G T := by
    let lift (x : ↥(S : Set (Without a))) : ↥(T : Set V) :=
      ⟨x.val.val, (hmem x.val).2 x.property⟩
    let restrict (x : ↥(T : Set V)) : ↥(S : Set (Without a)) := by
      let y : Without a := ⟨x.val, fun h => hleaf (h ▸ x.property)⟩
      exact ⟨y, (hmem y).1 x.property⟩
    let iso : H.induce (S : Set (Without a)) ≃g G.induce (T : Set V) :=
      { toFun := lift
        invFun := restrict
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact iso.card_edgeFinset_eq
  have hcross : crossing H S = crossing G T := by
    have hh := volume_eq_twice_internal_add_crossing H S
    have hg := volume_eq_twice_internal_add_crossing G T
    omega
  have hvolc : volume G Tᶜ = volume H Sᶜ + 2 := by
    have hh := volume_add_compl H S
    have hg := volume_add_compl G T
    have hedges : H.edgeFinset.card = G.edgeFinset.card - 1 := by
      rw [G.card_edgeFinset_induce_compl_singleton a, G.card_edgeFinset_deleteIncidenceSet a, ha]
    have hpos := G.degree_le_card_edgeFinset a
    omega
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hsc
  refine ⟨T, ⟨x.val, (hmem x).2 hx⟩, ⟨y.val, ?_⟩, ?_⟩
  · exact mem_compl.mpr fun hyT => (mem_compl.mp hy) ((hmem y).1 hyT)
  · rw [← hcross, hvol, hvolc]
    apply hcut.trans
    apply Nat.mul_le_mul_left
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega))

private theorem goodLowerCut_lift_of_degree_eq_one {a : V} (ha : G.degree a = 1)
    (hcut : ∃ S, GoodLowerCut (G.induce ({a}ᶜ : Set V)) S) :
    ∃ T, GoodLowerCut G T :=
  cut_lift_of_degree_eq_one G ha 3 2 hcut

/-- A cut supported on a nonempty set with a universal vertex. -/
private theorem goodLowerCut_of_universal_on {T : Finset V} {b : V} (hb : b ∈ T)
    (hadj : ∀ v ∈ T, b ≠ v → G.Adj b v) (hproper : T.card < Fintype.card V)
    (hvol : volume G T ≤ G.edgeFinset.card) (hbound : volume G T ≤ 6 * (T.card - 1)) :
    GoodLowerCut G T := by
  have hc : (G.induce (T : Set V)).Connected := by
    apply Connected.of_isUniversal (v := (⟨b, hb⟩ : ↥(T : Set V)))
    intro v hv
    exact hadj v.val v.property (fun h => hv (Subtype.ext h))
  have hinternal := internal_add_one_ge_card G hc
  have hcomp : Tᶜ.Nonempty := card_pos.mp (by rw [Finset.card_compl]; omega)
  exact (goodLowerCut_iff_of_volume_le G hvol).2 ⟨⟨b, hb⟩, hcomp, by omega⟩

/-- A leaf attached to a triangle has a lower good cut. -/
private theorem goodLowerCut_of_leaf_on_triangle {a : V} (ha : G.degree a = 1)
    (htop : G.induce ({a}ᶜ : Set V) = ⊤) (hsize : Fintype.card (Without a) = 3) :
    ∃ T, GoodLowerCut G T := by
  classical
  obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  have hcard : Fintype.card (Without a) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, Set.card_singleton]
  have hdegree : H.degree b' = 2 := by
    have hb : H.IsUniversal b' := eq_top_iff_forall_isUniversal.mp htop b'
    rw [(H.degree_eq_card_sub_one b').2 hb, hsize]
  have hdegree_b := degree_induce_without_leaf G hab hunique b'
  change G.degree b = H.degree b' + (if b = b then 1 else 0) at hdegree_b
  rw [ite_eq_left rfl] at hdegree_b
  have hedges : H.edgeFinset.card = 3 := by
    have he := congrArg (fun K : SimpleGraph (Without a) => Nat.card K.edgeSet) htop
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two, hsize, show (3 : ℕ).choose 2 = 3 by decide] using he
  have hdelete : H.edgeFinset.card = G.edgeFinset.card - 1 := by
    rw [G.card_edgeFinset_induce_compl_singleton a, G.card_edgeFinset_deleteIncidenceSet a, ha]
  have hv := volume_leaf_pair G ha hab
  have hc : ({a, b} : Finset V).card = 2 := by simp [hab.ne]
  refine ⟨{a, b}, goodLowerCut_of_universal_on G (b := b) (by simp) ?_
    (by omega) (by omega) (by omega)⟩
  intro v hvT hbv
  rcases mem_insert.mp hvT with rfl | hvT
  · exact hab.symm
  · exact (hbv (mem_singleton.mp hvT).symm).elim

/-- A leaf attached to a five-vertex core with at least nine edges has a lower good cut. -/
private theorem goodLowerCut_of_leaf_on_dense_five {a : V} (ha : G.degree a = 1)
    (hsize : Fintype.card (Without a) = 5)
    (hedges : 9 ≤ (G.induce ({a}ᶜ : Set V)).edgeFinset.card) : ∃ T, GoodLowerCut G T := by
  classical
  obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  have hcard : Fintype.card (Without a) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, Set.card_singleton]
  have hdelete : H.edgeFinset.card = G.edgeFinset.card - 1 := by
    rw [G.card_edgeFinset_induce_compl_singleton a, G.card_edgeFinset_deleteIncidenceSet a, ha]
  change 9 ≤ H.edgeFinset.card at hedges
  have hbpos : 0 < H.degree b' := by
    by_contra! hzero
    have hm := H.card_edgeFinset_induce_compl_singleton b'
    rw [H.card_edgeFinset_deleteIncidenceSet b'] at hm
    have hc := (H.induce ({b'}ᶜ : Set (Without a))).card_edgeFinset_le_card_choose_two
    have hn : Fintype.card ↑(({b'} : Set (Without a))ᶜ) = 4 := by
      rw [Fintype.card_compl_set, Set.card_singleton, hsize]
    rw [hn, show (4 : ℕ).choose 2 = 6 by decide, hm] at hc
    omega
  obtain ⟨w, hbw⟩ := (H.degree_pos_iff_exists_adj b').1 hbpos
  have hwa : w.val ≠ a := w.property
  have hwb : w.val ≠ b := fun he => hbw.ne.symm (Subtype.ext he)
  have hdegree_b := degree_induce_without_leaf G hab hunique b'
  change G.degree b = H.degree b' + (if b = b then 1 else 0) at hdegree_b
  rw [ite_eq_left rfl] at hdegree_b
  have hdegree_w := degree_induce_without_leaf G hab hunique w
  change G.degree w.val = H.degree w + (if w.val = b then 1 else 0) at hdegree_w
  rw [ite_eq_right hwb, Nat.add_zero] at hdegree_w
  have hbmax := H.degree_lt_card_verts b'
  have hwmax := H.degree_lt_card_verts w
  change H.degree b' < Fintype.card (Without a) at hbmax
  change H.degree w < Fintype.card (Without a) at hwmax
  rw [hsize] at hbmax hwmax
  let T : Finset V := {a, b, w.val}
  have haT : a ∉ ({b, w.val} : Finset V) := by simp [hab.ne, hwa.symm]
  have hbT : b ∉ ({w.val} : Finset V) := by simpa using hwb.symm
  have hc : T.card = 3 := by
    change (insert a (insert b ({w.val} : Finset V))).card = 3
    rw [card_insert_of_notMem haT, card_insert_of_notMem hbT, card_singleton]
  have hv : volume G T ≤ 10 := by
    change (∑ x ∈ insert a (insert b {w.val}), G.degree x) ≤ 10
    rw [sum_insert haT, sum_insert hbT, sum_singleton, ha]
    omega
  refine ⟨T, goodLowerCut_of_universal_on G (b := b) (by simp [T]) ?_
    (by omega) (by omega) (by omega)⟩
  intro v hvT hbv
  rcases mem_insert.mp hvT with rfl | hvT
  · exact hab.symm
  rcases mem_insert.mp hvT with rfl | hvT
  · exact (hbv rfl).elim
  · rw [mem_singleton.mp hvT]
    exact hbw

private theorem goodLowerCut_of_neighbor_degree_two {a b : V}
    (ha : G.degree a = 1) (hab : G.Adj a b) (hb : G.degree b = 2)
    (hdeg : ∀ x, 0 < G.degree x) (hcard : 4 ≤ Fintype.card V) :
    GoodLowerCut G {a, b} := by
  let T : Finset V := {a, b}
  have hT : T.card = 2 := by simp [T, hab.ne]
  have hTc : Tᶜ.card = Fintype.card V - 2 := by rw [Finset.card_compl, hT]
  have hvolc : 2 ≤ volume G Tᶜ := by
    calc
      2 ≤ Tᶜ.card := by omega
      _ = ∑ _x ∈ Tᶜ, (1 : ℕ) := by simp
      _ ≤ volume G Tᶜ := sum_le_sum fun x _ => hdeg x
  have hTcpos : 0 < Tᶜ.card := by omega
  refine ⟨⟨a, by simp⟩, card_pos.mp hTcpos, ?_⟩
  have hvol : volume G T = 3 := by
    rw [show T = {a, b} from rfl, volume_leaf_pair G ha hab, hb]
  have hcross : crossing G T = 1 := by
    rw [show T = {a, b} from rfl, crossing_leaf_pair G ha hab, hb]
  have hmin : 2 ≤ min (volume G T) (volume G Tᶜ) := le_min (by omega) hvolc
  change 3 * crossing G T ≤ 2 * min (volume G T) (volume G Tᶜ)
  omega

/-- Removal of leaves reduces classification to graphs with minimum degree at least two. -/
private theorem classify_no_goodLowerCut_of_min_degree_two
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], 2 ≤ Fintype.card W → (∀ x, 2 ≤ H.degree x) →
      (¬ ∃ S, GoodLowerCut H S) → LowerCoreException H)
    (hdeg : ∀ x, 0 < G.degree x) (htwo : 2 ≤ Fintype.card V)
    (hcut : ¬ ∃ S, GoodLowerCut G S) :
    IsStar G ∨ LowerCoreException G := by
  suffices aux : ∀ n (W : Type u) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
      [DecidableRel K.Adj], Fintype.card W = n → (∀ x, 0 < K.degree x) →
      2 ≤ Fintype.card W → (¬ ∃ S, GoodLowerCut K S) →
      IsStar K ∨ LowerCoreException K from
    aux (Fintype.card V) V G rfl hdeg htwo hcut
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ K _ hcard hdeg htwo hcut
    classical
    by_cases hsmall : Fintype.card W = 2
    · exact Or.inl (star_of_card_two K hdeg hsmall)
    by_cases hleaf : ∃ a, K.degree a = 1
    · obtain ⟨a, ha⟩ := hleaf
      obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
      let H := K.induce ({a}ᶜ : Set W)
      let b' : Without a := ⟨b, hab.ne.symm⟩
      have hcardH : Fintype.card (Without a) = Fintype.card W - 1 := by
        rw [Fintype.card_compl_set, Set.card_singleton]
      have htwoH : 2 ≤ Fintype.card (Without a) := by omega
      have hlt : Fintype.card (Without a) < n := by omega
      have : Nonempty W := ⟨a⟩
      have : Nontrivial (Without a) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hconnH : H.Connected :=
        (connected_of_no_goodLowerCut K hcut).induce_compl_singleton_of_degree_eq_one ha
      have hdegH (x : Without a) : 0 < H.degree x :=
        hconnH.preconnected.degree_pos_of_nontrivial x
      have hcutH : ¬ ∃ S, GoodLowerCut H S :=
        fun h => hcut (goodLowerCut_lift_of_degree_eq_one K ha h)
      rcases ih _ hlt _ H rfl hdegH htwoH hcutH with hstarH | htriangle | hfive
      · obtain ⟨c, hc⟩ := hstarH
        by_cases hbc : b = c.val
        · exact Or.inl (star_of_induced_star_at_neighbor K hab hunique c hc hbc)
        · have hb'c : b' ≠ c := fun h => hbc (congrArg Subtype.val h)
          by_cases hthree : Fintype.card W = 3
          · have hall (x : Without a) : x = b' ∨ x = c := by
              have hpair : ({b', c} : Finset (Without a)).card = Fintype.card (Without a) :=
                (card_pair_eq_two_iff.mpr hb'c).trans (by omega)
              have hx : x ∈ ({b', c} : Finset (Without a)) := by
                rw [Finset.eq_univ_of_card _ hpair]
                exact mem_univ _
              simpa using hx
            refine Or.inl (star_of_induced_star_at_neighbor K hab hunique b' ?_ rfl)
            intro x y
            rw [hc]
            rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
              simp [hb'c, hb'c.symm]
          have hdegreeH : H.degree b' = 1 := by
            apply degree_eq_one_iff_existsUnique_adj.mpr
            refine ⟨c, (hc b' c).2 (Or.inr ⟨rfl, hb'c⟩), ?_⟩
            intro x hx
            exact ((hc b' x).1 hx).elim (fun h => (hb'c h.1).elim) And.left
          have hdegreeK : K.degree b = 2 := by
            have h := degree_induce_without_leaf K hab hunique b'
            change K.degree b = H.degree b' + (if b = b then 1 else 0) at h
            simpa [hdegreeH] using h
          exact (hcut ⟨{a, b},
            goodLowerCut_of_neighbor_degree_two K ha hab hdegreeK hdeg (by omega)⟩).elim
      · exact (hcut (goodLowerCut_of_leaf_on_triangle K ha htriangle.2 htriangle.1)).elim
      · exact (hcut (goodLowerCut_of_leaf_on_dense_five K ha hfive.1 hfive.2)).elim
    · exact Or.inr (hcore K htwo (fun x => by
        have hx := hdeg x
        have hne : K.degree x ≠ 1 := fun h => hleaf ⟨x, h⟩
        omega) hcut)

omit [Fintype V] [DecidableEq V] in
private theorem internal_le_choose_two (S : Finset V) :
    internal G S ≤ S.card.choose 2 := by
  have h := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
  have hcard : Fintype.card ↑(S : Set V) = S.card :=
    (Fintype.card_congr (Equiv.refl (↑(S : Set V)))).trans (Fintype.card_coe S)
  simpa only [internal, hcard] using h

omit [Fintype V] in
private theorem internal_pair_eq {x y : V} (hxy : x ≠ y) :
    internal G {x, y} = if G.Adj x y then 1 else 0 := by
  let S : Finset V := {x, y}
  have hcard : S.card = 2 := by simp [S, hxy]
  have hle := internal_le_choose_two G S
  rw [hcard, show (2 : ℕ).choose 2 = 1 by decide] at hle
  change internal G S = _
  by_cases h : G.Adj x y
  · rw [ite_eq_left h]
    let x' : ↥(S : Set V) := ⟨x, by simp [S]⟩
    let y' : ↥(S : Set V) := ⟨y, by simp [S]⟩
    have hedge : s(x', y') ∈ (G.induce (S : Set V)).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact h
    have hpos : 0 < internal G S := card_pos.mpr ⟨_, hedge⟩
    omega
  · rw [ite_eq_right h]
    have hb : G.induce (S : Set V) = ⊥ := by
      apply eq_bot_iff_forall_not_adj.mpr
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have ha' : a = x ∨ a = y := by simpa [S] using ha
      have hb' : b = x ∨ b = y := by simpa [S] using hb
      have hadj : G.Adj a b := hab
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact hadj.ne rfl
      · exact h hadj
      · exact h hadj.symm
      · exact hadj.ne rfl
    simp [internal, hb]

omit [DecidableEq V] in
/-- Nine edges at order five specify the unique missing pair and the two degrees. -/
private theorem five_nine_structure (hn : Fintype.card V = 5) (hm : G.edgeFinset.card = 9) :
    ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧
      ∀ z, z ≠ x → z ≠ y → G.IsUniversal z ∧ G.degree z = 4 := by
  classical
  let M := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  have hM : M.card = 1 := by
    dsimp only [M]
    rw [card_sdiff_of_subset (edgeFinset_mono (show G ≤ ⊤ from le_top)),
      card_edgeFinset_top_eq_card_choose_two, hn, hm]
    decide
  have hG : G ≠ ⊤ := by
    intro h
    have he := congrArg (fun K : SimpleGraph V => Nat.card K.edgeSet) h
    simp only [Nat.card_eq_fintype_card, card_edgeSet, hm,
      card_edgeFinset_top_eq_card_choose_two, hn] at he
    rw [show (5 : ℕ).choose 2 = 10 by decide] at he
    omega
  obtain ⟨x, y, hxy, hmiss⟩ := ne_top_iff_exists_not_adj.mp hG
  have hmem {a b : V} (hne : a ≠ b) (h : ¬ G.Adj a b) : s(a, b) ∈ M := by
    apply mem_sdiff.mpr
    simp only [mem_edgeFinset, mem_edgeSet, top_adj]
    exact ⟨hne, h⟩
  have huniq {a b : V} (hne : a ≠ b) (h : ¬ G.Adj a b) :
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) :=
    Sym2.eq_iff.mp (card_le_one.mp hM.le _ (hmem hne h) _ (hmem hxy hmiss))
  have hdegree (a b : V) (hne : a ≠ b) (hnot : ¬ G.Adj a b)
      (hother : ∀ z, z ≠ a → z ≠ b → G.Adj a z) : G.degree a = 3 := by
    have heq : G.neighborFinset a = (univ.erase a).erase b := by
      ext z
      simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun h => ⟨fun he => hnot (he ▸ h), h.ne.symm⟩, fun h => hother z h.2 h.1⟩
    rw [← card_neighborFinset_eq_degree, heq, card_erase_of_mem (by simp [hne.symm]),
      card_erase_of_mem (mem_univ a), card_univ, hn]
  refine ⟨x, y, hxy, hmiss, hdegree x y hxy hmiss ?_,
    hdegree y x hxy.symm (fun h => hmiss h.symm) ?_, ?_⟩
  · intro z hzx hzy
    by_contra h
    exact (huniq hzx.symm h).elim (fun he => hzy he.2) (fun he => hxy he.1)
  · intro z hzy hzx
    by_contra h
    exact (huniq hzy.symm h).elim (fun he => hxy he.1.symm) (fun he => hzx he.2)
  · intro z hzx hzy
    have hu : G.IsUniversal z := by
      intro w hzw
      by_contra h
      exact (huniq hzw h).elim (fun he => hzx he.1) (fun he => hzy he.1)
    exact ⟨hu, by rw [(G.degree_eq_card_sub_one z).2 hu, hn]⟩

/-- The five-vertex graph with one missing edge has minimum conductance exactly 5/7. -/
private theorem exists_min_rationalConductance_five_nine
    (hn : Fintype.card V = 5) (hm : G.edgeFinset.card = 9) :
    ∃ S, NontrivialSplit S ∧ rationalConductance G S = 5 / 7 ∧
      ∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T := by
  classical
  obtain ⟨x, y, hxy, hmiss, hxdeg, hydeg, hother⟩ := five_nine_structure G hn hm
  have hminDeg (v : V) : 3 ≤ G.degree v := by
    by_cases hvx : v = x
    · rw [hvx, hxdeg]
    by_cases hvy : v = y
    · rw [hvy, hydeg]
    rw [(hother v hvx hvy).2]
    decide
  have hpair (a b : V) (hab : G.Adj a b) : 7 ≤ G.degree a + G.degree b := by
    have ha := hminDeg a
    have hb := hminDeg b
    by_cases hax : a = x
    · subst a
      have hb' := (hother b hab.ne.symm (fun h => hmiss (h ▸ hab))).2
      omega
    by_cases hay : a = y
    · subst a
      have hb' := (hother b (fun h => hmiss (h ▸ hab.symm)) hab.ne.symm).2
      omega
    have := (hother a hax hay).2
    omega
  have hsmall (T : Finset V) (hT : T.card ≤ 2) :
      5 * volume G T ≤ 7 * crossing G T := by
    have hpartition := volume_eq_twice_internal_add_crossing G T
    by_cases hf : T.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hf
      rw [internal_pair_eq G hab] at hpartition
      by_cases h : G.Adj a b
      · rw [ite_eq_left h] at hpartition
        have hv : volume G {a, b} = G.degree a + G.degree b := by simp [volume, hab]
        have hd := hpair a b h
        omega
      · rw [ite_eq_right h] at hpartition
        omega
    · have hi := internal_le_choose_two G T
      have hf' : T.card = 0 ∨ T.card = 1 := by omega
      rcases hf' with he | he <;> rw [he] at hi <;> norm_num at hi <;> omega
  have hpos (T : Finset V) (hT : T.Nonempty) : 0 < volume G T := by
    obtain ⟨a, ha⟩ := hT
    exact sum_pos' (fun v _ => Nat.zero_le (G.degree v)) ⟨a, ha, by have := hminDeg a; omega⟩
  have hlower (T : Finset V) (hT : NontrivialSplit T) :
      (5 : ℚ) / 7 ≤ rationalConductance G T := by
    have hTcard := card_compl T
    have hnat : 5 * min (volume G T) (volume G Tᶜ) ≤ 7 * crossing G T := by
      by_cases hleft : T.card ≤ 2
      · exact (Nat.mul_le_mul_left 5 (min_le_left _ _)).trans (hsmall T hleft)
      · have hright := hsmall Tᶜ (by omega)
        rw [crossing_compl] at hright
        exact (Nat.mul_le_mul_left 5 (min_le_right _ _)).trans hright
    have hden : 0 < (min (volume G T) (volume G Tᶜ) : ℚ) := by
      exact_mod_cast lt_min (hpos T hT.1) (hpos Tᶜ hT.2)
    rw [rationalConductance, le_div_iff₀ hden, div_mul_eq_mul_div,
      div_le_iff₀ (by decide : (0 : ℚ) < 7)]
    rw [mul_comm _ (7 : ℚ)]
    exact_mod_cast hnat
  obtain ⟨z, hz⟩ : ({x, y} : Finset V)ᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl, hn, show ({x, y} : Finset V).card = 2 by simp [hxy]]
    decide
  have hzx : z ≠ x := by exact fun h => (mem_compl.mp hz) (by simp [h])
  have hzy : z ≠ y := by exact fun h => (mem_compl.mp hz) (by simp [h])
  obtain ⟨hzu, hzdeg⟩ := hother z hzx hzy
  let S : Finset V := {x, z}
  have hS : S.card = 2 := by simp [S, hzx.symm]
  have hSc : Sᶜ.card = 3 := by rw [card_compl, hn, hS]
  have hv : volume G S = 7 := by simp [S, volume, hzx.symm, hxdeg, hzdeg]
  have hi : internal G S = 1 := by
    rw [show S = {x, z} by rfl, internal_pair_eq G hzx.symm, ite_eq_left (hzu hzx).symm]
  have htotal := volume_add_compl G S
  have hcrossing := volume_eq_twice_internal_add_crossing G S
  have hvalue : rationalConductance G S = 5 / 7 := by
    have hc : crossing G S = 5 := by omega
    have hmin : min (volume G S) (volume G Sᶜ) = 7 := by omega
    rw [rationalConductance, hc, ← Nat.cast_min, hmin]
    norm_num
  exact ⟨S, ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩,
    hvalue, fun T hT => hvalue ▸ hlower T hT⟩

private theorem no_lower_gap_of_complete {S : Finset V} (hS : NontrivialSplit S)
    (hmin : ∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T)
    (hG : G = ⊤) (hsize : Fintype.card V = 3 ∨ Fintype.card V = 5) :
    ¬ rationalConductance G S < 5 / 7 := by
  intro hhi
  subst G
  have hdec : (‹DecidableRel (⊤ : SimpleGraph V).Adj›) = SimpleGraph.Top.adjDecidable V :=
    Subsingleton.elim _ _
  have hhiTop :
      @rationalConductance V _ _ (⊤ : SimpleGraph V) (SimpleGraph.Top.adjDecidable V) S <
        5 / 7 :=
    (congrArg (fun dec => @rationalConductance V _ _ (⊤ : SimpleGraph V) dec S) hdec) ▸ hhi
  rcases hsize with hn | hn
  · rw [rationalConductance_K3 hn hS] at hhiTop
    norm_num at hhiTop
  · obtain ⟨T, _, _, hvalue, hminT⟩ := exists_min_rationalConductance_K5 hn
    have hbound := hminT S hS
    rw [hvalue] at hbound
    linarith

/-- At order at least seven, weighted rounding or the certificate gives a lower good cut. -/
private theorem exists_goodLowerCut_of_order_ge_seven
    (hdeg : ∀ v, 2 ≤ G.degree v) (hcard : 7 ≤ Fintype.card V)
    (hcut : ¬ ∃ S, GoodLowerCut G S) : ∃ S, GoodLowerCut G S := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hround : 4 * (G.maxDegree : ℚ) + 3 * ((G.cliqueNum : ℚ) - 1) ≤
      2 * (G.edgeFinset.card : ℚ)
  · exact exists_goodLowerCut_of_bound G (fun v => by have := hdeg v; omega) hround
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨C, hC, hCcard⟩ := G.exists_isNClique_cliqueNum
    have hclique : 0 < G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
    have hCne : C.Nonempty := card_pos.mp (hCcard ▸ hclique)
    have hdensity := twice_edges_ge_half_volume_density G hcut hdeg
    have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
    have hden : 6 * Fintype.card V ≤ 2 * G.edgeFinset.card + 14 := by omega
    have hviolation : 2 * G.edgeFinset.card < 4 * G.degree v + 3 * (C.card - 1) := by
      rw [← hv, hCcard]
      have hlt := lt_of_not_ge hround
      have hcast : ((G.cliqueNum - 1 : ℕ) : ℚ) = (G.cliqueNum : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ G.cliqueNum), Nat.cast_one]
      rw [← hcast] at hlt
      exact_mod_cast hlt
    exact graph_cut_of_rounding_violation G v (fun w => hv ▸ G.degree_le_maxDegree w)
      C hC hCne hcard hdeg hden hviolation

/-- The lower-interval endpoint follows from the core classification through order six. -/
private theorem no_attained_rational_min_in_lower_gap_of_small_core
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], 2 ≤ Fintype.card W → Fintype.card W ≤ 6 →
      (∀ x, 2 ≤ H.degree x) → (¬ ∃ S, GoodLowerCut H S) → LowerCoreException H)
    (hdeg : ∀ v, 0 < G.degree v) (hcard : 2 ≤ Fintype.card V) :
    ¬ ∃ S, NontrivialSplit S ∧
      (∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T) ∧
      2 / 3 < rationalConductance G S ∧ rationalConductance G S < 5 / 7 := by
  rintro ⟨S, hS, hmin, hlo, hhi⟩
  have hcut : ¬ ∃ T, GoodLowerCut G T := by
    rintro ⟨T, hT⟩
    exact (not_lt_of_ge ((hmin T ⟨hT.1, hT.2.1⟩).trans
      (rationalConductance_le_two_thirds G hdeg hT))) hlo
  have hcore' {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (hn : 2 ≤ Fintype.card W) (hd : ∀ x, 2 ≤ H.degree x)
      (hbad : ¬ ∃ S, GoodLowerCut H S) : LowerCoreException H := by
    by_cases hlarge : 7 ≤ Fintype.card W
    · exact (hbad (exists_goodLowerCut_of_order_ge_seven H hd hlarge hbad)).elim
    · exact hcore H hn (by omega) hd hbad
  rcases classify_no_goodLowerCut_of_min_degree_two G (fun H => hcore' H) hdeg hcard hcut with
    hstar | ⟨hn, htop⟩ | ⟨hn, hm⟩
  · rw [rationalConductance_star G hstar hS] at hhi
    norm_num at hhi
  · exact no_lower_gap_of_complete G hS hmin htop (.inl hn) hhi
  · by_cases h9 : G.edgeFinset.card = 9
    · obtain ⟨T, _, hvalue, hminT⟩ := exists_min_rationalConductance_five_nine G hn h9
      have hbound := hminT S hS
      rw [hvalue] at hbound
      exact (not_lt_of_ge hbound) hhi
    · have htopCard : (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
        rw [card_edgeFinset_top_eq_card_choose_two, hn]
        decide
      have hle := card_le_card (edgeFinset_mono (show G ≤ ⊤ from le_top))
      have htop : G = ⊤ := edgeFinset_inj.mp
        (eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega))
      exact no_lower_gap_of_complete G hS hmin htop (.inr hn) hhi

/-- No attained rational conductance minimum lies strictly between `2/3` and `5/7`.
The minimum is taken over nontrivial vertex splits, under positive degrees and at
least two vertices. -/
theorem no_attained_rational_min_in_open_gap
    (hdeg : ∀ v, 0 < G.degree v) (hcard : 2 ≤ Fintype.card V) :
    ¬ ∃ S, NontrivialSplit S ∧
      (∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T) ∧
      2 / 3 < rationalConductance G S ∧ rationalConductance G S < 5 / 7 := by
  exact no_attained_rational_min_in_lower_gap_of_small_core G
    (fun H => classify_no_goodLowerCut_of_order_le_six H) hdeg hcard

end ConductanceLower
