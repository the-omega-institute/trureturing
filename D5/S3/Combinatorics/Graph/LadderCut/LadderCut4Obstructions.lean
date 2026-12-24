/- GID: D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Obstructions
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/LadderCut4Obstructions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Blocked insertions into disconnected four-sets on circular and Möbius ladders. -/

import D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
import D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card

/-!
# Blocked insertions on ladders

A blocked insertion in a triangle-free graph of degree at most three at the
inserted vertex comes from a three-vertex path and an isolate. In the ladder
vertex order, only the first vertex can be a smaller blocked insertion. The
two squares containing the first rung determine its two forbidden targets.
-/

set_option autoImplicit false

namespace LadderBlockedFour

open HexFour (HasCut connected_of_root disconnected_of_hasCut induced_reachable_of_adj)

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Restricting to nonempty sets accounts for Mathlib's convention for
connectivity of the empty graph. -/
theorem hasCut_iff_induce_disconnected {T : Finset V} (hT : T.Nonempty) :
    HasCut G T ↔ ¬ (G.induce (↑T : Set V)).Connected := by
  classical
  let H := G.induce (↑T : Set V)
  refine ⟨disconnected_of_hasCut G, ?_⟩
  · intro hDisconnected
    obtain ⟨a, ha⟩ := hT
    let a' : (↑T : Set V) := ⟨a, ha⟩
    have hMissing : ¬ (∀ v, H.Reachable a' v) := fun h =>
      hDisconnected (connected_of_root a' h)
    obtain ⟨b, hb⟩ := not_forall.mp hMissing
    let A : Finset V := T.filter fun v => ∃ hv : v ∈ T, H.Reachable a' ⟨v, hv⟩
    have hMem {v : V} (hv : v ∈ T) : v ∈ A ↔ H.Reachable a' ⟨v, hv⟩ := by
      change v ∈ T.filter (fun z => ∃ hz : z ∈ T, H.Reachable a' ⟨z, hz⟩) ↔ _
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hv, hv, h⟩⟩
    have hAT : A ⊆ T := Finset.filter_subset _ _
    have haA : a ∈ A := (hMem ha).mpr (SimpleGraph.Reachable.refl a')
    have hbA : b.val ∈ T \ A :=
      Finset.mem_sdiff.mpr ⟨b.property, fun h => hb ((hMem b.property).mp h)⟩
    refine ⟨A, hAT, ⟨a, haA⟩, ⟨b.val, hbA⟩, ?_⟩
    intro u hu v hv huv
    obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
    have hEdge : H.Adj ⟨u, hAT hu⟩ ⟨v, hvT⟩ := huv
    exact hvA ((hMem hvT).mpr (((hMem (hAT hu)).mp hu).trans hEdge.reachable))

/-- Every possible deletion after inserting `w` leaves a set with no cut. -/
def Blocked (T : Finset V) (w : V) : Prop :=
  ∀ v ∈ T, ¬ HasCut G (insert w (T.erase v))

/-- The test for a blocked insertion uses precisely the replacements in the
induced-graph formulation. -/
private theorem blocked_iff_induce_connected {T : Finset V} {w : V} :
    Blocked G T w ↔ ∀ v ∈ T, (G.induce (↑(insert w (T.erase v)) : Set V)).Connected := by
  classical
  have bridge (v : V) := hasCut_iff_induce_disconnected G
    (Finset.insert_nonempty w (T.erase v))
  constructor
  · intro h v hv
    by_contra hDisconnected
    exact h v hv ((bridge v).mpr hDisconnected)
  · intro h v hv hCut
    exact ((bridge v).mp hCut) (h v hv)

/-- The four-set is an isolate `i` and a path with center `x` and leaves
`a, b`. The inserted vertex misses `x` and sees the other three. -/
def BlockedPath (T : Finset V) (w : V) : Prop :=
  ∃ i x a b : V, T = {i, x, a, b} ∧ a ≠ b ∧
    (∀ y ∈ T, ¬ G.Adj i y) ∧ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj a b ∧
    ¬ G.Adj w x ∧ G.Adj w i ∧ G.Adj w a ∧ G.Adj w b

/-- Classify both kinds of blocked insertion in a triangle-free graph. -/
private theorem blocked_iff_all_adj_or_path {T : Finset V} {w : V} (hT : T.card = 4)
    (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected) (hw : w ∉ T)
    (hTriangleFree : G.CliqueFree 3) :
    Blocked G T w ↔ (∀ y ∈ T, G.Adj w y) ∨ BlockedPath G T w := by
  classical
  constructor
  · intro hBlocked
    by_cases hAll : ∀ y ∈ T, G.Adj w y
    · exact Or.inl hAll
    refine Or.inr ?_
    have hConnected := (blocked_iff_induce_connected G).mp hBlocked
    -- A surviving vertex has a neighbor in every replacement.
    have neighborAfterDeleting {y v : V} (hy : y ∈ T) (hyv : y ≠ v) (hv : v ∈ T) :
        G.Adj y w ∨ ∃ z ∈ T, z ≠ v ∧ G.Adj y z := by
      let U := insert w (T.erase v)
      let y' : (↑U : Set V) :=
        ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv, hy⟩)⟩
      let w' : (↑U : Set V) := ⟨w, Finset.mem_insert_self _ _⟩
      have hne : y' ≠ w' := by
        intro h
        have hyw : y = w := congrArg Subtype.val h
        exact hw (hyw ▸ hy)
      obtain ⟨z, hz⟩ := (hConnected v hv y' w').nonempty_neighborSet_left hne
      have hyz : G.Adj y z.val := hz
      rcases Finset.mem_insert.mp (show z.val ∈ U from z.property) with hzw | hzErase
      · exact Or.inl (hzw ▸ hyz)
      · obtain ⟨hzv, hzT⟩ := Finset.mem_erase.mp hzErase
        exact Or.inr ⟨z.val, hzT, hzv, hyz⟩
    obtain ⟨x, hxMissing⟩ := not_forall.mp hAll
    have hx : x ∈ T := by
      by_contra h
      exact hxMissing (fun hx => (h hx).elim)
    have hwx : ¬ G.Adj w x := fun h => hxMissing (fun _ => h)
    have hxw : ¬ G.Adj x w := fun h => hwx h.symm
    have hErase : (T.erase x).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hx, hT]
      decide)
    obtain ⟨v, hv⟩ := hErase
    obtain ⟨hvx, hvT⟩ := Finset.mem_erase.mp hv
    obtain ⟨a, ha, _, hxa⟩ := (neighborAfterDeleting hx hvx.symm hvT).resolve_left hxw
    obtain ⟨b, hb, hba, hxb⟩ := (neighborAfterDeleting hx hxa.ne ha).resolve_left hxw
    have hTriple : ({x, a, b} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, a, b, hxa.ne, hxb.ne, hba.symm, rfl⟩
    have hLt : ({x, a, b} : Finset V).card < T.card := by
      rw [hTriple, hT]
      decide
    obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card hLt
    obtain ⟨hiT, hiTriple⟩ := Finset.mem_sdiff.mp hi
    have hEq : T = {i, x, a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hiT, hx, ha, hb,
          and_self]
      · rw [Finset.card_insert_of_notMem hiTriple, hTriple, hT]
    have inTriple {y : V} (hy : y ∈ T) (hyi : y ≠ i) :
        (G.induce (↑T : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      have hCases : y = i ∨ y = x ∨ y = a ∨ y = b := by
        simpa only [hEq, Finset.mem_insert, Finset.mem_singleton] using hy
      rcases hCases.resolve_left hyi with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact induced_reachable_of_adj G hx hy hxa
      · exact induced_reachable_of_adj G hx hy hxb
    have hIsolate (y : V) (hy : y ∈ T) : ¬ G.Adj i y := by
      intro hiy
      apply hDisconnected
      refine connected_of_root ⟨x, hx⟩ ?_
      rintro ⟨z, hz⟩
      by_cases hzi : z = i
      · subst z
        exact (inTriple hy hiy.ne.symm).trans (induced_reachable_of_adj G hy hz hiy.symm)
      · exact inTriple hz hzi
    have hix : i ≠ x := fun h => hiTriple (by simp [h])
    have hwi : G.Adj w i := by
      rcases neighborAfterDeleting hiT hix hx with hiw | ⟨y, hy, _, hiy⟩
      · exact hiw.symm
      · exact (hIsolate y hy hiy).elim
    -- Deleting one leaf separates the other leaf and the center from
    -- `{i, w}` if `w` misses that remaining leaf.
    have hitsLeaf {u v : V} (hOrder : T = {i, x, u, v})
        (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (hxv : x ≠ v) : G.Adj w u := by
      by_contra hwu
      have hPairT : ({x, u} : Finset V) ⊆ T := by
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hu]
      have hxU : x ∈ insert w (T.erase v) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      have huU : u ∈ insert w (T.erase v) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
      have hPairU : ({x, u} : Finset V) ⊆ insert w (T.erase v) := by
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hxU, huU]
      apply hBlocked v hv
      refine ⟨{x, u}, hPairU, ⟨x, by simp⟩,
        ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h => hw (hPairT h)⟩⟩, ?_⟩
      intro s hs t ht
      obtain ⟨htU, htPair⟩ := Finset.mem_sdiff.mp ht
      rcases Finset.mem_insert.mp htU with rfl | htErase
      · have hsCases : s = x ∨ s = u := by simpa using hs
        rcases hsCases with rfl | rfl
        · exact fun h => hwx h.symm
        · exact fun h => hwu h.symm
      · obtain ⟨htv, htT⟩ := Finset.mem_erase.mp htErase
        have htCases : t = i ∨ t = x ∨ t = u ∨ t = v := by
          simpa only [hOrder, Finset.mem_insert, Finset.mem_singleton] using htT
        rcases htCases with rfl | rfl | rfl | rfl
        · exact fun h => hIsolate s (hPairT hs) h.symm
        · exact (htPair (by simp)).elim
        · exact (htPair (by simp)).elim
        · exact (htv rfl).elim
    have hwa : G.Adj w a := hitsLeaf hEq ha hb hba.symm hxb.ne
    have hwb : G.Adj w b := hitsLeaf
      (by rwa [← Finset.pair_comm a b]) hb ha hba hxa.ne
    have hab : ¬ G.Adj a b := fun h =>
      hTriangleFree {x, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨x, a, b, hxa, hxb, h, rfl⟩)
    exact ⟨i, x, a, b, hEq, hba.symm, hIsolate, hxa, hxb, hab, hwx, hwi, hwa, hwb⟩
  · intro hCases
    apply (blocked_iff_induce_connected G).mpr
    intro v _
    let U := insert w (T.erase v)
    have hwU : w ∈ U := Finset.mem_insert_self _ _
    have reachesOfAdj {y : V} (hy : y ∈ U) (hwy : G.Adj w y) :
        (G.induce (↑U : Set V)).Reachable ⟨w, hwU⟩ ⟨y, hy⟩ :=
      induced_reachable_of_adj G hwU hy hwy
    change (G.induce (↑U : Set V)).Connected
    refine connected_of_root ⟨w, hwU⟩ ?_
    rintro ⟨y, hy⟩
    rcases Finset.mem_insert.mp (show y ∈ insert w (T.erase v) from hy) with rfl | hyErase
    · exact SimpleGraph.Reachable.refl _
    have hyT := (Finset.mem_erase.mp hyErase).2
    rcases hCases with hAll | ⟨i, x, a, b, hEq, hab, _, hxa, hxb, _, _, hwi, hwa, hwb⟩
    · exact reachesOfAdj hy (hAll y hyT)
    have hyCases : y = i ∨ y = x ∨ y = a ∨ y = b := by
      simpa only [hEq, Finset.mem_insert, Finset.mem_singleton] using hyT
    rcases hyCases with rfl | rfl | rfl | rfl
    · exact reachesOfAdj hy hwi
    · have survives {z : V} (hz : z ∈ T) (hzv : z ≠ v) : z ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hz⟩)
      by_cases hav : a = v
      · have hbT : b ∈ T := by rw [hEq]; simp
        have hbU := survives hbT (fun hbv => hab (hav.trans hbv.symm))
        exact (reachesOfAdj hbU hwb).trans (induced_reachable_of_adj G hbU hy hxb.symm)
      · have haT : a ∈ T := by rw [hEq]; simp
        have haU := survives haT hav
        exact (reachesOfAdj haU hwa).trans (induced_reachable_of_adj G haU hy hxa.symm)
    · exact reachesOfAdj hy hwa
    · exact reachesOfAdj hy hwb

/-- Only the degree at the inserted vertex is used to exclude the
all-adjacent case. -/
theorem blocked_iff_path_of_degree_le_three {T : Finset V} {w : V}
    [Fintype (G.neighborSet w)] (hT : T.card = 4)
    (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected) (hw : w ∉ T)
    (hTriangleFree : G.CliqueFree 3) (hDegree : G.degree w ≤ 3) :
    Blocked G T w ↔ BlockedPath G T w := by
  have noAll : ¬ (∀ y ∈ T, G.Adj w y) := by
    intro hAll
    have hSub : T ⊆ G.neighborFinset w := fun y hy =>
      (G.mem_neighborFinset w y).mpr (hAll y hy)
    have hFour : 4 ≤ G.degree w := by
      simpa only [hT, SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hSub
    exact (by decide : ¬ (4 ≤ 3)) (hFour.trans hDegree)
  rw [blocked_iff_all_adj_or_path G hT hDisconnected hw hTriangleFree, or_iff_right noAll]

end LadderBlockedFour

namespace LadderRowFacts

section

open BipartiteLadder

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

omit [NeZero n] in
private theorem railRow_compl (i : Fin n) (b : Bool) :
    railRow twisted i (!b) = !railRow twisted i b := by
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [railRow, h]

private theorem adj_rungs {u v : Vertex n} (h : (rows hn twisted).Adj u v) :
    (rows hn twisted).Adj (rung u) (rung v) := by
  apply (adj_iff hn twisted).mpr
  rcases (adj_iff hn twisted).mp h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Prod.ext rfl (railRow_compl twisted _ _).symm))
  · exact Or.inr (Or.inr (Prod.ext rfl (railRow_compl twisted _ _).symm))

private theorem commonColumn_consecutive (hn : 5 ≤ n) {i j k : Fin n}
    (hij : j = next i) (hki : columnsClose i k) (hkj : columnsClose j k) :
    k = i ∨ k = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  subst j
  rcases next_index i with hstep | ⟨hzero, hend⟩ <;>
    simp only [columnsClose] at hki hkj <;>
    by_contra h <;>
    push Not at h <;>
    obtain ⟨hki', hkj'⟩ := h <;>
    have hki'' : k.val ≠ i.val := fun he => hki' (Fin.ext he) <;>
    have hkj'' : k.val ≠ (next i).val := fun he => hkj' (Fin.ext he) <;>
    rcases hki with h | h | h | h | h <;> rcases hkj with h' | h' | h' | h' | h' <;>
    omega

private theorem commonColumn_rails (hn : 5 ≤ n) (i k : Fin n)
    (hp : columnsClose (prev i) k) (hf : columnsClose (next i) k) : k = i := by
  have hi := i.isLt
  have hk := k.isLt
  have hpLt := (prev i).isLt
  have hfLt := (next i).isLt
  apply Fin.ext
  rcases prev_index i with hprev | ⟨hi₀, hprev⟩ <;>
    rcases next_index i with hnext | ⟨hf₀, hnext⟩ <;>
    simp only [columnsClose] at hp hf <;>
    rcases hp with hp | hp | hp | hp | hp <;>
    rcases hf with hf | hf | hf | hf | hf <;> omega

/-- The two rail neighbors have precisely the original vertex as a common neighbor. -/
private theorem commonNeighbors_railPrev_railNext (u : Vertex n) :
    (rows hn twisted).commonNeighbors (railPrev twisted u) (railNext twisted u) = {u} := by
  ext x
  change ((rows hn twisted).Adj (railPrev twisted u) x ∧
    (rows hn twisted).Adj (railNext twisted u) x) ↔ x = u
  constructor
  · rintro ⟨hp, hf⟩
    have hc := commonColumn_rails hn u.1 x.1
      (columnsClose_of_adj hn twisted hp) (columnsClose_of_adj hn twisted hf)
    exact neighbors_same_column_eq hn twisted hp (adj_railPrev hn twisted u).symm hc
  · intro h
    subst x
    exact ⟨(adj_railPrev hn twisted u).symm, (adj_railNext hn twisted u).symm⟩

/-- A rung and a rail out of the same vertex complete a unique square.
The displayed column condition permits either rail direction, including the seam. -/
private theorem commonNeighbors_rung_rail {u v : Vertex n} (h : (rows hn twisted).Adj u v)
    (hcol : u.1 ≠ v.1) :
    (rows hn twisted).commonNeighbors (rung u) v = {u, rung v} := by
  ext x
  change ((rows hn twisted).Adj (rung u) x ∧ (rows hn twisted).Adj v x) ↔
    x = u ∨ x = rung v
  constructor
  · rintro ⟨hx, hy⟩
    have hxu : columnsClose u.1 x.1 := columnsClose_of_adj hn twisted (u := rung u) hx
    have hxv := columnsClose_of_adj hn twisted hy
    have hc : x.1 = u.1 ∨ x.1 = v.1 := by
      rcases (adj_iff hn twisted).mp h with hr | hf | hp
      · exact (hcol (congrArg Prod.fst hr).symm).elim
      · exact commonColumn_consecutive hn (congrArg Prod.fst hf) hxu hxv
      · have he : u.1 = next v.1 := by
          rw [hp]
          exact (congrArg Prod.fst (railNext_railPrev twisted u)).symm
        exact (commonColumn_consecutive hn he hxv hxu).symm
    rcases hc with hu | hv
    · exact Or.inl (neighbors_same_column_eq hn twisted hx (adj_rung hn twisted u).symm hu)
    · exact Or.inr (neighbors_same_column_eq hn twisted hy (adj_rung hn twisted v) hv)
  · rintro (he | he) <;> subst x
    · exact ⟨(adj_rung hn twisted u).symm, h.symm⟩
    · exact ⟨adj_rungs hn twisted h, adj_rung hn twisted v⟩

/-- These are all the simple four-cycles, in either orientation from `u`. -/
private theorem four_cycle_iff_square {u v z w : Vertex n}
    (huv : (rows hn twisted).Adj u v) (huw : (rows hn twisted).Adj u w)
    (hvw : v ≠ w) (huz : z ≠ u) :
    ((rows hn twisted).Adj v z ∧ (rows hn twisted).Adj w z) ↔
      (v = rung u ∧ z = rung w) ∨ (w = rung u ∧ z = rung v) := by
  have railColumn {t : Vertex n} (ht : (rows hn twisted).Adj u t) (hne : t ≠ rung u) :
      u.1 ≠ t.1 := fun he =>
    hne (neighbors_same_column_eq hn twisted ht (adj_rung hn twisted u) he.symm)
  have complete {t : Vertex n} (ht : (rows hn twisted).Adj u t) (hne : t ≠ rung u)
      (hz : z ∈ (rows hn twisted).commonNeighbors (rung u) t) : z = rung t := by
    rw [commonNeighbors_rung_rail hn twisted ht (railColumn ht hne)] at hz
    exact (show z = u ∨ z = rung t from hz).resolve_left huz
  constructor
  · rintro ⟨hvz, hwz⟩
    by_cases hv : v = rung u
    · subst v
      exact Or.inl ⟨rfl, complete huw hvw.symm ⟨hvz, hwz⟩⟩
    by_cases hw : w = rung u
    · subst w
      exact Or.inr ⟨rfl, complete huv hv ⟨hwz, hvz⟩⟩
    rcases ((adj_iff hn twisted).mp huv).resolve_left hv with hnf | hnp <;>
      rcases ((adj_iff hn twisted).mp huw).resolve_left hw with hmf | hmp
    · exact (hvw (hnf.trans hmf.symm)).elim
    · have hz : z ∈ (rows hn twisted).commonNeighbors (railPrev twisted u)
          (railNext twisted u) := ⟨hmp ▸ hwz, hnf ▸ hvz⟩
      rw [commonNeighbors_railPrev_railNext] at hz
      exact (huz hz).elim
    · have hz : z ∈ (rows hn twisted).commonNeighbors (railPrev twisted u)
          (railNext twisted u) := ⟨hnp ▸ hvz, hmf ▸ hwz⟩
      rw [commonNeighbors_railPrev_railNext] at hz
      exact (huz hz).elim
    · exact (hvw (hnp.trans hmp.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨adj_rungs hn twisted huw, adj_rung hn twisted w⟩
    · exact ⟨adj_rung hn twisted v, adj_rungs hn twisted huv⟩

/-- Distinct vertices have at most two common neighbors.
In particular, a vertex adjacent to the three neighbors of `u` must be `u`. -/
theorem commonNeighbors_card_le_two {u v : Vertex n} (huv : u ≠ v) :
    ((rows hn twisted).commonNeighbors u v).ncard ≤ 2 := by
  classical
  let N := (rows hn twisted).commonNeighbors u v
  by_cases hN : N.Nonempty
  · obtain ⟨x, hxu, hxv⟩ := hN
    by_cases hu : u = rung x
    · subst u
      have hcol : x.1 ≠ v.1 := fun h =>
        huv (neighbors_same_column_eq hn twisted (adj_rung hn twisted x) hxv.symm h)
      rw [commonNeighbors_rung_rail hn twisted hxv.symm hcol]
      simpa only [Set.ncard_singleton] using Set.ncard_insert_le _ ({_} : Set (Vertex n))
    by_cases hv : v = rung x
    · subst v
      have hcol : x.1 ≠ u.1 := fun h =>
        huv (neighbors_same_column_eq hn twisted hxu.symm (adj_rung hn twisted x) h.symm)
      rw [SimpleGraph.commonNeighbors_symm, commonNeighbors_rung_rail hn twisted hxu.symm hcol]
      simpa only [Set.ncard_singleton] using Set.ncard_insert_le _ ({_} : Set (Vertex n))
    rcases ((adj_iff hn twisted).mp hxu.symm).resolve_left hu with huf | hup <;>
      rcases ((adj_iff hn twisted).mp hxv.symm).resolve_left hv with hvf | hvp
    · exact (huv (huf.trans hvf.symm)).elim
    · rw [huf, hvp, SimpleGraph.commonNeighbors_symm, commonNeighbors_railPrev_railNext,
        Set.ncard_singleton]
      decide
    · rw [hup, hvf, commonNeighbors_railPrev_railNext, Set.ncard_singleton]
      decide
    · exact (huv (hup.trans hvp.symm)).elim
  · change N.ncard ≤ 2
    rw [Set.not_nonempty_iff_eq_empty.mp hN, Set.ncard_empty]
    exact Nat.zero_le _

end

end LadderRowFacts

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour

open HexFour (HasCut)

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

/-- The rung mate of the seam neighbor of `a0`. -/
def seamMate : Vertex n := rung (q hn twisted)


omit [NeZero n] in
theorem a0_a1_col_ne : (a0 hn).1 ≠ (a1 hn).1 := by
  intro h
  have := congrArg Fin.val h
  contradiction

theorem a0_q_col_ne : (a0 hn).1 ≠ (q hn twisted).1 := by
  intro h
  have hq := q_column hn twisted
  have hc := congrArg Fin.val h
  change 0 = (q hn twisted).1.val at hc
  omega

theorem commonNeighbors_a1_b0 :
    (rows hn twisted).commonNeighbors (a1 hn) (b0 hn) = {a0 hn, b1 hn} := by
  rw [SimpleGraph.commonNeighbors_symm]
  exact commonNeighbors_rung_rail hn twisted
    (by rw [← railNext_a0 hn twisted]; exact adj_railNext hn twisted (a0 hn)) (a0_a1_col_ne hn)

theorem commonNeighbors_q_b0 :
    (rows hn twisted).commonNeighbors (q hn twisted) (b0 hn) = {a0 hn, seamMate hn twisted} := by
  rw [SimpleGraph.commonNeighbors_symm]
  exact commonNeighbors_rung_rail hn twisted (adj_railPrev hn twisted (a0 hn)) (a0_q_col_ne hn twisted)

theorem commonNeighbors_a1_q :
    (rows hn twisted).commonNeighbors (a1 hn) (q hn twisted) = {a0 hn} := by
  rw [SimpleGraph.commonNeighbors_symm, ← railNext_a0]
  exact commonNeighbors_railPrev_railNext hn twisted (a0 hn)

def initialNeighbors : Finset (Vertex n) := {a1 hn, q hn twisted, b0 hn}

/-- The blocked target through the square on columns zero and one. -/
def firstBlockedTarget : Finset (Vertex n) := insert (b1 hn) (initialNeighbors hn twisted)

/-- The blocked target through the square on the seam. -/
def seamBlockedTarget : Finset (Vertex n) := insert (seamMate hn twisted) (initialNeighbors hn twisted)

theorem mem_initialNeighbors {w : Vertex n} :
    w ∈ initialNeighbors hn twisted ↔ (rows hn twisted).Adj (a0 hn) w := by
  classical
  let : Fintype ((rows hn twisted).neighborSet (a0 hn)) := Fintype.ofFinite _
  rw [← SimpleGraph.mem_neighborFinset, a0_neighborFinset]
  simp only [initialNeighbors, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem initialNeighbors_independent {v w : Vertex n}
    (hv : v ∈ initialNeighbors hn twisted) (hw : w ∈ initialNeighbors hn twisted) :
    ¬ (rows hn twisted).Adj v w :=
  neighbors_not_adj hn twisted ((mem_initialNeighbors hn twisted).mp hv)
    ((mem_initialNeighbors hn twisted).mp hw)

theorem q_not_adj_b1 : ¬ (rows hn twisted).Adj (q hn twisted) (b1 hn) := by
  intro h
  have hc := columnsClose_of_adj hn twisted h
  have hq := q_column hn twisted
  change 1 = (q hn twisted).1.val ∨ 1 = (q hn twisted).1.val + 1 ∨
    (q hn twisted).1.val = 2 ∨ (1 = 0 ∧ (q hn twisted).1.val + 1 = n) ∨
    ((q hn twisted).1.val = 0 ∧ 1 + 1 = n) at hc
  omega

theorem a1_not_adj_seamMate : ¬ (rows hn twisted).Adj (a1 hn) (seamMate hn twisted) := by
  intro h
  have hc := columnsClose_of_adj hn twisted h.symm
  have hq := q_column hn twisted
  change 1 = (q hn twisted).1.val ∨ 1 = (q hn twisted).1.val + 1 ∨
    (q hn twisted).1.val = 2 ∨ (1 = 0 ∧ (q hn twisted).1.val + 1 = n) ∨
    ((q hn twisted).1.val = 0 ∧ 1 + 1 = n) at hc
  omega

theorem a2_not_adj_exceptional_tail {v : Vertex n}
    (hv : v = q hn twisted ∨ v = seamMate hn twisted ∨ v = b0 hn) :
    ¬ (rows hn twisted).Adj (a2 hn) v := by
  intro h
  have hc := columnsClose_of_adj hn twisted h.symm
  have hq := q_column hn twisted
  rcases hv with rfl | rfl | rfl
  · change 2 = (q hn twisted).1.val ∨ 2 = (q hn twisted).1.val + 1 ∨
      (q hn twisted).1.val = 3 ∨ (2 = 0 ∧ (q hn twisted).1.val + 1 = n) ∨
      ((q hn twisted).1.val = 0 ∧ 2 + 1 = n) at hc
    omega
  · change columnsClose (q hn twisted).1 (a2 hn).1 at hc
    change 2 = (q hn twisted).1.val ∨ 2 = (q hn twisted).1.val + 1 ∨
      (q hn twisted).1.val = 3 ∨ (2 = 0 ∧ (q hn twisted).1.val + 1 = n) ∨
      ((q hn twisted).1.val = 0 ∧ 2 + 1 = n) at hc
    omega
  · change 2 = 0 ∨ 2 = 0 + 1 ∨ 0 = 2 + 1 ∨ (2 = 0 ∧ 0 + 1 = n) ∨
      (0 = 0 ∧ 2 + 1 = n) at hc
    omega

private theorem triangleFree : (rows hn twisted).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact neighbors_not_adj hn twisted huv huw hvw

private theorem blocked_iff_path {T : Finset (Vertex n)} {w : Vertex n}
    (hcard : T.card = 4) (hdis : ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected)
    (hw : w ∉ T) :
    Blocked (rows hn twisted) T w ↔ BlockedPath (rows hn twisted) T w := by
  classical
  let : Fintype ((rows hn twisted).neighborSet w) := Fintype.ofFinite _
  exact blocked_iff_path_of_degree_le_three _ hcard hdis hw (triangleFree hn twisted)
    (degree_eq_three hn twisted w).le

private theorem equal_neighborFinset_of_path {T : Finset (Vertex n)} {w i x a b : Vertex n}
    (hT : T = {i, x, a, b}) (hab : a ≠ b)
    (hi : ∀ y ∈ T, ¬ (rows hn twisted).Adj i y)
    (hxa : (rows hn twisted).Adj x a) (hxb : (rows hn twisted).Adj x b)
    (hwi : (rows hn twisted).Adj w i) (hwa : (rows hn twisted).Adj w a)
    (hwb : (rows hn twisted).Adj w b) [Fintype ((rows hn twisted).neighborSet w)] :
    ({i, a, b} : Finset (Vertex n)) = (rows hn twisted).neighborFinset w := by
  have hx : x ∈ T := by simp [hT]
  have hia : i ≠ a := fun he => hi x hx (he ▸ hxa.symm)
  have hib : i ≠ b := fun he => hi x hx (he ▸ hxb.symm)
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hwi, hwa, hwb]
  · rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_three hn twisted w]
    exact (Finset.card_eq_three.mpr ⟨i, a, b, hia, hib, hab, rfl⟩).ge

/-- Any blocked insertion from a strictly earlier snake-order block inserts the first vertex. -/
private theorem earlier_blocker_eq_a0 {T : Finset (Vertex n)} {w : Vertex n}
    (hcard : T.card = 4) (hdis : ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected)
    (hlt : ∀ y ∈ T, snakeRank w < snakeRank y) (h : Blocked (rows hn twisted) T w) :
    w = a0 hn := by
  classical
  by_contra hw
  have hwT : w ∉ T := fun hm => (lt_irrefl _ (hlt w hm))
  obtain ⟨i, x, a, b, hT, hab, hi, hxa, hxb, _, _, hwi, hwa, hwb⟩ :=
    (blocked_iff_path hn twisted hcard hdis hwT).mp h
  obtain ⟨v, hv, hadj⟩ := exists_predecessor_neighbor hn twisted hw
  let : Fintype ((rows hn twisted).neighborSet w) := Fintype.ofFinite _
  have hcover := equal_neighborFinset_of_path hn twisted hT hab hi hxa hxb hwi hwa hwb
  have hvMem : v ∈ ({i, a, b} : Finset (Vertex n)) :=
    hcover ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
  have hvT : v ∈ T := by
    rw [hT]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvMem ⊢
    tauto
  have h := hlt v hvT
  omega

/-- If the first vertex is blocked, its two leaves determine one of the two squares. -/
private theorem target_of_blocked_a0 {T : Finset (Vertex n)} (hcard : T.card = 4)
    (hdis : ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected) (ho : a0 hn ∉ T)
    (h : Blocked (rows hn twisted) T (a0 hn)) :
    T = firstBlockedTarget hn twisted ∨ T = seamBlockedTarget hn twisted := by
  classical
  obtain ⟨i, x, a, b, hT, hab, hi, hxa, hxb, _, _, hwi, hwa, hwb⟩ :=
    (blocked_iff_path hn twisted hcard hdis ho).mp h
  let : Fintype ((rows hn twisted).neighborSet (a0 hn)) := Fintype.ofFinite _
  have hN : ({i, a, b} : Finset (Vertex n)) = initialNeighbors hn twisted := by
    rw [equal_neighborFinset_of_path hn twisted hT hab hi hxa hxb hwi hwa hwb]
    ext v
    rw [SimpleGraph.mem_neighborFinset, mem_initialNeighbors]
  have hx : x ≠ a0 hn := fun he => ho (by simp [hT, he])
  have ha := (mem_initialNeighbors hn twisted).mpr hwa
  have hb := (mem_initialNeighbors hn twisted).mpr hwb
  have hcommon : x ∈ (rows hn twisted).commonNeighbors a b := ⟨hxa.symm, hxb.symm⟩
  have hfirst (he : x ∈ (rows hn twisted).commonNeighbors (a1 hn) (b0 hn)) :
      T = firstBlockedTarget hn twisted := by
    rw [commonNeighbors_a1_b0] at he
    have hd := (show x = a0 hn ∨ x = b1 hn from he).resolve_left hx
    rw [hT, firstBlockedTarget, ← hd, ← hN, Finset.insert_comm i x]
  have hseam (he : x ∈ (rows hn twisted).commonNeighbors (q hn twisted) (b0 hn)) :
      T = seamBlockedTarget hn twisted := by
    rw [commonNeighbors_q_b0] at he
    have hd := (show x = a0 hn ∨ x = seamMate hn twisted from he).resolve_left hx
    rw [hT, seamBlockedTarget, ← hd, ← hN, Finset.insert_comm i x]
  have himpossible (he : x ∈ (rows hn twisted).commonNeighbors (a1 hn) (q hn twisted)) :
      False := by
    rw [commonNeighbors_a1_q] at he
    exact hx he
  simp only [initialNeighbors, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals
    first
    | exact (hab (ha.trans hb.symm)).elim
    | rw [ha, hb] at hcommon
      first
      | exact Or.inl (hfirst hcommon)
      | exact Or.inr (hseam hcommon)
      | exact (himpossible hcommon).elim
      | rw [SimpleGraph.commonNeighbors_symm] at hcommon
        first
        | exact Or.inl (hfirst hcommon)
        | exact Or.inr (hseam hcommon)
        | exact (himpossible hcommon).elim


theorem isolated_hasCut {T : Finset (Vertex n)} {i x : Vertex n}
    (hi : i ∈ T) (hx : x ∈ T) (hxi : x ≠ i)
    (hiso : ∀ y ∈ T, ¬ (rows hn twisted).Adj i y) : HasCut (rows hn twisted) T := by
  refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i,
    ⟨x, Finset.mem_sdiff.mpr ⟨hx, by simpa using hxi⟩⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_singleton.mp hu]
  exact hiso v (Finset.mem_sdiff.mp hv).1

private theorem blocked_neighbors_of_independent_erase {N : Finset (Vertex n)}
    {x w : Vertex n} (hx : x ∉ N) (hw : w ∉ insert x N)
    (hind : ∀ a ∈ N, ∀ b ∈ N, ¬ (rows hn twisted).Adj a b)
    (hb : Blocked (rows hn twisted) (insert x N) w) :
    ∀ y ∈ N, (rows hn twisted).Adj w y := by
  intro y hy
  by_contra hyw
  have hnoCut := hb x (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert hx] at hnoCut
  apply hnoCut
  have hwy : w ≠ y := fun he => hw (he ▸ Finset.mem_insert_of_mem hy)
  refine isolated_hasCut hn twisted (Finset.mem_insert_of_mem hy)
    (Finset.mem_insert_self _ _) hwy ?_
  intro v hv
  rcases Finset.mem_insert.mp hv with he | hm
  · exact fun h => hyw (he ▸ h.symm)
  · exact hind y hy v hm

private theorem square_target_data {i x a b : Vertex n}
    (hN : initialNeighbors hn twisted = {i, a, b}) (hab : a ≠ b)
    (hxa : (rows hn twisted).Adj x a) (hxb : (rows hn twisted).Adj x b)
    (hix : ¬ (rows hn twisted).Adj i x) :
    let T := insert x (initialNeighbors hn twisted)
    T.card = 4 ∧ ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected ∧
      a0 hn ∉ T ∧ ∀ w ∉ T, (Blocked (rows hn twisted) T w ↔ w = a0 hn) := by
  classical
  let N := initialNeighbors hn twisted
  let T := insert x N
  have hiN : i ∈ N := by change i ∈ initialNeighbors hn twisted; rw [hN]; simp
  have haN : a ∈ N := by change a ∈ initialNeighbors hn twisted; rw [hN]; simp
  have hbN : b ∈ N := by change b ∈ initialNeighbors hn twisted; rw [hN]; simp
  have hoN : a0 hn ∉ N := fun hm =>
    (rows hn twisted).loopless.irrefl _ ((mem_initialNeighbors hn twisted).mp hm)
  have hox : ¬ (rows hn twisted).Adj (a0 hn) x := fun h =>
    neighbors_not_adj hn twisted h ((mem_initialNeighbors hn twisted).mp haN) hxa
  have hxo : x ≠ a0 hn := fun he => hix (he ▸ ((mem_initialNeighbors hn twisted).mp hiN).symm)
  have hxN : x ∉ N := fun hm => hox ((mem_initialNeighbors hn twisted).mp hm)
  have hoT : a0 hn ∉ T := by simp [T, hxo.symm, hoN]
  have hia : i ≠ a := fun he => hix (he ▸ hxa.symm)
  have hib : i ≠ b := fun he => hix (he ▸ hxb.symm)
  have hcardN : N.card = 3 :=
    Finset.card_eq_three.mpr ⟨i, a, b, hia, hib, hab, hN⟩
  have hcard : T.card = 4 := by rw [Finset.card_insert_of_notMem hxN, hcardN]
  have hIso (y : Vertex n) (hy : y ∈ T) : ¬ (rows hn twisted).Adj i y := by
    rcases Finset.mem_insert.mp hy with he | hm
    · exact he ▸ hix
    · exact initialNeighbors_independent hn twisted hiN hm
  have hdis : ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected :=
    (hasCut_iff_induce_disconnected _ (Finset.insert_nonempty _ _)).mp
      (isolated_hasCut hn twisted (Finset.mem_insert_of_mem hiN) (Finset.mem_insert_self _ _)
        (fun he => hxN (he ▸ hiN)) hIso)
  refine ⟨hcard, hdis, hoT, ?_⟩
  intro w hw
  constructor
  · intro h
    have hall := blocked_neighbors_of_independent_erase hn twisted hxN hw
      (fun _ hv _ hz => initialNeighbors_independent hn twisted hv hz) h
    have hp : a1 hn ∈ N := by simp [N, initialNeighbors]
    have hq : q hn twisted ∈ N := by simp [N, initialNeighbors]
    have hpair : w ∈ (rows hn twisted).commonNeighbors (a1 hn) (q hn twisted) :=
      ⟨(hall _ hp).symm, (hall _ hq).symm⟩
    rw [commonNeighbors_a1_q] at hpair
    exact hpair
  · intro he
    subst w
    have hperm : T = {i, x, a, b} := by
      change insert x (initialNeighbors hn twisted) = _
      rw [hN, Finset.insert_comm]
    exact (blocked_iff_path hn twisted hcard hdis hoT).mpr
      ⟨i, x, a, b, hperm, hab, hIso, hxa, hxb,
        initialNeighbors_independent hn twisted haN hbN, hox,
        (mem_initialNeighbors hn twisted).mp hiN, (mem_initialNeighbors hn twisted).mp haN,
        (mem_initialNeighbors hn twisted).mp hbN⟩

private theorem first_target_data :
    let T := firstBlockedTarget hn twisted
    T.card = 4 ∧ ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected ∧
      a0 hn ∉ T ∧ ∀ w ∉ T, (Blocked (rows hn twisted) T w ↔ w = a0 hn) := by
  have hpair : b1 hn ∈ (rows hn twisted).commonNeighbors (a1 hn) (b0 hn) := by
    rw [commonNeighbors_a1_b0]
    exact Set.mem_insert_of_mem _ rfl
  refine square_target_data hn twisted (i := q hn twisted) (a := a1 hn) (b := b0 hn)
    (Finset.insert_comm _ _ _) ?_ hpair.1.symm hpair.2.symm (q_not_adj_b1 hn twisted)
  intro he
  exact a0_a1_col_ne hn (congrArg Prod.fst he).symm

private theorem seam_target_data :
    let T := seamBlockedTarget hn twisted
    T.card = 4 ∧ ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected ∧
      a0 hn ∉ T ∧ ∀ w ∉ T, (Blocked (rows hn twisted) T w ↔ w = a0 hn) := by
  have hpair : seamMate hn twisted ∈ (rows hn twisted).commonNeighbors (q hn twisted) (b0 hn) := by
    rw [commonNeighbors_q_b0]
    exact Set.mem_insert_of_mem _ rfl
  refine square_target_data hn twisted rfl ?_ hpair.1.symm hpair.2.symm
    (a1_not_adj_seamMate hn twisted)
  intro he
  exact a0_q_col_ne hn twisted (congrArg Prod.fst he).symm

/-- Both targets are disconnected four-sets, and in each case only the first
vertex is blocked among outside insertions. -/
theorem exceptional_targets :
    ∀ T : Finset (Vertex n), T = firstBlockedTarget hn twisted ∨ T = seamBlockedTarget hn twisted →
      T.card = 4 ∧ ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected ∧
        a0 hn ∉ T ∧ ∀ w ∉ T, (Blocked (rows hn twisted) T w ↔ w = a0 hn) := by
  rintro T (rfl | rfl)
  · exact first_target_data hn twisted
  · exact seam_target_data hn twisted

/-- A blocked cross-block insertion occurs exactly for the first vertex and
one of the two exceptional targets. -/
theorem blocked_earlier_iff {T : Finset (Vertex n)} {w : Vertex n}
    (hcard : T.card = 4) (hdis : ¬ ((rows hn twisted).induce (↑T : Set (Vertex n))).Connected)
    (hlt : ∀ y ∈ T, snakeRank w < snakeRank y) :
    Blocked (rows hn twisted) T w ↔
      w = a0 hn ∧ (T = firstBlockedTarget hn twisted ∨ T = seamBlockedTarget hn twisted) := by
  constructor
  · intro hw
    have he := earlier_blocker_eq_a0 hn twisted hcard hdis hlt hw
    subst w
    exact ⟨rfl, target_of_blocked_a0 hn twisted hcard hdis
      (fun hm => lt_irrefl _ (hlt _ hm)) hw⟩
  · rintro ⟨he, hT⟩
    exact ((exceptional_targets hn twisted T hT).2.2.2 w
      (fun hm => lt_irrefl _ (hlt _ hm))).mpr he

end

end LadderRowFacts
