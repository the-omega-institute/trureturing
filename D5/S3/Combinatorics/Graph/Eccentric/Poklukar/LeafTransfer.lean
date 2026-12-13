/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inverse connective eccentricity and strict improvement by leaf transfer. -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic
import D5.S3.Combinatorics.Graph.Distances.TreeContact
import D5.S3.Combinatorics.Graph.Distances.TreeGraft

/-! # Strict improvement by transferring pendant neighbors to a diametral endpoint -/

set_option autoImplicit false

namespace SimpleGraph.Poklukar

open OmegaMath.TreeGraft
open D5.S3.Combinatorics.Graph.Distances.Transmission
  (treePath treePath_isPath edge_distance_of_notMem)
open scoped Classical

/-- The old parent has eccentricity `e` and degree `s + 1`. The receiving
endpoint has eccentricity `D` and degree one. After the degree swap their
eccentricities are `e'` and `D'`, and `L'` is a lower bound for each
transferred leaf's new eccentricity. -/
private theorem strict_local_gain {s e D e' D' L' : ℕ}
    (hs : 0 < s) (heD : e < D) (he' : e ≤ e') (hD' : D ≤ D')
    (hL' : D + 1 ≤ L') :
    0 < (s : ℚ)^2 * ((D : ℚ) - e) / ((s : ℚ) + 1) ∧
    (s : ℚ)^2 * ((D : ℚ) - e) / ((s : ℚ) + 1) ≤
      ((e' : ℚ) + (D' : ℚ) / ((s : ℚ) + 1) + (s : ℚ) * L') -
        ((e : ℚ) / ((s : ℚ) + 1) + D + (s : ℚ) * ((e : ℚ) + 1)) := by
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hgap : (0 : ℚ) < (D : ℚ) - e :=
    sub_pos.mpr (by exact_mod_cast heD)
  have hden : (0 : ℚ) < (s : ℚ) + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  have heq :
      (s : ℚ)^2 * ((D : ℚ) - e) / ((s : ℚ) + 1) =
        ((e : ℚ) + (D : ℚ) / ((s : ℚ) + 1) + (s : ℚ) * ((D : ℚ) + 1)) -
          ((e : ℚ) / ((s : ℚ) + 1) + D + (s : ℚ) * ((e : ℚ) + 1)) := by
    field_simp
    ring
  rw [heq]
  apply sub_le_sub_right
  apply add_le_add
  · exact add_le_add (by exact_mod_cast he')
      (div_le_div_of_nonneg_right (by exact_mod_cast hD') hden.le)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL') hsq.le

variable {V : Type*} {T H : SimpleGraph V}

/-- The single-tip graft preserves the tree property at any surviving attachment point. -/
private theorem graft_tree (hT : T.IsTree) {z x a : V}
    (hz : ∀ v, T.Adj z v ↔ v = x) (ha : a ≠ z) : (graft T z a).IsTree := by
  have hSurvive : (surviving T z).Preconnected := by
    apply hT.connected.preconnected.induce_of_degree_eq_one
    intro v hv
    have hvz : v = z := by simpa using hv
    exact hvz ▸ leaf_subsingleton hz
  have hreach (v : V) : (graft T z a).Reachable v a := by
    by_cases hv : v = z
    · subst v
      exact ((graft_adj_leaf ha a).2 rfl).reachable
    · have hs := hSurvive ⟨v, hv⟩ ⟨a, ha⟩
      rw [← surviving_graft (T := T) (r := a)] at hs
      exact hs.map (Embedding.induce _).toHom
  have hno : ¬ (T.deleteIncidenceSet z).Reachable z a := by
    rintro ⟨q⟩
    cases q with
    | nil => exact ha rfl
    | cons h _ => simp [deleteIncidenceSet_adj] at h
  let : Nonempty V := ⟨a⟩
  exact ⟨⟨fun u v => (hreach u).trans (hreach v).symm⟩,
    (hT.isAcyclic.anti (deleteIncidenceSet_le T z)).sup_edge_of_not_reachable hno⟩

private theorem graft_adj_surviving {z a u v : V} (hu : u ≠ z) (hv : v ≠ z) :
    (graft T z a).Adj u v ↔ T.Adj u v := by
  simp [graft, sup_adj, deleteIncidenceSet_adj, edge_adj, hu, hv]

/-- A simultaneous transfer of leaves preserves adjacency and distances between all
surviving vertices, and attaches exactly the specified leaves to the new parent. -/
structure IsLeafTransfer (T H : SimpleGraph V) (L : Finset V) (a : V) : Prop where
  isTree : H.IsTree
  adj_surviving : ∀ {u v}, u ∉ L → v ∉ L → (H.Adj u v ↔ T.Adj u v)
  dist_surviving : ∀ {u v}, u ∉ L → v ∉ L → H.dist u v = T.dist u v
  leaf_adj : ∀ {z}, z ∈ L → ∀ v, H.Adj z v ↔ v = a

theorem exists_leaf_transfer (hT : T.IsTree) {x a : V} (L : Finset V)
    (hx : x ∉ L) (ha : a ∉ L) (hL : ∀ z ∈ L, ∀ v, T.Adj z v ↔ v = x) :
    ∃ H : SimpleGraph V, IsLeafTransfer T H L a := by
  induction L using Finset.induction_on with
  | empty =>
      exact ⟨T, hT, fun _ _ => Iff.rfl, fun _ _ => rfl,
        fun hz => (Finset.notMem_empty _ hz).elim⟩
  | insert z L hz ih =>
      simp only [Finset.mem_insert, not_or] at hx ha
      obtain ⟨J, hJ⟩ := ih hx.2 ha.2
        (fun v hv => hL v (Finset.mem_insert_of_mem hv))
      have hzJ (v : V) : J.Adj z v ↔ v = x := by
        by_cases hv : v ∈ L
        · rw [J.adj_comm, hJ.leaf_adj hv]
          simp [Ne.symm ha.1, show v ≠ x from fun h => hx.2 (h ▸ hv)]
        · exact (hJ.adj_surviving hz hv).trans (hL z (Finset.mem_insert_self _ _) v)
      refine ⟨graft J z a, graft_tree hJ.isTree hzJ ha.1, ?_, ?_, ?_⟩
      · intro u v hu hv
        simp only [Finset.mem_insert, not_or] at hu hv
        exact (graft_adj_surviving hu.1 hv.1).trans (hJ.adj_surviving hu.2 hv.2)
      · intro u v hu hv
        simp only [Finset.mem_insert, not_or] at hu hv
        obtain ⟨hnew, hold⟩ := graft_dist_surviving hJ.isTree hzJ
          ⟨a, ha.1⟩ ⟨u, hu.1⟩ ⟨v, hv.1⟩
        exact hnew.trans (hold.symm.trans (hJ.dist_surviving hu.2 hv.2))
      · intro w hw v
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact graft_adj_leaf ha.1 v
        · by_cases hv : v = z
          · subst v
            rw [adj_comm, graft_adj_leaf ha.1]
            simp [show w ≠ a from fun h => ha.2 (h ▸ hw'), Ne.symm ha.1]
          · have hwz : w ≠ z := fun he => hz (he ▸ hw')
            exact (graft_adj_surviving hwz hv).trans (hJ.leaf_adj hw' v)

/-- Natural-number eccentricity, used only for finite connected graphs below. -/
noncomputable def eccentricity (T : SimpleGraph V) (v : V) : ℕ :=
  (T.eccent v).toNat

private theorem dist_le_eccentricity_of_connected [Finite V] (hT : T.Connected) (u v : V) :
    T.dist u v ≤ eccentricity T u := by
  let : Nonempty V := hT.nonempty
  have htop : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT
  have hfin : T.eccent u ≠ ⊤ := ne_top_of_le_ne_top htop eccent_le_ediam
  simpa [eccentricity, ← (hT u v).coe_dist_eq_edist] using
    ENat.toNat_le_toNat (edist_le_eccent (G := T) (u := u) (v := v)) hfin

private theorem eccentricity_le_diam [Finite V] (hT : T.Connected) (v : V) :
    eccentricity T v ≤ T.diam := by
  let : Nonempty V := hT.nonempty
  exact ENat.toNat_le_toNat eccent_le_ediam (connected_iff_ediam_ne_top.mp hT)

private theorem eccentricity_eq_max_dist [Finite V] (hT : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) (v : V) :
    eccentricity T v = max (T.dist v a) (T.dist v b) := by
  rw [eccentricity, TreeContact.eccent_eq_max_edist_of_diametral hT hab,
    ← (hT.connected v a).coe_dist_eq_edist, ← (hT.connected v b).coe_dist_eq_edist]
  rcases le_total (T.dist v a) (T.dist v b) with h | h
  · rw [max_eq_right h, max_eq_right (ENat.natCast_le_natCast.mpr h), ENat.toNat_natCast]
  · rw [max_eq_left h, max_eq_left (ENat.natCast_le_natCast.mpr h), ENat.toNat_natCast]

private theorem dist_of_leaf (hT : T.Connected) {z x v : V}
    (hz : ∀ w, T.Adj z w ↔ w = x) (hv : v ≠ z) :
    T.dist z v = 1 + T.dist x v := by
  have hx : x ≠ z := ((hz x).2 rfl).ne'
  rw [leaf_dist hT hz ⟨x, hx⟩ rfl ⟨v, hv⟩, surviving_dist hT (leaf_subsingleton hz)]

private theorem eccentricity_le_of_dist_le (hT : T.Connected) {z : V} {d : ℕ}
    (h : ∀ v, T.dist z v ≤ d) : eccentricity T z ≤ d := by
  apply ENat.toNat_le_of_le_natCast
  apply (eccent_le_iff _ _).mpr
  intro v
  rw [← (hT z v).coe_dist_eq_edist]
  exact ENat.natCast_le_natCast.mpr (h v)

/-- An original farthest endpoint still witnesses the old eccentricity of each
survivor. For every moved leaf, the opposite endpoint is farthest in the new tree. -/
private theorem IsLeafTransfer.eccentricity_bounds [Finite V] {L : Finset V} {a b : V}
    (h : IsLeafTransfer T H L a) (hT : T.IsTree) (ha : a ∉ L) (hb : b ∉ L)
    (hab : T.dist a b = T.diam) :
    (∀ v ∉ L, eccentricity T v ≤ eccentricity H v) ∧
      ∀ z ∈ L, H.dist z b = T.diam + 1 ∧ eccentricity H z = T.diam + 1 := by
  constructor
  · intro v hv
    rw [eccentricity_eq_max_dist hT hab, ← h.dist_surviving hv ha, ← h.dist_surviving hv hb]
    exact max_le (dist_le_eccentricity_of_connected h.isTree.connected v a)
      (dist_le_eccentricity_of_connected h.isTree.connected v b)
  · intro z hz
    let : Nonempty V := hT.connected.nonempty
    have dist_bound {v w : V} : T.dist v w ≤ T.diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
    have haz : a ≠ z := fun he => ha (he.symm ▸ hz)
    have hbz : b ≠ z := fun he => hb (he.symm ▸ hz)
    have hD : 0 < T.diam :=
      (hT.connected.pos_dist_of_ne haz).trans_le dist_bound
    have hd : H.dist z b = T.diam + 1 := by
      rw [dist_of_leaf h.isTree.connected (h.leaf_adj hz) hbz, h.dist_surviving ha hb,
        hab, Nat.add_comm]
    refine ⟨hd, le_antisymm ?_ (hd ▸ dist_le_eccentricity_of_connected h.isTree.connected z b)⟩
    apply eccentricity_le_of_dist_le h.isTree.connected
    intro v
    by_cases hvz : v = z
    · simp [hvz]
    rw [dist_of_leaf h.isTree.connected (h.leaf_adj hz) hvz]
    by_cases hv : v ∈ L
    · have hav : H.Adj a v := ((h.leaf_adj hv a).mpr rfl).symm
      rw [dist_eq_one_iff_adj.mpr hav]
      omega
    · rw [h.dist_surviving ha hv]
      have hle : T.dist a v ≤ T.diam := dist_bound
      omega

private theorem degree_of_leaf [Fintype V] {z x : V} (hz : ∀ v, T.Adj z v ↔ v = x) :
    T.degree z = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr ⟨x, (hz x).2 rfl, fun v hv => (hz v).1 hv⟩

/-- The transfer interchanges the endpoint and parent degrees, leaving every
other degree fixed. The vertex `p` is the parent's sole retained neighbor. -/
private theorem IsLeafTransfer.degrees [Fintype V] {L : Finset V} {x a p : V}
    (h : IsLeafTransfer T H L a) (hx : x ∉ L) (ha : a ∉ L) (hp : p ∉ L)
    (hxa : x ≠ a) (hda : T.degree a = 1)
    (hL : ∀ z ∈ L, ∀ v, T.Adj z v ↔ v = x)
    (hParent : ∀ v, T.Adj x v ↔ v = p ∨ v ∈ L) :
    T.degree x = L.card + 1 ∧ H.degree x = 1 ∧ H.degree a = L.card + 1 ∧
      ∀ v, v ≠ x → v ≠ a → H.degree v = T.degree v := by
  obtain ⟨t, ht, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hda
  have hAt (v : V) : T.Adj a v ↔ v = t := adj_iff_of_degree_one hda ht v
  have htL : t ∉ L := fun htL => hxa ((hL t htL a).1 ht.symm).symm
  have hxOld : T.neighborFinset x = insert p L := by
    ext v
    simp [hParent]
  have hxNew (v : V) : H.Adj x v ↔ v = p := by
    by_cases hv : v ∈ L
    · rw [H.adj_comm, h.leaf_adj hv]
      simp [hxa, show v ≠ p from fun he => hp (he ▸ hv)]
    · rw [h.adj_surviving hx hv, hParent]
      simp [hv]
  have haNew : H.neighborFinset a = insert t L := by
    ext v
    rw [mem_neighborFinset, Finset.mem_insert]
    by_cases hv : v ∈ L
    · rw [H.adj_comm, h.leaf_adj hv]
      simp [hv]
    · rw [h.adj_surviving ha hv, hAt]
      simp [hv]
  refine ⟨by rw [← card_neighborFinset_eq_degree, hxOld, Finset.card_insert_of_notMem hp],
    degree_of_leaf hxNew,
    by rw [← card_neighborFinset_eq_degree, haNew, Finset.card_insert_of_notMem htL], ?_⟩
  intro v hvx hva
  by_cases hv : v ∈ L
  · rw [degree_of_leaf (h.leaf_adj hv), degree_of_leaf (hL v hv)]
  · have hneigh : H.neighborFinset v = T.neighborFinset v := by
      ext w
      simp only [mem_neighborFinset]
      by_cases hw : w ∈ L
      · rw [H.adj_comm, T.adj_comm, h.leaf_adj hw, hL w hw]
        simp [hvx, hva]
      · exact h.adj_surviving hv hw
    rw [← card_neighborFinset_eq_degree, hneigh, card_neighborFinset_eq_degree]

/-- Each vertex contributes eccentricity divided by degree for `a = -1, b = 1`. -/
noncomputable def inverseContribution [Fintype V] (T : SimpleGraph V) (v : V) : ℚ :=
  (eccentricity T v : ℚ) / (T.degree v : ℚ)

/-- The rational inverse connective eccentricity index on a finite carrier. -/
noncomputable def inverseIndex [Fintype V] (T : SimpleGraph V) : ℚ :=
  ∑ v, inverseContribution T v

/-- Transfer all pendant neighbors of `x` other than its retained neighbor `p`
to a diametral endpoint. This preserves the maximum degree exactly and gives
the quantitative strict gain in Remark 3.3. -/
private theorem exists_leaf_transfer_with_gain [Fintype V] {x a b p : V} (hT : T.IsTree)
    (hab : T.dist a b = T.diam) (hxa : x ≠ a) (hda : T.degree a = 1)
    (L : Finset V) (hNonempty : L.Nonempty) (hx : x ∉ L) (ha : a ∉ L)
    (hb : b ∉ L) (hp : p ∉ L) (hL : ∀ z ∈ L, ∀ v, T.Adj z v ↔ v = x)
    (hParent : ∀ v, T.Adj x v ↔ v = p ∨ v ∈ L) :
    ∃ H : SimpleGraph V, IsLeafTransfer T H L a ∧ H.maxDegree = T.maxDegree ∧
      0 < ((L.card : ℚ)^2 * ((T.diam : ℚ) - eccentricity T x) / ((L.card : ℚ) + 1)) ∧
      ((L.card : ℚ)^2 * ((T.diam : ℚ) - eccentricity T x) / ((L.card : ℚ) + 1)) ≤
        inverseIndex H - inverseIndex T := by
  obtain ⟨H, hH⟩ := exists_leaf_transfer hT L hx ha hL
  obtain ⟨hOldX, hNewX, hNewA, hDegree⟩ := hH.degrees hx ha hp hxa hda hL hParent
  obtain ⟨hKeep, hMove⟩ := hH.eccentricity_bounds hT ha hb hab
  have hOldA : eccentricity T a = T.diam :=
    le_antisymm (eccentricity_le_diam hT.connected a)
      (hab ▸ dist_le_eccentricity_of_connected hT.connected a b)
  have hOldL (z : V) (hz : z ∈ L) : eccentricity T z = eccentricity T x + 1 := by
    have haz : a ≠ z := fun he => ha (he.symm ▸ hz)
    have hbz : b ≠ z := fun he => hb (he.symm ▸ hz)
    rw [eccentricity_eq_max_dist hT hab z, eccentricity_eq_max_dist hT hab x,
      dist_of_leaf hT.connected (hL z hz) haz, dist_of_leaf hT.connected (hL z hz) hbz]
    omega
  have hs := Finset.card_pos.mpr hNonempty
  obtain ⟨z, hz⟩ := hNonempty
  have heD : eccentricity T x < T.diam := by
    have hle := eccentricity_le_diam hT.connected z
    rw [hOldL z hz] at hle
    omega
  have hNewMaximum : H.maxDegree = T.maxDegree := by
    apply le_antisymm
    · apply maxDegree_le_of_forall_degree_le
      intro v
      by_cases hvx : v = x
      · subst v
        rw [hNewX, ← hda]
        exact T.degree_le_maxDegree a
      · by_cases hva : v = a
        · subst v
          rw [hNewA, ← hOldX]
          exact T.degree_le_maxDegree x
        · rw [hDegree v hvx hva]
          exact T.degree_le_maxDegree v
    · apply maxDegree_le_of_forall_degree_le
      intro v
      by_cases hvx : v = x
      · subst v
        rw [hOldX, ← hNewA]
        exact H.degree_le_maxDegree a
      · by_cases hva : v = a
        · subst v
          rw [hda, ← hNewX]
          exact H.degree_le_maxDegree x
        · rw [← hDegree v hvx hva]
          exact H.degree_le_maxDegree v
  let changed := insert x (insert a L)
  have hxchanged : x ∉ insert a L := by simp [hx, hxa]
  have hRest : ∑ v ∈ Finset.univ \ changed, inverseContribution T v ≤
      ∑ v ∈ Finset.univ \ changed, inverseContribution H v := by
    apply Finset.sum_le_sum
    intro v hv
    have hv' : v ∉ changed := (Finset.mem_sdiff.mp hv).2
    simp only [changed, Finset.mem_insert, not_or] at hv'
    unfold inverseContribution
    rw [hDegree v hv'.1 hv'.2.1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hKeep v hv'.2.2
  have hOldSum : ∑ v ∈ L, inverseContribution T v =
      (L.card : ℚ) * ((eccentricity T x : ℚ) + 1) := by
    calc
      _ = ∑ _v ∈ L, ((eccentricity T x : ℚ) + 1) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [inverseContribution, degree_of_leaf (hL v hv), hOldL v hv]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hNewSum : (L.card : ℚ) * ((T.diam : ℚ) + 1) ≤
      ∑ v ∈ L, inverseContribution H v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v hv
    simp only [inverseContribution, degree_of_leaf (hH.leaf_adj hv), Nat.cast_one, div_one]
    exact_mod_cast (hMove v hv).2.ge
  have hSplit (J : SimpleGraph V) :
      inverseIndex J = inverseContribution J x + inverseContribution J a +
        (∑ v ∈ L, inverseContribution J v) +
        (∑ v ∈ Finset.univ \ changed, inverseContribution J v) := by
    unfold inverseIndex
    rw [← Finset.sum_sdiff (Finset.subset_univ changed)]
    simp only [changed, Finset.sum_insert hxchanged, Finset.sum_insert ha]
    ring
  obtain ⟨hPos, hGain⟩ := strict_local_gain hs heD
    (hKeep x hx) (hOldA ▸ hKeep a ha) (L' := T.diam + 1) le_rfl
  refine ⟨H, hH, hNewMaximum, hPos, hGain.trans ?_⟩
  rw [hSplit H, hSplit T, hOldSum]
  simp only [inverseContribution, hOldX, hNewX, hda, hNewA, hOldA,
    Nat.cast_one, Nat.cast_add, div_one] at hNewSum hRest ⊢
  linarith only [hNewSum, hRest]

private theorem degree_one_of_diametral_end [Fintype V] {a b : V} (hT : T.IsTree)
    (hab : T.dist a b = T.diam) (hne : a ≠ b) : T.degree a = 1 := by
  let : Nonempty V := hT.connected.nonempty
  let q := treePath hT a b
  have hq : q.IsPath := treePath_isPath hT a b
  have hAdj := q.adj_snd (Walk.not_nil_of_ne hne)
  apply degree_of_leaf (x := q.snd)
  intro v
  refine ⟨?_, fun he => he.symm ▸ hAdj⟩
  intro hv
  by_cases hvq : v ∈ q.support
  · exact hT.isAcyclic.eq_snd_of_adj_start hq hv hvq
  · have hDist := edge_distance_of_notMem hT hv hvq
    have hBound : T.dist v b ≤ T.diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
    omega

/-- A nonleaf outside any diametral path gives a strict improvement on the same
vertex carrier, at exactly the same maximum degree. -/
theorem exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf [Fintype V]
    {a b : V} (hT : T.IsTree) (P : T.Walk a b) (hP : P.IsPath)
    (hab : T.dist a b = T.diam)
    (hOff : ∃ x, x ∉ P.support ∧ 1 < T.degree x) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.maxDegree = T.maxDegree ∧
      inverseIndex T < inverseIndex H := by
  let : Nonempty V := hT.connected.nonempty
  let off := Finset.univ.filter fun v => v ∉ P.support ∧ 1 < T.degree v
  have hoff (v : V) : v ∈ off ↔ v ∉ P.support ∧ 1 < T.degree v := by simp [off]
  have hex : off.Nonempty := by
    obtain ⟨v, hv⟩ := hOff
    exact ⟨v, (hoff v).mpr hv⟩
  obtain ⟨x, hxoff, hmax⟩ := Finset.exists_max_image off (T.dist · a) hex
  obtain ⟨hxP, hxDeg⟩ := (hoff x).mp hxoff
  have hxa : x ≠ a := fun he => hxP (he.symm ▸ P.start_mem_support)
  have habne : a ≠ b := by
    have hpos := hT.connected.pos_dist_of_ne hxa
    have hle : T.dist x a ≤ T.diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
    intro he
    subst b
    simp at hab
    omega
  let q := treePath hT x a
  let p := q.snd
  have hq : q.IsPath := treePath_isPath hT x a
  have hnq : ¬ q.Nil := Walk.not_nil_of_ne hxa
  have hxp : T.Adj x p := q.adj_snd hnq
  let L := (T.neighborFinset x).erase p
  have hLmem (v : V) : v ∈ L ↔ v ≠ p ∧ T.Adj x v := by
    simp [L]
  have hLoff (v : V) (hv : v ∈ L) : v ∉ P.support := by
    obtain ⟨hvne, hvadj⟩ := (hLmem v).mp hv
    intro hvP
    let segment := P.takeUntil v hvP
    have hprefix : segment.IsPath := hP.takeUntil hvP
    have hxPrefix : x ∉ segment.reverse.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using
        (fun hx : x ∈ segment.support => hxP (P.support_takeUntil_subset_support hvP hx))
    have hs : (Walk.cons hvadj segment.reverse).IsPath :=
      (Walk.cons_isPath_iff hvadj segment.reverse).mpr ⟨hprefix.reverse, hxPrefix⟩
    have heq : Walk.cons hvadj segment.reverse = q :=
      (hT.existsUnique_path x a).unique hs hq
    have hvq : v ∈ q.support := by
      rw [← heq, Walk.support_cons]
      exact List.mem_cons_of_mem _ segment.reverse.start_mem_support
    exact hvne (hT.isAcyclic.eq_snd_of_adj_start hq hvadj hvq)
  have hLleaves (v : V) (hv : v ∈ L) (w : V) : T.Adj v w ↔ w = x := by
    obtain ⟨hvne, hvadj⟩ := (hLmem v).mp hv
    have hvq : v ∉ q.support :=
      fun hmem => hvne (hT.isAcyclic.eq_snd_of_adj_start hq hvadj hmem)
    have hdist := edge_distance_of_notMem hT hvadj hvq
    have hdeg : T.degree v = 1 := by
      have hpos := hvadj.degree_pos_right
      by_contra hne
      have hbig : 1 < T.degree v := by omega
      have hle := hmax v ((hoff v).mpr ⟨hLoff v hv, hbig⟩)
      change T.dist v a ≤ T.dist x a at hle
      omega
    exact adj_iff_of_degree_one hdeg hvadj.symm w
  have hNonempty : L.Nonempty := by
    apply Finset.card_pos.mp
    have hp : p ∈ T.neighborFinset x := (T.mem_neighborFinset x p).mpr hxp
    rw [show L.card = T.degree x - 1 by
      exact (Finset.card_erase_of_mem hp).trans (by rw [card_neighborFinset_eq_degree])]
    omega
  have hParent (v : V) : T.Adj x v ↔ v = p ∨ v ∈ L := by
    rw [hLmem]
    constructor
    · intro hv
      by_cases he : v = p
      · exact Or.inl he
      · exact Or.inr ⟨he, hv⟩
    · rintro (rfl | ⟨_, hv⟩)
      · exact hxp
      · exact hv
  have hxL : x ∉ L := fun hv => ((hLmem x).mp hv).2.ne rfl
  have haL : a ∉ L := fun hv => hLoff a hv P.start_mem_support
  have hbL : b ∉ L := fun hv => hLoff b hv P.end_mem_support
  have hpL : p ∉ L := fun hv => ((hLmem p).mp hv).1 rfl
  obtain ⟨H, hH, hDegree, hPos, hGain⟩ := exists_leaf_transfer_with_gain hT hab hxa
    (degree_one_of_diametral_end hT hab habne) L hNonempty hxL haL hbL hpL hLleaves hParent
  exact ⟨H, hH.isTree, hDegree, sub_pos.mp (hPos.trans_le hGain)⟩

/-- Lemma 3.1 at `a = -1, b = 1`, expressed for every diametral path of a
maximizer over trees of the same exact maximum degree. -/
theorem degree_eq_one_of_off_diametral_of_maximizes [Fintype V]
    {a b x : V} (hT : T.IsTree) (P : T.Walk a b) (hP : P.IsPath)
    (hab : T.dist a b = T.diam) (hx : x ∉ P.support)
    (hmax : ∀ H : SimpleGraph V, H.IsTree → H.maxDegree = T.maxDegree →
      inverseIndex H ≤ inverseIndex T) : T.degree x = 1 := by
  have hxa : x ≠ a := fun he => hx (he.symm ▸ P.start_mem_support)
  let q := (hT.connected x a).some
  have hpos : 0 < T.degree x := (q.adj_snd (Walk.not_nil_of_ne hxa)).degree_pos_left
  by_contra hne
  have hbig : 1 < T.degree x := by omega
  obtain ⟨H, hH, hD, hlt⟩ :=
    exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf hT P hP hab ⟨x, hx, hbig⟩
  exact (hmax H hH hD).not_gt hlt

end SimpleGraph.Poklukar
