/- GID: D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Walk.Decomp]
   utility: none
   digest: Rooted quadrangles give unique rooted medians and locate convex punctured cube faces. -/

import D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

section

/-! A failed rooted quadrangle across an edge in an isometrically labelled graph. -/

set_option autoImplicit false

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.YanCubeFace

open SimpleGraph
open D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph (GeodesicallyConvex)

variable {α V : Type*} [DecidableEq α] {G : SimpleGraph V}

/-- Change one coordinate of a cube label. -/
def toggle (i : α) (x : Finset α) : Finset α :=
  x ∆ {i}

/-- Every pair of distinct downward edges at a label completes a downward square. -/
def LabelQuadrangle (L : Set (Finset α)) (r : Finset α) : Prop :=
  ∀ ⦃y : Finset α⦄ ⦃i j : α⦄, i ≠ j → i ∈ r ∆ y → j ∈ r ∆ y →
    y ∈ L → toggle i y ∈ L → toggle j y ∈ L → toggle j (toggle i y) ∈ L

/-- The quadrangle condition evaluated on graph distances from a root. -/
def RootedQuadrangle (G : SimpleGraph V) (r : V) : Prop :=
  ∀ ⦃y x₁ x₂ : V⦄, x₁ ≠ x₂ → G.Adj y x₁ → G.Adj y x₂ →
    G.dist r x₁ + 1 = G.dist r y → G.dist r x₂ + 1 = G.dist r y →
    ∃ z, G.Adj x₁ z ∧ G.Adj x₂ z ∧ G.dist r z + 2 = G.dist r y

private theorem toggle_toggle (i : α) (x : Finset α) :
    toggle i (toggle i x) = x :=
  symmDiff_symmDiff_cancel_right _ _

private theorem toggle_comm (i j : α) (x : Finset α) :
    toggle i (toggle j x) = toggle j (toggle i x) :=
  symmDiff_right_comm _ _ _

private theorem diff_toggle (i : α) (x : Finset α) :
    x ∆ toggle i x = {i} :=
  symmDiff_symmDiff_cancel_left _ _

private theorem diff_toggle_toggle (i j : α) (x : Finset α) :
    x ∆ toggle j (toggle i x) = ({i} : Finset α) ∆ {j} := by
  rw [toggle, ← symmDiff_assoc, diff_toggle]

private theorem diff_translate (b x y : Finset α) :
    (b ∆ x) ∆ (b ∆ y) = x ∆ y := by
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]

private theorem mem_diff_toggle_iff {i j : α} {r y : Finset α} :
    i ∈ r ∆ toggle j y ↔ if i = j then i ∉ r ∆ y else i ∈ r ∆ y := by
  rw [toggle, ← symmDiff_assoc]
  by_cases h : i = j <;> simp [Finset.mem_symmDiff, h]

private theorem mem_diff_toggle_of_ne {i j : α} {r y : Finset α} (h : i ≠ j) :
    i ∈ r ∆ toggle j y ↔ i ∈ r ∆ y := by
  rw [mem_diff_toggle_iff, ite_eq_right h]

private theorem toggle_root_diff (a : α) (w y : Finset α) :
    toggle a w ∆ y = w ∆ toggle a y := by
  simp only [toggle, symmDiff_assoc]
  rw [symmDiff_comm ({a} : Finset α) y]

private theorem symmDiff_singleton_insert {i : α} {s : Finset α} (hi : i ∉ s) :
    s ∆ {i} = insert i s := by
  ext j
  by_cases h : j = i
  · subst j
    simp [Finset.mem_symmDiff, hi]
  · simp [Finset.mem_symmDiff, h]

private theorem card_diff_toggle_add_one_iff {i : α} {r y : Finset α} :
    (r ∆ toggle i y).card + 1 = (r ∆ y).card ↔ i ∈ r ∆ y := by
  rw [show r ∆ toggle i y = toggle i (r ∆ y) by simp only [toggle, symmDiff_assoc]]
  let s := r ∆ y
  change (toggle i s).card + 1 = s.card ↔ i ∈ s
  by_cases hi : i ∈ s
  · have he : toggle i s = s.erase i := by
      ext j
      by_cases hj : j = i <;>
        simp [toggle, Finset.mem_symmDiff, Finset.mem_erase, hj, hi]
    rw [he]
    exact ⟨fun _ => hi, fun _ => Finset.card_erase_add_one hi⟩
  · rw [toggle, symmDiff_singleton_insert hi, Finset.card_insert_of_notMem hi]
    exact ⟨fun h => by omega, fun h => (hi h).elim⟩

private theorem exists_toggle_of_card_one {x y : Finset α} (h : (x ∆ y).card = 1) :
    ∃ i, y = toggle i x := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  exact ⟨i, calc
    y = x ∆ (x ∆ y) := (symmDiff_symmDiff_cancel_left x y).symm
    _ = toggle i x := congrArg (x ∆ ·) hi⟩

/-- Distance-preserving cube labels identify the graph and label quadrangle conditions. -/
theorem rootedQuadrangle_iff_labelQuadrangle (label : V ↪ Finset α)
    (hIso : ∀ x y, G.dist x y = (label x ∆ label y).card) (r : V) :
    RootedQuadrangle G r ↔ LabelQuadrangle (Set.range label) (label r) := by
  have adj_iff (x y : V) : G.Adj x y ↔ (label x ∆ label y).card = 1 := by
    rw [← hIso x y, dist_eq_one_iff_adj]
  have desc {y x : V} (hAdj : G.Adj y x) (hRank : G.dist r x + 1 = G.dist r y) :
      ∃ i ∈ label r ∆ label y, label x = toggle i (label y) := by
    obtain ⟨i, hi⟩ := exists_toggle_of_card_one ((adj_iff y x).mp hAdj)
    rw [hIso r x, hIso r y, hi] at hRank
    exact ⟨i, card_diff_toggle_add_one_iff.mp hRank, hi⟩
  constructor
  · intro h y i j hij hi hj hy hxi hxj
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨x₁, hx₁⟩ := hxi
    obtain ⟨x₂, hx₂⟩ := hxj
    have hr₁ : G.dist r x₁ + 1 = G.dist r y := by
      rw [hIso r x₁, hIso r y, hx₁]
      exact card_diff_toggle_add_one_iff.mpr hi
    have hr₂ : G.dist r x₂ + 1 = G.dist r y := by
      rw [hIso r x₂, hIso r y, hx₂]
      exact card_diff_toggle_add_one_iff.mpr hj
    have hne : x₁ ≠ x₂ := by
      intro hEq
      have h : toggle i (label y) = toggle j (label y) :=
        hx₁.symm.trans ((congrArg label hEq).trans hx₂)
      have hm : i ∈ label y ∆ toggle j (label y) := by rw [← h, diff_toggle]; simp
      exact hij (by simpa only [diff_toggle, Finset.mem_singleton] using hm)
    have ha₁ : G.Adj y x₁ := (adj_iff y x₁).mpr (by rw [hx₁, diff_toggle]; simp)
    have ha₂ : G.Adj y x₂ := (adj_iff y x₂).mpr (by rw [hx₂, diff_toggle]; simp)
    obtain ⟨z, hz₁, hz₂, hzr⟩ := h hne ha₁ ha₂ hr₁ hr₂
    obtain ⟨k, _, hk⟩ := desc hz₁ (by omega)
    obtain ⟨l, hlr, hl⟩ := desc hz₂ (by omega)
    have hjl : j ≠ l := by
      intro he
      subst l
      rw [hx₂, mem_diff_toggle_iff, ite_eq_left rfl] at hlr
      exact hlr hj
    have hm : j ∈ label y ∆ label z := by
      rw [hl, hx₂, diff_toggle_toggle]
      simp [Finset.mem_symmDiff, hjl]
    rw [hk, hx₁, diff_toggle_toggle] at hm
    have hjk : j = k := by
      simpa [Finset.mem_symmDiff, hij.symm] using hm
    exact ⟨z, by rw [hk, hx₁, hjk]⟩
  · intro h y x₁ x₂ hne ha₁ ha₂ hr₁ hr₂
    obtain ⟨i, hi, hx₁⟩ := desc ha₁ hr₁
    obtain ⟨j, hj, hx₂⟩ := desc ha₂ hr₂
    have hij : i ≠ j := by
      intro he
      subst j
      exact hne (label.injective (hx₁.trans hx₂.symm))
    obtain ⟨z, hz⟩ := h hij hi hj ⟨y, rfl⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    have hz₁ : label z = toggle j (label x₁) := by rw [hz, hx₁]
    have hz₂ : label z = toggle i (label x₂) := by rw [hz, hx₂, toggle_comm]
    have hDown : G.dist r z + 1 = G.dist r x₁ := by
      rw [hIso r z, hIso r x₁, hz₁]
      apply card_diff_toggle_add_one_iff.mpr
      rwa [hx₁, mem_diff_toggle_of_ne hij.symm]
    exact ⟨z, (adj_iff x₁ z).mpr (by rw [hz₁, diff_toggle]; simp),
      (adj_iff x₂ z).mpr (by rw [hz₂, diff_toggle]; simp), by omega⟩

private theorem exists_downward_toggle_in_range (label : V ↪ Finset α)
    (hIso : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {r y : Finset α} (hr : r ∈ Set.range label) (hy : y ∈ Set.range label)
    (hry : r ≠ y) :
    ∃ i ∈ r ∆ y, toggle i y ∈ Set.range label := by
  classical
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨y, rfl⟩ := hy
  have hPos : G.dist y r ≠ 0 := by
    simpa [hIso, Finset.card_eq_zero, Finset.symmDiff_eq_empty] using hry.symm
  have hReach : G.Reachable y r := Reachable.of_dist_ne_zero hPos
  obtain ⟨p, hp⟩ := hReach.exists_walk_length_eq_dist
  have hNotNil : ¬p.Nil := fun hn => hry (congrArg label hn.eq.symm)
  have hAdj := p.adj_snd hNotNil
  have hAdjDist := dist_eq_one_iff_adj.mpr hAdj
  have hSplit : p.tail.length + 1 = G.dist y r := by
    rw [p.length_tail_add_one hNotNil, hp]
  have hLe := G.dist_le p.tail
  have hTriangle := hAdj.reachable.dist_triangle_left r
  have hDown : G.dist r p.snd + 1 = G.dist r y := by
    rw [dist_comm (u := r) (v := p.snd), dist_comm (u := r) (v := y)]
    omega
  obtain ⟨i, hi⟩ := exists_toggle_of_card_one ((hIso y p.snd).symm.trans hAdjDist)
  rw [hIso r p.snd, hIso r y, hi] at hDown
  exact ⟨i, card_diff_toggle_add_one_iff.mp hDown, ⟨p.snd, hi⟩⟩

private theorem split_differences {x z y : Finset α}
    (h : (x ∆ z).card + (z ∆ y).card = (x ∆ y).card) :
    x ∆ z ⊆ x ∆ y := by
  let A := x ∆ z
  let B := z ∆ y
  have hDiff : A ∆ B = x ∆ y := by
    dsimp [A, B]
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  have hSum : A.card + B.card = (A ∆ B).card := by rw [hDiff]; exact h
  have hUnion := Finset.card_union_add_card_inter A B
  have hLe : (A ∆ B).card ≤ (A ∪ B).card :=
    Finset.card_le_card Finset.symmDiff_subset_union
  have hDisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (by omega))
  rw [← hDiff, Finset.symmDiff_eq_union hDisj]
  exact Finset.subset_union_left

private theorem face_image_convex (label : V ↪ Finset α)
    (hIso : ∀ x y, G.dist x y = (label x ∆ label y).card)
    (base directions : Finset α) :
    GeodesicallyConvex ((⊤ : G.Subgraph).induce {x | base ∆ label x ⊆ directions}) := by
  classical
  intro x y hx hy p hp
  apply p.toSubgraph_le_induce_support.trans
  apply Subgraph.induce_mono_right
  intro z hz
  have hz' : z ∈ p.support := hz
  have hlen : (p.takeUntil z hz').length + (p.dropUntil z hz').length = G.dist x y := by
    rw [← Walk.length_append, Walk.take_spec, hp]
  have h₁ := G.dist_le (p.takeUntil z hz')
  have h₂ := G.dist_le (p.dropUntil z hz')
  have h₃ := (show G.Reachable x z from ⟨p.takeUntil z hz'⟩).dist_triangle_left y
  have hBetween : G.dist x z + G.dist z y = G.dist x y := by omega
  rw [hIso x z, hIso z y, hIso x y] at hBetween
  have hx' : base ∆ label x ⊆ directions := hx
  have hy' : base ∆ label y ⊆ directions := hy
  have hxy : label x ∆ label y ⊆ directions := by
    rw [← diff_translate base (label x) (label y)]
    intro i hi
    exact Finset.union_subset hx' hy' (Finset.symmDiff_subset_union hi)
  change base ∆ label z ⊆ directions
  have hShift : (base ∆ label x) ∆ (label x ∆ label z) = base ∆ label z := by
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  have hxz : label x ∆ label z ⊆ directions := by
    intro i hi
    exact hxy (split_differences hBetween hi)
  rw [← hShift]
  intro i hi
  exact Finset.union_subset hx' hxz (Finset.symmDiff_subset_union hi)

private theorem exists_face_offsets {L : Set (Finset α)} {w v : Finset α}
    (step : ∀ ⦃r y⦄, r ∈ L → y ∈ L → r ≠ y → ∃ i ∈ r ∆ y, toggle i y ∈ L)
    (hv : v ∈ L) (hEdge : (w ∆ v).card = 1)
    (hGood : LabelQuadrangle L w) (hBad : ¬ LabelQuadrangle L v) :
    ∃ base directions missing : Finset α, directions.card = 3 ∧
      missing ⊆ directions ∧ ∀ s ⊆ directions, base ∆ s ∈ L ↔ s ≠ missing := by
  classical
  obtain ⟨a, rfl⟩ := exists_toggle_of_card_one hEdge
  let Failure (y : Finset α) : Prop :=
    ∃ j, a ≠ j ∧ a ∈ toggle a w ∆ y ∧ j ∈ toggle a w ∆ y ∧
      y ∈ L ∧ toggle a y ∈ L ∧ toggle j y ∈ L ∧ toggle j (toggle a y) ∉ L
  -- Only the direction of the edge between the roots can change its orientation.
  have hSome : ∃ y, Failure y := by
    by_contra hNone
    apply hBad
    intro y i j hij hi hj hy hxi hxj
    by_contra hMiss
    by_cases hia : i = a
    · subst i
      exact hNone ⟨y, j, hij, hi, hj, hy, hxi, hxj, hMiss⟩
    by_cases hja : j = a
    · subst j
      exact hNone ⟨y, i, hij.symm, hj, hi, hy, hxj, hxi, by
        rw [toggle_comm]
        exact hMiss⟩
    have hiw : i ∈ w ∆ y := by
      rwa [toggle_root_diff, mem_diff_toggle_of_ne hia] at hi
    have hjw : j ∈ w ∆ y := by
      rwa [toggle_root_diff, mem_diff_toggle_of_ne hja] at hj
    exact hMiss (hGood hij hiw hjw hy hxi hxj)
  have hRank : ∃ n, ∃ y, (w ∆ y).card = n ∧ Failure y := by
    obtain ⟨y, hy⟩ := hSome
    exact ⟨_, y, rfl, hy⟩
  obtain ⟨y, hyRank, j, haj, ha, hj, hy, hya, hyj, hMissing⟩ := Nat.find_spec hRank
  have haAway : a ∉ w ∆ y := by
    rwa [toggle_root_diff, mem_diff_toggle_iff, ite_eq_left rfl] at ha
  have hjToward : j ∈ w ∆ y := by
    rwa [toggle_root_diff, mem_diff_toggle_of_ne haj.symm] at hj
  have hTranslate : toggle a w ∆ toggle a y = w ∆ y := by
    rw [toggle_root_diff, toggle_toggle]
  have hNe : toggle a w ≠ toggle a y := by
    intro he
    rw [← hTranslate, he, symmDiff_self] at hjToward
    exact Finset.notMem_empty _ hjToward
  -- A first step toward the bad root gives a third direction.
  obtain ⟨l, hl, hyl_a⟩ := step hv hya hNe
  rw [hTranslate] at hl
  have hla : l ≠ a := fun he => haAway (he ▸ hl)
  have hlj : l ≠ j := fun he => hMissing (he ▸ hyl_a)
  have hyl : toggle l y ∈ L := by
    have hal : a ∈ w ∆ toggle a y := by rwa [mem_diff_toggle_iff, ite_eq_left rfl]
    have hll : l ∈ w ∆ toggle a y := (mem_diff_toggle_of_ne hla).mpr hl
    have h := hGood hla.symm hal hll hya (by simpa only [toggle_toggle] using hy) hyl_a
    simpa only [toggle_toggle] using h
  have hyl_j : toggle j (toggle l y) ∈ L := hGood hlj hl hjToward hy hyl hyj
  have hya_l : toggle a (toggle l y) ∈ L := by rw [toggle_comm]; exact hyl_a
  -- A missing corner in this parallel square would give a lower-ranked failure.
  have hFull : toggle j (toggle a (toggle l y)) ∈ L := by
    by_contra hMiss
    have hSmall : (w ∆ toggle l y).card < Nat.find hRank := by
      have hDown := card_diff_toggle_add_one_iff.mpr hl
      omega
    apply Nat.find_min hRank hSmall
    exact ⟨toggle l y, rfl, j, haj, (mem_diff_toggle_of_ne hla.symm).mpr ha,
      (mem_diff_toggle_of_ne hlj.symm).mpr hj, hyl, hya_l, hyl_j, hMiss⟩
  refine ⟨y, {a, j, l}, {a, j}, ?_, ?_, ?_⟩
  · have h₁ : a ∉ ({j, l} : Finset α) := by simp [haj, hla.symm]
    have h₂ : j ∉ ({l} : Finset α) := by simp [hlj.symm]
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_singleton]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
  · intro s hs
    have haL : a ∉ ({l} : Finset α) := by simp [hla.symm]
    have hjL : j ∉ ({l} : Finset α) := by simp [hlj.symm]
    have hjAL : j ∉ ({a, l} : Finset α) := by simp [haj.symm, hlj.symm]
    have hjA : j ∉ ({a} : Finset α) := by simp [haj.symm]
    have hPair : y ∆ ({a, j} : Finset α) = toggle j (toggle a y) := by
      simp only [toggle, symmDiff_assoc]
      rw [symmDiff_singleton_insert hjA, Finset.pair_comm a j]
    -- Enumerate the offsets in the powerset of the three varying coordinates.
    have hCases : s = ∅ ∨ s = {l} ∨ s = {j} ∨ s = {j, l} ∨
        s = {a} ∨ s = {a, l} ∨ s = {a, j} ∨ s = {a, j, l} := by
      have hp : s ∈ (insert a (insert j (insert l ∅)) : Finset α).powerset :=
        Finset.mem_powerset.mpr hs
      simp only [Finset.powerset_insert, Finset.powerset_empty, Finset.image_union,
        Finset.image_singleton, Finset.mem_union, Finset.mem_singleton] at hp
      simpa only [Finset.insert_empty, or_assoc] using hp
    refine ⟨?_, fun h => ?_⟩
    · intro h he
      apply hMissing
      rwa [he, hPair] at h
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change y ∆ ⊥ ∈ L
      rwa [symmDiff_bot]
    · exact hyl
    · exact hyj
    · simpa only [toggle, symmDiff_assoc, symmDiff_singleton_insert hjL] using hyl_j
    · exact hya
    · simpa only [toggle, symmDiff_assoc, symmDiff_singleton_insert haL] using hya_l
    · exact (h rfl).elim
    · have hCoords : insert j ({a, l} : Finset α) = {a, j, l} := Finset.insert_comm _ _ _
      simpa only [toggle, symmDiff_assoc, symmDiff_singleton_insert haL,
        symmDiff_singleton_insert hjAL, hCoords] using hFull

/-- A change from a good root to a bad root across an edge yields a 3-face with
one missing label. The other seven offsets embed with their Hamming distances,
and their induced image is geodesically convex in the original graph. -/
theorem exists_convex_punctured_cube_face (label : V ↪ Finset α)
    (hIso : ∀ x y, G.dist x y = (label x ∆ label y).card)
    {w v : V} (hEdge : G.Adj w v)
    (hGood : RootedQuadrangle G w) (hBad : ¬ RootedQuadrangle G v) :
    ∃ base directions missing : Finset α,
      directions.card = 3 ∧ missing ⊆ directions ∧
      (∀ s ⊆ directions, base ∆ s ∈ Set.range label ↔ s ≠ missing) ∧
      (directions.powerset.erase missing).card = 7 ∧
      ∃ e : (↥(directions.powerset.erase missing)) ↪ V,
        (∀ s, label (e s) = base ∆ s.val) ∧
        (∀ s t, G.dist (e s) (e t) = (s.val ∆ t.val).card) ∧
        GeodesicallyConvex ((⊤ : G.Subgraph).induce (Set.range e)) := by
  classical
  obtain ⟨base, directions, missing, hDim, hMissing, hFace⟩ := exists_face_offsets
    (L := Set.range label)
    (by
      intro r y hr hy hne
      exact exists_downward_toggle_in_range label hIso hr hy hne)
    ⟨v, rfl⟩
    ((hIso w v).symm.trans (dist_eq_one_iff_adj.mpr hEdge))
    ((rootedQuadrangle_iff_labelQuadrangle label hIso w).mp hGood)
    (fun h => hBad ((rootedQuadrangle_iff_labelQuadrangle label hIso v).mpr h))
  let offsets := directions.powerset.erase missing
  have hOffset (s : ↥offsets) : ∃ x, label x = base ∆ s.val := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp s.property
    exact (hFace s.val (Finset.mem_powerset.mp hmem)).mpr hne
  let e : ↥offsets ↪ V :=
    ⟨fun s => (hOffset s).choose, by
      intro s t hst
      have heq : base ∆ s.val = base ∆ t.val :=
        (hOffset s).choose_spec.symm.trans
          ((congrArg label hst).trans (hOffset t).choose_spec)
      exact Subtype.ext (symmDiff_right_inj.mp heq)⟩
  have he (s : ↥offsets) : label (e s) = base ∆ s.val := (hOffset s).choose_spec
  refine ⟨base, directions, missing, hDim, hMissing, hFace, ?_, e, he, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr hMissing),
      Finset.card_powerset, hDim]
    decide
  · intro s t
    rw [hIso (e s) (e t), he s, he t, diff_translate]
  · have hRange : Set.range e = {x | base ∆ label x ⊆ directions} := by
      ext x
      change (∃ s, e s = x) ↔ base ∆ label x ⊆ directions
      constructor
      · rintro ⟨s, rfl⟩
        rw [he s, symmDiff_symmDiff_cancel_left]
        exact Finset.mem_powerset.mp (Finset.mem_erase.mp s.property).2
      · intro hx
        have hxLabel : base ∆ (base ∆ label x) = label x :=
          symmDiff_symmDiff_cancel_left _ _
        have hxNe : base ∆ label x ≠ missing :=
          (hFace _ hx).mp (by rw [hxLabel]; exact ⟨x, rfl⟩)
        let s : ↥offsets :=
          ⟨base ∆ label x, Finset.mem_erase.mpr ⟨hxNe, Finset.mem_powerset.mpr hx⟩⟩
        exact ⟨s, label.injective ((he s).trans hxLabel)⟩
    rw [hRange]
    exact face_image_convex label hIso base directions

end D5.S3.Combinatorics.Graph.Distances.YanCubeFace

end

section

/-! Rooted quadrangles at medico vertices and edges between good and bad roots. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.YanRooted

open SimpleGraph
open MedicoConvexSubgraph (Between Medico)
open YanCubeFace (RootedQuadrangle)

variable {V : Type*} {G : SimpleGraph V}

/-- The median of the root and two distinct lower neighbors completes their downward square. -/
theorem rootedQuadrangle_of_medico {r : V} (hr : Medico G r) : RootedQuadrangle G r := by
  intro y x₁ x₂ hne ha₁ ha₂ hd₁ hd₂
  have hry : G.Reachable r y := Reachable.of_dist_ne_zero (by omega)
  have hrx₁ := hry.trans ha₁.reachable
  have hrx₂ := hry.trans ha₂.reachable
  have hRank : G.dist r x₁ = G.dist r x₂ := by omega
  have hne₁ : r ≠ x₁ := by
    intro h
    have hZero := hrx₁.dist_eq_zero_iff.mpr h
    exact hne (h.symm.trans (hrx₂.dist_eq_zero_iff.mp (hRank.symm.trans hZero)))
  have hne₂ : r ≠ x₂ := by
    intro h
    exact hne₁ (hrx₁.dist_eq_zero_iff.mp (hRank.trans (hrx₂.dist_eq_zero_iff.mpr h)))
  obtain ⟨z, ⟨hz₁, hz₂, hz₁₂⟩, _⟩ := hr hne₁ hne₂ hne
  have hx₁x₂ := ha₁.symm.reachable.trans ha₂.reachable
  have hPos := hx₁x₂.pos_dist_of_ne hne
  have hBound := ha₁.symm.reachable.dist_triangle_left x₂
  rw [dist_eq_one_iff_adj.mpr ha₁.symm, dist_eq_one_iff_adj.mpr ha₂] at hBound
  -- The median has equal distances to the two lower neighbors. Their sum is at most two.
  unfold Between at hz₁ hz₂ hz₁₂
  rw [dist_comm (u := x₁) (v := z)] at hz₁₂
  have hzAdj₁ : G.Adj z x₁ := dist_eq_one_iff_adj.mp (by omega)
  have hzAdj₂ : G.Adj z x₂ := dist_eq_one_iff_adj.mp (by omega)
  exact ⟨z, hzAdj₁.symm, hzAdj₂.symm, by omega⟩

/-- A walk from a good root to a bad root contains a good-to-bad edge. -/
theorem exists_adj_good_bad_of_connected (hconn : G.Connected) {good bad : V}
    (hGood : RootedQuadrangle G good) (hBad : ¬ RootedQuadrangle G bad) :
    ∃ u v, G.Adj u v ∧ RootedQuadrangle G u ∧ ¬ RootedQuadrangle G v := by
  classical
  obtain ⟨p⟩ := hconn good bad
  revert hGood hBad
  induction p with
  | nil => exact fun hGood hBad => (hBad hGood).elim
  | @cons u v _ hAdj _ ih =>
    intro hGood hBad
    by_cases hNext : RootedQuadrangle G v
    · exact ih hNext hBad
    · exact ⟨u, v, hAdj, hGood, hNext⟩

end D5.S3.Combinatorics.Graph.Distances.YanRooted

end

section

/-! A rooted quadrangle condition supplies the unique medians with that root
in a graph with isometric cube labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.YanModular

open SimpleGraph
open MedicoConvexSubgraph (Between Median)
open YanCubeFace (RootedQuadrangle)
open MedicoPartialCube (card_symmDiff_eq_card_sdiff_add eq_inter_of_card_symmDiff)

variable {α V : Type*} [DecidableEq α] {G : SimpleGraph V}

private theorem dist_le_of_adj {a b : V} (hab : G.Adj a b) (c : V) :
    G.dist a c ≤ 1 + G.dist b c := by
  simpa only [dist_eq_one_iff_adj.mpr hab] using hab.reachable.dist_triangle_left c

private theorem exists_neighbor_toward (hconn : G.Connected) {a b : V} (hne : a ≠ b) :
    ∃ p, G.Adj a p ∧ G.dist p b + 1 = G.dist a b := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
  have hnonempty : ¬w.Nil := fun h => hne h.eq
  have hAdj := w.adj_snd hnonempty
  have hTail := w.length_tail_add_one hnonempty
  have hUpper := G.dist_le w.tail
  have hLower := dist_le_of_adj hAdj b
  exact ⟨w.snd, hAdj, by omega⟩

private theorem median_of_descending_step (hconn : G.Connected) {r x a y m : V}
    (hxa : G.Adj x a) (hax : G.dist r a + 1 = G.dist r x)
    (hay : G.dist a y + 1 = G.dist x y) (hm : Median G r a y m) :
    Median G r x y m := by
  obtain ⟨hra, hry, haym⟩ := hm
  unfold Between at hra haym
  have hUpper := dist_le_of_adj hxa m
  have hLower := hconn.dist_triangle (u := x) (v := m) (w := y)
  rw [dist_comm (u := m) (v := a)] at hra
  have hxm : G.dist x m = G.dist a m + 1 := by omega
  refine ⟨?_, hry, ?_⟩
  · unfold Between
    rw [dist_comm (u := m) (v := x)]
    omega
  · unfold Between
    omega

private theorem exists_median_of_rank_step (hconn : G.Connected) {r : V}
    (hQuad : RootedQuadrangle G r)
    (hStep : ∀ ⦃a b : V⦄, G.Adj a b →
      G.dist r b + 1 = G.dist r a ∨ G.dist r a + 1 = G.dist r b)
    (x y : V) : ∃ m, Median G r x y m := by
  induction x using (measure (fun x => G.dist x y)).wf.induction with
  | h x ih =>
    by_cases hxy : x = y
    · subst x
      exact ⟨y, by simp [Median, Between]⟩
    obtain ⟨a, hxa, hay⟩ := exists_neighbor_toward hconn hxy
    have haSmall : G.dist a y < G.dist x y := by omega
    obtain ⟨m, hm⟩ := ih a haSmall
    rcases hStep hxa with hDown | hUp
    · exact ⟨m, median_of_descending_step hconn hxa hDown hay hm⟩
    by_cases hma : m = a
    · subst m
      have h := hm.2.1
      unfold Between at h
      exact ⟨x, ⟨by simp [Between], by unfold Between; omega, by simp [Between]⟩⟩
    -- The median for (r, a, y) supplies a descending step from a toward y.
    obtain ⟨b, hab, hbm⟩ := exists_neighbor_toward hconn (Ne.symm hma)
    obtain ⟨hra, _, haym⟩ := hm
    unfold Between at hra haym
    rw [dist_comm (u := m) (v := a)] at hra
    have hrbUpper := hconn.dist_triangle (u := r) (v := m) (w := b)
    rw [dist_comm (u := m) (v := b)] at hrbUpper
    have hrbLower := hconn.dist_triangle (u := r) (v := b) (w := a)
    rw [dist_eq_one_iff_adj.mpr hab.symm] at hrbLower
    have hrb : G.dist r b + 1 = G.dist r a := by omega
    have hbyUpper := hconn.dist_triangle (u := b) (v := m) (w := y)
    have hbyLower := dist_le_of_adj hab y
    have hby : G.dist b y + 1 = G.dist a y := by omega
    have hxb : x ≠ b := by
      intro he
      rw [he] at hay
      omega
    -- Complete the quadrangle to get a descending step from x toward y.
    obtain ⟨z, hxz, hbz, hzr⟩ := hQuad hxb hxa.symm hab hUp hrb
    have hzyUpper := dist_le_of_adj hbz.symm y
    have hzyLower := dist_le_of_adj hxz y
    have hzy : G.dist z y + 1 = G.dist x y := by omega
    have hzSmall : G.dist z y < G.dist x y := by omega
    obtain ⟨n, hn⟩ := ih z hzSmall
    exact ⟨n, median_of_descending_step hconn hxz (by omega) hzy hn⟩

/-- The quadrangle condition at one root gives a unique median for each triple
containing that root. The root and the isometric labelling give connectedness.
The graph and the coordinate type may be infinite. -/
theorem existsUnique_median_of_rootedQuadrangle
    (label : V ↪ Finset α) (hIso : ∀ a b, G.dist a b = (label a ∆ label b).card)
    {r : V} (hQuad : RootedQuadrangle G r) (x y : V) :
    ∃! m, Median G r x y m := by
  have hconn : G.Connected :=
    { preconnected := by
        intro a b
        by_cases hab : a = b
        · subst b
          exact Reachable.rfl
        · apply Reachable.of_dist_ne_zero
          rw [hIso a b]
          intro hZero
          exact hab (label.injective (Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp hZero)))
      nonempty := ⟨r⟩ }
  let shifted (v : V) := label r ∆ label v
  have hRank (v : V) : G.dist r v = (shifted v).card := hIso r v
  have hDist (a b : V) : G.dist a b = (shifted a ∆ shifted b).card := by
    rw [hIso a b]
    dsimp [shifted]
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]
  have hStep ⦃a b : V⦄ (hab : G.Adj a b) :
      G.dist r b + 1 = G.dist r a ∨ G.dist r a + 1 = G.dist r b := by
    have hOne := (hDist a b).symm.trans (dist_eq_one_iff_adj.mpr hab)
    rw [card_symmDiff_eq_card_sdiff_add] at hOne
    have ha := Finset.card_sdiff_add_card_inter (shifted a) (shifted b)
    have hb := Finset.card_sdiff_add_card_inter (shifted b) (shifted a)
    rw [Finset.inter_comm (shifted b) (shifted a)] at hb
    rw [hRank a, hRank b]
    omega
  have hLabel {m : V} (hm : Median G r x y m) : shifted m = shifted x ∩ shifted y := by
    obtain ⟨hx, hy, hxy⟩ := hm
    unfold Between at hx hy hxy
    rw [hRank m, hDist m x, hRank x] at hx
    rw [hRank m, hDist m y, hRank y] at hy
    rw [hDist x m, hDist m y, hDist x y] at hxy
    exact eq_inter_of_card_symmDiff hx hy hxy
  obtain ⟨m, hm⟩ := exists_median_of_rank_step hconn hQuad hStep x y
  refine ⟨m, hm, fun n hn => label.injective ?_⟩
  exact symmDiff_right_inj.mp ((hLabel hn).trans (hLabel hm).symm)

end D5.S3.Combinatorics.Graph.Distances.YanModular

end
