/- GID: D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.claim; result=D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.result; claim=D5/S3/Combinatorics/Graph/Domination/MellaPasotti27Refutation.claim
   digest: The 27-vertex path has no extended irregular dominating labelling with at most 15 labels. -/

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Mella–Pasotti, Conjecture 6.2 at 27 vertices

An exact matching obstruction for the 15-label assertion in
arXiv:2410.04782v1, Definition 1.1 and Conjecture 6.2 (issue #9490).
-/

namespace MellaPasotti27

private structure State where
  endpoints : List ℕ
  centres : List ℕ

private def State.place (s : State) (g c : ℕ) : State :=
  ⟨(c - g) :: (c + g) :: s.endpoints, c :: s.centres⟩

private def Admissible (s : State) (g c : ℕ) : Prop :=
  g ≤ c ∧ c + g ≤ 26 ∧ c ∉ s.centres ∧
    c - g ∉ s.endpoints ∧ c + g ∉ s.endpoints

private def extend (g : ℕ) (s : State) : List State :=
  ((List.range' g (27 - 2*g)).filter fun c =>
    !s.centres.contains c && !s.endpoints.contains (c-g) && !s.endpoints.contains (c+g)
    ).map (s.place g)

private theorem mem_extend (g : ℕ) (s t : State) :
    t ∈ extend g s ↔ ∃ c, Admissible s g c ∧ s.place g c = t := by
  simp only [extend, List.mem_map, List.mem_filter, List.mem_range'_1,
    Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    Admissible]
  constructor
  · rintro ⟨c, ⟨⟨hc, hc'⟩, ⟨h₁, h₂⟩, h₃⟩, rfl⟩
    exact ⟨c, ⟨hc, by omega, h₁, h₂, h₃⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hc', h₁, h₂, h₃⟩, rfl⟩
    exact ⟨c, ⟨⟨hc, by omega⟩, ⟨h₁, h₂⟩, h₃⟩, rfl⟩

private def search (gaps : List ℕ) (frontier : List State) : List State :=
  match gaps with
  | [] => frontier
  | g :: gs => search gs (frontier.flatMap (extend g))

private def CanPlace (gaps : List ℕ) (s : State) : Prop :=
  match gaps with
  | [] => True
  | g :: gs => ∃ c, Admissible s g c ∧ CanPlace gs (s.place g c)

-- Exact recurrence: every surviving state has a legal predecessor, and
-- every legal extension of a predecessor occurs in the next frontier.
private theorem search_iff (gaps : List ℕ) (frontier : List State) :
    (∃ t, t ∈ search gaps frontier) ↔ ∃ s ∈ frontier, CanPlace gaps s := by
  induction gaps generalizing frontier with
  | nil => simp [search, CanPlace]
  | cons g gs ih =>
    rw [search, ih]
    simp only [List.mem_flatMap, mem_extend, CanPlace]
    constructor
    · rintro ⟨_, ⟨s, hs, c, hc, rfl⟩, hmore⟩
      exact ⟨s, hs, c, hc, hmore⟩
    · rintro ⟨s, hs, c, hc, hmore⟩
      exact ⟨_, ⟨s, hs, c, hc, rfl⟩, hmore⟩

private theorem search_empty (gaps : List ℕ) (s : State)
    (h : search gaps [s] = []) : ¬ CanPlace gaps s := by
  intro hc
  obtain ⟨t, ht⟩ := (search_iff gaps [s]).mpr ⟨s, by simp, hc⟩
  simp [h] at ht

private def State.reflect (s : State) : State :=
  ⟨s.endpoints.map (26 - ·), s.centres.map (26 - ·)⟩

private def State.Bounded (s : State) : Prop :=
  (∀ x ∈ s.endpoints, x ≤ 26) ∧ (∀ x ∈ s.centres, x ≤ 26)

private theorem canPlace_perm (gaps : List ℕ) {s t : State}
    (he : s.endpoints.Perm t.endpoints) (hm : s.centres.Perm t.centres)
    (h : CanPlace gaps s) : CanPlace gaps t := by
  induction gaps generalizing s t with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨c, ⟨hl, hr, hn, hL, hR⟩, ht⟩ := h
    exact ⟨c, ⟨hl, hr, mt hm.mem_iff.mpr hn, mt he.mem_iff.mpr hL,
      mt he.mem_iff.mpr hR⟩, ih (he.cons _ |>.cons _) (hm.cons _) ht⟩

private theorem bounded_place {s : State} {g c : ℕ}
    (hb : s.Bounded) (hr : c + g ≤ 26) : (s.place g c).Bounded := by
  simp only [State.Bounded, State.place, List.mem_cons, forall_eq_or_imp]
  exact ⟨⟨by omega, hr, hb.1⟩, by omega, hb.2⟩

private theorem reflect_place {s t : State} {g c : ℕ} (hl : g ≤ c)
    (hr : c + g ≤ 26) (he : s.reflect.endpoints.Perm t.endpoints)
    (hm : s.reflect.centres.Perm t.centres) :
    (s.place g c).reflect.endpoints.Perm (t.place g (26-c)).endpoints ∧
    (s.place g c).reflect.centres.Perm (t.place g (26-c)).centres := by
  have hL : (26-c)-g = 26-(c+g) := by omega
  have hR : (26-c)+g = 26-(c-g) := by omega
  constructor
  · simp only [State.reflect, State.place, List.map_cons, hL, hR]
    exact (he.cons _ |>.cons _).trans (List.Perm.swap _ _ _)
  · exact hm.cons _

private theorem reflect_canPlace (gaps : List ℕ) {s : State}
    (hb : s.Bounded) (h : CanPlace gaps s) :
    CanPlace gaps s.reflect := by
  induction gaps generalizing s with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨c, ⟨hleft, hright, hcentre, hendL, hendR⟩, hrest⟩ := h
    have hcL : (26-c)-g = 26-(c+g) := by omega
    have hcR : (26-c)+g = 26-(c-g) := by omega
    have hmem {xs : List ℕ} (hx : ∀ x ∈ xs, x ≤ 26) {v : ℕ}
        (hv : v ≤ 26) (hn : v ∉ xs) : 26-v ∉ xs.map (26 - ·) := by
      intro he
      obtain ⟨x, hxs, heq⟩ := List.mem_map.mp he
      have := hx x hxs
      obtain rfl : x = v := by omega
      exact hn hxs
    have hadm : Admissible s.reflect g (26-c) :=
      ⟨by omega, by omega, hmem hb.2 (by omega) hcentre,
        hcL ▸ hmem hb.1 hright hendR, hcR ▸ hmem hb.1 (by omega) hendL⟩
    obtain ⟨he, hm⟩ := reflect_place hleft hright (List.Perm.refl s.reflect.endpoints)
      (List.Perm.refl s.reflect.centres)
    exact ⟨26-c, hadm, canPlace_perm gs he hm (ih (bounded_place hb hright) hrest)⟩

private def gaps : List ℕ := [11,10,9,8,7,6,5,4,3,2,1]

private def top13 : State := ⟨[0,26], [13]⟩
private def side12 : State := ⟨[0,24], [12]⟩
private def middle12 : State := ⟨[1,25], [13]⟩
private def bothTop : State := ⟨[0,24,26], [12,13]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem side12_empty : ¬ CanPlace gaps side12 :=
  search_empty _ _ (by rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem bothTop_empty : ¬ CanPlace gaps bothTop :=
  search_empty _ _ (by rfl)

-- Reflection fixes each of the two endpoint sets and exchanges the allowed
-- first centres. Replay only the branch with the smaller centre.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem symmetric_empty (s : State) (c : ℕ)
    (hb : s.Bounded) (hs : s.reflect.endpoints.Perm s.endpoints)
    (hc : s.reflect.centres.Perm s.centres)
    (hfirst : ∀ d, Admissible s 11 d → d = c ∨ d = 26-c)
    (hle : c < 13)
    (hclose : search gaps.tail [s.place 11 c] = []) : ¬ CanPlace gaps s := by
  have close : ¬ CanPlace gaps.tail (s.place 11 c) := search_empty _ _ hclose
  intro h
  obtain ⟨d, hd, hrest⟩ := h
  rcases hfirst _ hd with rfl | rfl
  · exact close hrest
  · obtain ⟨he, hm⟩ := reflect_place hd.1 hd.2.1 hs hc
    have hrev : 26 - (26-c) = c := by omega
    rw [hrev] at he hm
    exact close (canPlace_perm _ he hm (reflect_canPlace _ (bounded_place hb hd.2.1) hrest))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem top13_empty : ¬ CanPlace gaps top13 := by
  apply symmetric_empty top13 12
  · simp [top13, State.Bounded]
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _
  · intro d hd
    simp [Admissible, top13] at hd
    omega
  · decide
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem middle12_empty : ¬ CanPlace gaps middle12 := by
  apply symmetric_empty middle12 11
  · simp [middle12, State.Bounded]
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _
  · intro d hd
    simp [Admissible, middle12] at hd
    omega
  · decide
  · rfl

/-- Definition 1.1 on the path graph. The two embeddings encode distinct
labelled vertices and distinct labels, and the range of the labels includes 0. -/
def HasLabeling (n k : ℕ) : Prop :=
  ∃ (centres : Fin k ↪ Fin n) (labels : Fin k ↪ ℕ),
    (∃ i, labels i = 0) ∧
      ∀ v, ∃ i, (SimpleGraph.pathGraph n).dist (centres i) v = labels i

/-- The value of the minimum asserted by Conjecture 6.2 at n = 27. -/
def claim : Prop := IsLeast {k | HasLabeling 27 k} 15

private theorem walk_distance_bound {n : ℕ} {u v : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk u v) :
    u.val ≤ v.val + w.length ∧ v.val ≤ u.val + w.length := by
  induction w with
  | nil => simp
  | cons ha _ ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rw [SimpleGraph.pathGraph_adj] at ha
    omega

private theorem walk_forward {n : ℕ} (u v : Fin n) (h : u.val ≤ v.val) :
    ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = v.val - u.val := by
  by_cases he : u = v
  · subst v
    exact ⟨.nil, by simp⟩
  · have hne : u.val ≠ v.val := fun heq => he (Fin.ext heq)
    let u' : Fin n := ⟨u.val+1, by omega⟩
    have huu' : (SimpleGraph.pathGraph n).Adj u u' :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have hu' : u'.val = u.val + 1 := rfl
    obtain ⟨w, hw⟩ := walk_forward u' v (by omega)
    exact ⟨.cons huu' w, by rw [SimpleGraph.Walk.length_cons, hw]; omega⟩
termination_by v.val - u.val
decreasing_by omega

private theorem path_distance {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = (v.val - u.val) + (u.val - v.val) := by
  let G := SimpleGraph.pathGraph n
  obtain ⟨p, hp⟩ :=
    (SimpleGraph.preconnected_pathGraph n u v).exists_walk_length_eq_dist
  have ⟨h₁, h₂⟩ := walk_distance_bound p
  rw [hp] at h₁ h₂
  have hupper : G.dist u v ≤ (v.val - u.val) + (u.val - v.val) := by
    by_cases h : u.val ≤ v.val
    · obtain ⟨w, hw⟩ := walk_forward u v h
      have hw' := SimpleGraph.dist_le w
      change G.dist u v ≤ w.length at hw'
      omega
    · obtain ⟨w, hw⟩ := walk_forward v u (by omega)
      have hw' := SimpleGraph.dist_le w.reverse
      rw [SimpleGraph.Walk.length_reverse, hw] at hw'
      change G.dist u v ≤ u.val - v.val at hw'
      omega
  change G.dist u v = _
  change u.val ≤ v.val + G.dist u v at h₁
  change v.val ≤ u.val + G.dist u v at h₂
  omega

-- Select one covering label for each vertex. The selected fibres partition
-- the path, even when two labels physically cover the same vertex.
private structure Assignment (k : ℕ) where
  centres : Fin k ↪ Fin 27
  labels : Fin k ↪ ℕ
  owner : Fin 27 → Fin k
  sound : ∀ v, v.val + labels (owner v) = (centres (owner v)).val ∨
    (centres (owner v)).val + labels (owner v) = v.val

private def Assignment.centre {k : ℕ} (a : Assignment k) (i : Fin k) : ℕ :=
  (a.centres i).val

private def Assignment.fibre {k : ℕ} (a : Assignment k) (i : Fin k) : Finset (Fin 27) :=
  Finset.univ.filter fun v => a.owner v = i

private def Assignment.Owns {k : ℕ} (a : Assignment k) (i : Fin k) (x : ℕ) : Prop :=
  ∃ v ∈ a.fibre i, (v : Fin 27).val = x

private theorem owns_unique {k : ℕ} {a : Assignment k} {i j : Fin k} {x : ℕ}
    (hi : a.Owns i x) (hj : a.Owns j x) : i = j := by
  obtain ⟨u, hu, huv⟩ := hi
  obtain ⟨v, hv, hvv⟩ := hj
  obtain rfl : u = v := Fin.ext (huv.trans hvv.symm)
  simp only [Assignment.fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hu.symm.trans hv

private theorem fibre_bounds {k : ℕ} (a : Assignment k) (i : Fin k) {v : Fin 27}
    (hv : v ∈ a.fibre i) :
    v.val + a.labels i = a.centre i ∨ a.centre i + a.labels i = v.val := by
  have h := a.sound v
  simp only [Assignment.fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simpa only [hv, Assignment.centre] using h

private theorem card_fibre_le_two {k : ℕ} (a : Assignment k) (i : Fin k) :
    (a.fibre i).card ≤ 2 := by
  apply (Finset.card_le_card_of_injOn
    (f := fun (x : Fin 27) => x.val)
    (t := {a.centre i - a.labels i, a.centre i + a.labels i})
    (fun v hv => ?_) (fun _ _ _ _ => Fin.ext)).trans Finset.card_le_two
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases fibre_bounds a i hv with hl | hr
  · exact Or.inl (by omega)
  · exact Or.inr hr.symm

private structure AssignedPair {k : ℕ} (a : Assignment k) (i : Fin k) : Prop where
  positive : 0 < a.labels i
  left_bound : a.labels i ≤ a.centre i
  right_bound : a.centre i + a.labels i ≤ 26
  left_owned : a.Owns i (a.centre i - a.labels i)
  right_owned : a.Owns i (a.centre i + a.labels i)

private theorem assigned_pair {k : ℕ} (a : Assignment k) (i : Fin k)
    (h : 2 ≤ (a.fibre i).card) : AssignedPair a i := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp h
  have hne' : u.val ≠ v.val := fun he => hne (Fin.ext he)
  have makePair {x y : Fin 27} (hx : x ∈ a.fibre i) (hy : y ∈ a.fibre i)
      (hxy : x.val ≠ y.val) (hl : x.val + a.labels i = a.centre i)
      (hr : a.centre i + a.labels i = y.val) : AssignedPair a i :=
    ⟨by omega, by omega, by omega, ⟨x, hx, by omega⟩, ⟨y, hy, hr.symm⟩⟩
  rcases fibre_bounds a i hu with hL | hR <;> rcases fibre_bounds a i hv with hL' | hR'
  · omega
  · exact makePair hu hv hne' hL hR'
  · exact makePair hv hu hne'.symm hL' hR
  · omega

private theorem double_top_conflict {k : ℕ} {a : Assignment k} {i j : Fin k}
    (hi : a.labels i = 12) (hj : a.labels j = 13)
    (pi : AssignedPair a i) (pj : AssignedPair a j) : False := by
  have hne : i ≠ j := by
    intro h
    subst j
    omega
  have hcentre : a.centre i ≠ a.centre j :=
    fun h => hne (a.centres.injective (Fin.ext h))
  have ciL := pi.left_bound
  have ciR := pi.right_bound
  have cjL := pj.left_bound
  have cjR := pj.right_bound
  have cj : a.centre j = 13 := by omega
  have ci : a.centre i = 12 ∨ a.centre i = 14 := by omega
  rcases ci with ci | ci
  · have hij : a.centre i - a.labels i = a.centre j - a.labels j := by omega
    exact hne (owns_unique (hij ▸ pi.left_owned) pj.left_owned)
  · have hij : a.centre i + a.labels i = a.centre j + a.labels j := by omega
    exact hne (owns_unique (hij ▸ pi.right_owned) pj.right_owned)

private def Assignment.doubleLabels {k : ℕ} (a : Assignment k) : Finset ℕ :=
  (Finset.univ.filter fun i => 2 ≤ (a.fibre i).card).map a.labels

private theorem mem_doubleLabels {k : ℕ} (a : Assignment k) {g : ℕ} :
    g ∈ a.doubleLabels ↔ ∃ i, a.labels i = g ∧ 2 ≤ (a.fibre i).card := by
  simp only [Assignment.doubleLabels, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => and_comm

private theorem double_label_range {k : ℕ} (a : Assignment k) {g : ℕ}
    (hg : g ∈ a.doubleLabels) : 1 ≤ g ∧ g ≤ 13 := by
  obtain ⟨i, rfl, hi⟩ := (mem_doubleLabels a).mp hg
  obtain ⟨h₀, h₁, h₂, _, _⟩ := assigned_pair a i hi
  omega

private theorem top_labels_exclusive {k : ℕ} (a : Assignment k)
    (h₁₂ : 12 ∈ a.doubleLabels) (h₁₃ : 13 ∈ a.doubleLabels) : False := by
  obtain ⟨i, hi, pi⟩ := (mem_doubleLabels a).mp h₁₂
  obtain ⟨j, hj, pj⟩ := (mem_doubleLabels a).mp h₁₃
  exact double_top_conflict hi hj (assigned_pair a i pi) (assigned_pair a j pj)

private theorem capacity {k : ℕ} (a : Assignment k) (hk : k ≤ 15) :
    k = 15 ∧ (∀ i, (a.fibre i).Nonempty) ∧
      (∀ g, 1 ≤ g → g ≤ 11 → g ∈ a.doubleLabels) ∧
      (12 ∈ a.doubleLabels ∨ 13 ∈ a.doubleLabels) := by
  let active := Finset.univ.filter fun i => 1 ≤ (a.fibre i).card
  have hactive : active.card ≤ k := by
    simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k)))
  have hpartition : 27 = ∑ i, (a.fibre i).card := by
    simpa only [Assignment.fibre, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := a.owner)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  have hpoint (i : Fin k) : (a.fibre i).card ≤
      (if 1 ≤ (a.fibre i).card then 1 else 0) + (if 2 ≤ (a.fibre i).card then 1 else 0) := by
    have hb := card_fibre_le_two a i
    split <;> split <;> omega
  have htotal : 27 ≤ active.card + a.doubleLabels.card := by
    rw [hpartition, Assignment.doubleLabels, Finset.card_map]
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hcard : 12 ≤ a.doubleLabels.card := by omega
  let allowed : Finset ℕ := if 13 ∈ a.doubleLabels then insert 13 (Finset.Icc 1 11) else Finset.Icc 1 12
  have hallowed : a.doubleLabels ⊆ allowed := by
    intro g hg
    obtain ⟨h₁, h₂⟩ := double_label_range a hg
    by_cases h : 13 ∈ a.doubleLabels
    · have hn : g ≠ 12 := by
        rintro rfl
        exact top_labels_exclusive a hg h
      simp [allowed, h, Finset.mem_insert, Finset.mem_Icc]
      omega
    · have hn : g ≠ 13 := by rintro rfl; exact h hg
      simp [allowed, h, Finset.mem_Icc]
      omega
  have hallowedCard : allowed.card = 12 := by
    by_cases h : 13 ∈ a.doubleLabels
    · have hn : (13 : ℕ) ∉ Finset.Icc 1 11 := by decide
      simp [allowed, h, Finset.card_insert_of_notMem hn]
    · simp [allowed, h]
  have hdoubleCard : a.doubleLabels.card ≤ 12 := hallowedCard ▸ Finset.card_le_card hallowed
  have heq : a.doubleLabels = allowed :=
    Finset.eq_of_subset_of_card_le hallowed (hallowedCard.symm ▸ hcard)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have ha : active = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
    intro i
    have hi : i ∈ active := ha.symm ▸ Finset.mem_univ i
    exact Finset.card_pos.mp (by simpa [active] using hi)
  · intro g h₁ h₂
    rw [heq]
    have hg : g ∈ Finset.Icc 1 11 := Finset.mem_Icc.mpr ⟨h₁, h₂⟩
    by_cases h : 13 ∈ a.doubleLabels
    · simp [allowed, h, hg]
    · simpa [allowed, h] using (show g ∈ Finset.Icc 1 12 from Finset.mem_Icc.mpr ⟨h₁, by omega⟩)
  · by_cases h : 13 ∈ a.doubleLabels
    · exact Or.inr h
    · exact Or.inl (by rw [heq]; simp [allowed, h])

private theorem find_matching {k : ℕ} (a : Assignment k) (gs : List ℕ)
    (hn : gs.Nodup) (s : State)
    (h : ∀ g ∈ gs, ∃ i, a.labels i = g ∧ AssignedPair a i ∧ Admissible s g (a.centre i)) :
    CanPlace gs s := by
  induction gs generalizing s with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨i, hi, pi, ha⟩ := h g (by simp)
    have hn' := List.nodup_cons.mp hn
    refine ⟨a.centre i, ha, ih hn'.2 _ ?_⟩
    intro d hd
    obtain ⟨j, hj, pj, hb⟩ := h d (by simp [hd])
    have hne : j ≠ i := by
      rintro rfl
      exact hn'.1 (hi.symm.trans hj ▸ hd)
    refine ⟨j, hj, pj, hb.1, hb.2.1, ?_, ?_, ?_⟩
    · simp only [State.place, List.mem_cons, not_or]
      exact ⟨fun he => hne (a.centres.injective (Fin.ext he)), hb.2.2.1⟩
    · simp only [State.place, List.mem_cons, not_or]
      have ho : a.Owns j (a.centre j-d) := hj ▸ pj.left_owned
      exact ⟨fun he => hne (owns_unique (he ▸ ho) (hi ▸ pi.left_owned)),
        fun he => hne (owns_unique (he ▸ ho) (hi ▸ pi.right_owned)), hb.2.2.2.1⟩
    · simp only [State.place, List.mem_cons, not_or]
      have ho : a.Owns j (a.centre j+d) := hj ▸ pj.right_owned
      exact ⟨fun he => hne (owns_unique (he ▸ ho) (hi ▸ pi.left_owned)),
        fun he => hne (owns_unique (he ▸ ho) (hi ▸ pi.right_owned)), hb.2.2.2.2⟩

private def Reserves {k : ℕ} (a : Assignment k) (s : State) : Prop :=
  (∀ x ∈ s.endpoints, ∃ i, 12 ≤ a.labels i ∧ a.Owns i x) ∧
    (∀ x ∈ s.centres, ∃ i, 12 ≤ a.labels i ∧ a.centre i = x)

private theorem reserved_matching {k : ℕ} (a : Assignment k) {s : State}
    (hr : Reserves a s) (h : ∀ g, 1 ≤ g → g ≤ 11 → g ∈ a.doubleLabels) :
    CanPlace gaps s := by
  apply find_matching a gaps (by decide) s
  intro g hg
  have hg' : 1 ≤ g ∧ g ≤ 11 := by
    simp only [gaps, List.mem_cons, List.mem_nil_iff, or_false] at hg
    omega
  obtain ⟨i, hi, hc⟩ := (mem_doubleLabels a).mp (h g hg'.1 hg'.2)
  have p := assigned_pair a i hc
  refine ⟨i, hi, p, hi ▸ p.left_bound, hi ▸ p.right_bound, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨j, hj, he⟩ := hr.2 _ hm
    obtain rfl : j = i := a.centres.injective (Fin.ext he)
    omega
  · intro hm
    obtain ⟨j, hj, ho⟩ := hr.1 _ hm
    obtain rfl : i = j := owns_unique (hi ▸ p.left_owned) ho
    omega
  · intro hm
    obtain ⟨j, hj, ho⟩ := hr.1 _ hm
    obtain rfl : i = j := owns_unique (hi ▸ p.right_owned) ho
    omega

private def Assignment.TwoSided {k : ℕ} (a : Assignment k) (i : Fin k) : Prop :=
  a.labels i ≤ a.centre i ∧ a.centre i + a.labels i ≤ 26

private theorem AssignedPair.twoSided {k : ℕ} {a : Assignment k} {i : Fin k}
    (p : AssignedPair a i) : a.TwoSided i :=
  ⟨p.left_bound, p.right_bound⟩

private theorem reserves_pair {k : ℕ} {a : Assignment k} {i : Fin k} {c g : ℕ}
    (p : AssignedPair a i) (hi : a.labels i = g) (hc : a.centre i = c) (hg : 12 ≤ g) :
    Reserves a (State.place ⟨[], []⟩ g c) := by
  constructor
  · intro x hx
    simp only [State.place, List.mem_cons, List.mem_nil_iff, or_false] at hx
    refine ⟨i, hi.symm ▸ hg, ?_⟩
    rcases hx with rfl | rfl
    · simpa only [hi, hc] using p.left_owned
    · simpa only [hi, hc] using p.right_owned
  · intro x hx
    simp only [State.place, List.mem_singleton] at hx
    exact ⟨i, hi.symm ▸ hg, hc.trans hx.symm⟩

-- If the shared endpoint belongs to one label, an active overlapping
-- label must own its other endpoint.
private theorem owns_other_endpoint {k : ℕ} {a : Assignment k} {i j : Fin k}
    {shared other : ℕ} (hne : i ≠ j) (hshared : a.Owns i shared)
    (hactive : (a.fibre j).Nonempty)
    (hoptions : ∀ v ∈ a.fibre j, (v : Fin 27).val = shared ∨ v.val = other) :
    a.Owns j other := by
  obtain ⟨v, hv⟩ := hactive
  rcases hoptions v hv with hl | hr
  · exact (hne (owns_unique hshared ⟨v, hv, hl⟩)).elim
  · exact ⟨v, hv, hr⟩

private theorem overlap_endpoints {k : ℕ} {a : Assignment k} {i j : Fin k}
    {shared otherI otherJ : ℕ} (hne : i ≠ j)
    (hactive : ∀ t, (a.fibre t).Nonempty)
    (hi : ∀ v ∈ a.fibre i, (v : Fin 27).val = shared ∨ v.val = otherI)
    (hj : ∀ v ∈ a.fibre j, (v : Fin 27).val = shared ∨ v.val = otherJ)
    (pi : AssignedPair a i → a.Owns i shared ∧ a.Owns i otherI)
    (pj : AssignedPair a j → a.Owns j shared ∧ a.Owns j otherJ)
    (hp : AssignedPair a i ∨ AssignedPair a j) :
    (a.Owns i shared ∨ a.Owns j shared) ∧ a.Owns i otherI ∧ a.Owns j otherJ := by
  rcases hp with hp | hp
  · obtain ⟨hs, ho⟩ := pi hp
    exact ⟨Or.inl hs, ho, owns_other_endpoint hne hs (hactive j) hj⟩
  · obtain ⟨hs, ho⟩ := pj hp
    exact ⟨Or.inr hs, owns_other_endpoint hne.symm hs (hactive i) hi, ho⟩

private theorem overlap_obstruction {k : ℕ} (a : Assignment k) {i j : Fin k}
    (hi : a.labels i = 12) (hj : a.labels j = 13)
    (hti : a.TwoSided i) (htj : a.TwoSided j)
    (hp : AssignedPair a i ∨ AssignedPair a j)
    (hactive : ∀ t, (a.fibre t).Nonempty)
    (hsmall : ∀ g, 1 ≤ g → g ≤ 11 → g ∈ a.doubleLabels) : False := by
  have hne : i ≠ j := by rintro rfl; omega
  have hnc : a.centre i ≠ a.centre j := fun h => hne (a.centres.injective (Fin.ext h))
  obtain ⟨hiL, hiR⟩ := hti
  obtain ⟨hjL, hjR⟩ := htj
  have cj : a.centre j = 13 := by omega
  have ci : a.centre i = 12 ∨ a.centre i = 14 := by omega
  have cover (t : Fin k) {v : Fin 27} (hv : v ∈ a.fibre t) :
      v.val = a.centre t - a.labels t ∨ v.val = a.centre t + a.labels t := by
    rcases fibre_bounds a t hv with hs | hs
    · exact Or.inl (by omega)
    · exact Or.inr hs.symm
  have h12 : 12 ≤ a.labels i := by omega
  have h13 : 12 ≤ a.labels j := by omega
  rcases ci with ci | ci
  · obtain ⟨h0, h24, h26⟩ := overlap_endpoints hne hactive
      (shared := 0) (otherI := 24) (otherJ := 26)
      (fun v hv => by simpa only [ci, hi] using cover i hv)
      (fun v hv => by simpa only [cj, hj] using cover j hv)
      (fun p => by simpa only [ci, hi] using And.intro p.left_owned p.right_owned)
      (fun p => by simpa only [cj, hj] using And.intro p.left_owned p.right_owned) hp
    apply bothTop_empty (reserved_matching a ?_ hsmall)
    constructor
    · intro x hx
      change x ∈ [0,24,26] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0.elim (fun h => ⟨i, h12, h⟩) (fun h => ⟨j, h13, h⟩)
      · exact ⟨i, h12, h24⟩
      · exact ⟨j, h13, h26⟩
    · intro x hx
      change x ∈ [12,13] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨i, h12, ci⟩
      · exact ⟨j, h13, cj⟩
  · obtain ⟨h26, h2, h0⟩ := overlap_endpoints hne hactive
      (shared := 26) (otherI := 2) (otherJ := 0)
      (fun v hv => by simpa only [ci, hi] using (cover i hv).symm)
      (fun v hv => by simpa only [cj, hj] using (cover j hv).symm)
      (fun p => by simpa only [ci, hi] using And.intro p.right_owned p.left_owned)
      (fun p => by simpa only [cj, hj] using And.intro p.right_owned p.left_owned) hp
    have hb : bothTop.reflect.Bounded := by
      simp [bothTop, State.reflect, State.Bounded]
    apply bothTop_empty (reflect_canPlace gaps hb (reserved_matching a ?_ hsmall))
    constructor
    · intro x hx
      change x ∈ [26,2,0] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h26.elim (fun h => ⟨i, h12, h⟩) (fun h => ⟨j, h13, h⟩)
      · exact ⟨i, h12, h2⟩
      · exact ⟨j, h13, h0⟩
    · intro x hx
      change x ∈ [14,13] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨i, h12, ci⟩
      · exact ⟨j, h13, cj⟩

private theorem assigned_obstruction {k : ℕ} (a : Assignment k) (hk : k ≤ 15) : False := by
  obtain ⟨_, hactive, hsmall, htop⟩ := capacity a hk
  rcases htop with h12 | h13
  · obtain ⟨i, hi, hpi⟩ := (mem_doubleLabels a).mp h12
    have pi := assigned_pair a i hpi
    by_cases hother : ∃ j, a.labels j = 13 ∧ a.TwoSided j
    · obtain ⟨j, hj, htj⟩ := hother
      exact overlap_obstruction a hi hj pi.twoSided htj (Or.inl pi) hactive hsmall
    · have hL := pi.left_bound
      have hR := pi.right_bound
      have hc : a.centre i = 12 ∨ a.centre i = 13 ∨ a.centre i = 14 := by omega
      rcases hc with hc | hc | hc
      · exact side12_empty (reserved_matching a (reserves_pair pi hi hc (by decide)) hsmall)
      · exact middle12_empty (reserved_matching a (reserves_pair pi hi hc (by decide)) hsmall)
      · let s : State := ⟨[2,26], [14]⟩
        have hr : Reserves a s := reserves_pair pi hi hc (by decide)
        have hb : s.Bounded := by simp [s, State.Bounded]
        apply side12_empty
        apply canPlace_perm gaps (s := s.reflect)
        · exact List.Perm.swap _ _ _
        · exact List.Perm.refl _
        · exact reflect_canPlace gaps hb (reserved_matching a hr hsmall)
  · obtain ⟨j, hj, hpj⟩ := (mem_doubleLabels a).mp h13
    have pj := assigned_pair a j hpj
    by_cases hother : ∃ i, a.labels i = 12 ∧ a.TwoSided i
    · obtain ⟨i, hi, hti⟩ := hother
      exact overlap_obstruction a hi hj hti pj.twoSided (Or.inr pj) hactive hsmall
    · have hL := pj.left_bound
      have hR := pj.right_bound
      have hc : a.centre j = 13 := by omega
      exact top13_empty (reserved_matching a (reserves_pair pj hj hc (by decide)) hsmall)

private theorem path_obstruction {k : ℕ} (hk : k ≤ 15) : ¬ HasLabeling 27 k := by
  intro h
  obtain ⟨centres, labels, _, hcover⟩ := h
  choose owner howner using hcover
  apply assigned_obstruction (k := k) ⟨centres, labels, owner, ?_⟩ hk
  intro v
  have h := howner v
  rw [path_distance] at h
  omega

/-- The claimed 15-label minimum for the 27-vertex path is impossible. -/
theorem result : ¬ claim := fun h => path_obstruction (by decide) h.1

end MellaPasotti27
