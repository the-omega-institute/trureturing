/- GID: D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/InteriorSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Column starts and local boundary losses characterize interior support. -/

import D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace BipartiteLadder

/-- Two induced vertex sets which cover a third set and share an anchor
give paths from the anchor to each vertex of the third set. -/
private theorem connected_of_induced_cover {V : Type*} (G : SimpleGraph V)
    {s t₁ t₂ : Set V} (h₁ : t₁ ⊆ s) (h₂ : t₂ ⊆ s) (hcover : s ⊆ t₁ ∪ t₂)
    {z : V} (hz₁ : z ∈ t₁) (hz₂ : z ∈ t₂)
    (hc₁ : (G.induce t₁).Connected) (hc₂ : (G.induce t₂).Connected) :
    (G.induce s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨z, h₁ hz₁⟩, ?_⟩
  rintro ⟨x, hx⟩
  rcases hcover hx with hx₁ | hx₂
  · exact (hc₁.preconnected ⟨z, hz₁⟩ ⟨x, hx₁⟩).map (G.induceHomOfLE h₁).toHom
  · exact (hc₂.preconnected ⟨z, hz₂⟩ ⟨x, hx₂⟩).map (G.induceHomOfLE h₂).toHom

/-- In a disconnected induced graph, two distinct deletions that leave a
common surviving vertex cannot both yield connected induced graphs. -/
private theorem at_most_one_reconnecting_deletion {V : Type*} (G : SimpleGraph V)
    (s : Set V) {a c z : V} (hac : a ≠ c) (hz : z ∈ s)
    (hza : z ≠ a) (hzc : z ≠ c) (hdis : ¬ (G.induce s).Connected)
    (ha : (G.induce {x | x ∈ s ∧ x ≠ a}).Connected)
    (hc : (G.induce {x | x ∈ s ∧ x ≠ c}).Connected) : False := by
  classical
  apply hdis
  refine connected_of_induced_cover G
    (t₁ := {x | x ∈ s ∧ x ≠ a}) (t₂ := {x | x ∈ s ∧ x ≠ c})
    (fun {_} h => h.1) (fun {_} h => h.1) ?_ ⟨hz, hza⟩ ⟨hz, hzc⟩ ha hc
  intro x hx
  by_cases heq : x = a
  · exact Or.inr ⟨hx, heq ▸ hac⟩
  · exact Or.inl ⟨hx, heq⟩

variable {n : ℕ} [NeZero n]

/-- The indicator of loss at the incoming boundary of the deleted vertex. -/
def incomingLoss (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) : ℕ :=
  if prev v.1 ∈ lostBoundaries twisted hn d v then 1 else 0

private theorem incomingLoss_le_one (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) : incomingLoss twisted hn d v ≤ 1 := by
  unfold incomingLoss
  split <;> omega

private theorem outgoing_joined_iff (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (i : Fin n) (hfull : ∀ r : Bool, (next i, r) ∉ d) :
    railJoined twisted hn d i ↔ columnOccupied d i := by
  constructor
  · rintro ⟨r, _, hr, _, _⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, nextRail twisted i r, hr, hfull _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem outgoing_mem_lostBoundaries_iff (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (hv : v ∉ d)
    (hfull : ∀ r : Bool, (next v.1, r) ∉ d) :
    v.1 ∈ lostBoundaries twisted hn d v ↔ occupancyLoss d v = 1 := by
  have hfull' (r : Bool) : (next v.1, r) ∉ insert v d := by
    have hne : (next v.1, r) ≠ v := fun h => next_ne hn v.1 (congrArg Prod.fst h)
    simp [hne, hfull r]
  have hocc : columnOccupied d v.1 := ⟨v.2, by simpa using hv⟩
  simp only [lostBoundaries, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    or_true, true_and, outgoing_joined_iff twisted hn d v.1 hfull,
    outgoing_joined_iff twisted hn (insert v d) v.1 hfull', hocc, occupancyLoss]
  by_cases h : columnOccupied (insert v d) v.1 <;> simp [h]

private theorem card_subset_pair {α : Type*} [DecidableEq α]
    (s : Finset α) {a c : α} (hac : a ≠ c) (hs : s ⊆ {a, c}) :
    s.card = (if a ∈ s then 1 else 0) + (if c ∈ s then 1 else 0) := by
  have heq : s = (if a ∈ s then {a} else ∅) ∪ (if c ∈ s then {c} else ∅) := by
    ext x
    constructor
    · intro hx
      rcases (show x = a ∨ x = c by simpa using hs hx) with rfl | rfl
      · simp [hx]
      · simp [hx]
    · by_cases ha : a ∈ s <;> by_cases hc : c ∈ s <;> simp_all
      rintro (rfl | rfl)
      · exact ha
      · exact hc
  calc
    s.card = Finset.card ((if a ∈ s then {a} else ∅) ∪ (if c ∈ s then {c} else ∅)) :=
      congrArg Finset.card heq
    _ = _ := by
      by_cases ha : a ∈ s <;> by_cases hc : c ∈ s <;>
        simp [ha, hc, hac, Finset.card_insert_of_notMem]

private theorem startCount_insert_of_full_successor (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (hv : v ∉ d)
    (hfull : ∀ r : Bool, (next v.1, r) ∉ d) :
    startCount twisted hn (insert v d) =
      startCount twisted hn d + incomingLoss twisted hn d v := by
  have hne := prev_ne hn v.1
  have hout := outgoing_mem_lostBoundaries_iff twisted hn d v hv hfull
  have hcount := columnStart_insert twisted hn d v hv
  simp only [natCard_columnStart] at hcount
  have hloss : (lostBoundaries twisted hn d v).card =
      incomingLoss twisted hn d v + occupancyLoss d v := by
    unfold incomingLoss
    have hE : occupancyLoss d v =
        if v.1 ∈ lostBoundaries twisted hn d v then 1 else 0 := by
      by_cases h : columnOccupied (insert v d) v.1 <;> simp [hout, occupancyLoss, h]
    rw [hE]
    apply card_subset_pair _ hne
    intro j hj
    simp only [lostBoundaries, Finset.mem_filter] at hj
    exact hj.1
  omega

private theorem row_nonempty_disconnected_iff (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (h : Nonempty (RowSurvivor d)) :
    ¬ (rowSurvivorGraph twisted hn d).Connected ↔ 2 ≤ startCount twisted hn d := by
  rw [row_not_connected_iff_empty_or_two_column_starts]
  have he : ¬ IsEmpty (RowSurvivor d) := fun he => (not_nonempty_iff.mpr he) h
  classical
  let := Fintype.ofFinite (ColumnStart twisted hn d)
  rw [or_iff_right he, ← natCard_columnStart, ← Nat.lt_iff_add_one_le,
    Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial, nontrivial_iff]

/-- A surviving vertex and its two successor-column vertices are distinct. -/
private theorem exists_survivor_avoiding_two (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) (hv : v ∉ d) (hfull : ∀ r : Bool, (next v.1, r) ∉ d)
    (a c : Vertex n) : ∃ z : Vertex n, z ∉ d ∧ z ≠ a ∧ z ≠ c := by
  have hfalse : (next v.1, false) ≠ v := fun h => next_ne hn v.1 (congrArg Prod.fst h)
  have htrue : (next v.1, true) ≠ v := fun h => next_ne hn v.1 (congrArg Prod.fst h)
  have hrows : (next v.1, false) ≠ (next v.1, true) := fun h =>
    Bool.false_ne_true (congrArg Prod.snd h)
  by_contra! h
  by_cases hva : v = a
  · have hfc := h (next v.1, false) (hfull false)
      (fun he => hfalse (he.trans hva.symm))
    have htc := h (next v.1, true) (hfull true)
      (fun he => htrue (he.trans hva.symm))
    exact hrows (hfc.trans htc.symm)
  · have hvc := h v hv hva
    by_cases hfa : (next v.1, false) = a
    · have htc := h (next v.1, true) (hfull true)
        (fun he => hrows (hfa.trans he.symm))
      exact htrue (htc.trans hvc.symm)
    · exact hfalse ((h (next v.1, false) (hfull false) hfa).trans hvc.symm)

private theorem survivor_after_any_deletion (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) (hv : v ∉ d) (hfull : ∀ r : Bool, (next v.1, r) ∉ d)
    (w : Vertex n) : Nonempty (RowSurvivor (insert w d)) := by
  obtain ⟨z, hz, hzw, _⟩ := exists_survivor_avoiding_two hn d v hv hfull w w
  exact ⟨⟨z, by simp [hz, hzw]⟩⟩

private theorem distinguished_deletion_iff (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (hv : v ∉ d)
    (hfull : ∀ r : Bool, (next v.1, r) ∉ d) :
    ¬ (rowSurvivorGraph twisted hn (insert v d)).Connected ↔
      2 ≤ startCount twisted hn d + incomingLoss twisted hn d v := by
  have hsurv := survivor_after_any_deletion hn d v hv hfull v
  rw [row_nonempty_disconnected_iff twisted hn _ hsurv,
    startCount_insert_of_full_successor twisted hn d v hv hfull]

private theorem deletion_at_one_start_iff (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (w : Vertex n) (hw : w ∉ d)
    (hs : startCount twisted hn d = 1) (hsurv : Nonempty (RowSurvivor (insert w d))) :
    ¬ (rowSurvivorGraph twisted hn (insert w d)).Connected ↔
      occupancyLoss d w < (lostBoundaries twisted hn d w).card := by
  rw [row_nonempty_disconnected_iff twisted hn _ hsurv]
  have hcount := columnStart_insert twisted hn d w hw
  simp only [natCard_columnStart, hs] at hcount
  omega

private theorem candidate_of_two_starts (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (P : Finset (Vertex n))
    (hv : v ∉ d) (hP : 2 ≤ P.card) (hvP : v ∉ P)
    (hs : 2 ≤ startCount twisted hn d) :
    ∃ w ∈ P, ¬ (rowSurvivorGraph twisted hn (insert w d)).Connected := by
  classical
  have hdis := (row_nonempty_disconnected_iff twisted hn d ⟨⟨v, hv⟩⟩).mpr hs
  obtain ⟨a, haP, c, hcP, hac⟩ := Finset.one_lt_card.mp hP
  by_cases ha : (rowSurvivorGraph twisted hn (insert a d)).Connected
  · refine ⟨c, hcP, fun hc => ?_⟩
    have hafter (w : Vertex n) :
        {x : Vertex n | x ∈ {x | x ∉ d} ∧ x ≠ w} = {x | x ∉ insert w d} := by
      ext x
      simp [Finset.mem_insert, not_or, and_comm]
    have hva : v ≠ a := fun he => hvP (he.symm ▸ haP)
    have hvc : v ≠ c := fun he => hvP (he.symm ▸ hcP)
    apply at_most_one_reconnecting_deletion (rowGraph n twisted hn)
      {x | x ∉ d} hac hv hva hvc hdis
    · rw [hafter]
      exact ha
    · rw [hafter]
      exact hc
  · exact ⟨a, haP, ha⟩

/-- The exact support criterion in terms of the executable start count.
The two disjuncts are the positive cases, and both fail at zero starts. -/
theorem interior_support_iff (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (P : Finset (Vertex n))
    (hv : v ∉ d) (hfull : ∀ r : Bool, (next v.1, r) ∉ d)
    (hP : 2 ≤ P.card) (hvP : v ∉ P) (hsurvP : ∀ w ∈ P, w ∉ d) :
    (∃ w ∈ P, ¬ (rowSurvivorGraph twisted hn (insert v d)).Connected ∧
      ¬ (rowSurvivorGraph twisted hn (insert w d)).Connected) ↔
      2 ≤ startCount twisted hn d ∨
        (startCount twisted hn d = 1 ∧ incomingLoss twisted hn d v = 1 ∧
          ∃ w ∈ P, occupancyLoss d w < (lostBoundaries twisted hn d w).card) := by
  have hnonempty (w : Vertex n) := survivor_after_any_deletion hn d v hv hfull w
  have hviff := distinguished_deletion_iff twisted hn d v hv hfull
  have hb := incomingLoss_le_one twisted hn d v
  constructor
  · rintro ⟨w, hwP, hdisv, hdisw⟩
    by_cases hs : 2 ≤ startCount twisted hn d
    · exact Or.inl hs
    · have hpost := hviff.mp hdisv
      have hs₁ : startCount twisted hn d = 1 := by omega
      have hb₁ : incomingLoss twisted hn d v = 1 := by omega
      exact Or.inr ⟨hs₁, hb₁, w, hwP,
        (deletion_at_one_start_iff twisted hn d w (hsurvP w hwP) hs₁ (hnonempty w)).mp
          hdisw⟩
  · rintro (hs | ⟨hs₁, hb₁, w, hwP, hloss⟩)
    · obtain ⟨w, hwP, hdisw⟩ := candidate_of_two_starts twisted hn d v P hv hP hvP hs
      exact ⟨w, hwP, hviff.mpr (by omega), hdisw⟩
    · exact ⟨w, hwP, hviff.mpr (by omega),
        (deletion_at_one_start_iff twisted hn d w (hsurvP w hwP) hs₁ (hnonempty w)).mpr hloss⟩

end BipartiteLadder
