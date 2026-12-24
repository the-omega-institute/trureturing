/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Auxiliary edges and triangle faces of the four-deletion ladder complex. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionColumns

/-! Rungs and blocked-boundary diagonals control the triangle faces of the
four-deletion cut complex in physical rail coordinates. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- The unmatched rail across a forward boundary. -/
def blockedRail (twisted : Bool) (i : Fin n) (b : Bool) : Bool :=
  !nextRail twisted i b

omit [NeZero n] in
private theorem blockedRail_involutive (twisted : Bool) (i : Fin n) :
    Function.Involutive (blockedRail twisted i) := by
  intro b
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [blockedRail, nextRail, h]

/-- The spanning graph of rungs and blocked-boundary diagonals. -/
def fourDeletionAuxGraph (twisted : Bool) (hn : 5 ≤ n) : SimpleGraph (Vertex n) where
  Adj u v :=
    (v.1 = u.1 ∧ v.2 = !u.2) ∨
    (v.1 = next u.1 ∧ v.2 = blockedRail twisted u.1 u.2) ∨
    (u.1 = next v.1 ∧ u.2 = blockedRail twisted v.1 v.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h, h'⟩ | h | h
    · exact Or.inl ⟨h.symm, by simp [h']⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases u.2 <;> simp at h
    · exact next_ne (by omega : 2 ≤ n) u.1 h.symm
    · exact next_ne (by omega : 2 ≤ n) u.1 h.symm⟩

private theorem aux_rung (twisted : Bool) (hn : 5 ≤ n) (i : Fin n) (b : Bool) :
    (fourDeletionAuxGraph twisted hn).Adj (i, b) (i, !b) :=
  Or.inl ⟨rfl, rfl⟩

private theorem aux_forward (twisted : Bool) (hn : 5 ≤ n) (i : Fin n) (b : Bool) :
    (fourDeletionAuxGraph twisted hn).Adj (i, b) (next i, blockedRail twisted i b) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Any physical column can be reached along the forward diagonals, with
the rungs allowing either rail at the destination. -/
theorem fourDeletionAuxGraph_connected (twisted : Bool) (hn : 5 ≤ n) :
    (fourDeletionAuxGraph twisted hn).Connected := by
  let G := fourDeletionAuxGraph twisted hn
  have lateral (i : Fin n) (b c : Bool) : G.Reachable (i, b) (i, c) := by
    cases b <;> cases c
    · exact .rfl
    · exact (aux_rung twisted hn i false).reachable
    · exact (aux_rung twisted hn i true).reachable
    · exact .rfl
  have fromZero (i : Fin n) : G.Reachable (0, false) (i, false) := by
    generalize hi : i.val = k
    induction k generalizing i with
    | zero =>
      have hi' : i = 0 := Fin.ext hi
      subst i
      exact .rfl
    | succ k ih =>
      let j : Fin n := ⟨k, by have := i.isLt; omega⟩
      have hj : next j = i := by
        apply Fin.ext
        have h := next_index j
        have hi' := i.isLt
        have hjVal : j.val = k := rfl
        rw [hjVal] at h
        omega
      have hstep := (aux_forward twisted hn j false).reachable
      rw [hj] at hstep
      exact ((ih j rfl).trans hstep).trans (lateral _ _ _)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨(0, false), fun v => (fromZero v.1).trans (lateral v.1 false v.2)⟩

/-- A finite vertex set contains an edge of the auxiliary graph. -/
def fourDeletionHasAuxEdge (twisted : Bool) (hn : 5 ≤ n) (s : Finset (Vertex n)) : Prop :=
  ∃ u ∈ s, ∃ v ∈ s, (fourDeletionAuxGraph twisted hn).Adj u v

omit [NeZero n] in
private theorem nextRail_not (twisted : Bool) (i : Fin n) (b : Bool) :
    nextRail twisted i (!b) = !(nextRail twisted i b) := by
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [nextRail, h]

private theorem face_of_subset_fullColumn_diagonal (twisted : Bool) (hn : 5 ≤ n)
    (e i : Fin n) (b : Bool) (hei : e ≠ i) (hej : e ≠ next i)
    {s : Finset (Vertex n)} (hs : s.Nonempty)
    (hsub : s ⊆ {(e, false), (e, true), (i, b), (next i, blockedRail twisted i b)}) :
    s ∈ fourDeletionCutComplex twisted hn := by
  let c := blockedRail twisted i b
  let d : Finset (Vertex n) := {(e, false), (e, true), (i, b), (next i, c)}
  have hji := next_ne (by omega : 2 ≤ n) i
  have hd : d.card = 4 := Finset.card_eq_four.mpr
    ⟨_, _, _, _, by simp, by simp [hei], by simp [hej], by simp [hei], by simp [hej],
      by simp [Ne.symm hji], rfl⟩
  have mem_away (j : Fin n) (a : Bool) (hj : j ≠ e) :
      (j, a) ∈ d ↔ (j = i ∧ a = b) ∨ (j = next i ∧ a = c) := by
    simp [d, Prod.mk.injEq, hj]
  have leftSurvives : (i, !b) ∉ d := by
    rw [mem_away _ _ hei.symm]
    simp [Ne.symm hji]
  have rightSurvives : (next i, !c) ∉ d := by
    rw [mem_away _ _ hej.symm]
    simp [hji]
  have he : emptyColumns d = {e} := by
    ext j
    rw [mem_emptyColumns_iff, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hje
      apply h
      by_cases h₁ : j = i
      · exact ⟨!b, h₁ ▸ leftSurvives⟩
      by_cases h₂ : j = next i
      · exact ⟨!c, h₂ ▸ rightSurvives⟩
      exact ⟨false, by simp [mem_away _ _ hje, h₁, h₂]⟩
    · rintro rfl ⟨a, ha⟩
      cases a <;> simp [d] at ha
  have hb : nonmatchingSurvivors twisted d i := by
    refine ⟨!b, !c, leftSurvives, by simp [d], rightSurvives, by simp [d], ?_⟩
    simp [c, blockedRail, nextRail_not]
  have count := card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns d
  rw [hd, he, Finset.card_singleton] at count
  exact ⟨hs, d, hd, (row_not_connected_iff_fourDeletionPattern twisted hn hd).mpr
    (Or.inr (Or.inl ⟨e, he, by omega, i, hb⟩)), hsub⟩

omit [NeZero n] in
private theorem triangle_third {s : Finset (Vertex n)} (hs : s.card = 3)
    {u v : Vertex n} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    ∃ w, w ∉ ({u, v} : Finset (Vertex n)) ∧ s = {u, v, w} := by
  have hsub : ({u, v} : Finset (Vertex n)) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · simpa only [Finset.mem_singleton.mp hx] using hv
  obtain ⟨w, hw, he⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsub, by simp [hne, hs]⟩
  refine ⟨w, hw, he.symm.trans ?_⟩
  ext x
  simp [or_left_comm, or_comm]

private theorem triangle_face_of_rung (twisted : Bool) (hn : 5 ≤ n)
    {s : Finset (Vertex n)} (hs : s.card = 3) (i : Fin n)
    (hf : (i, false) ∈ s) (ht : (i, true) ∈ s) :
    s ∈ fourDeletionCutComplex twisted hn := by
  obtain ⟨⟨j, b⟩, hw, rfl⟩ := triangle_third hs hf ht (by simp)
  have hij : i ≠ j := by
    intro h
    subst j
    cases b <;> simp at hw
  have hs' : ({(i, false), (i, true), (j, b)} : Finset (Vertex n)).Nonempty := by simp
  by_cases hk : i = next j
  · have hp : i ≠ prev j := hk ▸ (prev_ne_next (by omega : 3 ≤ n) j).symm
    apply face_of_subset_fullColumn_diagonal twisted hn i (prev j)
      (blockedRail twisted (prev j) b) hp (by simpa using hij) hs'
    rw [next_prev, blockedRail_involutive]
    simp
  · apply face_of_subset_fullColumn_diagonal twisted hn i j b hij hk hs'
    simp

private theorem triangle_face_of_forward (twisted : Bool) (hn : 5 ≤ n)
    {s : Finset (Vertex n)} (hs : s.card = 3) (i : Fin n) (b : Bool)
    (hu : (i, b) ∈ s) (hv : (next i, blockedRail twisted i b) ∈ s) :
    s ∈ fourDeletionCutComplex twisted hn := by
  have hji := next_ne (by omega : 2 ≤ n) i
  obtain ⟨⟨j, c⟩, hw, rfl⟩ := triangle_third hs hu hv (by simp [Ne.symm hji])
  by_cases he : j = i
  · subst j
    have hc : c = !b := Bool.eq_not_iff.mpr (fun h => hw (by simp [h]))
    subst c
    apply triangle_face_of_rung twisted hn hs i
    all_goals cases b <;> simp
  by_cases he' : j = next i
  · subst j
    have hc : c = !(blockedRail twisted i b) := Bool.eq_not_iff.mpr
      (fun h => hw (by simp [h]))
    subst c
    apply triangle_face_of_rung twisted hn hs (next i)
    all_goals generalize blockedRail twisted i b = r; cases r <;> simp
  · apply face_of_subset_fullColumn_diagonal twisted hn j i b he he' (by simp)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp
    · simp
    · cases c <;> simp

/-- Every three-element set containing a rung or a blocked-boundary
diagonal is a face of the four-deletion cut complex. -/
theorem triangle_face_of_auxEdge (twisted : Bool) (hn : 5 ≤ n)
    {s : Finset (Vertex n)} (hs : s.card = 3) (h : fourDeletionHasAuxEdge twisted hn s) :
    s ∈ fourDeletionCutComplex twisted hn := by
  obtain ⟨⟨i, b⟩, hu, ⟨j, c⟩, hv, h⟩ := h
  rcases h with ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩
  · change j = i at h
    change c = !b at hr
    subst j
    subst c
    cases b
    · exact triangle_face_of_rung twisted hn hs i hu hv
    · exact triangle_face_of_rung twisted hn hs i hv hu
  · change j = next i at h
    change c = blockedRail twisted i b at hr
    subst j
    subst c
    exact triangle_face_of_forward twisted hn hs i b hu hv
  · change i = next j at h
    change b = blockedRail twisted j c at hr
    subst i
    subst b
    exact triangle_face_of_forward twisted hn hs j c hv hu

private theorem prev_next_column (i : Fin n) : prev (next i) = i := by
  simp [next, prev]

private theorem next_injective : Function.Injective (next : Fin n → Fin n) :=
  Function.LeftInverse.injective prev_next_column

omit [NeZero n] in
private theorem mem_of_emptyColumn {d : Finset (Vertex n)} {i : Fin n}
    (hi : i ∈ emptyColumns d) (b : Bool) : (i, b) ∈ d :=
  Classical.byContradiction fun hb => mem_emptyColumns_iff.mp hi ⟨b, hb⟩

/-- A blocked boundary contributes its two deleted vertices as a forward auxiliary diagonal. -/
theorem blocked_deleted_pair {twisted : Bool} {d : Finset (Vertex n)} {i : Fin n}
    (h : nonmatchingSurvivors twisted d i) :
    ∃ b, (i, b) ∈ d ∧ (next i, blockedRail twisted i b) ∈ d := by
  obtain ⟨b, c, _, hb, _, hc, hne⟩ := h
  have hmatch : c = !(nextRail twisted i b) := Bool.eq_not_iff.mpr hne
  exact ⟨!b, hb, by simpa [blockedRail, nextRail_not, hmatch] using hc⟩

private theorem row_adj_complement_iff (twisted : Bool) (hn : 5 ≤ n)
    (w u : Vertex n) :
    (rowGraph n twisted (by omega)).Adj (w.1, !w.2) u ↔
      u = w ∨ u = (prev w.1, blockedRail twisted (prev w.1) w.2) ∨
        u = (next w.1, blockedRail twisted w.1 w.2) := by
  obtain ⟨i, b⟩ := w
  obtain ⟨j, c⟩ := u
  change ((j = i ∧ c = !(!b)) ∨ (j = next i ∧ c = nextRail twisted i (!b)) ∨
    (i = next j ∧ (!b) = nextRail twisted j c)) ↔ _
  have col : i = next j ↔ j = prev i := by
    constructor
    · intro h
      rw [h, prev_next_column]
    · intro h
      rw [h, next_prev]
  have rail : (!b) = nextRail twisted j c ↔ c = blockedRail twisted j b := by
    cases b <;> cases c <;> by_cases h : j.val + 1 = n ∧ twisted = true <;>
      simp [blockedRail, nextRail, h]
  have forward : nextRail twisted i (!b) = blockedRail twisted i b :=
    nextRail_not twisted i b
  simp only [Bool.not_not, forward, rail, col, Prod.mk.injEq]
  constructor <;> rintro (h | h | ⟨rfl, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inl h
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr (Or.inr ⟨rfl, h⟩)
  · exact Or.inr (Or.inl ⟨rfl, h⟩)

/-- An auxiliary-edge-free triangle face is completed by a single vertex to
a facet containing the full neighborhood of a surviving vertex. Its three
other triangle faces each contain an auxiliary edge. -/
theorem triangle_neighborhood_completion (twisted : Bool) (hn : 5 ≤ n)
    {s : Finset (Vertex n)} (hs : s.card = 3)
    (hface : s ∈ fourDeletionCutComplex twisted hn)
    (hfree : ¬ fourDeletionHasAuxEdge twisted hn s) :
    ∃ w : Vertex n, w ∉ s ∧ Maximal (· ∈ fourDeletionCutComplex twisted hn) (insert w s) ∧
      ∃ center : Vertex n, center ∉ insert w s ∧
        (∀ u, (rowGraph n twisted (by omega)).Adj center u → u ∈ insert w s) ∧
        ∀ t ⊆ insert w s, t.card = 3 → t ≠ s → fourDeletionHasAuxEdge twisted hn t := by
  obtain ⟨_, d, hd, hdis, hsd⟩ := hface
  have hpattern := (row_not_connected_iff_fourDeletionPattern twisted hn hd).mp hdis
  obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsd, by rw [hs, hd]⟩
  have hwd : w ∈ d := by rw [← hins]; exact Finset.mem_insert_self _ _
  have toTriangle {u : Vertex n} (hu : u ∈ d) (hne : u ≠ w) : u ∈ s := by
    rw [← hins] at hu
    exact (Finset.mem_insert.mp hu).resolve_left hne
  have outside {u v : Vertex n} (hu : u ∈ d) (hv : v ∈ d)
      (he : (fourDeletionAuxGraph twisted hn).Adj u v) : u = w ∨ v = w := by
    by_contra! h
    exact hfree ⟨u, toTriangle hu h.1, v, toTriangle hv h.2, he⟩
  have rung (i : Fin n) (hi : i ∈ emptyColumns d) : i = w.1 := by
    rcases outside (mem_of_emptyColumn hi false) (mem_of_emptyColumn hi true)
      (aux_rung twisted hn i false) with h | h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
  let l : Vertex n := (prev w.1, blockedRail twisted (prev w.1) w.2)
  let r : Vertex n := (next w.1, blockedRail twisted w.1 w.2)
  have boundary (i : Fin n) (hi : nonmatchingSurvivors twisted d i) :
      (i = w.1 ∧ r ∈ s) ∨ (next i = w.1 ∧ l ∈ s) := by
    obtain ⟨b, hb, hc⟩ := blocked_deleted_pair hi
    rcases outside hb hc (aux_forward twisted hn i b) with h | h
    · refine Or.inl ⟨congrArg Prod.fst h, ?_⟩
      change (next w.1, blockedRail twisted w.1 w.2) ∈ s
      rw [← h]
      exact toTriangle hc (fun he => next_ne (by omega : 2 ≤ n) i
        ((congrArg Prod.fst he).trans (congrArg Prod.fst h).symm))
    · refine Or.inr ⟨congrArg Prod.fst h, ?_⟩
      change (prev w.1, blockedRail twisted (prev w.1) w.2) ∈ s
      rw [← h]
      rw [prev_next_column, blockedRail_involutive twisted i b]
      exact toTriangle hb (fun he => next_ne (by omega : 2 ≤ n) i
        ((congrArg Prod.fst h).trans (congrArg Prod.fst he).symm))
  have hmax := (fourDeletionCutComplex_facet_iff twisted hn d).mpr ⟨hd, hpattern⟩
  rcases hpattern with ⟨a, b, hab, hempty, _, _, _⟩ | ⟨e, hempty, _, i, hi⟩ |
    ⟨hempty, _, i, j, hij, hi, hj⟩
  · exact (hab ((rung a (by simp [hempty])).trans (rung b (by simp [hempty])).symm)).elim
  · have he : e = w.1 := rung e (by simp [hempty])
    obtain ⟨b, c, hb, _, hc, _, _⟩ := hi
    rcases boundary i ⟨b, c, hb, by assumption, hc, by assumption, by assumption⟩ with
      ⟨hi, _⟩ | ⟨hi, _⟩
    · exact (hb (mem_of_emptyColumn (by simp only [hi, ← he, hempty, Finset.mem_singleton]) b)).elim
    · exact (hc (mem_of_emptyColumn (by simp only [hi, ← he, hempty, Finset.mem_singleton]) c)).elim
  have hlegs : l ∈ s ∧ r ∈ s := by
    rcases boundary i hi with ⟨hi, hr⟩ | ⟨hi, hl⟩
    · rcases boundary j hj with ⟨hj, _⟩ | ⟨_, hl⟩
      · exact (hij (hi.trans hj.symm)).elim
      · exact ⟨hl, hr⟩
    · rcases boundary j hj with ⟨_, hr⟩ | ⟨hj, _⟩
      · exact ⟨hl, hr⟩
      · exact (hij (next_injective (hi.trans hj.symm))).elim
  obtain ⟨hl, hr⟩ := hlegs
  have hrl : r ≠ l := fun h =>
    prev_ne_next (by omega : 3 ≤ n) w.1 (congrArg Prod.fst h).symm
  have hleft : (fourDeletionAuxGraph twisted hn).Adj w l :=
    Or.inr (Or.inr ⟨(next_prev w.1).symm, (blockedRail_involutive twisted _ _).symm⟩)
  have hright : (fourDeletionAuxGraph twisted hn).Adj w r := aux_forward twisted hn _ _
  refine ⟨w, hws, hins ▸ hmax, (w.1, !w.2), ?_, ?_, ?_⟩
  · rw [hins]
    intro hcenter
    have h := hwd
    obtain ⟨i, b⟩ := w
    have hfully : i ∈ emptyColumns d := by
      cases b <;> simp_all [emptyColumns]
    simp [hempty] at hfully
  · intro u hu
    rcases (row_adj_complement_iff twisted hn w u).mp hu with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hl
    · exact Finset.mem_insert_of_mem hr
  · intro t ht hcard hne
    have hwt : w ∈ t := by
      by_contra hw
      refine hne (Finset.eq_of_subset_of_card_le ?_ (by rw [hs, hcard]))
      intro u hu
      exact toTriangle (hins ▸ ht hu) (fun h => hw (h ▸ hu))
    by_cases hlt : l ∈ t
    · exact ⟨w, hwt, l, hlt, hleft⟩
    · have htl : t ⊆ d.erase l := Finset.subset_erase.mpr ⟨hins ▸ ht, hlt⟩
      have hEq := Finset.eq_of_subset_of_card_le htl (by
        rw [Finset.card_erase_of_mem (hsd hl), hd, hcard])
      exact ⟨w, hwt, r, hEq ▸ Finset.mem_erase.mpr ⟨hrl, hsd hr⟩, hright⟩

end BipartiteLadder
