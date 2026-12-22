/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivision
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Decompose a connected graph into trails with nonregular endpoints. -/

import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Tactic.Tauto

open SimpleGraph Finset
open scoped Sym2

namespace MostafaSubdivision

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A prospective subdivided multigraph edge, oriented for bookkeeping. -/
structure Segment where
  left : V
  right : V
  walk : G.Walk left right

namespace Segment

variable {G}

def edges (s : Segment G) : Multiset (Sym2 V) := s.walk.edges

def incidence (s : Segment G) (v : V) : ℕ :=
  s.edges.countP (fun e => v ∈ e)

def ports (s : Segment G) (v : V) : ℕ :=
  (if v = s.left then 1 else 0) + (if v = s.right then 1 else 0)

/-- A segment is nonempty and traverses no vertex of degree different from two
as an internal vertex. The latter condition is expressed by incidence counts. -/
def Valid (s : Segment G) : Prop :=
  0 < s.walk.length ∧ ∀ v, G.degree v ≠ 2 → s.incidence v = s.ports v

def reverse (s : Segment G) : Segment G := ⟨s.right, s.left, s.walk.reverse⟩

def append (s t : Segment G) (h : s.right = t.left) : Segment G :=
  ⟨s.left, t.right, s.walk.append (t.walk.copy h.symm rfl)⟩

@[simp] theorem edges_reverse (s : Segment G) : s.reverse.edges = s.edges := by
  simp [reverse, edges, Walk.edges_reverse]

@[simp] theorem edges_append (s t : Segment G) (h : s.right = t.left) :
    (s.append t h).edges = s.edges + t.edges := by
  cases s with | mk a b p =>
    cases t with | mk c d q =>
      change b = c at h
      subst c
      simp [append, edges, Walk.edges_append, Multiset.coe_add]

theorem valid_reverse {s : Segment G} (hs : s.Valid) : s.reverse.Valid := by
  refine ⟨by simpa [reverse] using hs.1, ?_⟩
  intro v hv
  simp only [incidence, edges_reverse]
  change s.incidence v = _
  rw [hs.2 v hv]
  simp [ports, reverse, Nat.add_comm]
  rfl

theorem valid_append {s t : Segment G} (hs : s.Valid) (ht : t.Valid)
    (h : s.right = t.left) (hd : G.degree s.right = 2) : (s.append t h).Valid := by
  have hlen : 0 < (s.append t h).walk.length := by
    cases s with | mk a b p =>
      cases t with | mk c d q =>
        change b = c at h
        subst c
        simp [append, Walk.length_append]
        exact Or.inl hs.1
  refine ⟨hlen, ?_⟩
  intro v hv
  have hn : v ≠ s.right := fun he => hv (he ▸ hd)
  have hn' : v ≠ t.left := h ▸ hn
  rw [incidence, edges_append, Multiset.countP_add]
  change s.incidence v + t.incidence v = _
  rw [hs.2 v hv, ht.2 v hv]
  simp [ports, append, hn, hn']
  rfl

theorem trail_of_nodup {s : Segment G} (h : s.edges.Nodup) : s.walk.IsTrail :=
  by
  rw [Walk.isTrail_def]
  exact Multiset.coe_nodup.mp h

theorem incidence_pos_iff {s : Segment G} (hs : s.Valid) (v : V) :
    0 < s.incidence v ↔ v ∈ s.walk.support := by
  rw [incidence, Multiset.countP_pos, Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_iff_lt_length.mpr hs.1)]
  rfl

theorem even_incidence {s : Segment G} (hs : s.edges.Nodup) (v : V) :
    Even (s.incidence v) ↔ s.left ≠ s.right → v ≠ s.left ∧ v ≠ s.right := by
  simpa [incidence, edges, Multiset.coe_countP] using
    (trail_of_nodup hs).even_countP_edges_iff v

theorem incident_count (v : V) :
    G.edgeFinset.val.countP (fun e => v ∈ e) = G.degree v := by
  rw [Multiset.countP_eq_card_filter, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter]
  rfl

theorem incidence_le_degree {s : Segment G} (hs : s.edges ≤ G.edgeFinset.val) (v : V) :
    s.incidence v ≤ G.degree v := by
  rw [← incident_count (G := G) v]
  exact Multiset.countP_le_of_le _ hs

theorem incidence_one_of_endpoint {s : Segment G} (_hs : s.Valid)
    (hsub : s.edges ≤ G.edgeFinset.val) (v : V) (hd : G.degree v = 2)
    (hopen : s.left ≠ s.right) (hv : v = s.left ∨ v = s.right) :
    s.incidence v = 1 := by
  have hnodup := Multiset.nodup_of_le hsub G.edgeFinset.nodup
  have hle := incidence_le_degree hsub v
  have hodd : ¬ Even (s.incidence v) := by
    rw [even_incidence hnodup]
    tauto
  have hcases : s.incidence v = 0 ∨ s.incidence v = 1 ∨ s.incidence v = 2 := by omega
  rcases hcases with h | h | h
  · exact False.elim (hodd (h.symm ▸ (show Even (0 : ℕ) by decide)))
  · exact h
  · exact False.elim (hodd (h.symm ▸ (show Even (2 : ℕ) by decide)))

/-- A closed trail of positive length with only degree-two vertices
would be a separate connected component. -/
theorem no_closed_regular_segment (hG : G.Connected) (hcore : ∃ v, G.degree v ≠ 2)
    {s : Segment G} (hs : s.Valid) (hsub : s.edges ≤ G.edgeFinset.val)
    (hclosed : s.left = s.right) (hdeg : G.degree s.left = 2) : False := by
  have hnodup := Multiset.nodup_of_le hsub G.edgeFinset.nodup
  have hsat (v : V) (hv : v ∈ s.walk.support) : s.incidence v = G.degree v ∧ G.degree v = 2 := by
    have hp := (incidence_pos_iff hs v).2 hv
    have hd : G.degree v = 2 := by
      by_contra hn
      have hne : v ≠ s.left := fun he => hn (he ▸ hdeg)
      have hz := hs.2 v hn
      simp [ports, hne, ← hclosed] at hz
      omega
    have hle := incidence_le_degree hsub v
    obtain ⟨k,hk⟩ := (even_incidence hnodup v).2 (fun h => False.elim (h hclosed))
    omega
  have hclosedSupport (v w : V) (hv : v ∈ s.walk.support) (he : G.Adj v w) :
      w ∈ s.walk.support := by
    have heG : s(v,w) ∈ G.edgeFinset.val := by simpa using he
    obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hsub
    have hc := incident_count (G := G) v
    rw [hrest, Multiset.countP_add] at hc
    have hs' := (hsat v hv).1
    have hz : rest.countP (fun e => v ∈ e) = 0 := by
      change s.incidence v + _ = _ at hc
      omega
    rw [hrest, Multiset.mem_add] at heG
    rcases heG with heS | heR
    · exact s.walk.snd_mem_support_of_mem_edges (by exact heS)
    · exfalso
      exact (Multiset.countP_eq_zero.mp hz _ heR) (by simp)
  obtain ⟨v,hv⟩ := hcore
  have hmem (a b : V) (w : G.Walk a b) : a ∈ s.walk.support → b ∈ s.walk.support := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hclosedSupport _ _ ha h)
  obtain ⟨w⟩ := hG.preconnected s.left v
  exact hv (hsat v (hmem _ _ w s.walk.start_mem_support)).2

end Segment

variable {G}

def ValidCollection (S : Multiset (Segment G)) : Prop :=
  ∀ s ∈ S, s.Valid

theorem initial_collection (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) :
    ∃ S : Multiset (Segment G), ValidCollection S ∧ S.bind Segment.edges = E.val := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨0, by simp [ValidCollection], by simp⟩
  | @insert e E he ih =>
    have heG := hE (mem_insert_self e E)
    obtain ⟨S,hS,hEq⟩ := ih (fun e' he' => hE (mem_insert_of_mem he'))
    have hex : ∃ s : Segment G, s.Valid ∧ s.edges = {e} := by
      induction e using Sym2.ind with
      | h u v =>
        have hadj : G.Adj u v := by simpa using heG
        let s : Segment G := ⟨u,v,hadj.toWalk⟩
        refine ⟨s, ⟨by simp [s], ?_⟩, by simp [s, Segment.edges]⟩
        intro x _
        have hn := hadj.ne
        change (Multiset.countP (fun e => x ∈ e) {s(u,v)}) = _
        rw [show ({s(u,v)} : Multiset (Sym2 V)) = s(u,v) ::ₘ 0 from rfl, Multiset.countP_cons, Multiset.countP_zero]
        simp only [Segment.ports, s, Sym2.mem_iff, zero_add]
        by_cases hxu : x = u
        · simp [hxu, hn]
        · by_cases hxv : x = v
          · simp [hxv, Ne.symm hn]
          · simp [hxu, hxv]
    obtain ⟨s,hs,hsE⟩ := hex
    refine ⟨s ::ₘ S, ?_, ?_⟩
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact hS t ht
    · simp [Multiset.cons_bind, hsE, hEq, Finset.insert_val_of_notMem he]

/-- Orient two segments meeting at a degree-two vertex so they concatenate. -/
theorem merge_segments {s t : Segment G} (hs : s.Valid) (ht : t.Valid) (v : V)
    (hd : G.degree v = 2)
    (hsv : v = s.left ∨ v = s.right) (htv : v = t.left ∨ v = t.right) :
    ∃ r : Segment G, r.Valid ∧ r.edges = s.edges + t.edges := by
  have merge (s t : Segment G) (hs : s.Valid) (ht : t.Valid)
      (h1 : s.right = v) (h2 : t.left = v) :
      ∃ r : Segment G, r.Valid ∧ r.edges = s.edges + t.edges := by
    let h : s.right = t.left := h1.trans h2.symm
    exact ⟨s.append t h, Segment.valid_append hs ht h (h1.symm ▸ hd),
      Segment.edges_append s t h⟩
  rcases hsv with h | h <;> rcases htv with h' | h'
  · simpa using merge s.reverse t (Segment.valid_reverse hs) ht h.symm h'.symm
  · simpa using merge s.reverse t.reverse (Segment.valid_reverse hs)
      (Segment.valid_reverse ht) h.symm h'.symm
  · exact merge s t hs ht h.symm h'.symm
  · simpa using merge s t.reverse hs (Segment.valid_reverse ht) h.symm h'.symm

/-- Every edge can be partitioned into nonempty segments whose endpoints
have degree other than two. Internal core incidences are excluded. -/
theorem subdivision_collection (hG : G.Connected) (hcore : ∃ v, G.degree v ≠ 2) :
    ∃ S : Multiset (Segment G), ValidCollection S ∧ S.bind Segment.edges = G.edgeFinset.val ∧
      ∀ s ∈ S, G.degree s.left ≠ 2 ∧ G.degree s.right ≠ 2 := by
  classical
  obtain ⟨S,hS,hEq⟩ := initial_collection G.edgeFinset (Subset.rfl)
  let P (n : ℕ) := ∃ T : Multiset (Segment G), T.card = n ∧ ValidCollection T ∧
    T.bind Segment.edges = G.edgeFinset.val
  have hex : ∃ n, P n := ⟨S.card, S, rfl, hS, hEq⟩
  obtain ⟨T,hcard,hT,hTE⟩ := Nat.find_spec hex
  refine ⟨T,hT,hTE, ?_⟩
  intro s hs
  by_contra hn
  push Not at hn
  obtain ⟨v,hd,hv⟩ : ∃ v, G.degree v = 2 ∧ (v = s.left ∨ v = s.right) := by
    by_cases h : G.degree s.left = 2
    · exact ⟨s.left,h,Or.inl rfl⟩
    · exact ⟨s.right,hn h,Or.inr rfl⟩
  have hsValid := hT s hs
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hs
  have hTE' : s.edges + R.bind Segment.edges = G.edgeFinset.val := by
    simpa [hR, Multiset.cons_bind] using hTE
  have hsub : s.edges ≤ G.edgeFinset.val := hTE' ▸ Multiset.le_add_right _ _
  have hopen : s.left ≠ s.right := by
    intro hc
    have hdeg : G.degree s.left = 2 := by
      rcases hv with he | he
      · rw [← he]; exact hd
      · rw [hc, ← he]; exact hd
    exact Segment.no_closed_regular_segment hG hcore hsValid hsub hc hdeg
  have hsi := Segment.incidence_one_of_endpoint hsValid hsub v hd hopen hv
  have htotal := Segment.incident_count (G := G) v
  rw [← hTE', Multiset.countP_add] at htotal
  change s.incidence v + _ = _ at htotal
  have hRi : (R.bind Segment.edges).countP (fun e => v ∈ e) = 1 := by omega
  obtain ⟨e,he,hev⟩ := Multiset.countP_pos.mp (by omega : 0 < (R.bind Segment.edges).countP (fun e => v ∈ e))
  obtain ⟨t,ht,het⟩ := Multiset.mem_bind.mp he
  obtain ⟨U,hU⟩ := Multiset.exists_cons_of_mem ht
  have htValid : t.Valid := hT t (by rw [hR]; exact Multiset.mem_cons.mpr (Or.inr ht))
  have hTfull : s.edges + (t.edges + U.bind Segment.edges) = G.edgeFinset.val := by
    simpa [hU, Multiset.cons_bind] using hTE'
  have htSub : t.edges ≤ G.edgeFinset.val := by
    rw [← hTfull]
    exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)
  have htNodup := Multiset.nodup_of_le htSub G.edgeFinset.nodup
  have htInc : t.incidence v = 1 := by
    rw [hU, Multiset.cons_bind, Multiset.countP_add] at hRi
    have hpos : 0 < t.incidence v := Multiset.countP_pos.mpr ⟨e,het,hev⟩
    change t.incidence v + _ = 1 at hRi
    omega
  have htv : v = t.left ∨ v = t.right := by
    by_contra! hh
    obtain ⟨k,hk⟩ := (Segment.even_incidence htNodup v).2 (fun _ => hh)
    omega
  obtain ⟨r,hr,hrEq⟩ := merge_segments hsValid htValid v hd hv htv
  have hUmem (z : Segment G) (hz : z ∈ U) : z ∈ T := by
    rw [hR, hU]
    simp [hz]
  have hvalid : ValidCollection (r ::ₘ U) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hr
    · exact hT z (hUmem z hz)
  have hUeq : (r ::ₘ U).bind Segment.edges = G.edgeFinset.val := by
    rw [Multiset.cons_bind, hrEq, Multiset.add_assoc, hTfull]
  have hmin := Nat.find_min' hex (show P (r ::ₘ U).card from ⟨r ::ₘ U,rfl,hvalid,hUeq⟩)
  rw [hR, hU] at hcard
  simp only [Multiset.card_cons] at hcard hmin
  omega

end
end MostafaSubdivision
