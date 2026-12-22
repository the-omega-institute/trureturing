/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivisionCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Count core vertices, segment edges and subdivision vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaSubdivision

open SimpleGraph Finset
open scoped Sym2

namespace MostafaSubdivision

set_option linter.unusedSectionVars false
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Segment

def interiors (s : Segment G) : Multiset V := s.walk.support.tail.dropLast

def endpoints (s : Segment G) : Multiset V := s.left ::ₘ s.right ::ₘ 0

private theorem walk_incidence_support {u w : V} (p : G.Walk u w) (v : V) :
    (p.edges : Multiset (Sym2 V)).countP (fun e => v ∈ e) +
      ((if v = u then 1 else 0) + (if v = w then 1 else 0)) =
      2 * (p.support : Multiset V).count v := by
  induction p with
  | @nil a =>
    change 0 + ((if v = a then 1 else 0) + (if v = a then 1 else 0)) =
      2 * (a ::ₘ 0 : Multiset V).count v
    simp only [Multiset.count_cons, Multiset.count_zero, zero_add]
    split_ifs <;> omega
  | @cons a b c h p ih =>
    change (s(a,b) ::ₘ (p.edges : Multiset (Sym2 V))).countP (fun e => v ∈ e) +
      ((if v = a then 1 else 0) + (if v = c then 1 else 0)) =
      2 * (a ::ₘ (p.support : Multiset V)).count v
    rw [Multiset.countP_cons, Multiset.count_cons]
    simp only [Sym2.mem_iff]
    have hn := h.ne
    by_cases ha : v = a
    · simp [ha, hn] at ih ⊢
      omega
    · by_cases hb : v = b
      · simp [hb, Ne.symm hn] at ih ⊢
        omega
      · simp [ha, hb] at ih ⊢
        omega

theorem endpoints_count (s : Segment G) (v : V) :
    s.endpoints.count v = s.ports v := by
  simp only [endpoints, ports, Multiset.count_cons, Multiset.count_zero, zero_add]
  omega

theorem support_eq (s : Segment G) (hs : s.Valid) :
    (s.walk.support : Multiset V) = s.endpoints + s.interiors := by
  rcases s with ⟨a,b,p⟩
  cases p with
  | nil => exfalso; exact Nat.not_lt_zero _ hs.1
  | cons h q =>
    have he := List.dropLast_append_getLast q.support_ne_nil
    rw [Walk.getLast_support] at he
    have hm : (q.support : Multiset V) = b ::ₘ (q.support.dropLast : Multiset V) := by
      calc
        _ = (↑(q.support.dropLast ++ [b]) : Multiset V) := congrArg (fun l : List V => (l : Multiset V)) he.symm
        _ = (q.support.dropLast : Multiset V) + {b} := by rw [← Multiset.coe_add]; rfl
        _ = _ := by rw [Multiset.add_comm]; rfl
    change a ::ₘ (q.support : Multiset V) =
      (a ::ₘ b ::ₘ 0) + (q.support.dropLast : Multiset V)
    rw [hm, Multiset.cons_add, Multiset.cons_add, zero_add]

/-- Every interior occurrence uses two incident edges, every endpoint occurrence
uses one. This identity counts repeated endpoints of loops twice. -/
theorem incidence_formula (s : Segment G) (hs : s.Valid) (v : V) :
    s.incidence v = s.endpoints.count v + 2 * s.interiors.count v := by
  have h := walk_incidence_support s.walk v
  change s.incidence v + s.ports v = _ at h
  rw [support_eq s hs, Multiset.count_add, ← endpoints_count] at h
  omega

theorem interior_count_eq_zero (s : Segment G) (hs : s.Valid) (v : V)
    (hv : G.degree v ≠ 2) : s.interiors.count v = 0 := by
  have h := incidence_formula s hs v
  rw [hs.2 v hv, endpoints_count] at h
  omega

theorem edges_card (s : Segment G) (hs : s.Valid) :
    s.edges.card = s.interiors.card + 1 := by
  have hp := hs.1
  simp [edges, interiors, List.length_dropLast, List.length_tail]
  omega

end Segment

/-- The aggregate incidence identity for any valid collection. -/
theorem collection_incidence (S : Multiset (Segment G)) (hs : ValidCollection S) (v : V) :
    (S.bind Segment.edges).countP (fun e => v ∈ e) =
      (S.bind Segment.endpoints).count v + 2 * (S.bind Segment.interiors).count v := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    have hs' := hs s (Multiset.mem_cons_self _ _)
    have hS : ValidCollection S := fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    simp only [Multiset.cons_bind, Multiset.countP_add, Multiset.count_add]
    change s.incidence v + _ = _
    rw [Segment.incidence_formula s hs', ih hS]
    omega

/-- Internal vertex occurrences in the segment collection are exactly the
degree-two vertices, each occurring once. Core endpoint multiplicity is its
original degree. -/
theorem collection_vertices (S : Multiset (Segment G)) (hs : ValidCollection S)
    (he : S.bind Segment.edges = G.edgeFinset.val)
    (hc : ∀ s ∈ S, G.degree s.left ≠ 2 ∧ G.degree s.right ≠ 2) :
    S.bind Segment.interiors = (univ.filter (fun v => G.degree v = 2)).val ∧
    ∀ v, (S.bind Segment.endpoints).count v =
      if G.degree v = 2 then 0 else G.degree v := by
  classical
  have hi (v : V) := collection_incidence S hs v
  simp only [he, Segment.incident_count] at hi
  have hregular (v : V) (hv : G.degree v = 2) :
      (S.bind Segment.endpoints).count v = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_bind]
    rintro ⟨s,hS,hmem⟩
    have he := hc s hS
    simp [Segment.endpoints] at hmem
    rcases hmem with h | h
    · exact he.1 (h ▸ hv)
    · exact he.2 (h ▸ hv)
  have hcore (v : V) (hv : G.degree v ≠ 2) :
      (S.bind Segment.interiors).count v = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_bind]
    rintro ⟨s,hS,hmem⟩
    exact (Multiset.count_eq_zero.mp (Segment.interior_count_eq_zero s (hs s hS) v hv)) hmem
  constructor
  · apply Multiset.ext.mpr
    intro v
    by_cases hv : G.degree v = 2
    · have h1 := hi v
      rw [hregular v hv, hv] at h1
      have hc1 : (S.bind Segment.interiors).count v = 1 := by omega
      have hm : v ∈ univ.filter (fun v => G.degree v = 2) := by simp [hv]
      rw [hc1, Multiset.count_eq_of_nodup (univ.filter (fun v => G.degree v = 2)).nodup]
      simp [hv]
    · have hm : v ∉ univ.filter (fun v => G.degree v = 2) := by simp [hv]
      rw [hcore v hv, Multiset.count_eq_zero.mpr hm]
  · intro v
    by_cases hv : G.degree v = 2
    · simp [hv, hregular v hv]
    · have h1 := hi v
      rw [hcore v hv] at h1
      simp [hv]
      omega

theorem collection_card (S : Multiset (Segment G)) (hs : ValidCollection S) :
    (S.bind Segment.edges).card = (S.bind Segment.interiors).card + S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    have hv := hs s (Multiset.mem_cons_self _ _)
    have hS : ValidCollection S := fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    simp only [Multiset.cons_bind, Multiset.card_add, Multiset.card_cons]
    rw [Segment.edges_card s hv, ih hS]
    omega

/-- The edge decomposition, with exact vertex multiplicities and the
bicyclic number of segments. -/
theorem bicyclic_subdivision (hG : G.Connected) (hcore : ∃ v, G.degree v ≠ 2)
    (hm : G.edgeFinset.card = Fintype.card V + 1) :
    ∃ S : Multiset (Segment G), ValidCollection S ∧
      S.bind Segment.edges = G.edgeFinset.val ∧
      (∀ s ∈ S, G.degree s.left ≠ 2 ∧ G.degree s.right ≠ 2) ∧
      S.bind Segment.interiors = (univ.filter (fun v => G.degree v = 2)).val ∧
      (∀ v, (S.bind Segment.endpoints).count v =
        if G.degree v = 2 then 0 else G.degree v) ∧
      S.card = (univ.filter (fun v => G.degree v ≠ 2)).card + 1 := by
  obtain ⟨S,hs,he,hc⟩ := subdivision_collection hG hcore
  obtain ⟨hi,hp⟩ := collection_vertices S hs he hc
  refine ⟨S,hs,he,hc,hi,hp,?_⟩
  have hcard := collection_card S hs
  rw [he,hi] at hcard
  change G.edgeFinset.card = (univ.filter (fun v => G.degree v = 2)).card + S.card at hcard
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun v => G.degree v = 2)
  rw [card_univ] at hpart
  change (univ.filter (fun v => G.degree v = 2)).card +
    (univ.filter (fun v => G.degree v ≠ 2)).card = Fintype.card V at hpart
  omega

end
end MostafaSubdivision
