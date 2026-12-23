/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset, mathlib/module/Mathlib.Data.Fintype.Prod, mathlib/module/Mathlib.Data.Fintype.Sets, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Paths]
   utility: none
   digest: Degree-six and degree-eight witnesses with no ordinary even cycle decomposition. -/

import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOne

open CycleColoring DikoMazakQuestionOneCore
open scoped BigOperators

section CycleParity

variable {n : ℕ}

private def Crosses (H : Finset (Fin n)) (e : Edge n) : Prop :=
  ¬ (e.1 ∈ H ↔ e.2 ∈ H)

instance (H : Finset (Fin n)) : DecidablePred (Crosses H) := fun e => by
  unfold Crosses
  infer_instance

private theorem crosses_orderedEdge (H : Finset (Fin n)) (a b : Fin n) :
    Crosses H (orderedEdge a b) ↔ ¬ (a ∈ H ↔ b ∈ H) := by
  by_cases h : a ≤ b
  · simp [Crosses, orderedEdge, h]
  · simp only [Crosses, orderedEdge, ite_eq_right h]
    exact not_congr (iff_comm)

private def cut (w : CycleWord n) (H : Finset (Fin n)) : Finset (Edge n) :=
  w.edges.filter (Crosses H)

private def attachments (w : CycleWord n) (H : Finset (Fin n)) (c : Fin n) :
    Finset (Edge n) :=
  w.edges.filter fun e => Crosses H e ∧ Incident c e

private theorem even_cut_of_edgeAt_injective (w : CycleWord n)
    (hinj : Function.Injective w.edgeAt) (H : Finset (Fin n)) :
    Even (cut w H).card := by
  classical
  let f : Fin w.length → ℕ := fun i => if w.vertex i ∈ H then 1 else 0
  have hrotate : (∑ i : Fin w.length, f (w.next i)) = ∑ i : Fin w.length, f i :=
    Equiv.sum_comp w.next f
  have hcut : (cut w H).card =
      ∑ i : Fin w.length, if Crosses H (w.edgeAt i) then 1 else 0 := by
    calc
      (cut w H).card = ∑ e ∈ w.edges, if Crosses H e then (1 : ℕ) else 0 := by
        simpa only [cut, Nat.cast_id] using
          (Finset.natCast_card_filter (R := ℕ) (Crosses H) w.edges)
      _ = ∑ i : Fin w.length, if Crosses H (w.edgeAt i) then 1 else 0 := by
        rw [CycleWord.edges, Finset.sum_image hinj.injOn]
  have hsum : (∑ i : Fin w.length, (f i + f (w.next i))) =
      ∑ i : Fin w.length,
        (2 * (if Internal H (w.edgeAt i) then 1 else 0) +
          (if Crosses H (w.edgeAt i) then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [CycleWord.edgeAt, internal_orderedEdge, crosses_orderedEdge]
    by_cases ha : w.vertex i ∈ H <;> by_cases hb : w.vertex (w.next i) ∈ H <;>
      simp [f, ha, hb]
  rw [Finset.sum_add_distrib, hrotate] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hcut] at hsum
  refine ⟨(∑ i : Fin w.length, f i) -
    (∑ i : Fin w.length, if Internal H (w.edgeAt i) then 1 else 0), ?_⟩
  omega

private theorem even_cut (w : CycleWord n) (hw : w.IsEvenCycle) (H : Finset (Fin n)) :
    Even (cut w H).card :=
  even_cut_of_edgeAt_injective w (w.edgeAt_injective hw) H

private theorem even_internal_of_closed (w : CycleWord n) (hw : w.IsEvenCycle)
    (H : Finset (Fin n)) (hclosed : ∀ e ∈ w.edges, e.1 ∈ H ↔ e.2 ∈ H) :
    Even (w.edges.filter (Internal H)).card := by
  rcases w.internal_filter_eq_edges_or_empty H hclosed with h | h
  · rw [h, w.edges_card hw]
    exact hw.1
  · simp [h]

/-- If every crossing edge of an even cycle meets the same center outside
the gadget, the internal edges of that gadget occur in even number. -/
private theorem even_internal_no_external (w : CycleWord n) (hw : w.IsEvenCycle)
    (H : Finset (Fin n)) (c : Fin n) (hc : c ∉ H)
    (hcross : ∀ e ∈ w.edges, Crosses H e → Incident c e) :
    Even (w.edges.filter (Internal H)).card := by
  classical
  by_cases hnone : cut w H = ∅
  · apply even_internal_of_closed w hw H
    intro e he
    by_contra h
    have hm : e ∈ cut w H := Finset.mem_filter.mpr ⟨he, h⟩
    rw [hnone] at hm
    exact Finset.notMem_empty e hm
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hnone
    obtain ⟨hew, hex⟩ := Finset.mem_filter.mp he
    have hcv := w.vertex_mem_of_incident hew (hcross e hew hex)
    have htwo := w.incident_card hw hcv
    have hsub : cut w H ⊆ w.edges.filter (Incident c) := by
      intro a ha
      obtain ⟨haw, hax⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haw, hcross a haw hax⟩
    have hle := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr (show (cut w H).Nonempty from ⟨e, he⟩)
    obtain ⟨k, hk⟩ := even_cut w hw H
    have hcard : (cut w H).card = 2 := by omega
    have heq : cut w H = w.edges.filter (Incident c) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hall : ∀ a ∈ w.edges, Incident c a ↔ Crosses H a := by
      intro a ha
      constructor
      · intro hi
        have hm : a ∈ cut w H := heq.symm ▸ Finset.mem_filter.mpr ⟨ha, hi⟩
        exact (Finset.mem_filter.mp hm).2
      · exact hcross a ha
    have hclosed : ∀ a ∈ w.edges, a.1 ∈ insert c H ↔ a.2 ∈ insert c H := by
      intro a ha
      by_cases h₁ : a.1 ∈ H <;> by_cases h₂ : a.2 ∈ H
      · simp [Finset.mem_insert, h₁, h₂]
      · have hi := (hall a ha).mpr (fun h => h₂ (h.mp h₁))
        have hcenter := hi.resolve_left (fun h => hc (h.symm ▸ h₁))
        simp [Finset.mem_insert, h₁, hcenter.symm]
      · have hi := (hall a ha).mpr (fun h => h₁ (h.mpr h₂))
        have hcenter := hi.resolve_right (fun h => hc (h.symm ▸ h₂))
        simp [Finset.mem_insert, h₂, hcenter.symm]
      · have hi : ¬ Incident c a := by
          intro h
          exact (hall a ha).mp h ⟨fun h' => (h₁ h').elim, fun h' => (h₂ h').elim⟩
        have hn₁ : a.1 ≠ c := fun h => hi (Or.inl h.symm)
        have hn₂ : a.2 ≠ c := fun h => hi (Or.inr h.symm)
        simp [Finset.mem_insert, h₁, h₂, hn₁, hn₂]
    have heinside : Internal (insert c H) e := by
      have hi := hcross e hew hex
      have hclosed' := hclosed e hew
      rcases hi with hi | hi
      · have hm : e.1 ∈ insert c H := Finset.mem_insert.mpr (Or.inl hi.symm)
        exact ⟨hm, hclosed'.mp hm⟩
      · have hm : e.2 ∈ insert c H := Finset.mem_insert.mpr (Or.inl hi.symm)
        exact ⟨hclosed'.mpr hm, hm⟩
    have hfull : w.edges.filter (Internal (insert c H)) = w.edges := by
      rcases w.internal_filter_eq_edges_or_empty (insert c H) hclosed with h | h
      · exact h
      · have hm : e ∈ w.edges.filter (Internal (insert c H)) :=
          Finset.mem_filter.mpr ⟨hew, heinside⟩
        rw [h] at hm
        exact (Finset.notMem_empty e hm).elim
    have hinternal : w.edges.filter (Internal H) =
        w.edges.filter (fun a => ¬ Incident c a) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hinside⟩
        exact ⟨ha, fun hi => (hall a ha).mp hi ⟨fun _ => hinside.2, fun _ => hinside.1⟩⟩
      · rintro ⟨ha, hi⟩
        have hm : a ∈ w.edges.filter (Internal (insert c H)) := hfull.symm ▸ ha
        have hinside := (Finset.mem_filter.mp hm).2
        simp only [Internal, Finset.mem_insert] at hinside
        exact ⟨ha, hinside.1.resolve_left (fun h => hi (Or.inl h.symm)),
          hinside.2.resolve_left (fun h => hi (Or.inr h.symm))⟩
    have hpartition := Finset.card_filter_add_card_filter_not (s := w.edges) (Incident c)
    rw [← hinternal, htwo, w.edges_card hw] at hpartition
    obtain ⟨j, hj⟩ := hw.1
    exact ⟨j - 1, by omega⟩

/-- A used external edge is the unique crossing edge not incident with the
center. The cycle consequently uses exactly one center attachment. -/
private theorem attachment_card_of_external (w : CycleWord n) (hw : w.IsEvenCycle)
    (H : Finset (Fin n)) (c : Fin n) (x : Edge n)
    (hx : x ∈ w.edges) (hxcross : Crosses H x) (hxcenter : ¬ Incident c x)
    (hcross : ∀ e ∈ w.edges, Crosses H e → e = x ∨ Incident c e) :
    (attachments w H c).card = 1 := by
  classical
  have hxm : x ∈ cut w H := Finset.mem_filter.mpr ⟨hx, hxcross⟩
  have heq : attachments w H c = (cut w H).erase x := by
    ext e
    simp only [attachments, cut, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨he, hce, hie⟩
      exact ⟨fun h => hxcenter (h ▸ hie), he, hce⟩
    · rintro ⟨hne, he, hce⟩
      exact ⟨he, hce, (hcross e he hce).resolve_left hne⟩
  have hcard := Finset.card_erase_of_mem hxm
  rw [← heq] at hcard
  have hpos := Finset.card_pos.mpr (show (cut w H).Nonempty from ⟨x, hxm⟩)
  obtain ⟨k, hk⟩ := even_cut w hw H
  have ha_pos : 0 < (attachments w H c).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp ha_pos
  have hcv := w.vertex_mem_of_incident (Finset.mem_filter.mp ha).1
    (Finset.mem_filter.mp ha).2.2
  have htwo := w.incident_card hw hcv
  have hsub : attachments w H c ⊆ w.edges.filter (Incident c) := by
    intro e he
    obtain ⟨hew, _, hei⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hew, hei⟩
  have hle := Finset.card_le_card hsub
  omega

private theorem existsUnique_attachment_of_external (w : CycleWord n) (hw : w.IsEvenCycle)
    (H : Finset (Fin n)) (c : Fin n) (x : Edge n)
    (hx : x ∈ w.edges) (hxcross : Crosses H x) (hxcenter : ¬ Incident c x)
    (hcross : ∀ e ∈ w.edges, Crosses H e → e = x ∨ Incident c e) :
    ∃! e, e ∈ w.edges ∧ Crosses H e ∧ Incident c e := by
  simpa only [attachments, Finset.mem_filter] using
    Finset.card_eq_one_iff_existsUnique.mp
      (attachment_card_of_external w hw H c x hx hxcross hxcenter hcross)

end CycleParity

/-- The two gadgets indexed by a core edge lie at its two endpoints. -/
private abbrev Gadget := CoreEdge × Bool

private def incident (v : Fin 5) (e : CoreEdge) : Prop := Incident v e.val

instance (v : Fin 5) : DecidablePred (incident v) := fun e =>
  inferInstanceAs (Decidable (Incident v e.val))

private def degree (S : Finset CoreEdge) (v : Fin 5) : ℕ :=
  (S.filter (incident v)).card

private theorem core_card : (Finset.univ : Finset CoreEdge).card = 10 := by decide

private theorem incidence_sum (S : Finset CoreEdge) :
    ∑ v : Fin 5, degree S v = 2 * S.card := by
  have hEnds (e : CoreEdge) :
      (∑ v : Fin 5, if incident v e then (1 : ℕ) else 0) = 2 := by
    simp only [Finset.sum_boole, Nat.cast_id]
    have hFilter : Finset.univ.filter (fun v : Fin 5 => incident v e) =
        {e.val.1, e.val.2} := by
      apply Finset.ext
      intro v
      simp only [↓Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, incident, Incident]
    rw [hFilter, Finset.card_pair_eq_two_iff]
    exact ne_of_lt e.property
  calc
    ∑ v : Fin 5, degree S v =
        ∑ v : Fin 5, ∑ e ∈ S, if incident v e then (1 : ℕ) else 0 := by
      simp only [degree, Finset.sum_boole, Nat.cast_id]
    _ = ∑ e ∈ S, ∑ v : Fin 5, if incident v e then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = 2 * S.card := by
      rw [Finset.sum_const_nat (fun e _ => hEnds e), Nat.mul_comm]

/-- A nonempty even subgraph of the core with degrees zero or two has four edges. -/
private theorem card_eq_four (S : Finset CoreEdge) (hNonempty : S.Nonempty)
    (hEven : Even S.card) (hDegree : ∀ v, degree S v = 0 ∨ degree S v = 2) :
    S.card = 4 := by
  have hBound : (∑ v : Fin 5, degree S v) ≤ ∑ _ : Fin 5, (2 : ℕ) := by
    apply Finset.sum_le_sum
    intro v _
    rcases hDegree v with h | h <;> omega
  have hTen : (∑ _ : Fin 5, (2 : ℕ)) = 10 := by decide
  rw [incidence_sum, hTen] at hBound
  have hNeTwo : S.card ≠ 2 := by
    intro hTwo
    obtain ⟨e, f, hne, hS⟩ := Finset.card_eq_two.mp hTwo
    have he : e ∈ S := by simp [hS]
    have hf : f ∈ S := by simp [hS]
    have both (v : Fin 5) (hv : incident v e) : incident v f := by
      have he' : e ∈ S.filter (incident v) := Finset.mem_filter.mpr ⟨he, hv⟩
      have hPos : 0 < degree S v := Finset.card_pos.mpr ⟨e, he'⟩
      have hFull : S.filter (incident v) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          change S.card ≤ degree S v
          rcases hDegree v with h | h <;> omega)
      have hf' : f ∈ S.filter (incident v) := by rwa [hFull]
      exact (Finset.mem_filter.mp hf').2
    have hLeft : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 := both _ (Or.inl rfl)
    have hRight : e.val.2 = f.val.1 ∨ e.val.2 = f.val.2 := both _ (Or.inr rfl)
    apply hne
    apply Subtype.ext
    rcases hLeft with h₁ | h₁ <;> rcases hRight with h₂ | h₂
    · exact (ne_of_lt e.property (h₁.trans h₂.symm)).elim
    · exact Prod.ext h₁ h₂
    · exact (lt_asymm e.property (by simpa only [h₁, h₂] using f.property)).elim
    · exact (ne_of_lt e.property (h₁.trans h₂.symm)).elim
  have hPos := Finset.card_pos.mpr hNonempty
  have hMod := Nat.even_iff.mp hEven
  omega

private def projected {n : ℕ} (external : CoreEdge ↪ Edge n) (W : Finset (Edge n)) :
    Finset CoreEdge :=
  Finset.univ.filter fun e => external e ∈ W

@[simp] private theorem mem_projected {n : ℕ} (external : CoreEdge ↪ Edge n)
    {e : CoreEdge} {W : Finset (Edge n)} :
    e ∈ projected external W ↔ external e ∈ W := by
  simp [projected]

/-- Exact coverage of the external edges transports to an exact cover of the core. -/
private theorem projected_obstruction {n k : ℕ} {G : Finset (Edge n)}
    {D : ColoredCycleFamily n k} (hD : D.IsDecomposition G)
    (external : CoreEdge ↪ Edge n) (hExternal : ∀ e, external e ∈ G)
    (hEven : ∀ i, Even (projected external (D.cycle i).edges).card)
    (hDegree : ∀ i v, degree (projected external (D.cycle i).edges) v = 0 ∨
      degree (projected external (D.cycle i).edges) v = 2) : False := by
  let P : Fin D.count → Finset CoreEdge := fun i => projected external (D.cycle i).edges
  have hCover : Finset.univ.biUnion P = Finset.univ := by
    ext e
    constructor
    · intro _
      exact Finset.mem_univ e
    · intro _
      obtain ⟨i, hi, _⟩ := (D.mem_graph_iff_existsUnique_cycle hD (external e)).mp (hExternal e)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (mem_projected external).mpr hi⟩
  have hDisj : (↑(Finset.univ : Finset (Fin D.count)) : Set (Fin D.count)).PairwiseDisjoint P := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact (Finset.disjoint_left.mp (hD.2.2.1 i j hne))
      ((mem_projected external).mp hi) ((mem_projected external).mp hj)
  have hDvd : 4 ∣ ∑ i, (P i).card := by
    apply Finset.dvd_sum
    intro i _
    by_cases h : (P i).Nonempty
    · rw [card_eq_four (P i) h (hEven i) (hDegree i)] <;> exact dvd_refl 4
    · have hEmpty : P i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [hEmpty]
  rw [← Finset.card_biUnion hDisj, hCover, core_card] at hDvd
  exact (by decide : ¬ (4 ∣ (10 : ℕ))) hDvd

/-- Each center contributes zero or two edges to a simple cycle. -/
private theorem center_card_cases {n : ℕ} (w : CycleWord n) (hw : w.IsEvenCycle) (v : Fin n) :
    (w.edges.filter (Incident v)).card = 0 ∨ (w.edges.filter (Incident v)).card = 2 := by
  by_cases hv : v ∈ w.vertices
  · exact Or.inr (w.incident_card hw hv)
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ he hInc => hv (w.vertex_mem_of_incident he hInc)

/-- Even block cuts and distinct center attachments give projected degree zero or two. -/
private theorem degree_cases_of_cut {n : ℕ} (w : CycleWord n) (hw : w.IsEvenCycle)
    (external : CoreEdge ↪ Edge n) (v : Fin 5) (center : Fin n)
    (cut : Finset (Edge n)) (attach : CoreEdge → Edge n)
    (hCut : cut = ((projected external w.edges).filter (incident v)).map external)
    (hEven : Even cut.card)
    (hAttach : Set.MapsTo attach
      (↑((projected external w.edges).filter (incident v)) : Set CoreEdge)
      (↑(w.edges.filter (Incident center)) : Set (Edge n)))
    (hDistinct : (↑((projected external w.edges).filter (incident v)) : Set CoreEdge).InjOn
      attach) :
    degree (projected external w.edges) v = 0 ∨
      degree (projected external w.edges) v = 2 := by
  have hBound : degree (projected external w.edges) v ≤
      (w.edges.filter (Incident center)).card :=
    Finset.card_le_card_of_injOn attach hAttach hDistinct
  rw [hCut, Finset.card_map] at hEven
  have hMod : degree (projected external w.edges) v % 2 = 0 := Nat.even_iff.mp hEven
  rcases center_card_cases w hw center with h | h <;> omega

private theorem even_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  rw [even_iff_two_dvd]
  exact Finset.dvd_sum fun i hi => (h i hi).two_dvd

/-- An external edge singles out its unique cycle in the exact cover of a gadget. -/
private theorem internal_mod_of_exact_cover {n k : ℕ} {G : Finset (Edge n)}
    {D : ColoredCycleFamily n k} (hD : D.IsDecomposition G)
    (inside : Finset (Edge n)) (hInside : inside ⊆ G)
    (external : Edge n)
    (hQuiet : ∀ i, external ∉ (D.cycle i).edges →
      Even (((D.cycle i).edges ∩ inside).card)) (i : Fin D.count) :
    ((D.cycle i).edges ∩ inside).card % 2 =
      if external ∈ (D.cycle i).edges then inside.card % 2 else 0 := by
  by_cases hi : external ∈ (D.cycle i).edges
  · let parts : Fin D.count → Finset (Edge n) := fun j => (D.cycle j).edges ∩ inside
    have hCover : Finset.univ.biUnion parts = inside := by
      ext e
      constructor
      · intro he
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_inter.mp hj).2
      · intro he
        obtain ⟨j, hj, _⟩ := (D.mem_graph_iff_existsUnique_cycle hD e).mp (hInside he)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hj, he⟩⟩
    have hDisj :
        (↑(Finset.univ : Finset (Fin D.count)) : Set (Fin D.count)).PairwiseDisjoint parts := by
      intro a _ b _ hne
      apply Finset.disjoint_left.mpr
      intro e ha hb
      exact (Finset.disjoint_left.mp (hD.2.2.1 a b hne))
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have hRest : Even (∑ j ∈ Finset.univ.erase i, (parts j).card) := by
      apply even_sum
      intro j hj
      apply hQuiet j
      intro he
      exact (Finset.disjoint_left.mp (hD.2.2.1 j i (Finset.mem_erase.mp hj).1)) he hi
    have hSum : (∑ j ∈ Finset.univ.erase i, (parts j).card) + (parts i).card = inside.card :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans
        ((Finset.card_biUnion hDisj).symm.trans (congrArg Finset.card hCover))
    have hMod := Nat.even_iff.mp hRest
    rw [ite_eq_left hi]
    change (parts i).card % 2 = inside.card % 2
    omega
  · rw [ite_eq_right hi]
    exact Nat.even_iff.mp (hQuiet i hi)

private theorem active_gadgets_card (S : Finset CoreEdge) :
    (Finset.univ.filter fun g : Gadget => g.1 ∈ S).card = S.card * 2 := by
  have hProduct : (Finset.univ.filter fun g : Gadget => g.1 ∈ S) =
      S ×ˢ (Finset.univ : Finset Bool) := by
    ext g
    simp
  have hBoolCard : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [hProduct, Finset.card_product, hBoolCard]

/-- Uniform gadget parity gives an even internal total in every cycle.
For odd gadget sizes the active terms occur twice for every projected edge. -/
private theorem even_internal_sum {n k : ℕ} {G : Finset (Edge n)}
    {D : ColoredCycleFamily n k} (hD : D.IsDecomposition G)
    (external : CoreEdge ↪ Edge n)
    (inside : Gadget → Finset (Edge n)) (hInside : ∀ g, inside g ⊆ G)
    (p : ℕ) (hParity : ∀ g, (inside g).card % 2 = p)
    (hQuiet : ∀ i g, external g.1 ∉ (D.cycle i).edges →
      Even (((D.cycle i).edges ∩ inside g).card)) (i : Fin D.count) :
    Even (∑ g : Gadget, ((D.cycle i).edges ∩ inside g).card) := by
  let S := projected external (D.cycle i).edges
  let count : Gadget → ℕ := fun g => ((D.cycle i).edges ∩ inside g).card
  let correction : Gadget → ℕ := fun g => if g.1 ∈ S then p else 0
  have hCorrect (g : Gadget) : count g % 2 = correction g := by
    simpa only [count, correction, S, mem_projected, hParity g] using
      internal_mod_of_exact_cover hD (inside g) (hInside g) (external g.1)
        (fun j => hQuiet j g) i
  have hShift : Even (∑ g : Gadget, (count g + correction g)) := by
    apply even_sum
    intro g _
    rw [Nat.even_iff]
    have h := hCorrect g
    omega
  have hAdjustment : (∑ g : Gadget, correction g) = 2 * (S.card * p) := by
    calc
      (∑ g : Gadget, correction g) =
          ∑ _ ∈ Finset.univ.filter (fun g : Gadget => g.1 ∈ S), p :=
        (Finset.sum_filter (fun g : Gadget => g.1 ∈ S) (fun _ => p)).symm
      _ = 2 * (S.card * p) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), active_gadgets_card]
        ac_rfl
  rw [Finset.sum_add_distrib, hAdjustment, Nat.even_iff] at hShift
  change Even (∑ g : Gadget, count g)
  rw [Nat.even_iff]
  omega

/-- Obtain the cardinality partition from pairwise-disjoint gadget parts, center
parts, and the mapped projection. -/
private theorem card_edge_partition {n : ℕ} (W : Finset (Edge n)) (center : Fin 5 → Fin n)
    (inside : Gadget → Finset (Edge n)) (external : CoreEdge ↪ Edge n)
    (hInternal : (↑(Finset.univ : Finset Gadget) : Set Gadget).PairwiseDisjoint
      (fun g => W ∩ inside g))
    (hCenters : (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun v => W.filter (Incident (center v))))
    (hParts :
      let A := Finset.univ.biUnion (fun g => W ∩ inside g)
      let B := Finset.univ.biUnion (fun v => W.filter (Incident (center v)))
      let C := (projected external W).map external
      Disjoint A B ∧ Disjoint (A ∪ B) C ∧ (A ∪ B) ∪ C = W) :
    W.card = (∑ g : Gadget, (W ∩ inside g).card) +
      (∑ v : Fin 5, (W.filter (Incident (center v))).card) +
      (projected external W).card := by
  rcases hParts with ⟨hAB, hABC, hCover⟩
  calc
    W.card = ((Finset.univ.biUnion (fun g => W ∩ inside g) ∪
        Finset.univ.biUnion (fun v => W.filter (Incident (center v)))) ∪
        (projected external W).map external).card :=
      congrArg Finset.card hCover.symm
    _ = _ := by
      rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
        Finset.card_biUnion hInternal, Finset.card_biUnion hCenters, Finset.card_map]

private theorem even_projected_of_partition {n : ℕ} (w : CycleWord n) (hw : w.IsEvenCycle)
    (center : Fin 5 → Fin n) (inside : Gadget → Finset (Edge n))
    (external : CoreEdge ↪ Edge n)
    (hInternal : Even (∑ g : Gadget, (w.edges ∩ inside g).card))
    (hPartition : w.edges.card = (∑ g : Gadget, (w.edges ∩ inside g).card) +
      (∑ v : Fin 5, (w.edges.filter (Incident (center v))).card) +
      (projected external w.edges).card) :
    Even (projected external w.edges).card := by
  have hCenters : Even (∑ v : Fin 5, (w.edges.filter (Incident (center v))).card) := by
    apply even_sum
    intro v _
    rcases center_card_cases w hw (center v) with h | h <;> rw [h] <;> decide
  have hTotal : Even w.edges.card := by simpa only [w.edges_card hw] using hw.1
  rw [Nat.even_iff] at hInternal hCenters hTotal ⊢
  omega

/-- Final obstruction given the graph-specific gadget and block-cut interfaces.
The internal parity parameter is zero for degree six and one for degree eight. -/
private theorem obstruction {n k : ℕ} {G : Finset (Edge n)}
    {D : ColoredCycleFamily n k} (hD : D.IsDecomposition G)
    (external : CoreEdge ↪ Edge n) (hExternal : ∀ e, external e ∈ G)
    (center : Fin 5 → Fin n)
    (inside : Gadget → Finset (Edge n)) (hInside : ∀ g, inside g ⊆ G)
    (p : ℕ) (hParity : ∀ g, (inside g).card % 2 = p)
    (hQuiet : ∀ i g, external g.1 ∉ (D.cycle i).edges →
      Even (((D.cycle i).edges ∩ inside g).card))
    (hPartition : ∀ i, (D.cycle i).edges.card =
      (∑ g : Gadget, ((D.cycle i).edges ∩ inside g).card) +
      (∑ v : Fin 5, ((D.cycle i).edges.filter (Incident (center v))).card) +
      (projected external (D.cycle i).edges).card)
    (cut : Fin D.count → Fin 5 → Finset (Edge n))
    (hCut : ∀ i v, cut i v =
      ((projected external (D.cycle i).edges).filter (incident v)).map external)
    (hCutEven : ∀ i v, Even (cut i v).card)
    (attach : Fin D.count → Fin 5 → CoreEdge → Edge n)
    (hAttach : ∀ i v, Set.MapsTo (attach i v)
      (↑((projected external (D.cycle i).edges).filter (incident v)) : Set CoreEdge)
      (↑((D.cycle i).edges.filter (Incident (center v))) : Set (Edge n)))
    (hDistinct : ∀ i v,
      (↑((projected external (D.cycle i).edges).filter (incident v)) : Set CoreEdge).InjOn
        (attach i v)) : False := by
  apply projected_obstruction hD external hExternal
  · intro i
    exact even_projected_of_partition (D.cycle i) (hD.1 i) center inside external
      (even_internal_sum hD external inside hInside p hParity hQuiet i) (hPartition i)
  · intro i v
    exact degree_cases_of_cut (D.cycle i) (hD.1 i) external v (center v)
      (cut i v) (attach i v) (hCut i v) (hCutEven i v) (hAttach i v) (hDistinct i v)


private abbrev GEdge (d : Degree) := Edge (5 * d.width)

private def gadgetIndex (g : Gadget) : Index :=
  if g.2 then toward g.1.val.2 g.1.val.1 else toward g.1.val.1 g.1.val.2

private theorem gadgetIndex_injective : Function.Injective gadgetIndex := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  have he := ne_of_lt e.property
  have hf := ne_of_lt f.property
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg target h
  cases b <;> cases c
  · have hleft : e.val.1 = f.val.1 := h₁
    have hright : e.val.2 = f.val.2 := by
      simpa [gadgetIndex, target_toward, he, hf] using h₂
    exact Prod.ext (Subtype.ext (Prod.ext hleft hright)) rfl
  · have hleft : e.val.1 = f.val.2 := h₁
    have hright : e.val.2 = f.val.1 := by
      simpa [gadgetIndex, target_toward, he, hf.symm] using h₂
    exact (lt_asymm e.property (by simpa only [hleft, hright] using f.property)).elim
  · have hleft : e.val.2 = f.val.1 := h₁
    have hright : e.val.1 = f.val.2 := by
      simpa [gadgetIndex, target_toward, he.symm, hf] using h₂
    exact (lt_asymm e.property (by simpa only [hleft, hright] using f.property)).elim
  · have hleft : e.val.2 = f.val.2 := h₁
    have hright : e.val.1 = f.val.1 := by
      simpa [gadgetIndex, target_toward, he.symm, hf.symm] using h₂
    exact Prod.ext (Subtype.ext (Prod.ext hright hleft)) rfl

private theorem gadgetIndex_surjective : Function.Surjective gadgetIndex := by
  intro g
  have hne : g.1 ≠ target g := by
    intro h
    have he := congrArg Fin.val h
    change g.1.val = (g.1.val + g.2.val + 1) % 5 at he
    have hi := g.1.isLt
    have hs := g.2.isLt
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(⟨(g.1, target g), h⟩, false), toward_target g⟩
  · exact ⟨(⟨(target g, g.1), h⟩, true), toward_target g⟩

private def inside (d : Degree) (g : Gadget) : Finset (GEdge d) :=
  (edges d).filter (Internal (gadget d (gadgetIndex g)))

private theorem inside_subset (d : Degree) (g : Gadget) :
    inside d g ⊆ edges d := Finset.filter_subset _ _

private theorem eq_of_mem_gadgets {d : Degree} {g h : Index} {v : Vertex d}
    (hg : v ∈ gadget d g) (hh : v ∈ gadget d h) : g = h :=
  ((mem_gadget_iff d g v).mp hg).2.symm.trans ((mem_gadget_iff d h v).mp hh).2

private theorem block_of_mem_gadget {d : Degree} {g : Index} {v : Vertex d}
    (hv : v ∈ gadget d g) : block v = g.1 :=
  congrArg Prod.fst ((mem_gadget_iff d g v).mp hv).2

private theorem external_endpoints (d : Degree) (x : CoreEdge) :
    (external d x).1 ∈ gadget d (gadgetIndex (x, false)) ∧
      (external d x).2 ∈ gadget d (gadgetIndex (x, true)) :=
  ⟨terminal_mem d _, terminal_mem d _⟩

private theorem external_blocks (d : Degree) (x : CoreEdge) :
    block (external d x).1 = x.val.1 ∧ block (external d x).2 = x.val.2 :=
  ⟨block_of_mem_gadget (external_endpoints d x).1,
    block_of_mem_gadget (external_endpoints d x).2⟩

private theorem external_not_incident (d : Degree) (v : Fin 5) (x : CoreEdge) :
    ¬ Incident (center d v) (external d x) := by
  intro h
  rcases h with h | h
  · exact center_not_mem_gadget d v _ (h.symm ▸ (external_endpoints d x).1)
  · exact center_not_mem_gadget d v _ (h.symm ▸ (external_endpoints d x).2)

private theorem external_crosses_iff (d : Degree) (x : CoreEdge) (g : Gadget) :
    Crosses (gadget d (gadgetIndex g)) (external d x) ↔ x = g.1 := by
  have h₁ : (external d x).1 ∈ gadget d (gadgetIndex g) ↔ (x, false) = g := by
    constructor
    · exact fun h => gadgetIndex_injective (eq_of_mem_gadgets (external_endpoints d x).1 h)
    · intro h
      exact h ▸ (external_endpoints d x).1
  have h₂ : (external d x).2 ∈ gadget d (gadgetIndex g) ↔ (x, true) = g := by
    constructor
    · exact fun h => gadgetIndex_injective (eq_of_mem_gadgets (external_endpoints d x).2 h)
    · intro h
      exact h ▸ (external_endpoints d x).2
  rcases g with ⟨y, b⟩
  rw [Crosses, h₁, h₂]
  cases b <;> simp

private theorem gadget_crossing {d : Degree} (g : Gadget) {e : GEdge d}
    (he : e ∈ edges d) (hc : Crosses (gadget d (gadgetIndex g)) e) :
    e = external d g.1 ∨ Incident (center d (gadgetIndex g).1) e := by
  rcases edge_cases he with ⟨j, hj⟩ | ⟨j, h₁, h₂⟩ | ⟨x, rfl⟩
  · have hall : ∀ v ∈ gadget d j, v ∈ gadget d (gadgetIndex g) ↔ j = gadgetIndex g := by
      intro v hv
      constructor
      · exact eq_of_mem_gadgets hv
      · intro h
        exact h ▸ hv
    exact (hc ((hall _ hj.1).trans (hall _ hj.2).symm)).elim
  · have hm : e.2 ∈ gadget d (gadgetIndex g) := by
      by_contra hn
      apply hc
      have hn' : e.1 ∉ gadget d (gadgetIndex g) := by
        rw [h₁]
        exact center_not_mem_gadget d j.1 _
      exact ⟨fun h => (hn' h).elim, fun h => (hn h).elim⟩
    have hj := eq_of_mem_gadgets h₂ hm
    exact Or.inr (Or.inl (by simpa only [hj] using h₁.symm))
  · exact Or.inl (congrArg (external d) ((external_crosses_iff d x g).mp hc))

private def blockSet (d : Degree) (v : Fin 5) : Finset (Vertex d) :=
  Finset.univ.filter fun u => block u = v

private theorem block_crossing_iff {d : Degree} (v : Fin 5) {e : GEdge d}
    (he : e ∈ edges d) :
    Crosses (blockSet d v) e ↔ ∃ x : CoreEdge, incident v x ∧ external d x = e := by
  have hex (x : CoreEdge) :
      Crosses (blockSet d v) (external d x) ↔ incident v x := by
    obtain ⟨h₁, h₂⟩ := external_blocks d x
    simp only [Crosses, blockSet, Finset.mem_filter, Finset.mem_univ, true_and, h₁, h₂,
      incident, Incident]
    have hn : x.val.1 ≠ x.val.2 := ne_of_lt x.property
    constructor
    · intro h
      by_cases ha : x.val.1 = v
      · exact Or.inl ha.symm
      · right
        by_contra hb
        exact h ⟨fun h' => (ha h').elim, fun h' => (hb h'.symm).elim⟩
    · rintro (ha | hb) h
      · exact hn (ha.symm.trans (h.mp ha.symm).symm)
      · exact hn ((h.mpr hb.symm).trans hb)
  constructor
  · intro hc
    rcases edge_cases he with ⟨g, hg⟩ | ⟨g, h₁, h₂⟩ | ⟨x, rfl⟩
    · exfalso
      apply hc
      simp [blockSet, block_of_mem_gadget hg.1, block_of_mem_gadget hg.2]
    · exfalso
      apply hc
      simp [blockSet, h₁, block_of_mem_gadget h₂]
    · exact ⟨x, (hex x).mp hc, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hex x).mpr hx

private theorem block_cut (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.edges ⊆ edges d) (v : Fin 5) :
    cut w (blockSet d v) =
      ((projected (external d) w.edges).filter (incident v)).map (external d) := by
  ext e
  constructor
  · intro he
    obtain ⟨hw', hc⟩ := Finset.mem_filter.mp he
    obtain ⟨x, hx, rfl⟩ := (block_crossing_iff v (hw hw')).mp hc
    exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr
      ⟨(mem_projected _).mpr hw', hx⟩, rfl⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(mem_projected _).mp hs,
      (block_crossing_iff v (external_mem d x)).mpr ⟨x, hi, rfl⟩⟩

private theorem internal_not_incident {d : Degree} {g : Index} {e : GEdge d}
    (hi : Internal (gadget d g) e) (v : Fin 5) : ¬ Incident (center d v) e := by
  rintro (h | h)
  · exact center_not_mem_gadget d v g (h.symm ▸ hi.1)
  · exact center_not_mem_gadget d v g (h.symm ▸ hi.2)

private theorem incident_center_eq {d : Degree} {e : GEdge d} (he : e ∈ edges d)
    {v : Fin 5} (hv : Incident (center d v) e) : e.1 = center d v := by
  rcases edge_cases he with ⟨g, h⟩ | ⟨g, h₁, h₂⟩ | ⟨x, rfl⟩
  · exact (internal_not_incident h v hv).elim
  · rcases hv with h | h
    · exact h.symm
    · exact (center_not_mem_gadget d v g (h.symm ▸ h₂)).elim
  · exact (external_not_incident d v x hv).elim

private theorem card_partition (d : Degree) (W : Finset (GEdge d)) (hW : W ⊆ edges d) :
    W.card = (∑ g : Gadget, (W ∩ inside d g).card) +
      (∑ v : Fin 5, (W.filter (Incident (center d v))).card) +
      (projected (external d) W).card := by
  apply card_edge_partition W (center d) (inside d) (external d)
  · intro g _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e hg hj
    have hg' : Internal (gadget d (gadgetIndex g)) e :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hg).2).2
    have hj' : Internal (gadget d (gadgetIndex j)) e :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    exact hne (gadgetIndex_injective (eq_of_mem_gadgets hg'.1 hj'.1))
  · intro v _ u _ hne
    apply Finset.disjoint_left.mpr
    intro e hv hu
    obtain ⟨hew, hvi⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, hui⟩ := Finset.mem_filter.mp hu
    have heq := (incident_center_eq (hW hew) hvi).symm.trans
      (incident_center_eq (hW hew) hui)
    exact hne (by simpa only [block_center] using congrArg (block (d := d)) heq)
  · dsimp only
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro e ha hb
      obtain ⟨g, _, hga⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨v, _, hvb⟩ := Finset.mem_biUnion.mp hb
      have hi : Internal (gadget d (gadgetIndex g)) e :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hga).2).2
      exact internal_not_incident hi v (Finset.mem_filter.mp hvb).2
    · intro e hab hc
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hc
      rcases Finset.mem_union.mp hab with ha | hb
      · obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp ha
        have hi : Internal (gadget d (gadgetIndex g)) (external d x) :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp hg).2).2
        obtain ⟨h₁, h₂⟩ := external_blocks d x
        exact (ne_of_lt x.property) (h₁.symm.trans
          ((block_of_mem_gadget hi.1).trans ((block_of_mem_gadget hi.2).symm.trans h₂)))
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hb
        exact external_not_incident d v x (Finset.mem_filter.mp hv).2
    · ext e
      constructor
      · intro he
        rcases Finset.mem_union.mp he with hab | hc
        · rcases Finset.mem_union.mp hab with ha | hb
          · obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp ha
            exact (Finset.mem_inter.mp hg).1
          · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hb
            exact (Finset.mem_filter.mp hv).1
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hc
          exact (mem_projected _).mp hx
      · intro he
        rcases edge_cases (hW he) with ⟨j, hj⟩ | ⟨j, h₁, _⟩ | ⟨x, rfl⟩
        · obtain ⟨g, hg⟩ := gadgetIndex_surjective j
          have hi : e ∈ inside d g := Finset.mem_filter.mpr ⟨hW he, hg.symm ▸ hj⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_inter.mpr ⟨he, hi⟩⟩))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨he, Or.inl h₁.symm⟩⟩))))
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_map.mpr ⟨x, (mem_projected _).mpr he, rfl⟩))

private theorem quiet_inside (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.IsEvenCycle) (hW : w.edges ⊆ edges d) (g : Gadget)
    (hx : external d g.1 ∉ w.edges) : Even ((w.edges ∩ inside d g).card) := by
  have hEq : w.edges ∩ inside d g =
      w.edges.filter (Internal (gadget d (gadgetIndex g))) := by
    ext e
    simp only [inside, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hW h.1, h.2⟩⟩
  rw [hEq]
  apply even_internal_no_external w hw (gadget d (gadgetIndex g))
    (center d (gadgetIndex g).1) (center_not_mem_gadget d _ _)
  intro e he hc
  exact (gadget_crossing g (hW he) hc).resolve_left (fun h => hx (h ▸ he))

private def atCenter (v : Fin 5) (x : CoreEdge) : Gadget :=
  (x, decide (v = x.val.2))

private theorem atCenter_block {v : Fin 5} {x : CoreEdge} (hx : incident v x) :
    (gadgetIndex (atCenter v x)).1 = v := by
  rcases hx with h | h
  · have hn : v ≠ x.val.2 := fun h' => (ne_of_lt x.property) (h.symm.trans h')
    have hd : decide (v = x.val.2) = false := by simp [hn]
    simpa [atCenter, gadgetIndex, hd, toward] using h.symm
  · have hd : decide (v = x.val.2) = true := by simp [h]
    simpa [atCenter, gadgetIndex, hd, toward] using h.symm

private theorem attachment_exists (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.IsEvenCycle) (hW : w.edges ⊆ edges d) (v : Fin 5) (x : CoreEdge)
    (hx : x ∈ (projected (external d) w.edges).filter (incident v)) :
    ∃! e, e ∈ w.edges ∧ Crosses (gadget d (gadgetIndex (atCenter v x))) e ∧
      Incident (center d v) e := by
  obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hx
  have hcenter := atCenter_block hi
  apply existsUnique_attachment_of_external w hw _ _ (external d x)
    ((mem_projected _).mp hs) ((external_crosses_iff d x (atCenter v x)).mpr rfl)
    (external_not_incident d v x)
  intro e he hc
  have hedge : (atCenter v x).1 = x := rfl
  simpa only [hcenter, hedge] using gadget_crossing (atCenter v x) (hW he) hc

private noncomputable def attach (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.IsEvenCycle) (hW : w.edges ⊆ edges d) (v : Fin 5) (x : CoreEdge) :
    GEdge d :=
  if hx : x ∈ (projected (external d) w.edges).filter (incident v) then
    (attachment_exists d w hw hW v x hx).exists.choose
  else external d x

private theorem attach_spec (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.IsEvenCycle) (hW : w.edges ⊆ edges d) (v : Fin 5) (x : CoreEdge)
    (hx : x ∈ (projected (external d) w.edges).filter (incident v)) :
    attach d w hw hW v x ∈ w.edges ∧
      Crosses (gadget d (gadgetIndex (atCenter v x))) (attach d w hw hW v x) ∧
      Incident (center d v) (attach d w hw hW v x) := by
  rw [attach, dite_eq_left hx]
  exact (attachment_exists d w hw hW v x hx).exists.choose_spec

private theorem attach_injOn (d : Degree) (w : CycleWord (5 * d.width))
    (hw : w.IsEvenCycle) (hW : w.edges ⊆ edges d) (v : Fin 5) :
    (↑((projected (external d) w.edges).filter (incident v)) : Set CoreEdge).InjOn
      (attach d w hw hW v) := by
  intro x hx y hy heq
  obtain ⟨hex, hcx, hix⟩ := attach_spec d w hw hW v x hx
  obtain ⟨_, hcy, _⟩ := attach_spec d w hw hW v y hy
  rw [← heq] at hcy
  have h₁ := incident_center_eq (hW hex) hix
  have other (g : Gadget)
      (hc : Crosses (gadget d (gadgetIndex g)) (attach d w hw hW v x)) :
      (attach d w hw hW v x).2 ∈ gadget d (gadgetIndex g) := by
    by_contra hn
    have hn' : (attach d w hw hW v x).1 ∉ gadget d (gadgetIndex g) := by
      rw [h₁]
      exact center_not_mem_gadget d v _
    exact hc ⟨fun h => (hn' h).elim, fun h => (hn h).elim⟩
  exact congrArg Prod.fst (gadgetIndex_injective (eq_of_mem_gadgets
    (other (atCenter v x) hcx) (other (atCenter v y) hcy)))

private def parity (d : Degree) : ℕ :=
  match d with
  | .six => 0
  | .eight => 1

private theorem inside_parity (d : Degree) (g : Gadget) :
    (inside d g).card % 2 = parity d := by
  unfold inside
  rw [internal_card]
  by_cases h : (gadgetIndex g).2.val = 0 <;> cases d <;> simp [h, parity]

/-- The degree-six and degree-eight graphs have no even cycle decomposition.
Each used core edge activates two gadgets, so the odd internal gadget counts
in degree eight also give an even total contribution. -/
private theorem no_even_cycle_decomposition (d : Degree) {k : ℕ}
    {D : ColoredCycleFamily (5 * d.width) k} :
    ¬ D.IsDecomposition (edges d) := by
  intro hD
  have hW (i : Fin D.count) : (D.cycle i).edges ⊆ edges d := by
    intro e he
    rw [← hD.2.1]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
  exact obstruction hD (external d) (external_mem d)
    (center d) (inside d) (inside_subset d) (parity d) (inside_parity d)
    (fun i g => quiet_inside d (D.cycle i) (hD.1 i) (hW i) g)
    (fun i => card_partition d (D.cycle i).edges (hW i))
    (fun i v => cut (D.cycle i) (blockSet d v))
    (fun i v => block_cut d (D.cycle i) (hW i) v)
    (fun i v => even_cut (D.cycle i) (hD.1 i) (blockSet d v))
    (fun i v => attach d (D.cycle i) (hD.1 i) (hW i) v)
    (fun i v x hx => by
      obtain ⟨he, _, hi⟩ := attach_spec d (D.cycle i) (hD.1 i) (hW i) v x hx
      exact Finset.mem_filter.mpr ⟨he, hi⟩)
    (fun i v => attach_injOn d (D.cycle i) (hD.1 i) (hW i) v)

/-- An ordinary even cycle decomposition partitions the graph edges into simple even cycles. -/
def HasEvenCycleDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (base : Fin m → Fin n) (cycle : (i : Fin m) → G.Walk (base i) (base i)),
    (∀ i, (cycle i).IsCycle ∧ Even (cycle i).length) ∧
    (∀ e ∈ G.edgeSet, ∃! i, e ∈ (cycle i).edges)

private def wordOfWalk {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (p : G.Walk v v) : CycleWord n where
  extra := p.length - 4
  vertex i := p.getVert i.val

private theorem wordOfWalk_length {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {p : G.Walk v v} (hp : p.IsCycle) (he : Even p.length) :
    (wordOfWalk p).length = p.length := by
  have h₃ := hp.three_le_length
  obtain ⟨k, hk⟩ := he
  change p.length - 4 + 4 = p.length
  omega

private theorem wordOfWalk_even {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {p : G.Walk v v} (hp : p.IsCycle) (he : Even p.length) : (wordOfWalk p).IsEvenCycle := by
  refine ⟨(wordOfWalk_length hp he).symm ▸ he, ?_⟩
  intro i j hij
  have hi : i.val < (wordOfWalk p).length := i.isLt
  have hj : j.val < (wordOfWalk p).length := j.isLt
  rw [wordOfWalk_length hp he] at hi hj
  exact Fin.ext (hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
    (by change j.val ≤ p.length - 1; omega) hij)

private theorem wordOfWalk_mem {n : ℕ} {G : SimpleGraph (Fin n)} {b u v : Fin n}
    {p : G.Walk b b} (hp : p.IsCycle) (he : Even p.length) :
    orderedEdge u v ∈ (wordOfWalk p).edges ↔ s(u, v) ∈ p.edges := by
  have hlen := wordOfWalk_length hp he
  have hnext (i : Fin (wordOfWalk p).length) :
      (wordOfWalk p).vertex ((wordOfWalk p).next i) = p.getVert (i.val + 1) := by
    change p.getVert ((wordOfWalk p).next i).val = p.getVert (i.val + 1)
    simp only [CycleWord.val_next]
    by_cases hi : i.val + 1 < (wordOfWalk p).length
    · rw [ite_eq_left hi]
    · have hbound : i.val < (wordOfWalk p).length := i.isLt
      rw [ite_eq_right hi, show i.val + 1 = p.length by omega,
        p.getVert_zero, p.getVert_length]
  rw [CycleWord.mem_edges, p.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.val, hlen ▸ i.isLt, ?_⟩
    change s((wordOfWalk p).vertex i, p.getVert (i.val + 1)) = s(u, v)
    simpa only [CycleWord.edgeAt, hnext, unordered_orderedEdge] using
      congrArg unordered hi
  · rintro ⟨i, hi, heq⟩
    let j : Fin (wordOfWalk p).length := ⟨i, hlen.symm ▸ hi⟩
    refine ⟨j, ?_⟩
    rw [CycleWord.edgeAt, hnext]
    change orderedEdge (p.getVert i) (p.getVert (i + 1)) = orderedEdge u v
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, orderedEdge_comm]

/-- Distinct cycle indices supply distinct colors for an ordinary decomposition. -/
private theorem colored_of_ordinary {n : ℕ} {G : SimpleGraph (Fin n)} {E : Finset (Edge n)}
    (hn : ∀ e ∈ E, e.1 < e.2) (ha : ∀ u v, G.Adj u v ↔ orderedEdge u v ∈ E)
    (h : HasEvenCycleDecomposition G) : ∃ k, HasColoredEvenCycleDecomposition E k := by
  obtain ⟨m, _, cycle, hcycle, hcover⟩ := h
  let D : ColoredCycleFamily n m := ⟨m, fun i => wordOfWalk (cycle i), id⟩
  have hmem (i : Fin m) (u v : Fin n) :
      orderedEdge u v ∈ (D.cycle i).edges ↔ s(u, v) ∈ (cycle i).edges :=
    wordOfWalk_mem (hcycle i).1 (hcycle i).2
  refine ⟨m, D, fun i => wordOfWalk_even (hcycle i).1 (hcycle i).2, ?_, ?_, ?_⟩
  · ext e
    constructor
    · intro hE
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨j, rfl⟩ := (CycleWord.mem_edges (D.cycle i)).mp hi
      let u := (D.cycle i).vertex j
      let v := (D.cycle i).vertex ((D.cycle i).next j)
      change orderedEdge u v ∈ E
      have hw := (hmem i u v).mp ((D.cycle i).edgeAt_mem j)
      exact (ha u v).mp (G.mem_edgeSet.mp ((cycle i).edges_subset_edgeSet hw))
    · rcases e with ⟨u, v⟩
      intro hE
      have horder : orderedEdge u v = (u, v) := ite_eq_left (hn _ hE).le
      have hadj := (ha u v).mpr (horder.symm ▸ hE)
      obtain ⟨i, hi, _⟩ := hcover _ (G.mem_edgeSet.mpr hadj)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, horder ▸ (hmem i u v).mpr hi⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨k, rfl⟩ := (CycleWord.mem_edges (D.cycle i)).mp hi
    let u := (D.cycle i).vertex k
    let v := (D.cycle i).vertex ((D.cycle i).next k)
    have hi' := (hmem i u v).mp ((D.cycle i).edgeAt_mem k)
    have hj' := (hmem j u v).mp hj
    obtain ⟨l, _, hl⟩ := hcover _ ((cycle i).edges_subset_edgeSet hi')
    exact hij ((hl i hi').trans (hl j hj').symm)
  · exact fun i j hij heq => (hij heq).elim

/-- Both prescribed degrees have a two-vertex-connected counterexample to even cycle decomposition. -/
theorem result (d : Degree) :
    ∃ (E : Finset (Edge (5 * d.width))) (G : SimpleGraph (Vertex d))
      (decAdj : DecidableRel G.Adj),
      letI : DecidableRel G.Adj := decAdj
      (∀ e ∈ E, e.1 < e.2) ∧
      (∀ u v, G.Adj u v ↔ orderedEdge u v ∈ E) ∧
      3 ≤ 5 * d.width ∧
      (∀ v, (G.induce {w | w ≠ v}).Connected) ∧
      G.IsRegularOfDegree d.val ∧
      Even G.edgeFinset.card ∧
      ¬ HasEvenCycleDecomposition G := by
  refine ⟨edges d, graph d, inferInstance, (fun _ => normalized d), adj_iff d, ?_,
    connected_delete d, regular d, even_edges d, ?_⟩
  · cases d <;> decide
  · intro h
    obtain ⟨_, D, hD⟩ := colored_of_ordinary (fun _ => normalized d) (adj_iff d) h
    exact no_even_cycle_decomposition d hD

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOne
