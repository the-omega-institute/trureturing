/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fin.VecNotation, mathlib/module/Mathlib.Data.Fintype.Fin, mathlib/module/Mathlib.Data.Fin.Embedding]
   utility: none
   digest: Gluing a four-clique along a color-1 edge extends the order by two and the span by three. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19.
proof_shape and live content
Coloring.prependK4 embeds every old ordered pair and adjoins five edges on the
two distinguished endpoints and two fresh vertices. The colors of the old
edges increase by three. The finite row lemmas describe the five new edges.
The witness theorem uses witness31.covers to obtain the attachment edge.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19.Witness19
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Embedding

/-! Extend an interval edge-coloring by gluing a four-clique along a color-1 edge. -/

set_option autoImplicit false

namespace IntervalColoring
open Finset
open scoped BigOperators

/-- Roles 0 and 1 are the attachment vertices, and 2 and 3 are fresh vertices. -/
private def k4Rows : Fin 5 → Pair 4 × ℕ :=
  ![((2, 3), 1), ((0, 2), 2), ((1, 3), 2), ((0, 3), 3), ((1, 2), 3)]

private def k4Pair (i : Fin 5) : Pair 4 := (k4Rows i).1
private def k4Color (i : Fin 5) : ℕ := (k4Rows i).2

private theorem k4Pair_injective : Function.Injective k4Pair := by
  have h : ∀ i j : Fin 5, k4Pair i = k4Pair j → i = j := by decide
  intro i j hij
  exact h i j hij

private theorem k4Ordered :
    ∀ i : Fin 5, (k4Pair i).1 < (k4Pair i).2 ∧ 2 ≤ (k4Pair i).2.val := by decide

private theorem k4Palette :
    ∀ i : Fin 5, 1 ≤ k4Color i ∧ k4Color i ≤ 3 := by decide

private theorem k4Proper :
    ∀ (i j : Fin 5) (x : Fin 4),
      x ∈ ends (k4Pair i) → x ∈ ends (k4Pair j) →
      k4Color i = k4Color j → i = j := by decide

private theorem k4Spectrum :
    ∀ (x t : Fin 4),
      (∃ i : Fin 5, k4Color i = t.val ∧ x ∈ ends (k4Pair i)) ↔
        (if x.val < 2 then 2 else 1) ≤ t.val := by decide

/-- The row spectra over all natural numbers. -/
private theorem k4SpectrumNat (x : Fin 4) (t : ℕ) :
    (∃ i : Fin 5, k4Color i = t ∧ x ∈ ends (k4Pair i)) ↔
      (if x.val < 2 then 2 else 1) ≤ t ∧ t < 4 := by
  by_cases ht : t < 4
  · have h := k4Spectrum x (⟨t, ht⟩ : Fin 4)
    change (∃ i : Fin 5, k4Color i = t ∧ x ∈ ends (k4Pair i)) ↔
      (if x.val < 2 then 2 else 1) ≤ t at h
    rw [h]
    exact ⟨fun hle => ⟨hle, ht⟩, And.left⟩
  · constructor
    · rintro ⟨i, hi, _⟩
      have h := (k4Palette i).2
      omega
    · rintro ⟨_, hlt⟩
      exact (ht hlt).elim

private theorem ends_prodMap {m k : ℕ} (f : Vertex m ↪ Vertex k) (e : Pair m) :
    ends ((f.prodMap f) e) = (ends e).map f := by
  change ({f e.1, f e.2} : Finset (Vertex k)) =
    ({e.1, e.2} : Finset (Vertex m)).map f
  rw [Finset.map_insert, Finset.map_singleton]

private theorem mapped_common {m k : ℕ} (f : Vertex m ↪ Vertex k)
    {s t : Finset (Vertex m)} {z : Vertex k}
    (hs : z ∈ s.map f) (ht : z ∈ t.map f) :
    ∃ x, x ∈ s ∧ x ∈ t := by
  obtain ⟨x, hx, hxz⟩ := Finset.mem_map.mp hs
  rw [← hxz] at ht
  exact ⟨x, hx, (Finset.mem_map' f).mp ht⟩

/-- Attach a four-clique along any distinguished color-1 edge. -/
def Coloring.prependK4 {n span : ℕ} (G : Coloring n span) (u v : Vertex n)
    (he : (u, v) ∈ G.edges) (hc : G.color (u, v) = 1) :
    Coloring (n + 2) (span + 3) := by
  have huv : u.val < v.val := G.ordered (u, v) he
  let old : Vertex n ↪ Vertex (n + 2) := Fin.castAddEmb 2
  let slot (i : Fin 4) : Vertex (n + 2) :=
    ⟨if i.val = 0 then u.val else if i.val = 1 then v.val else n + (i.val - 2), by
      have hu := u.isLt
      have hv := v.isLt
      have hi := i.isLt
      split_ifs <;> omega⟩
  have slotMono : StrictMono slot := by
    intro i j hij
    change i.val < j.val at hij
    have hu := u.isLt
    have hv := v.isLt
    have hi := i.isLt
    have hj := j.isLt
    change (if i.val = 0 then u.val else if i.val = 1 then v.val else n + (i.val - 2)) <
      (if j.val = 0 then u.val else if j.val = 1 then v.val else n + (j.val - 2))
    split_ifs <;> omega
  let role : Fin 4 ↪ Vertex (n + 2) := ⟨slot, slotMono.injective⟩
  have roleZero : role 0 = old u := by
    apply Fin.ext
    rfl
  have roleOne : role 1 = old v := by
    apply Fin.ext
    rfl
  have roleNew (j : Fin 2) : role (Fin.natAdd 2 j) = Fin.natAdd n j := by
    apply Fin.ext
    change (if 2 + j.val = 0 then u.val else if 2 + j.val = 1 then v.val
      else n + (2 + j.val - 2)) = n + j.val
    split_ifs <;> omega
  have roleOutside (i : Fin 4) (hi : 2 ≤ i.val) : n ≤ (role i).val := by
    change n ≤ (if i.val = 0 then u.val else if i.val = 1 then v.val
      else n + (i.val - 2))
    split_ifs <;> omega
  have roleOld {i : Fin 4} {w : Vertex n} (h : role i = old w) : w = u ∨ w = v := by
    have hv := congrArg Fin.val h
    have hw := w.isLt
    change (if i.val = 0 then u.val else if i.val = 1 then v.val
      else n + (i.val - 2)) = w.val at hv
    split_ifs at hv
    · exact Or.inl (Fin.ext hv.symm)
    · exact Or.inr (Fin.ext hv.symm)
    · omega
  let oldPair := old.prodMap old
  let rolePair := role.prodMap role
  let rowEdge : Fin 5 ↪ Pair (n + 2) :=
    ⟨fun i => rolePair (k4Pair i),
      fun _ _ h => k4Pair_injective (rolePair.injective h)⟩
  let edges : Finset (Pair (n + 2)) :=
    G.edges.map oldPair ∪ (Finset.univ : Finset (Fin 5)).map rowEdge
  let color (e : Pair (n + 2)) : ℕ :=
    if hy : e.2.val < n then
      if hx : e.1.val < n then
        G.color (⟨e.1.val, hx⟩, ⟨e.2.val, hy⟩) + 3
      else 0
    else
      ∑ i : Fin 5, if rowEdge i = e then k4Color i else 0
  let first : Vertex (n + 2) → ℕ :=
    Fin.append (fun w : Vertex n => if w = u ∨ w = v then 2 else G.first w + 3)
      (fun _ : Fin 2 => 1)
  let stop : Vertex (n + 2) → ℕ :=
    Fin.append (fun w : Vertex n => G.stop w + 3) (fun _ : Fin 2 => 4)

  have oldColor (e : Pair n) : color (oldPair e) = G.color e + 3 := by
    have hy : (oldPair e).2.val < n := e.2.isLt
    have hx : (oldPair e).1.val < n := e.1.isLt
    unfold color
    rw [dite_eq_left hy, dite_eq_left hx]; rfl
  have rowColor (i : Fin 5) : color (rowEdge i) = k4Color i := by
    have hout : n ≤ (rowEdge i).2.val := roleOutside (k4Pair i).2 (k4Ordered i).2
    have hnot : ¬ (rowEdge i).2.val < n := by omega
    unfold color
    rw [dite_eq_right hnot]
    calc
      (∑ j : Fin 5, if rowEdge j = rowEdge i then k4Color j else 0) =
          (if rowEdge i = rowEdge i then k4Color i else 0) := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro j _ hj
        exact ite_eq_right (fun h => hj (rowEdge.injective h))
      _ = _ := ite_eq_left rfl

  have origin {e : Pair (n + 2)} (h : e ∈ edges) :
      (∃ a ∈ G.edges, oldPair a = e) ∨ (∃ i : Fin 5, rowEdge i = e) := by
    change e ∈ G.edges.map oldPair ∪ (Finset.univ : Finset (Fin 5)).map rowEdge at h
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl (Finset.mem_map.mp h)
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Or.inr ⟨i, hi⟩
  have oldMem (e : Pair n) (h : e ∈ G.edges) : oldPair e ∈ edges :=
    Finset.mem_union_left _ (Finset.mem_map_of_mem oldPair h)
  have rowMem (i : Fin 5) : rowEdge i ∈ edges :=
    Finset.mem_union_right _ (Finset.mem_map_of_mem rowEdge (Finset.mem_univ i))
  have oldEnds (e : Pair n) : ends (oldPair e) = (ends e).map old :=
    ends_prodMap old e
  have rowEnds (i : Fin 5) : ends (rowEdge i) = (ends (k4Pair i)).map role :=
    ends_prodMap role (k4Pair i)

  have incidence (z : Vertex (n + 2)) (t : ℕ) :
      (∃ e ∈ edges, color e = t ∧ z ∈ ends e) ↔
        (∃ e ∈ G.edges, G.color e + 3 = t ∧ z ∈ (ends e).map old) ∨
        (∃ i : Fin 5, k4Color i = t ∧ z ∈ (ends (k4Pair i)).map role) := by
    constructor
    · rintro ⟨e, he', hcolor, hz⟩
      rcases origin he' with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨a, ha, (oldColor a).symm.trans hcolor, (oldEnds a) ▸ hz⟩
      · exact Or.inr ⟨i, (rowColor i).symm.trans hcolor, (rowEnds i) ▸ hz⟩
    · rintro (⟨e, he', hcolor, hz⟩ | ⟨i, hcolor, hz⟩)
      · exact ⟨oldPair e, oldMem e he', (oldColor e).trans hcolor,
          (oldEnds e).symm ▸ hz⟩
      · exact ⟨rowEdge i, rowMem i, (rowColor i).trans hcolor, (rowEnds i).symm ▸ hz⟩

  -- Only the shifted interval matters here, including when an old vertex
  -- has an empty spectrum.
  have oldSpectrum (w : Vertex n) (t : ℕ) :
      (∃ e ∈ G.edges, G.color e + 3 = t ∧ old w ∈ (ends e).map old) ↔
        G.first w + 3 ≤ t ∧ t < G.stop w + 3 := by
    constructor
    · rintro ⟨e, he', hcolor, hw⟩
      obtain ⟨hl, hr⟩ := (G.spectrum w (G.color e)).mp
        ⟨e, he', rfl, (Finset.mem_map' old).mp hw⟩
      constructor <;> omega
    · rintro ⟨hl, hr⟩
      have hbounds : G.first w ≤ t - 3 ∧ t - 3 < G.stop w := by
        constructor <;> omega
      obtain ⟨e, he', hcolor, hw⟩ := (G.spectrum w (t - 3)).mpr hbounds
      exact ⟨e, he', by omega, Finset.mem_map_of_mem old hw⟩
  have rowSpectrum (x : Fin 4) (t : ℕ) :
      (∃ i : Fin 5, k4Color i = t ∧ role x ∈ (ends (k4Pair i)).map role) ↔
        (if x.val < 2 then 2 else 1) ≤ t ∧ t < 4 := by
    simp only [Finset.mem_map']
    exact k4SpectrumNat x t

  refine
    { edges := edges
      color := color
      ordered := ?_
      palette := ?_
      proper := ?_
      covers := ?_
      first := first
      stop := stop
      spectrum := ?_ }
  · intro e he'
    rcases origin he' with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · change a.1 < a.2
      exact G.ordered a ha
    · exact slotMono (k4Ordered i).1
  · intro e he'
    rcases origin he' with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · rw [oldColor]
      obtain ⟨hl, hr⟩ := G.palette a ha
      constructor <;> omega
    · rw [rowColor]
      obtain ⟨hl, hr⟩ := k4Palette i
      constructor <;> omega
  · intro e he' f hf' z hzE hzF hcolor
    rcases origin he' with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases origin hf' with ⟨b, hb, rfl⟩ | ⟨j, rfl⟩
    · rw [oldEnds] at hzE hzF
      obtain ⟨w, hwA, hwB⟩ := mapped_common old hzE hzF
      simp only [oldColor] at hcolor
      have hab := G.proper a ha b hb w hwA hwB (by omega)
      exact congrArg (fun e => oldPair e) hab
    · simp only [oldColor, rowColor] at hcolor
      have hlo := (G.palette a ha).1
      have hhi := (k4Palette j).2
      exfalso
      omega
    · simp only [oldColor, rowColor] at hcolor
      have hhi := (k4Palette i).2
      have hlo := (G.palette b hb).1
      exfalso
      omega
    · rw [rowEnds] at hzE hzF
      obtain ⟨x, hxI, hxJ⟩ := mapped_common role hzE hzF
      simp only [rowColor] at hcolor
      exact congrArg (fun i => rowEdge i) (k4Proper i j x hxI hxJ hcolor)
  · intro t ht htSpan
    by_cases ht4 : t < 4
    · have hbounds : (if (2 : Fin 4).val < 2 then 2 else 1) ≤ t ∧ t < 4 :=
        ⟨ht, ht4⟩
      obtain ⟨i, hi, _⟩ := (k4SpectrumNat 2 t).mpr hbounds
      exact ⟨rowEdge i, rowMem i, (rowColor i).trans hi⟩
    · obtain ⟨e, he', hcolor⟩ := G.covers (t - 3) (by omega) (by omega)
      exact ⟨oldPair e, oldMem e he', by rw [oldColor, hcolor]; omega⟩
  · intro z t
    rw [incidence]
    cases z using Fin.addCases with
    | left w =>
      simp only [first, stop, Fin.append_left]
      change ((∃ e ∈ G.edges, G.color e + 3 = t ∧ old w ∈ (ends e).map old) ∨
        (∃ i : Fin 5, k4Color i = t ∧ old w ∈ (ends (k4Pair i)).map role)) ↔
          (if w = u ∨ w = v then 2 else G.first w + 3) ≤ t ∧ t < G.stop w + 3
      rw [oldSpectrum]
      by_cases hw : w = u ∨ w = v
      · have hnew :
            (∃ i : Fin 5, k4Color i = t ∧ old w ∈ (ends (k4Pair i)).map role) ↔
              2 ≤ t ∧ t < 4 := by
          rcases hw with h | h
          · rw [h, ← roleZero]
            exact rowSpectrum 0 t
          · rw [h, ← roleOne]
            exact rowSpectrum 1 t
        have hinc : w ∈ ends (u, v) := by
          simpa only [ends, Finset.mem_insert, Finset.mem_singleton] using hw
        obtain ⟨hfirst, hstop⟩ := (G.spectrum w 1).mp ⟨(u, v), he, hc, hinc⟩
        rw [ite_eq_left hw, hnew]
        omega
      · have hnone :
            ¬ (∃ i : Fin 5, k4Color i = t ∧ old w ∈ (ends (k4Pair i)).map role) := by
          rintro ⟨i, _, hz⟩
          obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hz
          exact hw (roleOld hx)
        simp only [ite_eq_right hw, hnone, or_false]
    | right j =>
      simp only [first, stop, Fin.append_right]
      have hnone :
          ¬ (∃ e ∈ G.edges, G.color e + 3 = t ∧
            Fin.natAdd n j ∈ (ends e).map old) := by
        rintro ⟨e, _, _, hz⟩
        obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hz
        have hv := congrArg Fin.val hw
        change w.val = n + j.val at hv
        have hlt := w.isLt
        omega
      simp only [hnone, false_or]
      rw [← roleNew j, rowSpectrum]
      have hlarge : ¬ (Fin.natAdd 2 j).val < 2 := by
        change ¬ 2 + j.val < 2
        omega
      rw [ite_eq_right hlarge]

end IntervalColoring

namespace IntervalOrder21
open IntervalColoring

/-- An order-21 coloring of span 34 obtained from the frozen order-19 witness. -/
theorem witness34 : Nonempty (Coloring 21 34) := by
  let G : Coloring 19 31 := IntervalOrder19.witness31
  obtain ⟨e, he, hc⟩ := G.covers 1 (by omega) (by omega)
  rcases e with ⟨u, v⟩
  exact ⟨G.prependK4 u v he hc⟩

end IntervalOrder21
