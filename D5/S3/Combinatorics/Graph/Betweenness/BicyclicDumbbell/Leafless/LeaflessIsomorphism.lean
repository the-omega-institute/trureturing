/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Characterize equality by isomorphism to the triangle barbell. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.CanonicalBarbell
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessComposition
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

open SimpleGraph MostafaBarbell MostafaPerfectReversal MostafaSpearmanGraph
open scoped Sym2

namespace MostafaLeafless

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem unfold_triangle {u : V} (c : G.Walk u u) (h : c.length = 3) :
    ∃ (b a : V) (_hub : G.Adj u b) (_hba : G.Adj b a) (_hau : G.Adj a u),
      c.support = [u, b, a, u] ∧ c.edgeSet = {s(u, b), s(b, a), s(a, u)} := by
  cases c with
  | nil => simp at h
  | cons hub q =>
    rename_i b
    cases q with
    | nil => simp at h
    | cons hba r =>
      rename_i a
      cases r with
      | nil => simp at h
      | cons haw t =>
        cases t with
        | nil =>
          exact ⟨b, a, hub, hba, haw, rfl, by simp [Walk.edgeSet_cons]⟩
        | cons hwt t =>
          simp only [Walk.length_cons] at h
          omega

private theorem path_edge_iff_consecutive {a b : V} {w : G.Walk a b}
    (hw : w.IsPath) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    s(w.getVert i, w.getVert j) ∈ w.edgeSet ↔ i + 1 = j ∨ j + 1 = i := by
  rw [Walk.mem_edgeSet, w.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [Sym2.eq_iff] at he
    have hk₀ : k ≤ w.length := by omega
    have hk₁ : k + 1 ≤ w.length := by omega
    rcases he with ⟨hki, hkj⟩ | ⟨hki, hkj⟩
    · exact Or.inl ((hw.getVert_injOn hk₀ hi hki ▸ hw.getVert_injOn hk₁ hj hkj))
    · exact Or.inr ((hw.getVert_injOn hk₀ hj hki ▸ hw.getVert_injOn hk₁ hi hkj))
  · rintro (h | h)
    · exact ⟨i, by omega, by rw [h]⟩
    · exact ⟨j, by omega, by rw [h, Sym2.eq_swap]⟩

private theorem spine_iso [Fintype V] [DecidableEq V] {a u v e : V} (w : G.Walk a e)
    (hw : w.IsHamiltonian) (hleft : w.getVert 2 = u)
    (hright : w.getVert (w.length - 2) = v) (hn : 10 ≤ Fintype.card V)
    (hcover : G.edgeSet = w.edgeSet ∪ {s(a, u), s(v, e)}) :
    Nonempty (canonicalBarbell (Fintype.card V) ≃g G) := by
  classical
  let f := (finCongr hw.length_support.symm).trans hw.getVertEquiv
  have hf (i : Fin (Fintype.card V)) : f i = w.getVert i.val := rfl
  have hlen := hw.length_eq
  refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
  intro i j
  have hi : i.val ≤ w.length := by have := i.isLt; omega
  have hj : j.val ≤ w.length := by have := j.isLt; omega
  have hzero (k : Fin (Fintype.card V)) : w.getVert k.val = a ↔ k.val = 0 :=
    hw.isPath.getVert_eq_start_iff (by have := k.isLt; omega)
  have htwo (k : Fin (Fintype.card V)) : w.getVert k.val = u ↔ k.val = 2 := by
    rw [← hleft]
    exact ⟨hw.isPath.getVert_injOn (by have := k.isLt; omega : k.val ≤ w.length)
      (by omega : 2 ≤ w.length),
      fun h => congrArg w.getVert h⟩
  have hlast (k : Fin (Fintype.card V)) :
      w.getVert k.val = e ↔ k.val + 1 = Fintype.card V := by
    rw [hw.isPath.getVert_eq_end_iff (by have := k.isLt; omega)]
    omega
  have hthird (k : Fin (Fintype.card V)) :
      w.getVert k.val = v ↔ k.val + 3 = Fintype.card V := by
    rw [← hright]
    constructor
    · intro h
      have heq := hw.isPath.getVert_injOn (by have := k.isLt; omega : k.val ≤ w.length)
        (by omega : w.length - 2 ≤ w.length) h
      omega
    · intro h
      rw [show k.val = w.length - 2 by omega]
  change G.Adj (f i) (f j) ↔ (canonicalBarbell _).Adj i j
  rw [← G.mem_edgeSet, hcover, Set.mem_union, hf, hf,
    path_edge_iff_consecutive hw.isPath hi hj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, hzero, htwo, hlast,
    hthird, canonical_adj]
  tauto

set_option maxHeartbeats 1000000 in
/-- A native triangle barbell of the given order is isomorphic to the canonical graph. -/
theorem triangleBarbell_iso_canonical [Fintype V] (hG : G.Connected)
    (hn : 10 ≤ Fintype.card V) {u v : V} (h : TriangleBarbell G u v) :
    Nonempty (G ≃g canonicalBarbell (Fintype.card V)) := by
  classical
  obtain ⟨c, d, p, _, _, hcd, hcp, hdp, hcover, hc₃, hd₃⟩ := h
  obtain ⟨b, a, hub, hba, hau, hcS, hcE⟩ := unfold_triangle c hc₃
  obtain ⟨d₁, e, hvd, hde, hev, hdS, hdE⟩ := unfold_triangle d hd₃
  rw [hcS, hdS] at hcd
  rw [hcS] at hcp
  rw [hdS] at hdp
  have hbp : b ∉ p.val.support := fun hb =>
    hub.ne' (hcp b (by simp) hb)
  have hap : a ∉ p.val.support := fun ha =>
    hau.ne (hcp a (by simp) ha)
  have hdp' : d₁ ∉ p.val.support := fun hd =>
    hvd.ne' (hdp d₁ (by simp) hd)
  have hep : e ∉ p.val.support := fun he =>
    hev.ne (hdp e (by simp) he)
  have hcross (x : V) (hx : x = a ∨ x = b ∨ x = u)
      (y : V) (hy : y = d₁ ∨ y = e ∨ y = v) : x ≠ y := by
    rintro rfl
    apply hcd x
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
  let q := (p.val.cons hub.symm).cons hba.symm
  let w := (q.concat hvd).concat hde
  have hqS : q.support = a :: b :: p.val.support := rfl
  have hwS : w.support = (a :: b :: p.val.support) ++ [d₁, e] := by
    simp [w, Walk.support_concat, hqS, List.append_assoc]
  have hq : q.IsPath := (p.property.cons hbp).cons (by simp [hba.ne', hap])
  have hda := (hcross a (Or.inl rfl) d₁ (Or.inl rfl)).symm
  have hdb := (hcross b (Or.inr (Or.inl rfl)) d₁ (Or.inl rfl)).symm
  have hea := (hcross a (Or.inl rfl) e (Or.inr (Or.inl rfl))).symm
  have heb := (hcross b (Or.inr (Or.inl rfl)) e (Or.inr (Or.inl rfl))).symm
  have hq' : (q.concat hvd).IsPath := hq.concat (by simp [hqS, hda, hdb, hdp']) hvd
  have hw : w.IsPath := hq'.concat
    (by simp [Walk.support_concat, hqS, hea, heb, hep, hde.ne']) hde
  have hecover : G.edgeSet = w.edgeSet ∪ {s(a, u), s(v, e)} := by
    rw [← hcover, hcE, hdE]
    ext z
    have h₁ : s(u, b) = s(b, u) := Sym2.eq_swap
    have h₂ : s(b, a) = s(a, b) := Sym2.eq_swap
    have h₃ : s(e, v) = s(v, e) := Sym2.eq_swap
    simp only [w, q, Walk.edgeSet_cons, Walk.edgeSet_concat, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, h₁, h₂, h₃]
    tauto
  have hham : w.IsHamiltonian := hw.isHamiltonian_of_mem fun x => by
    let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hxy⟩ := (SimpleGraph.mem_support G).mp (hG.preconnected.support_eq_univ ▸
      (Set.mem_univ x) : x ∈ G.support)
    have he := G.mem_edgeSet.mpr hxy
    rw [hecover, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he
    · exact w.fst_mem_support_of_mem_edges he
    · rw [Sym2.eq_iff] at he
      have hu := p.val.start_mem_support
      rw [hwS]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr hu))
    · rw [Sym2.eq_iff] at he
      have hv := p.val.end_mem_support
      rw [hwS]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (Or.inr (Or.inr hv))
      · exact Or.inr (Or.inr rfl)
  have hleft : w.getVert 2 = u := by
    rw [Walk.getVert_eq_support_getElem w (by simp [w, q, Walk.length_concat])]
    simp [hwS, List.getElem_append_left, Walk.length_support]
  have hright : w.getVert (w.length - 2) = v := by
    have hindex : w.length - 2 = q.length := by simp [w, Walk.length_concat]
    rw [hindex]
    simp [w, Walk.concat_eq_append, Walk.getVert_append, Walk.length_append]
  obtain ⟨f⟩ := spine_iso w hham hleft hright hn hecover
  exact ⟨f.symm⟩

private theorem triangleBarbell_map (f : G ≃g H) {u v : V} (h : TriangleBarbell G u v) :
    TriangleBarbell H (f u) (f v) := by
  obtain ⟨c, d, p, hc, hd, hcd, hcp, hdp, hcover, hc₃, hd₃⟩ := h
  have hsupport {a b : V} (w : G.Walk a b) (x : V) :
      f x ∈ (w.map f.toHom).support ↔ x ∈ w.support := by
    rw [Walk.support_map, List.mem_map]
    change (∃ y, y ∈ w.support ∧ f y = f x) ↔ _
    simp [f.injective.eq_iff]
  have hImage : Sym2.map f '' G.edgeSet = H.edgeSet := by
    apply Set.Subset.antisymm f.toHom.image_edgeSet_subset
    rintro ⟨x, y⟩ hz
    refine ⟨s(f.symm x, f.symm y), G.mem_edgeSet.mpr
      (f.symm.toHom.map_adj (H.mem_edgeSet.mp hz)), ?_⟩
    simp
  refine ⟨c.map f.toHom, d.map f.toHom, p.map f.toHom f.injective,
    hc.map f.injective, hd.map f.injective, ?_, ?_, ?_, ?_,
    by simpa using hc₃, by simpa using hd₃⟩
  · intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    simpa only [hsupport] using hcd y
  · intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    change f y ∈ (c.map f.toHom).support → f y ∈ (p.val.map f.toHom).support → f y = f u
    simpa only [hsupport, f.injective.eq_iff] using hcp y
  · intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    change f y ∈ (d.map f.toHom).support → f y ∈ (p.val.map f.toHom).support → f y = f v
    simpa only [hsupport, f.injective.eq_iff] using hdp y
  · change (c.map f.toHom).edgeSet ∪ (d.map f.toHom).edgeSet ∪
        (p.val.map f.toHom).edgeSet = H.edgeSet
    rw [Walk.edgeSet_map, Walk.edgeSet_map, Walk.edgeSet_map, ← Set.image_union,
      ← Set.image_union, hcover]
    exact hImage

theorem triangleBarbell_iff_iso_canonical [Fintype V] (hG : G.Connected)
    (hn : 10 ≤ Fintype.card V) :
    (∃ u v, TriangleBarbell G u v) ↔ Nonempty (G ≃g canonicalBarbell (Fintype.card V)) := by
  constructor
  · rintro ⟨u, v, h⟩
    exact triangleBarbell_iso_canonical hG hn h
  · rintro ⟨f⟩
    obtain ⟨u, v, h⟩ := canonicalBarbell_triangle hn
    exact ⟨f.symm u, f.symm v, triangleBarbell_map f.symm h⟩

/-- Equality in the sharp bound is equivalent to isomorphism with the canonical graph. -/
theorem gamma_leafless_bicyclic_eq_iff_iso [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hleafless : ∀ x, G.degree x ≠ 1) (hn : 10 ≤ Fintype.card V) :
    gamma (fun x => G.degree x) (betweenness G) =
      (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) ↔
      Nonempty (G ≃g canonicalBarbell (Fintype.card V)) :=
  (gamma_leafless_bicyclic hG hm hleafless hn).2.trans (triangleBarbell_iff_iso_canonical hG hn)

end MostafaLeafless
