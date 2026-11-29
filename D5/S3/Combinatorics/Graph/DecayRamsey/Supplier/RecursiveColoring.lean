/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/RecursiveColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/Supplier/RecursiveColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recursive triangle-free coloring from palette packings. -/

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

/-
Adapted from LeanPool/MulticolorTriangleRamsey.lean at
2c977d55c4bff8cde334058fee22200999d67a8b, lines 863–1617.
Original source: openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.
The port separates declarations into modules and keeps their proof bodies.
The full licenses and NOTICE are in docs/reports/licenses under
openai-multicolor-triangle-ramsey-LICENSE.txt,
lean-pool-multicolor-triangle-ramsey-LICENSE.txt, and
lean-pool-multicolor-triangle-ramsey-NOTICE.txt.
Use the equivalent declaration directly when it is present in this
repository's pinned Lean dependency closure.
-/

module

public import D5.S3.Combinatorics.Graph.DecayRamsey.Supplier.PalettePacking
public import OmegaBuild.Commands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Pigeonhole

compile_only_with_mathlib

/-! # Recursive triangle-free coloring from palette packings -/

@[expose] public section

namespace ErdosProblems.MulticolourTriangleRamsey

open Filter Finset SimpleGraph
open scoped Topology

/-- Two transformations cover every input vector in at least one coordinate. -/
def IsCoordinateCovering {H s : ℕ}
    (f g : (Fin s → Fin H) → (Fin s → Fin H)) : Prop :=
  ∀ x y : Fin s → Fin H,
    (∃ d : Fin s, x d = f y d) ∨
      (∃ d : Fin s, y d = g x d)

/-- Selects a cross-block color from a coordinate-covering pair of transformations. -/
noncomputable def recursiveCrossColour {K : Type*} {H s : ℕ}
    (a b : Fin s ↪ K)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : Fin s → Fin H) : K := by
  classical
  exact
    if hforward : ∃ d : Fin s, x d = f y d then
      a (Fin.find (fun d => x d = f y d) hforward)
    else
      b (Fin.find (fun d => y d = g x d)
        ((hcover x y).resolve_left hforward))

theorem recursiveCrossColour_spec {K : Type*} {H s : ℕ}
    (a b : Fin s ↪ K)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : Fin s → Fin H) :
    (∃ d : Fin s,
      recursiveCrossColour a b f g hcover x y = a d ∧ x d = f y d) ∨
    (∃ d : Fin s,
      recursiveCrossColour a b f g hcover x y = b d ∧ y d = g x d) := by
  classical
  by_cases hforward : ∃ d : Fin s, x d = f y d
  · let d := Fin.find (fun d => x d = f y d) hforward
    left
    refine ⟨d, ?_, Fin.find_spec hforward⟩
    simp [recursiveCrossColour, hforward, d]
  · have hbackward : ∃ d : Fin s, y d = g x d :=
      (hcover x y).resolve_left hforward
    let d := Fin.find (fun d => y d = g x d) hbackward
    right
    refine ⟨d, ?_, Fin.find_spec hbackward⟩
    simp [recursiveCrossColour, hforward, d]

theorem recursiveCrossColour_changes_membership {K : Type*} [DecidableEq K]
    {H s : ℕ} (P Q : Finset K)
    (a b : Fin s ↪ K)
    (ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : Fin s → Fin H) :
    (recursiveCrossColour a b f g hcover x y ∈ P) ≠
      (recursiveCrossColour a b f g hcover x y ∈ Q) := by
  rcases recursiveCrossColour_spec a b f g hcover x y with
    ⟨d, hcolour, _⟩ | ⟨d, hcolour, _⟩
  · rw [hcolour]
    have hmem := Finset.mem_sdiff.mp (ha d)
    simp [hmem.1, hmem.2]
  · rw [hcolour]
    have hmem := Finset.mem_sdiff.mp (hb d)
    simp [hmem.1, hmem.2]

theorem recursiveCrossColour_same_left_coordinate
    {K : Type*} [DecidableEq K] {H s : ℕ}
    (P Q : Finset K) (a b : Fin s ↪ K)
    (_ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x x' y : Fin s → Fin H) (colour : K)
    (hactive : colour ∉ P)
    (hxy : recursiveCrossColour a b f g hcover x y = colour)
    (hx'y : recursiveCrossColour a b f g hcover x' y = colour) :
    ∃ d : Fin s, colour = a d ∧ x d = x' d := by
  have select (z : Fin s → Fin H)
      (hz : recursiveCrossColour a b f g hcover z y = colour) :
      ∃ d : Fin s, colour = a d ∧ z d = f y d := by
    have hforward :=
      (recursiveCrossColour_spec a b f g hcover z y).resolve_right (by
        rintro ⟨d, hd, _⟩
        apply hactive
        rw [← hz, hd]
        exact (Finset.mem_sdiff.mp (hb d)).1)
    obtain ⟨d, hd, hforced⟩ := hforward
    exact ⟨d, hz.symm.trans hd, hforced⟩
  obtain ⟨d, hd, hforced⟩ := select x hxy
  obtain ⟨d', hd', hforced'⟩ := select x' hx'y
  have hindex : d = d' := a.injective (hd.symm.trans hd')
  exact ⟨d, hd, hforced.trans (by simpa [hindex] using hforced'.symm)⟩

theorem recursiveCrossColour_same_right_coordinate
    {K : Type*} [DecidableEq K] {H s : ℕ}
    (P Q : Finset K) (a b : Fin s ↪ K)
    (ha : ∀ d, a d ∈ Q \ P)
    (_hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y y' : Fin s → Fin H) (colour : K)
    (hactive : colour ∉ Q)
    (hxy : recursiveCrossColour a b f g hcover x y = colour)
    (hxy' : recursiveCrossColour a b f g hcover x y' = colour) :
    ∃ d : Fin s, colour = b d ∧ y d = y' d := by
  have select (z : Fin s → Fin H)
      (hz : recursiveCrossColour a b f g hcover x z = colour) :
      ∃ d : Fin s, colour = b d ∧ z d = g x d := by
    have hbackward :=
      (recursiveCrossColour_spec a b f g hcover x z).resolve_left (by
        rintro ⟨d, hd, _⟩
        apply hactive
        rw [← hz, hd]
        exact (Finset.mem_sdiff.mp (ha d)).1)
    obtain ⟨d, hd, hforced⟩ := hbackward
    exact ⟨d, hz.symm.trans hd, hforced⟩
  obtain ⟨d, hd, hforced⟩ := select y hxy
  obtain ⟨d', hd', hforced'⟩ := select y' hxy'
  have hindex : d = d' := b.injective (hd.symm.trans hd')
  exact ⟨d, hd, hforced.trans (by simpa [hindex] using hforced'.symm)⟩

/-- The vector of internal proper-coloring labels attached to a palette block vertex. -/
noncomputable def paletteBlockVector {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H) (P : Finset (Fin N)) (hP : P.card = t)
    (colours : Fin s ↪ Fin N)
    (hcolours : ∀ d : Fin s, colours d ∉ P)
    (u : V) : Fin s → Fin H :=
  fun d =>
    Fin.castLE hj
      (paletteBlockLabel C hC P hP (colours d) (hcolours d) u)

/-- The color assigned to an edge crossing two palette blocks. -/
noncomputable def paletteCrossColour {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (P Q : Finset (Fin N)) (hP : P.card = t) (hQ : Q.card = t)
    (a b : Fin s ↪ Fin N)
    (ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (u v : V) : Fin N :=
  recursiveCrossColour a b f g hcover
    (paletteBlockVector C hC hj P hP a
      (fun d => (Finset.mem_sdiff.mp (ha d)).2) u)
    (paletteBlockVector C hC hj Q hQ b
      (fun d => (Finset.mem_sdiff.mp (hb d)).2) v)

theorem paletteCrossColour_changes_membership
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (P Q : Finset (Fin N)) (hP : P.card = t) (hQ : Q.card = t)
    (a b : Fin s ↪ Fin N)
    (ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (u v : V) :
    (paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u v ∈ P) ≠
      (paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u v ∈ Q) := by
  exact recursiveCrossColour_changes_membership P Q a b ha hb f g hcover
    (paletteBlockVector C hC hj P hP a
      (fun d => (Finset.mem_sdiff.mp (ha d)).2) u)
    (paletteBlockVector C hC hj Q hQ b
      (fun d => (Finset.mem_sdiff.mp (hb d)).2) v)

theorem paletteCrossColour_same_left_label
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (P Q : Finset (Fin N)) (hP : P.card = t) (hQ : Q.card = t)
    (a b : Fin s ↪ Fin N)
    (ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (u u' v : V) (colour : Fin N) (hactive : colour ∉ P)
    (hu : paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u v =
      colour)
    (hu' : paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u' v =
      colour) :
    paletteBlockLabel C hC P hP colour hactive u =
      paletteBlockLabel C hC P hP colour hactive u' := by
  obtain ⟨d, hd, hequal⟩ :=
    recursiveCrossColour_same_left_coordinate P Q a b ha hb f g hcover
      (paletteBlockVector C hC hj P hP a
        (fun d => (Finset.mem_sdiff.mp (ha d)).2) u)
      (paletteBlockVector C hC hj P hP a
        (fun d => (Finset.mem_sdiff.mp (ha d)).2) u')
      (paletteBlockVector C hC hj Q hQ b
        (fun d => (Finset.mem_sdiff.mp (hb d)).2) v)
      colour hactive hu hu'
  change
    Fin.castLE hj
        (paletteBlockLabel C hC P hP (a d)
          ((Finset.mem_sdiff.mp (ha d)).2) u) =
      Fin.castLE hj
        (paletteBlockLabel C hC P hP (a d)
          ((Finset.mem_sdiff.mp (ha d)).2) u') at hequal
  have hlabels := Fin.castLE_injective hj hequal
  simpa [hd] using hlabels

theorem paletteCrossColour_same_right_label
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (P Q : Finset (Fin N)) (hP : P.card = t) (hQ : Q.card = t)
    (a b : Fin s ↪ Fin N)
    (ha : ∀ d, a d ∈ Q \ P)
    (hb : ∀ d, b d ∈ P \ Q)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (u v v' : V) (colour : Fin N) (hactive : colour ∉ Q)
    (hv : paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u v =
      colour)
    (hv' : paletteCrossColour C hC hj P Q hP hQ a b ha hb f g hcover u v' =
      colour) :
    paletteBlockLabel C hC Q hQ colour hactive v =
      paletteBlockLabel C hC Q hQ colour hactive v' := by
  obtain ⟨d, hd, hequal⟩ :=
    recursiveCrossColour_same_right_coordinate P Q a b ha hb f g hcover
      (paletteBlockVector C hC hj P hP a
        (fun d => (Finset.mem_sdiff.mp (ha d)).2) u)
      (paletteBlockVector C hC hj Q hQ b
        (fun d => (Finset.mem_sdiff.mp (hb d)).2) v)
      (paletteBlockVector C hC hj Q hQ b
        (fun d => (Finset.mem_sdiff.mp (hb d)).2) v')
      colour hactive hv hv'
  change
    Fin.castLE hj
        (paletteBlockLabel C hC Q hQ (b d)
          ((Finset.mem_sdiff.mp (hb d)).2) v) =
      Fin.castLE hj
        (paletteBlockLabel C hC Q hQ (b d)
          ((Finset.mem_sdiff.mp (hb d)).2) v') at hequal
  have hlabels := Fin.castLE_injective hj hequal
  simpa [hd] using hlabels

/-- Data certifying that a blockwise edge coloring contains no monochromatic triangle. -/
structure PaletteBlockCertificate {I V K : Type*} [DecidableEq K]
    (C : SimpleGraph.TopEdgeLabeling (I × V) K) (j : ℕ) where
  /-- The colors omitted from internal edges of each block. -/
  palette : I → Finset K
  /-- A proper internal vertex coloring for every active color in a block. -/
  label : ∀ (i : I) (colour : K), colour ∉ palette i → V → Fin j
  internal_no_triangle :
    ∀ (i : I) (colour : K) (u v w : V),
      ¬ ((C.labelGraph colour).Adj (i, u) (i, v) ∧
         (C.labelGraph colour).Adj (i, u) (i, w) ∧
         (C.labelGraph colour).Adj (i, v) (i, w))
  missing_has_no_internal_edge :
    ∀ (i : I) (colour : K), colour ∈ palette i →
      ∀ u v : V, ¬ (C.labelGraph colour).Adj (i, u) (i, v)
  internal_labels_proper :
    ∀ (i : I) (colour : K) (hactive : colour ∉ palette i)
      (u v : V),
      (C.labelGraph colour).Adj (i, u) (i, v) →
        label i colour hactive u ≠ label i colour hactive v
  cross_edge_changes_membership :
    ∀ (i i' : I) (colour : K) (u v : V), i ≠ i' →
      (C.labelGraph colour).Adj (i, u) (i', v) →
        (colour ∈ palette i) ≠ (colour ∈ palette i')
  cross_edges_force_equal_active_labels :
    ∀ (i i' : I) (colour : K) (u u' v : V)
      (_hne : i ≠ i') (hactive : colour ∉ palette i),
      (C.labelGraph colour).Adj (i, u) (i', v) →
      (C.labelGraph colour).Adj (i, u') (i', v) →
        label i colour hactive u = label i colour hactive u'

namespace PaletteBlockCertificate

theorem noMonochromaticTriangle {I V K : Type*} [DecidableEq K]
    {C : SimpleGraph.TopEdgeLabeling (I × V) K} {j : ℕ}
    (certificate : PaletteBlockCertificate C j) :
    ∀ colour : K, (C.labelGraph colour).CliqueFree 3 := by
  classical
  intro colour t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
    (SimpleGraph.is3Clique_iff).mp ht
  rcases x with ⟨i, u⟩
  rcases y with ⟨i', v⟩
  rcases z with ⟨i'', w⟩
  by_cases hii' : i = i'
  · subst i'
    by_cases hii'' : i = i''
    · subst i''
      exact certificate.internal_no_triangle i colour u v w ⟨hxy, hxz, hyz⟩
    · by_cases hmissing : colour ∈ certificate.palette i
      · exact certificate.missing_has_no_internal_edge i colour hmissing u v hxy
      · have hequal := certificate.cross_edges_force_equal_active_labels
          i i'' colour u v w hii'' hmissing hxz hyz
        exact certificate.internal_labels_proper
          i colour hmissing u v hxy hequal
  · by_cases hii'' : i = i''
    · subst i''
      by_cases hmissing : colour ∈ certificate.palette i
      · exact certificate.missing_has_no_internal_edge i colour hmissing u w hxz
      · have hequal := certificate.cross_edges_force_equal_active_labels
          i i' colour u w v hii' hmissing hxy hyz.symm
        exact certificate.internal_labels_proper
          i colour hmissing u w hxz hequal
    · by_cases hi'i'' : i' = i''
      · subst i''
        by_cases hmissing : colour ∈ certificate.palette i'
        · exact certificate.missing_has_no_internal_edge
            i' colour hmissing v w hyz
        · have hequal := certificate.cross_edges_force_equal_active_labels
            i' i colour v w u (Ne.symm hii') hmissing hxy.symm hxz.symm
          exact certificate.internal_labels_proper
            i' colour hmissing v w hyz hequal
      · exact no_three_pairwise_palette_disagreements
          (certificate.palette i) (certificate.palette i')
          (certificate.palette i'') colour
          (certificate.cross_edge_changes_membership
            i i' colour u v hii' hxy)
          (certificate.cross_edge_changes_membership
            i' i'' colour v w hi'i'' hyz)
          (certificate.cross_edge_changes_membership
            i'' i colour w u (Ne.symm hii'') hxz.symm)

/-- Extends the internal labels by a final label for omitted colors. -/
noncomputable def globalLabel {I V K : Type*} [DecidableEq K]
    {C : SimpleGraph.TopEdgeLabeling (I × V) K} {j : ℕ}
    (certificate : PaletteBlockCertificate C j) (colour : K)
    (x : I × V) : Fin (j + 1) := by
  classical
  exact
    if h : colour ∈ certificate.palette x.1 then
      Fin.last j
    else
      (certificate.label x.1 colour h x.2).castSucc

theorem colourGraph_colorable {I V K : Type*} [DecidableEq K]
    {C : SimpleGraph.TopEdgeLabeling (I × V) K} {j : ℕ}
    (certificate : PaletteBlockCertificate C j) (colour : K) :
    (C.labelGraph colour).Colorable (j + 1) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (globalLabel certificate colour) ?_⟩
  intro x y hadj
  rcases x with ⟨i, u⟩
  rcases y with ⟨i', v⟩
  by_cases hs : i = i'
  · subst i'
    by_cases hmissing : colour ∈ certificate.palette i
    · exact False.elim
        (certificate.missing_has_no_internal_edge i colour hmissing u v hadj)
    · have hproper := certificate.internal_labels_proper
        i colour hmissing u v hadj
      simp only [globalLabel, dite_eq_right hmissing]
      exact fun heq => hproper (Fin.castSucc_inj.mp heq)
  · have hchange := certificate.cross_edge_changes_membership
      i i' colour u v hs hadj
    by_cases hi : colour ∈ certificate.palette i
    · have hi' : colour ∉ certificate.palette i' := by
        intro h
        exact hchange (propext ⟨fun _ => h, fun _ => hi⟩)
      simp only [globalLabel, dite_eq_left hi, dite_eq_right hi']
      exact Ne.symm (Fin.castSucc_ne_last _)
    · have hi' : colour ∈ certificate.palette i' := by
        by_contra h
        exact hchange (propext ⟨fun h' => (hi h').elim, fun h' => (h h').elim⟩)
      simp only [globalLabel, dite_eq_right hi, dite_eq_left hi']
      exact Fin.castSucc_ne_last _

end PaletteBlockCertificate

/-- Lists `s` colors witnessing an ordered difference between two palettes. -/
noncomputable def paletteFamilyForwardList {N s : ℕ}
    (family : Finset (Finset (Fin N)))
    (hseparated : IsPaletteSeparated s family)
    (i i' : ↥family) (hne : i ≠ i') : Fin s ↪ Fin N :=
  differenceColourEmbedding i.val i'.val
    (hseparated i'.val i'.property i.val i.property
      (fun heq => hne (Subtype.ext heq.symm)))

theorem paletteFamilyForwardList_mem {N s : ℕ}
    (family : Finset (Finset (Fin N)))
    (hseparated : IsPaletteSeparated s family)
    (i i' : ↥family) (hne : i ≠ i') (d : Fin s) :
    paletteFamilyForwardList family hseparated i i' hne d ∈
      i'.val \ i.val := by
  unfold paletteFamilyForwardList
  exact differenceColourEmbedding_mem _ _ _ _

/-- Chooses a cross-block color from two separated palettes and coordinate vectors. -/
noncomputable def paletteFamilyCrossColour
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i i' : ↥family) (hne : i ≠ i') (u v : V) : Fin N :=
  paletteCrossColour C hC hj i.val i'.val
    (hcard i.val i.property) (hcard i'.val i'.property)
    (paletteFamilyForwardList family hseparated i i' hne)
    (paletteFamilyForwardList family hseparated i' i hne.symm)
    (paletteFamilyForwardList_mem family hseparated i i' hne)
    (paletteFamilyForwardList_mem family hseparated i' i hne.symm)
    f g hcover u v

theorem paletteFamilyCrossColour_changes_membership
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i i' : ↥family) (hne : i ≠ i') (u v : V) :
    (paletteFamilyCrossColour C hC hj family hcard hseparated
        f g hcover i i' hne u v ∈ i.val) ≠
      (paletteFamilyCrossColour C hC hj family hcard hseparated
        f g hcover i i' hne u v ∈ i'.val) := by
  exact paletteCrossColour_changes_membership C hC hj i.val i'.val
    (hcard i.val i.property) (hcard i'.val i'.property)
    (paletteFamilyForwardList family hseparated i i' hne)
    (paletteFamilyForwardList family hseparated i' i hne.symm)
    (paletteFamilyForwardList_mem family hseparated i i' hne)
    (paletteFamilyForwardList_mem family hseparated i' i hne.symm)
    f g hcover u v

theorem paletteFamilyCrossColour_same_left_label
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i i' : ↥family) (hne : i ≠ i')
    (u u' v : V) (colour : Fin N) (hactive : colour ∉ i.val)
    (hu : paletteFamilyCrossColour C hC hj family hcard hseparated
      f g hcover i i' hne u v = colour)
    (hu' : paletteFamilyCrossColour C hC hj family hcard hseparated
      f g hcover i i' hne u' v = colour) :
    paletteBlockLabel C hC i.val (hcard i.val i.property)
        colour hactive u =
      paletteBlockLabel C hC i.val (hcard i.val i.property)
        colour hactive u' := by
  exact paletteCrossColour_same_left_label C hC hj i.val i'.val
    (hcard i.val i.property) (hcard i'.val i'.property)
    (paletteFamilyForwardList family hseparated i i' hne)
    (paletteFamilyForwardList family hseparated i' i hne.symm)
    (paletteFamilyForwardList_mem family hseparated i i' hne)
    (paletteFamilyForwardList_mem family hseparated i' i hne.symm)
    f g hcover u u' v colour hactive hu hu'

theorem paletteFamilyCrossColour_same_right_label
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i i' : ↥family) (hne : i ≠ i')
    (u v v' : V) (colour : Fin N) (hactive : colour ∉ i'.val)
    (hv : paletteFamilyCrossColour C hC hj family hcard hseparated
      f g hcover i i' hne u v = colour)
    (hv' : paletteFamilyCrossColour C hC hj family hcard hseparated
      f g hcover i i' hne u v' = colour) :
    paletteBlockLabel C hC i'.val (hcard i'.val i'.property)
        colour hactive v =
      paletteBlockLabel C hC i'.val (hcard i'.val i'.property)
        colour hactive v' := by
  exact paletteCrossColour_same_right_label C hC hj i.val i'.val
    (hcard i.val i.property) (hcard i'.val i'.property)
    (paletteFamilyForwardList family hseparated i i' hne)
    (paletteFamilyForwardList family hseparated i' i hne.symm)
    (paletteFamilyForwardList_mem family hseparated i i' hne)
    (paletteFamilyForwardList_mem family hseparated i' i hne.symm)
    f g hcover u v v' colour hactive hv hv'

/-- Assigns colors recursively to edges between members of a palette family. -/
noncomputable def recursivePaletteEdgeColour
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : ↥family × V) (hne : x ≠ y) : Fin N := by
  classical
  exact
    if hsame : x.1 = y.1 then
      (paletteRelabel C x.1.val (hcard x.1.val x.1.property)).get
        x.2 y.2 (fun heq => hne (Prod.ext hsame heq))
    else if horder :
        (Finset.equivFin family) x.1 < (Finset.equivFin family) y.1 then
      paletteFamilyCrossColour C hC hj family hcard hseparated
        f g hcover x.1 y.1 hsame x.2 y.2
    else
      paletteFamilyCrossColour C hC hj family hcard hseparated
        f g hcover y.1 x.1 (Ne.symm hsame) y.2 x.2

theorem recursivePaletteEdgeColour_symm
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : ↥family × V) (hne : x ≠ y) :
    recursivePaletteEdgeColour C hC hj family hcard hseparated
        f g hcover y x hne.symm =
      recursivePaletteEdgeColour C hC hj family hcard hseparated
        f g hcover x y hne := by
  classical
  rcases x with ⟨i, u⟩
  rcases y with ⟨i', v⟩
  by_cases hsame : i = i'
  · subst i'
    have huv : u ≠ v := fun heq => hne (Prod.ext rfl heq)
    simpa [recursivePaletteEdgeColour] using
      (SimpleGraph.EdgeLabeling.get_comm
        (C := paletteRelabel C i.val (hcard i.val i.property))
        u v (Ne.symm huv))
  · have hrank :
        (Finset.equivFin family) i ≠ (Finset.equivFin family) i' :=
      fun heq => hsame ((Finset.equivFin family).injective heq)
    rcases lt_or_gt_of_ne hrank with horder | horder
    · simp [recursivePaletteEdgeColour, hsame, Ne.symm hsame,
        horder, not_lt_of_gt horder]
    · simp [recursivePaletteEdgeColour, hsame, Ne.symm hsame,
        horder, not_lt_of_gt horder]

/-- The complete edge coloring assembled recursively from a palette family. -/
noncomputable def recursivePaletteColouring
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g) :
    SimpleGraph.TopEdgeLabeling (↥family × V) (Fin N) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y hne => recursivePaletteEdgeColour C hC hj family hcard
      hseparated f g hcover x y hne)
    (fun x y hne => recursivePaletteEdgeColour_symm C hC hj family hcard
      hseparated f g hcover x y hne)

theorem recursivePaletteColouring_get
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (x y : ↥family × V) (hne : x ≠ y) :
    (recursivePaletteColouring C hC hj family hcard hseparated
      f g hcover).get x y hne =
        recursivePaletteEdgeColour C hC hj family hcard hseparated
          f g hcover x y hne := by
  rfl

theorem recursivePaletteColouring_internal_adj_iff
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i : ↥family) (colour : Fin N) (u v : V) :
    ((recursivePaletteColouring C hC hj family hcard hseparated
        f g hcover).labelGraph colour).Adj (i, u) (i, v) ↔
      ((paletteRelabel C i.val (hcard i.val i.property)).labelGraph
        colour).Adj u v := by
  constructor
  · intro hadj
    obtain ⟨hne, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj (i, u) (i, v)).mp hadj
    have huv : u ≠ v := by
      intro heq
      exact hne (Prod.ext rfl heq)
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
    refine ⟨huv, ?_⟩
    rw [recursivePaletteColouring_get] at hcolour
    simpa [recursivePaletteEdgeColour] using hcolour
  · intro hadj
    obtain ⟨huv, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
    have hne : (i, u) ≠ (i, v) := by
      intro heq
      exact huv (congrArg Prod.snd heq)
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj (i, u) (i, v)).mpr
    refine ⟨hne, ?_⟩
    rw [recursivePaletteColouring_get]
    simpa [recursivePaletteEdgeColour] using hcolour

theorem recursivePaletteColouring_cross_adj_iff_of_lt
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g)
    (i i' : ↥family) (hne : i ≠ i')
    (horder : (Finset.equivFin family) i < (Finset.equivFin family) i')
    (colour : Fin N) (u v : V) :
    ((recursivePaletteColouring C hC hj family hcard hseparated
        f g hcover).labelGraph colour).Adj (i, u) (i', v) ↔
      paletteFamilyCrossColour C hC hj family hcard hseparated
        f g hcover i i' hne u v = colour := by
  constructor
  · intro hadj
    obtain ⟨hpair, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj (i, u) (i', v)).mp hadj
    rw [recursivePaletteColouring_get] at hcolour
    simpa [recursivePaletteEdgeColour, hne, horder] using hcolour
  · intro hcolour
    have hpair : (i, u) ≠ (i', v) := by
      intro heq
      exact hne (congrArg Prod.fst heq)
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj (i, u) (i', v)).mpr
    refine ⟨hpair, ?_⟩
    rw [recursivePaletteColouring_get]
    simpa [recursivePaletteEdgeColour, hne, horder] using hcolour

theorem paletteFamily_reverse_rank_lt {N : ℕ}
    (family : Finset (Finset (Fin N)))
    (i i' : ↥family) (hne : i ≠ i')
    (hnot : ¬ (Finset.equivFin family) i <
      (Finset.equivFin family) i') :
    (Finset.equivFin family) i' < (Finset.equivFin family) i := by
  have hrank : (Finset.equivFin family) i ≠ (Finset.equivFin family) i' := by
    intro heq
    exact hne ((Finset.equivFin family).injective heq)
  exact lt_of_le_of_ne (le_of_not_gt hnot) hrank.symm

/-- The triangle-free certificate for the recursive palette coloring. -/
noncomputable def recursivePaletteCertificate
    {V : Type*} {N t j H s : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (htriangle : ∀ colour : Fin (N - t),
      (C.labelGraph colour).CliqueFree 3)
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (hj : j ≤ H)
    (family : Finset (Finset (Fin N)))
    (hcard : ∀ P ∈ family, P.card = t)
    (hseparated : IsPaletteSeparated s family)
    (f g : (Fin s → Fin H) → (Fin s → Fin H))
    (hcover : IsCoordinateCovering f g) :
    PaletteBlockCertificate
      (recursivePaletteColouring C hC hj family hcard hseparated
        f g hcover) j := by
  classical
  refine
    { palette := fun i => i.val
      label := fun i colour hactive =>
        paletteBlockLabel C hC i.val (hcard i.val i.property)
          colour hactive
      internal_no_triangle := ?_
      missing_has_no_internal_edge := ?_
      internal_labels_proper := ?_
      cross_edge_changes_membership := ?_
      cross_edges_force_equal_active_labels := ?_ }
  · intro i colour u v w htriangle'
    obtain ⟨huv, huw, hvw⟩ := htriangle'
    have huv' :=
      (recursivePaletteColouring_internal_adj_iff C hC hj family
        hcard hseparated f g hcover i colour u v).mp huv
    have huw' :=
      (recursivePaletteColouring_internal_adj_iff C hC hj family
        hcard hseparated f g hcover i colour u w).mp huw
    have hvw' :=
      (recursivePaletteColouring_internal_adj_iff C hC hj family
        hcard hseparated f g hcover i colour v w).mp hvw
    exact (paletteRelabel_cliqueFree C htriangle i.val
      (hcard i.val i.property) colour) {u, v, w}
        ((SimpleGraph.is3Clique_triple_iff).mpr ⟨huv', huw', hvw'⟩)
  · intro i colour hmissing u v hadj
    exact paletteRelabel_missing_no_adj C i.val
      (hcard i.val i.property) colour hmissing u v
        ((recursivePaletteColouring_internal_adj_iff C hC hj family
          hcard hseparated f g hcover i colour u v).mp hadj)
  · intro i colour hactive u v hadj
    exact paletteBlockLabel_valid C hC i.val
      (hcard i.val i.property) colour hactive u v
        ((recursivePaletteColouring_internal_adj_iff C hC hj family
          hcard hseparated f g hcover i colour u v).mp hadj)
  · intro i i' colour u v hne hadj
    by_cases horder :
        (Finset.equivFin family) i < (Finset.equivFin family) i'
    · have hcolour :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i i' hne horder colour u v).mp hadj
      have hchange := paletteFamilyCrossColour_changes_membership
        C hC hj family hcard hseparated f g hcover i i' hne u v
      rw [hcolour] at hchange
      exact hchange
    · have hreverse := paletteFamily_reverse_rank_lt family i i' hne horder
      have hcolour :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i' i (Ne.symm hne)
            hreverse colour v u).mp hadj.symm
      have hchange := paletteFamilyCrossColour_changes_membership
        C hC hj family hcard hseparated f g hcover i' i (Ne.symm hne) v u
      rw [hcolour] at hchange
      exact Ne.symm hchange
  · intro i i' colour u u' v hne hactive hadj hadj'
    by_cases horder :
        (Finset.equivFin family) i < (Finset.equivFin family) i'
    · have hu :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i i' hne horder colour u v).mp hadj
      have hu' :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i i' hne horder colour u' v).mp hadj'
      exact paletteFamilyCrossColour_same_left_label C hC hj family
        hcard hseparated f g hcover i i' hne u u' v colour hactive hu hu'
    · have hreverse := paletteFamily_reverse_rank_lt family i i' hne horder
      have hu :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i' i (Ne.symm hne)
            hreverse colour v u).mp hadj.symm
      have hu' :=
        (recursivePaletteColouring_cross_adj_iff_of_lt C hC hj family
          hcard hseparated f g hcover i' i (Ne.symm hne)
            hreverse colour v u').mp hadj'.symm
      exact paletteFamilyCrossColour_same_right_label C hC hj family
        hcard hseparated f g hcover i' i (Ne.symm hne)
          v u u' colour hactive hu hu'


end ErdosProblems.MulticolourTriangleRamsey
