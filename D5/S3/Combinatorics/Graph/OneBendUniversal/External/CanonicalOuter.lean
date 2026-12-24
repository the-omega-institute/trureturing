/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOuter
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOuter
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2410.12083/Papers/arxiv_2410_12083/CanonicalOrderPeel.lean.
License: docs/reports/licenses/OneBendFormalPapers2024-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Chordless Outer Vertex Peeling for Planar Near-Triangulations

Proves that every `2`-connected planar near-triangulation on `n ≥ 4` vertices has a chordless
outer vertex distinct from the two endpoints of a prescribed outer edge, and that deleting such a
vertex preserves `2`-connectivity and interior triangulation while updating the outer contour in
place.
-/

public section

open SimpleGraph Equiv Equiv.Perm

namespace Papers.arxiv_2410_12083

/-! ### 1. Chordless Outer Vertex Existence via `PlanarMap.splitAlongChord` -/

section ChordlessOuter

variable {V : Type*}

/-- A vertex `w` on the outer face of `(M, d_out)` is **chordless** if every dart leaving `w`
toward another outer-face vertex lies (in one of its two directions) on the outer face. -/
@[expose] def IsChordlessOuter {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (w : V) : Prop :=
  onOuter M d_out w ∧
    ∀ e : G.Dart, e.fst = w → onOuter M d_out e.snd →
      M.SameFace d_out e ∨ M.SameFace d_out e.symm

private lemma chordSplit_outer_dart_eq_or_sameFace₁ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    ∀ d : (G.induce cs.V₁).Dart, cs.M₁.SameFace e₁ d →
      d = e₁ ∨ M.SameFace (dartIncl G cs.V₁ d) b_u := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁ d hsf
  have hbu_lift : ∃ d_bu : (G.induce cs.V₁).Dart,
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace d_bu e₁ := by
    rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
    · exact h1
    · exfalso
      have hsnd : b_u.snd = d₂.snd.1 := congrArg (fun x : G.Dart ↦ x.snd) hd₂.symm
      exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ := hbu_lift
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₁ d_bu).fst = e.fst; rw [hd_bu_eq, hu]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₁.facePerm ^ k) e₁
    have hdk_sf : cs.M₁.SameFace e₁ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₁.facePerm dk
    have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₁ ∨ M.SameFace (dartIncl G cs.V₁ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bu.fst := by
        rw [hd_bu_fst]; change (cs.M₁.facePerm dk).fst = _; rw [cs.M₁.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bu :=
        cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bu_eq]; exact M.sameFace_refl b_u
    · set d₀ := dartIncl G cs.V₁ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u := (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]; rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
      · right
        have hfst_eq : dk1.fst = d₁'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₁'_eq]; rfl
        have hdk1_eq : dk1 = d₁' := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
          (hdk1_sf.symm.trans hd₁'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₁'_eq]; exact hd₀'_sf
      · have hmem₂ : dk1.fst.1 ∈ cs.V₂ := by rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨dk1.fst.2, hmem₂⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · right
          have hfst_eq : dk1.fst = d_bu.fst := by rw [hd_bu_fst]; exact Subtype.ext hfst_ef
          have hdk1_eq : dk1 = d_bu := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
            (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bu_eq]; exact M.sameFace_refl b_u
        · left
          exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hdk1_sf.symm (Subtype.ext hfst_es)

private lemma chordSplit_outer_dart_eq_or_sameFace₂ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hw : b_w.fst = e.snd) (cs : M.ChordSplit b_u b_w e) :
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    ∀ d : (G.induce cs.V₂).Dart, cs.M₂.SameFace e₂ d →
      d = e₂ ∨ M.SameFace (dartIncl G cs.V₂ d) b_u := by
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₂ d hsf
  have hbw_lift : ∃ d_bw : (G.induce cs.V₂).Dart,
      dartIncl G cs.V₂ d_bw = b_w ∧ cs.M₂.SameFace d_bw e₂ := by
    rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
    · exfalso
      have hsnd : b_w.snd = d₁.snd.1 := congrArg (fun x : G.Dart ↦ x.snd) hd₁.symm
      exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.2)
    · exact h2
  obtain ⟨d_bw, hd_bw_eq, hd_bw_sf⟩ := hbw_lift
  have hd_bw_fst : d_bw.fst = ⟨e.snd, cs.e_snd_mem₂⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₂ d_bw).fst = e.snd; rw [hd_bw_eq, hw]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₂.facePerm ^ k) e₂
    have hdk_sf : cs.M₂.SameFace e₂ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₂.facePerm dk
    have hdk1_sf : cs.M₂.SameFace e₂ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₂ ∨ M.SameFace (dartIncl G cs.V₂ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bw.fst := by
        rw [hd_bw_fst]; change (cs.M₂.facePerm dk).fst = _; rw [cs.M₂.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bw :=
        cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bw_eq]; exact hface.symm
    · set d₀ := dartIncl G cs.V₂ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u := (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]; rw [M.facePerm_fst, cs.M₂.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with ⟨d₁', hd₁'_eq, _⟩ | ⟨d₂', hd₂'_eq, hd₂'_sf⟩
      · have hmem₁ : dk1.fst.1 ∈ cs.V₁ := by rw [← hfst_d₀', ← hd₁'_eq]; exact d₁'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, dk1.fst.2⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · left
          exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hdk1_sf.symm (Subtype.ext hfst_ef)
        · right
          have hfst_eq : dk1.fst = d_bw.fst := by rw [hd_bw_fst]; exact Subtype.ext hfst_es
          have hdk1_eq : dk1 = d_bw := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
            (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bw_eq]; exact hface.symm
      · right
        have hfst_eq : dk1.fst = d₂'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₂'_eq]; rfl
        have hdk1_eq : dk1 = d₂' := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
          (hdk1_sf.symm.trans hd₂'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₂'_eq]; exact hd₀'_sf

/-- Helper for 3-vertex 2-connected planar maps: the unique vertex off `e` is chordless outer. -/
private lemma chordless_of_card_three [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V = 3) (M : PlanarMap G) (e : G.Dart)
    (w : V) (hw1 : w ≠ e.fst) (hw2 : w ≠ e.snd) (hw_out : onOuter M e w) :
    IsChordlessOuter M e w := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  refine ⟨hw_out, fun f hf_fst _ ↦ ?_⟩
  obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 e
  have hm_eq3 : m = 3 := by
    have hle : m ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective _ hc_inj
    rw [← Nat.card_eq_fintype_card, hcard] at hle; omega
  have hv1 : ((M.facePerm ^ 1) e).fst = e.snd := by simpa using M.facePerm_fst e
  have hv2 : ((M.facePerm ^ 2) e).fst = w := by
    set z := ((M.facePerm ^ 2) e).fst
    have hz0 : z ≠ e.fst := fun h ↦ by
      have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [z] using h)
      simp at this
    have hz1 : z ≠ e.snd := fun h ↦ by
      have h' : ((M.facePerm ^ 2) e).fst = ((M.facePerm ^ 1) e).fst := by rw [hv1]; exact h
      have := hc_inj (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) h'
      simp at this
    by_contra hzw
    have h4 : 4 ≤ Fintype.card V := by
      have hc4 : ({e.fst, e.snd, w, z} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hzw]
        · simp [hw2.symm, Ne.symm hz1]
        · simp [e.adj.ne, hw1.symm, Ne.symm hz0]
      exact hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
    rw [← Nat.card_eq_fintype_card, hcard] at h4; omega
  have hf_snd_ne : f.snd ≠ w := fun h ↦ f.adj.ne' (h.trans hf_fst.symm)
  have hf_cases : f.snd = e.fst ∨ f.snd = e.snd := by
    by_contra hneither; push Not at hneither
    have h4 : 4 ≤ Fintype.card V := by
      have hc4 : ({e.fst, e.snd, w, f.snd} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hf_snd_ne]
        · simp [hw2.symm, Ne.symm hneither.2]
        · simp [e.adj.ne, hw1.symm, Ne.symm hneither.1]
      exact hc4 ▸ (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
    rw [← Nat.card_eq_fintype_card, hcard] at h4; omega
  rcases hf_cases with hsnd0 | hsnd1
  · left
    have hfeq : f = (M.facePerm ^ 2) e := by
      apply Dart.ext; apply Prod.ext
      · rw [hf_fst, hv2]
      · rw [hsnd0, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ',
          show (2 + 1 : ℕ) = m by omega, hper]
    rw [hfeq]; exact ⟨2, rfl⟩
  · right
    have hfeq : f.symm = (M.facePerm ^ 1) e := by
      apply Dart.ext; apply Prod.ext
      · change f.snd = ((M.facePerm ^ 1) e).fst; rw [hsnd1, hv1]
      · change f.fst = ((M.facePerm ^ 1) e).snd
        rw [hf_fst, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', hv2]
    rw [hfeq]; exact ⟨1, rfl⟩

/-- Every `2`-connected near-triangulation with `≥ 4` vertices has a chordless outer vertex
distinct from both endpoints of the prescribed outer edge `d_out`. -/
theorem exists_chordless_outer_vertex.{u} :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → 4 ≤ n → G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hn4 h2 M d_out htri
    classical
    let _ := Fintype.ofFinite V
    let _ : Finite G.Dart := M.finite_dart
    by_cases hchord : ∃ e : G.Dart, onOuter M d_out e.fst ∧ onOuter M d_out e.snd ∧
        ¬ M.SameFace d_out e ∧ ¬ M.SameFace d_out e.symm
    · obtain ⟨e, ⟨b_u, hbu_sf, hbu_fst⟩, ⟨b_w, hbw_sf, hbw_fst⟩, hne1, hne2⟩ := hchord
      have hface_uw : M.SameFace b_u b_w := hbu_sf.symm.trans hbw_sf
      have hnot_e : ¬ M.SameFace b_u e := fun h ↦ hne1 (hbu_sf.trans h)
      have hnot_es : ¬ M.SameFace b_u e.symm := fun h ↦ hne2 (hbu_sf.trans h)
      obtain ⟨cs⟩ := M.splitAlongChord h2 hface_uw hbu_fst hbw_fst hnot_e hnot_es
      rcases cs.outer_mem_or d_out hbu_sf with ⟨d₁, hd₁_eq, _⟩ | ⟨d₂, hd₂_eq, _⟩
      · -- d_out lies in V₁ ⇒ recurse on V₂ with outer edge e₂
        let e₂ : (G.induce cs.V₂).Dart :=
          ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
        have hd_out_V₁ : d_out.fst ∈ cs.V₁ ∧ d_out.snd ∈ cs.V₁ := by
          have h1 : d_out.fst = d₁.fst.1 := by rw [← hd₁_eq]; rfl
          have h2' : d_out.snd = d₁.snd.1 := by rw [← hd₁_eq]; rfl
          exact ⟨h1 ▸ d₁.fst.2, h2' ▸ d₁.snd.2⟩
        have hlt_V₂ : Nat.card cs.V₂ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩)
            (Set.toFinite _)
          exact cs.bu_snd_mem.2 (h ▸ Set.mem_univ _)
        have htri₂ : ∀ d : (G.induce cs.V₂).Dart,
            ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := by
          intro d hnot
          obtain ⟨hnotM, hpow⟩ := cs.inner₂_pow_eq d hnot
          apply dartIncl_injective G cs.V₂
          rw [hpow 3]
          exact htri (dartIncl G cs.V₂ d) (fun h ↦ hnotM (h.trans hbu_sf))
        have hcard₂_ge3 : 3 ≤ Nat.card cs.V₂ := by
          have h3 := ((isVertexConnected_two_iff_card (G.induce cs.V₂)).mp cs.conn₂).1
          rwa [← Nat.card_eq_fintype_card] at h3
        have hlift₂ : ∀ w₂ : cs.V₂, w₂.1 ≠ e.fst → w₂.1 ≠ e.snd →
            IsChordlessOuter cs.M₂ e₂ w₂ →
            ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
          intro w₂ hw_fst hw_snd ⟨hw_out₂, hw_nc₂⟩
          have hw_notV₁ : w₂.1 ∉ cs.V₁ := fun h1 ↦ by
            have hmem : w₂.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨h1, w₂.2⟩
            rw [cs.inter_eq] at hmem
            rcases hmem with h | h <;> [exact hw_fst h; exact hw_snd h]
          have hw_outM : onOuter M d_out w₂.1 := by
            rw [onOuter_congr_sameFace hbu_sf]
            exact (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs w₂).mp hw_out₂
          refine ⟨w₂.1, fun h ↦ hw_notV₁ (h ▸ hd_out_V₁.1), fun h ↦ hw_notV₁ (h ▸ hd_out_V₁.2),
            hw_outM, fun f hf_fst hf_snd_out ↦ ?_⟩
          have hf_snd_V₂ : f.snd ∈ cs.V₂ := by
            rcases cs.adj_subset f.adj with ⟨h1, _⟩ | ⟨_, h2'⟩
            · exact absurd (hf_fst ▸ h1) hw_notV₁
            · exact h2'
          let f₂ : (G.induce cs.V₂).Dart :=
            ⟨(w₂, ⟨f.snd, hf_snd_V₂⟩), by simpa [hf_fst] using f.adj⟩
          have hf₂_incl : dartIncl G cs.V₂ f₂ = f := by
            apply Dart.ext; apply Prod.ext
            · exact hf_fst.symm
            · rfl
          have hf_snd_out₂ : onOuter cs.M₂ e₂ ⟨f.snd, hf_snd_V₂⟩ :=
            (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs ⟨f.snd, hf_snd_V₂⟩).mpr
              ((onOuter_congr_sameFace hbu_sf f.snd).mp hf_snd_out)
          rcases hw_nc₂ f₂ rfl hf_snd_out₂ with h1 | h2'
          · left
            have hne_e2 : f₂ ≠ e₂ := fun h ↦ hw_fst (congrArg (fun d ↦ d.fst.1) h)
            have hsf :=
              (chordSplit_outer_dart_eq_or_sameFace₂ hface_uw hbw_fst cs f₂ h1).resolve_left hne_e2
            exact hf₂_incl ▸ hbu_sf.trans hsf.symm
          · right
            have hne_e2 : f₂.symm ≠ e₂ := fun h ↦ hw_snd (congrArg (fun d ↦ d.snd.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₂ hface_uw hbw_fst cs f₂.symm
              h2').resolve_left hne_e2
            have hincl_s : dartIncl G cs.V₂ f₂.symm = f.symm := by rw [← hf₂_incl]; rfl
            exact hincl_s ▸ hbu_sf.trans hsf.symm
        by_cases hcard₂_ge4 : 4 ≤ Nat.card cs.V₂
        · obtain ⟨w₂, hw_fst, hw_snd, hw_nc₂⟩ :=
            ih (Nat.card cs.V₂) hlt_V₂ rfl hcard₂_ge4 cs.conn₂ cs.M₂ e₂ htri₂
          exact hlift₂ w₂ (fun h ↦ hw_fst (Subtype.ext h)) (fun h ↦ hw_snd (Subtype.ext h)) hw_nc₂
        · let w₂ : cs.V₂ := ⟨b_w.snd, cs.bw_snd_mem.1⟩
          have hw_fst : w₂.1 ≠ e.fst := fun h ↦
            cs.bw_snd_mem.2
              (show b_w.snd ∈ cs.V₁ by change w₂.1 ∈ cs.V₁; rw [h]; exact cs.e_fst_mem₁)
          have hw_snd : w₂.1 ≠ e.snd := fun h ↦
            cs.bw_snd_mem.2
              (show b_w.snd ∈ cs.V₁ by change w₂.1 ∈ cs.V₁; rw [h]; exact cs.e_snd_mem₁)
          have hw_out₂ : onOuter cs.M₂ e₂ w₂ :=
            (chordSplit_onOuter_iff₂ hface_uw hbu_fst hbw_fst cs w₂).mpr
              ⟨M.facePerm b_w, hface_uw.trans ⟨1, by simp⟩, M.facePerm_fst b_w⟩
          exact hlift₂ w₂ hw_fst hw_snd (chordless_of_card_three cs.conn₂ (by omega) cs.M₂ e₂ w₂
            (fun h ↦ hw_fst (congrArg Subtype.val h))
            (fun h ↦ hw_snd (congrArg Subtype.val h)) hw_out₂)
      · -- d_out lies in V₂ ⇒ recurse on V₁ with outer edge e₁s
        let e₁s : (G.induce cs.V₁).Dart :=
          ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
        have hd_out_V₂ : d_out.fst ∈ cs.V₂ ∧ d_out.snd ∈ cs.V₂ := by
          have h1 : d_out.fst = d₂.fst.1 := by rw [← hd₂_eq]; rfl
          have h2' : d_out.snd = d₂.snd.1 := by rw [← hd₂_eq]; rfl
          exact ⟨h1 ▸ d₂.fst.2, h2' ▸ d₂.snd.2⟩
        have hlt_V₁ : Nat.card cs.V₁ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩)
            (Set.toFinite _)
          exact cs.bw_snd_mem.2 (h ▸ Set.mem_univ _)
        have htri₁ : ∀ d : (G.induce cs.V₁).Dart,
            ¬ cs.M₁.SameFace d e₁s → (cs.M₁.facePerm ^ 3) d = d := by
          intro d hnot
          obtain ⟨hnotM, hpow⟩ := cs.inner₁_pow_eq d hnot
          apply dartIncl_injective G cs.V₁
          rw [hpow 3]
          exact htri (dartIncl G cs.V₁ d) (fun h ↦ hnotM (h.trans hbu_sf))
        have hcard₁_ge3 : 3 ≤ Nat.card cs.V₁ := by
          have h3 := ((isVertexConnected_two_iff_card (G.induce cs.V₁)).mp cs.conn₁).1
          rwa [← Nat.card_eq_fintype_card] at h3
        have hlift₁ : ∀ w₁ : cs.V₁, w₁.1 ≠ e.snd → w₁.1 ≠ e.fst →
            IsChordlessOuter cs.M₁ e₁s w₁ →
            ∃ w : V, w ≠ d_out.fst ∧ w ≠ d_out.snd ∧ IsChordlessOuter M d_out w := by
          intro w₁ hw_snd hw_fst ⟨hw_out₁, hw_nc₁⟩
          have hw_notV₂ : w₁.1 ∉ cs.V₂ := fun h2' ↦ by
            have hmem : w₁.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨w₁.2, h2'⟩
            rw [cs.inter_eq] at hmem
            rcases hmem with h | h <;> [exact hw_fst h; exact hw_snd h]
          have hw_outM : onOuter M d_out w₁.1 := by
            rw [onOuter_congr_sameFace hbu_sf]
            exact (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs w₁).mp hw_out₁
          refine ⟨w₁.1, fun h ↦ hw_notV₂ (h ▸ hd_out_V₂.1), fun h ↦ hw_notV₂ (h ▸ hd_out_V₂.2),
            hw_outM, fun f hf_fst hf_snd_out ↦ ?_⟩
          have hf_snd_V₁ : f.snd ∈ cs.V₁ := by
            rcases cs.adj_subset f.adj with ⟨_, h1⟩ | ⟨h2', _⟩
            · exact h1
            · exact absurd (hf_fst ▸ h2') hw_notV₂
          let f₁ : (G.induce cs.V₁).Dart :=
            ⟨(w₁, ⟨f.snd, hf_snd_V₁⟩), by simpa [hf_fst] using f.adj⟩
          have hf₁_incl : dartIncl G cs.V₁ f₁ = f := by
            apply Dart.ext; apply Prod.ext
            · exact hf_fst.symm
            · rfl
          have hf_snd_out₁ : onOuter cs.M₁ e₁s ⟨f.snd, hf_snd_V₁⟩ :=
            (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs ⟨f.snd, hf_snd_V₁⟩).mpr
              ((onOuter_congr_sameFace hbu_sf f.snd).mp hf_snd_out)
          rcases hw_nc₁ f₁ rfl hf_snd_out₁ with h1 | h2'
          · left
            have hne_e1 : f₁ ≠ e₁s := fun h ↦ hw_snd (congrArg (fun d ↦ d.fst.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₁ hbu_fst cs f₁ h1).resolve_left hne_e1
            exact hf₁_incl ▸ hbu_sf.trans hsf.symm
          · right
            have hne_e1 : f₁.symm ≠ e₁s := fun h ↦ hw_fst (congrArg (fun d ↦ d.snd.1) h)
            have hsf := (chordSplit_outer_dart_eq_or_sameFace₁ hbu_fst cs f₁.symm h2').resolve_left
              hne_e1
            have hincl_s : dartIncl G cs.V₁ f₁.symm = f.symm := by rw [← hf₁_incl]; rfl
            exact hincl_s ▸ hbu_sf.trans hsf.symm
        by_cases hcard₁_ge4 : 4 ≤ Nat.card cs.V₁
        · obtain ⟨w₁, hw_snd, hw_fst, hw_nc₁⟩ :=
            ih (Nat.card cs.V₁) hlt_V₁ rfl hcard₁_ge4 cs.conn₁ cs.M₁ e₁s htri₁
          exact hlift₁ w₁ (fun h ↦ hw_snd (Subtype.ext h)) (fun h ↦ hw_fst (Subtype.ext h)) hw_nc₁
        · let w₁ : cs.V₁ := ⟨b_u.snd, cs.bu_snd_mem.1⟩
          have hw_fst : w₁.1 ≠ e.fst := fun h ↦
            cs.bu_snd_mem.2
              (show b_u.snd ∈ cs.V₂ by change w₁.1 ∈ cs.V₂; rw [h]; exact cs.e_fst_mem₂)
          have hw_snd : w₁.1 ≠ e.snd := fun h ↦
            cs.bu_snd_mem.2
              (show b_u.snd ∈ cs.V₂ by change w₁.1 ∈ cs.V₂; rw [h]; exact cs.e_snd_mem₂)
          have hw_out₁ : onOuter cs.M₁ e₁s w₁ :=
            (chordSplit_onOuter_iff₁ hface_uw hbu_fst hbw_fst cs w₁).mpr
              ⟨M.facePerm b_u, ⟨1, by simp⟩, M.facePerm_fst b_u⟩
          exact hlift₁ w₁ hw_snd hw_fst (chordless_of_card_three cs.conn₁ (by omega) cs.M₁ e₁s w₁
            (fun h ↦ hw_snd (congrArg Subtype.val h))
            (fun h ↦ hw_fst (congrArg Subtype.val h)) hw_out₁)
    · push Not at hchord
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
      let d_prev := (M.facePerm ^ (m - 1)) d_out
      refine ⟨d_prev.fst, ?_, ?_, ⟨d_prev, ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩,
        fun e he_fst he_snd_out ↦ ?_⟩
      · intro h0
        have := hc_inj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [d_prev] using h0)
        simp at this; omega
      · intro h1
        have hv1 : ((M.facePerm ^ 1) d_out).fst = d_out.snd := by simpa using M.facePerm_fst d_out
        have h1' : ((M.facePerm ^ (m - 1)) d_out).fst = ((M.facePerm ^ 1) d_out).fst := by
          rw [hv1]; exact h1
        have := hc_inj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) h1'
        simp at this; omega
      · by_contra hneither; push Not at hneither
        have hfst_out : onOuter M d_out e.fst := he_fst ▸
          ⟨d_prev, ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, rfl⟩
        exact hneither.2 (hchord e hfst_out he_snd_out hneither.1)

end ChordlessOuter

/-! ### 2. Deleting a Chordless Outer Vertex Preserves 2-Connectivity and Updates the Contour -/

end Papers.arxiv_2410_12083
