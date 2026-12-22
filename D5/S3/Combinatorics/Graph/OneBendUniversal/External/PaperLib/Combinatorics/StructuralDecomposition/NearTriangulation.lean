/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/NearTriangulation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/NearTriangulation
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/NearTriangulation.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Near-Triangulations and Outer-Face Reductions for Planar Maps

Provides the combinatorial near-triangulation machinery used in Thomassen's `5`-choosability proof:

* `SimpleGraph.onOuter`: predicate for a vertex lying on the outer face of a `PlanarMap`.
* `SimpleGraph.exists_nearTriangulation`: every `2`-connected finite planar map embeds as a
  spanning subgraph of a `2`-connected near-triangulation preserving the outer-face cycle.
* `SimpleGraph.chordSplit_onOuter_iff₁`, `SimpleGraph.chordSplit_onOuter_iff₂`: characterization
  of outer-face vertices in both pieces of a `PlanarMap.ChordSplit`.
* `SimpleGraph.deleteVertex_outer_isVertexConnected_two`, `SimpleGraph.deleteVertex_outer_char`:
  deleting the outer-cycle predecessor of the precolored edge in a chordless near-triangulation
  preserves `2`-connectivity and all remaining interior triangles, and merges precisely its
  neighbors into the new outer face.
-/

@[expose] public section

namespace SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. Outer-Face Vertices and Interior Triangulation -/

section NearTriangulation

variable {V : Type*}

/-- A vertex lies on the outer face of `M` determined by `d_out` if some dart of that face starts
at `v`. -/
def onOuter {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (v : V) : Prop :=
  ∃ d : G.Dart, M.SameFace d_out d ∧ d.fst = v

/-- Changing the reference dart within the same face preserves `onOuter`. -/
theorem onOuter_congr_sameFace {G : SimpleGraph V} {M : PlanarMap G}
    {d₁ d₂ : G.Dart} (h : M.SameFace d₁ d₂) (v : V) :
    onOuter M d₁ v ↔ onOuter M d₂ v :=
  ⟨fun ⟨d, hd, hfst⟩ ↦ ⟨d, h.symm.trans hd, hfst⟩,
   fun ⟨d, hd, hfst⟩ ↦ ⟨d, h.trans hd, hfst⟩⟩

/-- Adding edges to a `2`-vertex-connected graph preserves `2`-vertex-connectivity. -/
theorem isVertexConnected_two_of_le [Finite V] {G H : SimpleGraph V}
    (hle : G ≤ H) (hG : G.IsVertexConnected 2) : H.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  rw [isVertexConnected_two_iff_card] at hG ⊢
  refine ⟨hG.1, fun w ↦ ?_⟩
  have hconn := hG.2 w
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, hconn.nonempty⟩
  obtain ⟨p⟩ := hconn.preconnected a b
  have hmap : ∀ {x y : ({w}ᶜ : Set V)},
      (G.induce ({w}ᶜ : Set V)).Walk x y → (H.induce ({w}ᶜ : Set V)).Reachable x y := by
    intro x y q
    induction q with
    | nil => exact .refl _
    | @cons x₁ x₂ _ h12 _ ih =>
      have hadj : (H.induce ({w}ᶜ : Set V)).Adj x₁ x₂ := hle h12
      exact hadj.reachable.trans ih
  exact hmap p

/-- Every `2`-connected finite planar map embeds as a spanning subgraph of a `2`-connected
near-triangulation with the same outer-face dart and outer-face vertex set. -/
theorem exists_nearTriangulation [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) :
    ∃ (H : SimpleGraph V) (MH : PlanarMap H) (d_outH : H.Dart),
      G ≤ H ∧ H.IsVertexConnected 2 ∧
      d_outH.fst = d_out.fst ∧ d_outH.snd = d_out.snd ∧
      (∀ v : V, onOuter MH d_outH v ↔ onOuter M d_out v) ∧
      (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k →
      G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      ∃ (H : SimpleGraph V) (MH : PlanarMap H) (d_outH : H.Dart),
        G ≤ H ∧ H.IsVertexConnected 2 ∧
        d_outH.fst = d_out.fst ∧ d_outH.snd = d_out.snd ∧
        (∀ v : V, onOuter MH d_outH v ↔ onOuter M d_out v) ∧
        (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl h2 M d_out
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hk h2 M d_out
    by_cases htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d
    · exact ⟨G, M, d_out, le_rfl, h2, rfl, rfl, fun _ ↦ Iff.rfl, htri⟩
    · push Not at htri
      obtain ⟨d₀, hnot0, hne3⟩ := htri
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have hm_eq : m = 3 := by omega
        subst hm_eq
        exact hne3 hper
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
          hc_inj (by simpa [d₂] using heq)
        have : (0 : ℕ) = 2 := congrArg Fin.val hEq
        omega
      have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
        have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
          hc_inj (by simpa [d₁, d₃] using heq)
        have : (1 : ℕ) = 3 := congrArg Fin.val hEq
        omega
      have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst ∧
          ¬ M.SameFace d_out a := by
        by_cases h02 : G.Adj d₀.fst d₂.fst
        · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
          refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13, fun hs ↦ hnot0 ?_⟩
          · dsimp only [d₁, d₃]
            rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
          · have h01 : M.SameFace d₀ d₁ := ⟨1, by simp [d₁]⟩
            exact h01.trans hs.symm
        · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02, fun hs ↦ hnot0 hs.symm⟩
      obtain ⟨a, b, hface, hne, hnadj, hnot⟩ := hpair
      let G₁ := addEdgeGraph G a.fst b.fst
      let M₁ := M.addChord hface hne hnadj
      let e := dartEquivAddEdge G hne hnadj
      let d_out₁ : G₁.Dart := e (Sum.inl d_out)
      have hle₁ : G ≤ G₁ := le_addEdgeGraph G a.fst b.fst
      have h2₁ : G₁.IsVertexConnected 2 := isVertexConnected_two_of_le hle₁ h2
      have hcard_lt : G.edgeFinset.card < G₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [mem_edgeFinset] at hx ⊢
          exact edgeSet_mono hle₁ hx
        · intro heq
          have hmem₁ : s(a.fst, b.fst) ∈ G₁.edgeFinset := by
            rw [mem_edgeFinset, mem_edgeSet]
            exact addEdgeGraph_adj_of_ne G hne
          rw [← heq, mem_edgeFinset, mem_edgeSet] at hmem₁
          exact hnadj hmem₁
      have hle_univ : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have hk₁ : Fintype.card (Sym2 V) - G₁.edgeFinset.card < k := by omega
      obtain ⟨H, MH, d_outH, hle₂, h2H, hfstH, hsndH, houterH, htriH⟩ :=
        ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card) hk₁ G₁ rfl h2₁ M₁ d_out₁
      have houter₁ : ∀ v : V, onOuter M₁ d_out₁ v ↔ onOuter M d_out v := by
        intro v
        constructor
        · rintro ⟨d, hd, rfl⟩
          obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
          refine ⟨(M.facePerm ^ n) d_out, ⟨(n : ℤ), by rw [zpow_natCast]⟩, ?_⟩
          have hpow := M.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hnot n
          dsimp only [M₁, d_out₁, e]
          rw [hpow, dartEquivAddEdge_inl]
        · rintro ⟨d, hd, rfl⟩
          refine ⟨e (Sum.inl d), ?_, ?_⟩
          · exact (M.addChord_sameFace_of_not_sameFace hface hne hnadj hnot).mpr hd
          · dsimp only [e]; rw [dartEquivAddEdge_inl]
      refine ⟨H, MH, d_outH, hle₁.trans hle₂, h2H, ?_, ?_,
        fun v ↦ (houterH v).trans (houter₁ v), htriH⟩
      · rw [hfstH]; dsimp only [d_out₁, e]; rw [dartEquivAddEdge_inl]
      · rw [hsndH]; dsimp only [d_out₁, e]; rw [dartEquivAddEdge_inl]

end NearTriangulation

/-! ### 2. Structural Helpers for Chord Splits and Boundary Vertex Deletion -/

section ThomassenHelpers

variable {V : Type*}

/-- In a `ChordSplit` along a chord `e` of the outer face containing `b_u`, the outer-face vertices
of the first piece `cs.M₁` are precisely the original outer-face vertices lying in `cs.V₁`. -/
theorem chordSplit_onOuter_iff₁ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) (v : cs.V₁) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    onOuter cs.M₁ e₁ v ↔ onOuter M b_u v.1 := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁
  have hbu_lift : ∃ d_bu : (G.induce cs.V₁).Dart,
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace d_bu e₁ := by
    rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
    · exact h1
    · exfalso
      have hsnd : b_u.snd = d₂.snd.1 := congrArg (fun d : G.Dart ↦ d.snd) hd₂.symm
      exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ := hbu_lift
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₁ d_bu).fst = e.fst
    rw [hd_bu_eq, hu]
  constructor
  · rintro ⟨d, hsf, rfl⟩
    obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
    have hinv : ∀ k : ℕ, (cs.M₁.facePerm ^ k) e₁ = e₁ ∨
        M.SameFace (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ k) e₁)) b_u := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        set dk := (cs.M₁.facePerm ^ k) e₁
        have hdk_sf : cs.M₁.SameFace e₁ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
        set dk1 := cs.M₁.facePerm dk
        have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
        rw [pow_succ', Perm.mul_apply]
        change dk1 = e₁ ∨ M.SameFace (dartIncl G cs.V₁ dk1) b_u
        rcases ih with hEq | hsf_k
        · right
          have hfst_eq : dk1.fst = d_bu.fst := by
            rw [hd_bu_fst]
            change (cs.M₁.facePerm dk).fst = _
            rw [cs.M₁.facePerm_fst, hEq]
          have hdk1_eq : dk1 = d_bu :=
            cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bu_eq]
          exact M.sameFace_refl b_u
        · set d₀ := dartIncl G cs.V₁ dk
          set d₀' := M.facePerm d₀
          have hd₀'_sf : M.SameFace d₀' b_u :=
            (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
          have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
            dsimp only [d₀', d₀, dk1]
            rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
          rcases cs.outer_mem_or d₀' hd₀'_sf with
              ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
          · right
            have hfst_eq : dk1.fst = d₁'.fst := by
              apply Subtype.ext
              rw [← hfst_d₀', ← hd₁'_eq]; rfl
            have hdk1_eq : dk1 = d₁' := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
              (hdk1_sf.symm.trans hd₁'_sf.symm) hfst_eq
            rw [hdk1_eq, hd₁'_eq]
            exact hd₀'_sf
          · have hmem₂ : dk1.fst.1 ∈ cs.V₂ := by
              rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.2
            have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨dk1.fst.2, hmem₂⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with hfst_ef | hfst_es
            · right
              have hfst_eq : dk1.fst = d_bu.fst := by
                rw [hd_bu_fst]; exact Subtype.ext hfst_ef
              have hdk1_eq : dk1 = d_bu := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
                (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
              rw [hdk1_eq, hd_bu_eq]
              exact M.sameFace_refl b_u
            · left
              have hfst_eq : dk1.fst = e₁.fst := Subtype.ext hfst_es
              exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hdk1_sf.symm hfst_eq
    rcases hinv n with hEq | hsfM
    · rw [hEq]
      exact ⟨b_w, hface, hw⟩
    · exact ⟨dartIncl G cs.V₁ ((cs.M₁.facePerm ^ n) e₁), hsfM.symm, rfl⟩
  · rintro ⟨d₀, hsf, hfst⟩
    rcases cs.outer_mem_or d₀ hsf.symm with
        ⟨d₁, hd₁_eq, hd₁_sf⟩ | ⟨d₂, hd₂_eq, _⟩
    · refine ⟨d₁, hd₁_sf.symm, ?_⟩
      apply Subtype.ext
      change (dartIncl G cs.V₁ d₁).fst = v.1
      rw [hd₁_eq, hfst]
    · have hmem₂ : v.1 ∈ cs.V₂ := by
        rw [← hfst, ← hd₂_eq]; exact d₂.fst.2
      have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨v.2, hmem₂⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with hv_ef | hv_es
      · refine ⟨cs.M₁.facePerm e₁, ⟨1, by simp⟩, ?_⟩
        rw [cs.M₁.facePerm_fst]
        exact Subtype.ext hv_ef.symm
      · exact ⟨e₁, cs.M₁.sameFace_refl e₁, Subtype.ext hv_es.symm⟩

/-- Symmetric outer-face characterization for the second piece `cs.M₂` of a `ChordSplit`. -/
theorem chordSplit_onOuter_iff₂ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) (v : cs.V₂) :
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    onOuter cs.M₂ e₂ v ↔ onOuter M b_u v.1 := by
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₂
  have hbw_lift : ∃ d_bw : (G.induce cs.V₂).Dart,
      dartIncl G cs.V₂ d_bw = b_w ∧ cs.M₂.SameFace d_bw e₂ := by
    rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
    · exfalso
      have hsnd : b_w.snd = d₁.snd.1 := congrArg (fun d : G.Dart ↦ d.snd) hd₁.symm
      exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.2)
    · exact h2
  obtain ⟨d_bw, hd_bw_eq, hd_bw_sf⟩ := hbw_lift
  have hd_bw_fst : d_bw.fst = ⟨e.snd, cs.e_snd_mem₂⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₂ d_bw).fst = e.snd
    rw [hd_bw_eq, hw]
  constructor
  · rintro ⟨d, hsf, rfl⟩
    obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
    have hinv : ∀ k : ℕ, (cs.M₂.facePerm ^ k) e₂ = e₂ ∨
        M.SameFace (dartIncl G cs.V₂ ((cs.M₂.facePerm ^ k) e₂)) b_u := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        set dk := (cs.M₂.facePerm ^ k) e₂
        have hdk_sf : cs.M₂.SameFace e₂ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
        set dk1 := cs.M₂.facePerm dk
        have hdk1_sf : cs.M₂.SameFace e₂ dk1 :=
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
        rw [pow_succ', Perm.mul_apply]
        change dk1 = e₂ ∨ M.SameFace (dartIncl G cs.V₂ dk1) b_u
        rcases ih with hEq | hsf_k
        · right
          have hfst_eq : dk1.fst = d_bw.fst := by
            rw [hd_bw_fst]
            change (cs.M₂.facePerm dk).fst = _
            rw [cs.M₂.facePerm_fst, hEq]
          have hdk1_eq : dk1 = d_bw :=
            cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bw_eq]
          exact hface.symm
        · set d₀ := dartIncl G cs.V₂ dk
          set d₀' := M.facePerm d₀
          have hd₀'_sf : M.SameFace d₀' b_u :=
            (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
          have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
            dsimp only [d₀', d₀, dk1]
            rw [M.facePerm_fst, cs.M₂.facePerm_fst]; rfl
          rcases cs.outer_mem_or d₀' hd₀'_sf with
              ⟨d₁', hd₁'_eq, _⟩ | ⟨d₂', hd₂'_eq, hd₂'_sf⟩
          · have hmem₁ : dk1.fst.1 ∈ cs.V₁ := by
              rw [← hfst_d₀', ← hd₁'_eq]; exact d₁'.fst.2
            have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, dk1.fst.2⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with hfst_ef | hfst_es
            · left
              have hfst_eq : dk1.fst = e₂.fst := Subtype.ext hfst_ef
              exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hdk1_sf.symm hfst_eq
            · right
              have hfst_eq : dk1.fst = d_bw.fst := by
                rw [hd_bw_fst]; exact Subtype.ext hfst_es
              have hdk1_eq : dk1 = d_bw := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
                (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
              rw [hdk1_eq, hd_bw_eq]
              exact hface.symm
          · right
            have hfst_eq : dk1.fst = d₂'.fst := by
              apply Subtype.ext
              rw [← hfst_d₀', ← hd₂'_eq]; rfl
            have hdk1_eq : dk1 = d₂' := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
              (hdk1_sf.symm.trans hd₂'_sf.symm) hfst_eq
            rw [hdk1_eq, hd₂'_eq]
            exact hd₀'_sf
    rcases hinv n with hEq | hsfM
    · rw [hEq]
      exact ⟨b_u, M.sameFace_refl b_u, hu⟩
    · exact ⟨dartIncl G cs.V₂ ((cs.M₂.facePerm ^ n) e₂), hsfM.symm, rfl⟩
  · rintro ⟨d₀, hsf, hfst⟩
    rcases cs.outer_mem_or d₀ hsf.symm with
        ⟨d₁, hd₁_eq, _⟩ | ⟨d₂, hd₂_eq, hd₂_sf⟩
    · have hmem₁ : v.1 ∈ cs.V₁ := by
        rw [← hfst, ← hd₁_eq]; exact d₁.fst.2
      have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, v.2⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with hv_ef | hv_es
      · exact ⟨e₂, cs.M₂.sameFace_refl e₂, Subtype.ext hv_ef.symm⟩
      · refine ⟨cs.M₂.facePerm e₂, ⟨1, by simp⟩, ?_⟩
        rw [cs.M₂.facePerm_fst]
        exact Subtype.ext hv_es.symm
    · refine ⟨d₂, hd₂_sf.symm, ?_⟩
      apply Subtype.ext
      change (dartIncl G cs.V₂ d₂).fst = v.1
      rw [hd₂_eq, hfst]

/-- Deleting `v₂ := (M.facePerm⁻¹ d_out).fst` from a `2`-connected near-triangulation `M` turns
precisely `M`'s outer vertices and neighbors of `v₂` into the new outer face, while preserving
all remaining interior faces as triangles. -/
theorem deleteVertex_outer_char [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    let d_prev := M.facePerm⁻¹ d_out
    let v₂ := d_prev.fst
    let M' := M.deleteVertex h2 v₂
    let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
    let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
    d_out'.fst.1 = d_out.fst ∧ d_out'.snd.1 = d_out.snd ∧
    (∀ u : ({v₂}ᶜ : Set V),
      onOuter M' d_out' u ↔ onOuter M d_out u.1 ∨ G.Adj v₂ u.1) ∧
    (∀ d : (G.induce ({v₂}ᶜ : Set V)).Dart,
      ¬ M'.SameFace d d_out' → (M'.facePerm ^ 3) d = d) := by
  let _ : Finite G.Dart := M.finite_dart
  intro d_prev v₂ M' hdisj d_out'
  have hfp_prev : M.facePerm d_prev = d_out := Equiv.apply_symm_apply M.facePerm d_out
  have hsf_prev : M.SameFace d_out d_prev :=
    M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp_prev⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (M.facePerm d_prev).fst = d_out.fst; rw [hfp_prev]
  · change (M.facePerm d_prev).snd = d_out.snd; rw [hfp_prev]
  · intro u
    constructor
    · rintro ⟨d, hsf, rfl⟩
      obtain ⟨e', he'_fst, hde'⟩ :=
        (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mp hsf
      by_cases hout : M.SameFace e' d_out
      · left
        exact ⟨dartInclCompl v₂ d, hout.symm.trans hde'.symm, rfl⟩
      · right
        have htri_e' := htri e' hout
        obtain ⟨k, hk⟩ := hde'.symm.exists_nat_pow_eq
        have hmod : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) e' = (M.facePerm ^ r) e' := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show 3 * (q + 1) + r = 3 + (3 * q + r) by ring, pow_add, Perm.mul_apply, ih]
            rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, htri_e']
        have hdiv := hmod (k / 3) (k % 3)
        rw [Nat.div_add_mod, hk] at hdiv
        have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2_
        · rw [h0, pow_zero, Perm.one_apply] at hdiv
          have hfst : d.fst.1 = v₂ := by
            change (dartInclCompl v₂ d).fst = v₂; rw [hdiv, he'_fst]
          exact (d.fst.2 hfst).elim
        · rw [h1, pow_one] at hdiv
          have hfst : d.fst.1 = e'.snd := by
            change (dartInclCompl v₂ d).fst = e'.snd; rw [hdiv, M.facePerm_fst]
          rw [hfst]
          change G.Adj d_prev.fst e'.snd
          rw [← he'_fst]; exact e'.adj
        · rw [h2_] at hdiv
          have hsnd : d.snd.1 = v₂ := by
            change (dartInclCompl v₂ d).snd = v₂
            rw [hdiv, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_e', he'_fst]
          exact (d.snd.2 hsnd).elim
    · rintro (⟨d₀, hsf₀, hfst₀⟩ | hadj)
      · by_cases hsnd_v₂ : d₀.snd = v₂
        · have hadj' : G.Adj v₂ u.1 := by
            have h := d₀.adj.symm
            rwa [hsnd_v₂, hfst₀] at h
          let e' : G.Dart := ⟨(v₂, u.1), hadj'⟩
          have hdisj' := M.facePerm_disjoint_of_fst_eq h2 (e := e') rfl
          let d := dartLiftCompl v₂ (M.facePerm e') hdisj'.1 hdisj'.2
          refine ⟨d, ?_, ?_⟩
          · refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', rfl, ?_⟩
            change M.SameFace (M.facePerm e') e'
            exact M.sameFace_symm ⟨1, by simp⟩
          · apply Subtype.ext
            change (M.facePerm e').fst = u.1
            rw [M.facePerm_fst]
        · let d := dartLiftCompl v₂ d₀ (hfst₀.symm ▸ u.2) hsnd_v₂
          refine ⟨d, ?_, Subtype.ext hfst₀⟩
          refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨d_prev, rfl, ?_⟩
          change M.SameFace d₀ d_prev
          exact hsf₀.symm.trans hsf_prev
      · let e' : G.Dart := ⟨(v₂, u.1), hadj⟩
        have hdisj' := M.facePerm_disjoint_of_fst_eq h2 (e := e') rfl
        let d := dartLiftCompl v₂ (M.facePerm e') hdisj'.1 hdisj'.2
        refine ⟨d, ?_, ?_⟩
        · refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', rfl, ?_⟩
          change M.SameFace (M.facePerm e') e'
          exact M.sameFace_symm ⟨1, by simp⟩
        · apply Subtype.ext
          change (M.facePerm e').fst = u.1
          rw [M.facePerm_fst]
  · intro d hnot
    have hnonV : ∀ e' : G.Dart, M.SameFace (dartInclCompl v₂ d) e' → e'.fst ≠ v₂ := by
      intro e' hsf he'
      exact hnot
        ((M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', he', hsf⟩).symm
    have hnot_out : ¬ M.SameFace (dartInclCompl v₂ d) d_out := fun hsf ↦
      hnonV d_prev (hsf.trans hsf_prev) rfl
    apply dartInclCompl_injective v₂
    rw [M.deleteVertex_pow_facePerm_of_not_incident h2 hnonV 3]
    exact htri (dartInclCompl v₂ d) hnot_out

end ThomassenHelpers

end SimpleGraph
