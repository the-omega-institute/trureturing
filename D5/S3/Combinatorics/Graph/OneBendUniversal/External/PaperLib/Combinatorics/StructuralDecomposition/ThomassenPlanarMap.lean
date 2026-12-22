/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMapCore
public import Mathlib.Combinatorics.SimpleGraph.Dart

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Dart.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The darts with tail `u` are the neighbours of `u`: a dart is sent to its head. -/
def dartFstEquivNeighborSet (u : V) :
    {d : G.Dart // d.fst = u} ≃ G.neighborSet u where
  toFun d := ⟨d.1.snd, (G.mem_neighborSet _ _).2 (Eq.mp (congrArg (G.Adj · d.1.snd) d.2) d.1.adj)⟩
  invFun w := ⟨G.dartOfNeighborSet u w, rfl⟩
  left_inv d := by
    obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := d
    rfl
  right_inv _ := rfl

end SimpleGraph
end


@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

section VertexDeletion

variable {V : Type*}

/-- Canonical inclusion of darts of `G.induce ({v}ᶜ : Set V)` into `G.Dart`. -/
def dartInclCompl {G : SimpleGraph V} (v : V) (d : (G.induce ({v}ᶜ : Set V)).Dart) : G.Dart :=
  ⟨(d.fst.1, d.snd.1), d.adj⟩

theorem dartInclCompl_injective {G : SimpleGraph V} (v : V) :
    Function.Injective (dartInclCompl (G := G) v) := by
  intro d₁ d₂ h
  apply Dart.ext
  exact Prod.ext (Subtype.ext (congrArg (fun d : G.Dart ↦ d.fst) h))
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h))

/-- Lift a dart of `G` disjoint from `v` to a dart of `G.induce ({v}ᶜ : Set V)`. -/
def dartLiftCompl {G : SimpleGraph V} (v : V) (d : G.Dart) (h1 : d.fst ≠ v) (h2 : d.snd ≠ v) :
    (G.induce ({v}ᶜ : Set V)).Dart :=
  ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩

@[simp]
theorem dartInclCompl_dartLiftCompl {G : SimpleGraph V} (v : V) (d : G.Dart)
    (h1 : d.fst ≠ v) (h2 : d.snd ≠ v) :
    dartInclCompl v (dartLiftCompl v d h1 h2) = d := by
  cases d with | mk p h => cases p; rfl

@[simp]
theorem dartLiftCompl_dartInclCompl {G : SimpleGraph V} (v : V)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    dartLiftCompl v (dartInclCompl v d) d.fst.2 d.snd.2 = d := by
  cases d with | mk p h => cases p; rfl

theorem rot_rot_snd_ne_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : G.Dart} (hd : d.snd ≠ v) (hrot : (M.rot d).snd = v) : (M.rot (M.rot d)).snd ≠ v := by
  intro h2
  have heq : M.rot (M.rot d) = M.rot d := by
    apply Dart.ext; exact Prod.ext (M.rot_fst (M.rot d)) (h2.trans hrot.symm)
  exact hd ((congrArg (fun x : G.Dart ↦ x.snd) (M.rot.injective heq).symm).trans hrot)

theorem rot_inv_rot_inv_snd_ne_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : G.Dart} (hd : d.snd ≠ v) (hrot : (M.rot⁻¹ d).snd = v) :
    (M.rot⁻¹ (M.rot⁻¹ d)).snd ≠ v := by
  intro h2
  have hfst_inv : ∀ e : G.Dart, (M.rot⁻¹ e).fst = e.fst := fun e ↦ by
    simpa using (M.rot_fst (M.rot⁻¹ e)).symm
  have heq : M.rot⁻¹ (M.rot⁻¹ d) = M.rot⁻¹ d := by
    apply Dart.ext; exact Prod.ext (hfst_inv (M.rot⁻¹ d)) (h2.trans hrot.symm)
  exact hd ((congrArg (fun x : G.Dart ↦ x.snd) (M.rot⁻¹.injective heq).symm).trans hrot)

/-- The vertex-deleted rotation permutation on `(G.induce ({v}ᶜ : Set V)).Dart`, skipping darts
pointing to `v`. -/
noncomputable def deleteVertexRot {G : SimpleGraph V} (M : PlanarMap G) (v : V) :
    Perm (G.induce ({v}ᶜ : Set V)).Dart := by
  classical
  have hfst_inv : ∀ e : G.Dart, (M.rot⁻¹ e).fst = e.fst := fun e ↦ by
    simpa using (M.rot_fst (M.rot⁻¹ e)).symm
  refine
    { toFun := fun d ↦
        let e := dartInclCompl v d
        if h : (M.rot e).snd = v then
          dartLiftCompl v (M.rot (M.rot e))
            (by rw [M.rot_fst, M.rot_fst]; exact d.fst.2)
            (rot_rot_snd_ne_of_snd_eq M d.snd.2 h)
        else dartLiftCompl v (M.rot e) (by rw [M.rot_fst]; exact d.fst.2) h
      invFun := fun d ↦
        let e := dartInclCompl v d
        if h : (M.rot⁻¹ e).snd = v then
          dartLiftCompl v (M.rot⁻¹ (M.rot⁻¹ e))
            (by rw [hfst_inv, hfst_inv]; exact d.fst.2)
            (rot_inv_rot_inv_snd_ne_of_snd_eq M d.snd.2 h)
        else dartLiftCompl v (M.rot⁻¹ e) (by rw [hfst_inv]; exact d.fst.2) h
      left_inv := fun d ↦ by
        apply dartInclCompl_injective v; dsimp only
        split_ifs with h1 h2 h2
        · simp
        · simp only [dartInclCompl_dartLiftCompl, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply] at h2
          exact (h2 h1).elim
        · simp only [dartInclCompl_dartLiftCompl, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply] at h2
          exact (d.snd.2 h2).elim
        · simp
      right_inv := fun d ↦ by
        apply dartInclCompl_injective v; dsimp only
        split_ifs with h1 h2 h2
        · simp
        · simp only [Equiv.Perm.coe_inv, dartInclCompl_dartLiftCompl,
            Equiv.apply_symm_apply] at h2
          exact (h2 h1).elim
        · simp only [Equiv.Perm.coe_inv, dartInclCompl_dartLiftCompl,
            Equiv.apply_symm_apply] at h2
          exact (d.snd.2 h2).elim
        · simp }

theorem dartInclCompl_deleteVertexRot_of_snd_ne {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.rot (dartInclCompl v d)).snd ≠ v) :
    dartInclCompl v (deleteVertexRot M v d) = M.rot (dartInclCompl v d) := by
  classical
  change dartInclCompl v (dite ((M.rot (dartInclCompl v d)).snd = v) _ _) = _
  simp [h]

theorem dartInclCompl_deleteVertexRot_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.rot (dartInclCompl v d)).snd = v) :
    dartInclCompl v (deleteVertexRot M v d) = M.rot (M.rot (dartInclCompl v d)) := by
  classical
  change dartInclCompl v (dite ((M.rot (dartInclCompl v d)).snd = v) _ _) = _
  simp [h]

theorem deleteVertexRot_fst {G : SimpleGraph V} (M : PlanarMap G) (v : V)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) : (deleteVertexRot M v d).fst = d.fst := by
  apply Subtype.ext
  change (dartInclCompl v (deleteVertexRot M v d)).fst = d.fst.1
  by_cases h : (M.rot (dartInclCompl v d)).snd = v
  · rw [dartInclCompl_deleteVertexRot_of_snd_eq M h, M.rot_fst, M.rot_fst]; rfl
  · rw [dartInclCompl_deleteVertexRot_of_snd_ne M h, M.rot_fst]; rfl

theorem deleteVertexRot_sameCycle_of_fst_eq [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (v : V) (d₁ d₂ : (G.induce ({v}ᶜ : Set V)).Dart) (hfst : d₁.fst = d₂.fst) :
    (deleteVertexRot M v).SameCycle d₁ d₂ := by
  let _ : Finite G.Dart := G.oneBendFiniteDart
  classical
  obtain ⟨n, hn⟩ :=
    (M.sameCycle_of_fst_eq (dartInclCompl v d₁) (dartInclCompl v d₂)
      (congrArg Subtype.val hfst)).exists_nat_pow_eq
  suffices h : ∀ (m : ℕ) (a b : (G.induce ({v}ᶜ : Set V)).Dart),
      (M.rot ^ m) (dartInclCompl v a) = dartInclCompl v b →
      (deleteVertexRot M v).SameCycle a b from h n d₁ d₂ hn
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hm
    rcases m with _ | m
    · simp only [pow_zero, Perm.one_apply] at hm
      exact dartInclCompl_injective v hm ▸ SameCycle.refl _ a
    · by_cases hsnd : (M.rot (dartInclCompl v a)).snd = v
      · rcases m with _ | m
        · simp only [pow_succ, pow_zero, one_mul] at hm
          exact (b.snd.2 (by change (dartInclCompl v b).snd = v; rw [← hm]; exact hsnd)).elim
        · have hstep : (M.rot ^ m) (dartInclCompl v (deleteVertexRot M v a)) =
              dartInclCompl v b := by
            rw [dartInclCompl_deleteVertexRot_of_snd_eq M hsnd]
            simpa [pow_succ, Perm.mul_apply] using hm
          exact (SameCycle.symm ⟨-1, by simp⟩).trans
            (ih m (by omega) (deleteVertexRot M v a) b hstep)
      · have hstep : (M.rot ^ m) (dartInclCompl v (deleteVertexRot M v a)) =
            dartInclCompl v b := by
          rw [dartInclCompl_deleteVertexRot_of_snd_ne M hsnd]
          simpa [pow_succ, Perm.mul_apply] using hm
        exact (SameCycle.symm ⟨-1, by simp⟩).trans
          (ih m (by omega) (deleteVertexRot M v a) b hstep)

/-- The dart immediately following any dart leaving `v` in `M.facePerm` avoids `v` at both ends. -/
theorem PlanarMap.facePerm_disjoint_of_fst_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v) :
    (M.facePerm e).fst ≠ v ∧ (M.facePerm e).snd ≠ v := by
  let _ := Fintype.ofFinite V
  classical
  refine ⟨by rw [M.facePerm_fst]; exact fun h ↦ e.adj.ne (he.trans h.symm), fun hsnd ↦ ?_⟩
  have hfst2 : (M.facePerm (M.facePerm e)).fst = e.fst := by rw [M.facePerm_fst, hsnd, he]
  have hsc2 : M.SameFace (M.facePerm (M.facePerm e)) e :=
    M.sameFace_symm ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
  have heq : M.facePerm (M.facePerm e) = e := M.eq_of_sameFace_of_fst_eq hG hsc2 hfst2
  have hfe : M.facePerm e = M.facePerm⁻¹ e := by
    apply M.facePerm.injective; rw [heq]; simp
  have hrot_inv_eq : M.rot⁻¹ e = e := by
    apply Dart.ext
    refine Prod.ext (by simpa using (M.rot_fst (M.rot⁻¹ e)).symm) ?_
    calc
      (M.rot⁻¹ e).snd = (M.facePerm⁻¹ e).fst := rfl
      _ = (M.facePerm e).fst := by rw [← hfe]
      _ = e.snd := M.facePerm_fst e
  have hrot_fix : M.rot e = e := by simpa using congrArg M.rot hrot_inv_eq.symm
  have hdeg : 2 ≤ G.degree v := hG.two_le_degree_of_two v
  have hcard : 2 ≤ Fintype.card {d : G.Dart // d.fst = v} := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet v), card_neighborSet_eq_degree]; exact hdeg
  obtain ⟨⟨e', he'⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {d : G.Dart // d.fst = v})
      ⟨e, he⟩
  exact hne
    (Subtype.ext ((M.sameCycle_of_fst_eq e e' (he.trans he'.symm)).eq_of_left hrot_fix).symm)

private theorem deleteVertexFace_seg_to_first [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) (hde : M.SameFace (dartInclCompl v d) e) :
    let φH := deleteVertexRot M v * (G.induce ({v}ᶜ : Set V)).dartSymmPerm
    let hd := M.facePerm_disjoint_of_fst_eq hG he
    φH.SameCycle (dartLiftCompl v (M.facePerm e) hd.1 hd.2) d := by
  let _ : Finite G.Dart := G.oneBendFiniteDart
  classical
  intro φH hd
  let fa := dartLiftCompl v (M.facePerm e) hd.1 hd.2
  have hφH_ne : ∀ x : (G.induce ({v}ᶜ : Set V)).Dart,
      (M.facePerm (dartInclCompl v x)).snd ≠ v →
      dartInclCompl v (φH x) = M.facePerm (dartInclCompl v x) := fun x hx ↦
    dartInclCompl_deleteVertexRot_of_snd_ne M (d := x.symm) hx
  have hsc0 : M.SameFace (M.facePerm e) (dartInclCompl v d) :=
    (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hde.symm
  obtain ⟨n, hn⟩ := hsc0.exists_nat_pow_eq
  have hex : ∃ m : ℕ, (M.facePerm ^ m) (M.facePerm e) = dartInclCompl v d := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : (M.facePerm ^ m) (M.facePerm e) = dartInclCompl v d := Nat.find_spec hex
  have hwalk : ∀ j ≤ m, (M.facePerm ^ j) (M.facePerm e) = dartInclCompl v ((φH ^ j) fa) := by
    intro j hj
    induction j with
    | zero => simp [fa]
    | succ j ih =>
      have hprev := ih (by omega)
      rw [pow_succ', pow_succ', Perm.mul_apply M.facePerm, Perm.mul_apply φH, hprev]
      have hsnd : (M.facePerm (dartInclCompl v ((φH ^ j) fa))).snd ≠ v := by
        intro hs
        have hfst2 : (M.facePerm (M.facePerm ((M.facePerm ^ j) (M.facePerm e)))).fst = e.fst := by
          rw [M.facePerm_fst, hprev, hs, he]
        have hsc2 : M.SameFace (M.facePerm (M.facePerm ((M.facePerm ^ j) (M.facePerm e)))) e := by
          refine M.sameFace_symm ⟨((j + 3 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, show j + 3 = (j + 2) + 1 by omega, pow_succ, Perm.mul_apply,
            pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
        have heq_e := M.eq_of_sameFace_of_fst_eq hG hsc2 hfst2
        have hne1 : j + 1 ≠ m := fun h1 ↦ d.snd.2 <| by
          have h2 : (M.facePerm ^ m) (M.facePerm e) =
              M.facePerm (dartInclCompl v ((φH ^ j) fa)) := by
            rw [← h1, pow_succ', Perm.mul_apply, hprev]
          rw [hm] at h2; change (dartInclCompl v d).snd = v; rw [h2]; exact hs
        have hne2 : j + 2 ≠ m := fun h1 ↦ d.fst.2 <| by
          have h2 : (M.facePerm ^ m) (M.facePerm e) = e := by
            rw [← h1, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]; exact heq_e
          rw [hm] at h2; change (dartInclCompl v d).fst = v; rw [h2]; exact he
        have hback : (M.facePerm ^ (j + 3)) (M.facePerm e) = M.facePerm e := by
          rw [show j + 3 = (j + 2) + 1 by omega, pow_succ', Perm.mul_apply]
          have h2 : (M.facePerm ^ (j + 2)) (M.facePerm e) = e := by
            simpa [pow_succ', Perm.mul_apply] using heq_e
          rw [h2]
        have hsmall : (M.facePerm ^ (m - (j + 3))) (M.facePerm e) = dartInclCompl v d := by
          calc
            (M.facePerm ^ (m - (j + 3))) (M.facePerm e)
                = (M.facePerm ^ (m - (j + 3))) ((M.facePerm ^ (j + 3)) (M.facePerm e)) := by
                  rw [hback]
            _ = (M.facePerm ^ ((m - (j + 3)) + (j + 3))) (M.facePerm e) := by
                  rw [pow_add M.facePerm (m - (j + 3)) (j + 3), Perm.mul_apply]
            _ = dartInclCompl v d := by rw [Nat.sub_add_cancel (by omega), hm]
        exact Nat.find_min hex (by omega) hsmall
      rw [hφH_ne _ hsnd]
  have hfin := hwalk m le_rfl; rw [hm] at hfin
  exact ⟨(m : ℤ), by rw [zpow_natCast]; exact (dartInclCompl_injective v hfin).symm⟩

private theorem deleteVertexFace_first_all [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e₁ e₂ : G.Dart}
    (he₁ : e₁.fst = v) (he₂ : e₂.fst = v) :
    let φH := deleteVertexRot M v * (G.induce ({v}ᶜ : Set V)).dartSymmPerm
    let h1 := M.facePerm_disjoint_of_fst_eq hG he₁
    let h2 := M.facePerm_disjoint_of_fst_eq hG he₂
    φH.SameCycle (dartLiftCompl v (M.facePerm e₁) h1.1 h1.2)
      (dartLiftCompl v (M.facePerm e₂) h2.1 h2.2) := by
  let _ : Finite G.Dart := G.oneBendFiniteDart
  classical
  intro φH h1 h2
  have hstep : ∀ (a : G.Dart) (ha : a.fst = v),
      let ha' : (M.rot⁻¹ a).fst = v := by simpa [ha] using (M.rot_fst (M.rot⁻¹ a)).symm
      let ha1 := M.facePerm_disjoint_of_fst_eq hG ha
      let ha2 := M.facePerm_disjoint_of_fst_eq hG ha'
      φH.SameCycle (dartLiftCompl v (M.facePerm a) ha1.1 ha1.2)
        (dartLiftCompl v (M.facePerm (M.rot⁻¹ a)) ha2.1 ha2.2) := by
    intro a ha ha' ha1 ha2
    let pred1 : G.Dart := M.facePerm⁻¹ a
    have hpred1_eq : pred1 = (M.rot⁻¹ a).symm := rfl
    have hpred1_snd : pred1.snd = v := ha'
    let dlastG : G.Dart := M.facePerm⁻¹ pred1
    have hdlast : dlastG.fst ≠ v ∧ dlastG.snd ≠ v := by
      refine ⟨fun hf ↦ ?_, ?_⟩
      · have hsc : M.SameFace dlastG a :=
          ⟨2, by
            rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply]
            simp [dlastG, pred1]⟩
        have heq := M.eq_of_sameFace_of_fst_eq hG hsc (hf.trans ha.symm)
        have hfe : M.facePerm a = pred1 := by simpa [dlastG] using (congrArg M.facePerm heq).symm
        exact ha1.2 ((congrArg (fun d : G.Dart ↦ d.snd) hfe).trans hpred1_snd)
      · rw [← M.facePerm_fst dlastG, show M.facePerm dlastG = pred1 by simp [dlastG], hpred1_eq]
        exact fun h ↦ (M.rot⁻¹ a).adj.ne (ha'.trans h.symm)
    let dlast := dartLiftCompl v dlastG hdlast.1 hdlast.2
    have hc1 := deleteVertexFace_seg_to_first hG M ha dlast (by
      rw [dartInclCompl_dartLiftCompl]
      exact ⟨2, by
        rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply]
        simp [dlastG, pred1]⟩)
    have hnext : φH dlast = dartLiftCompl v (M.facePerm (M.rot⁻¹ a)) ha2.1 ha2.2 := by
      apply dartInclCompl_injective v
      have hfp : M.facePerm (dartInclCompl v dlast) = pred1 := by
        rw [dartInclCompl_dartLiftCompl]; simp [dlastG]
      have hφH_eq : dartInclCompl v (φH dlast) =
          M.facePerm (M.facePerm (dartInclCompl v dlast)).symm :=
        dartInclCompl_deleteVertexRot_of_snd_eq M (d := dlast.symm)
          (by change (M.facePerm (dartInclCompl v dlast)).snd = v; rw [hfp, hpred1_snd])
      rw [hφH_eq, hfp, hpred1_eq, Dart.symm_symm, dartInclCompl_dartLiftCompl]
    exact hc1.trans ⟨1, by rw [zpow_one]; exact hnext⟩
  obtain ⟨n, hn⟩ := (sameCycle_inv.mpr
    (M.sameCycle_of_fst_eq e₁ e₂ (he₁.trans he₂.symm))).exists_nat_pow_eq
  suffices h : ∀ (m : ℕ) (a b : G.Dart) (ha : a.fst = v) (hb : b.fst = v),
      (M.rot⁻¹ ^ m) a = b →
      let ha1 := M.facePerm_disjoint_of_fst_eq hG ha
      let hb1 := M.facePerm_disjoint_of_fst_eq hG hb
      φH.SameCycle (dartLiftCompl v (M.facePerm a) ha1.1 ha1.2)
        (dartLiftCompl v (M.facePerm b) hb1.1 hb1.2) from h n e₁ e₂ he₁ he₂ hn
  intro m
  induction m with
  | zero => intro a b ha hb hab; have heq : a = b := by simpa using hab
            subst heq; exact SameCycle.refl _ _
  | succ m ih =>
    intro a b ha hb hab
    have ha' : (M.rot⁻¹ a).fst = v := by simpa [ha] using (M.rot_fst (M.rot⁻¹ a)).symm
    exact (hstep a ha).trans
      (ih (M.rot⁻¹ a) b ha' hb (by simpa [pow_succ, Perm.mul_apply] using hab))

/-- The vertex-deleted rotation system on `G - v` satisfies Euler's identity. -/
theorem PlanarMap.deleteVertex_euler_eq_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) (v : V) :
    (TauCeti.orbitCount (deleteVertexRot M v) : ℤ) +
      TauCeti.orbitCount (G.induce ({v}ᶜ : Set V)).dartSymmPerm +
      TauCeti.orbitCount ((G.induce ({v}ᶜ : Set V)).dartSymmPerm * deleteVertexRot M v) =
      (Nat.card (G.induce ({v}ᶜ : Set V)).Dart : ℤ) + 2 := by
  let _ := Fintype.ofFinite V
  let H := G.induce ({v}ᶜ : Set V)
  let _ : Finite G.Dart := G.oneBendFiniteDart
  let _ : Finite H.Dart := H.oneBendFiniteDart
  let _ := Fintype.ofFinite G.Dart
  let _ := Fintype.ofFinite H.Dart
  classical
  let ρH : Perm H.Dart := deleteVertexRot M v
  let αH : Perm H.Dart := H.dartSymmPerm
  let φH : Perm H.Dart := ρH * αH
  have hfst_H : ∀ d : H.Dart, (ρH d).fst = d.fst := deleteVertexRot_fst M v
  have hsame_H : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρH.SameCycle d₁ d₂ :=
    deleteVertexRot_sameCycle_of_fst_eq M v
  have hφH_ne : ∀ d : H.Dart, (M.facePerm (dartInclCompl v d)).snd ≠ v →
      dartInclCompl v (φH d) = M.facePerm (dartInclCompl v d) := fun d h ↦
    dartInclCompl_deleteVertexRot_of_snd_ne M (d := d.symm) h
  let Ev := {e : G.Dart // e.fst = v}
  have hdeg_v : 2 ≤ Fintype.card Ev := by
    have h2 := hG.two_le_degree_of_two v
    have hcard : Fintype.card Ev = G.degree v := by
      rw [← card_neighborSet_eq_degree, Fintype.card_congr (G.dartFstEquivNeighborSet v)]
    omega
  let firstDart : Ev → H.Dart := fun e ↦
    let hd := M.facePerm_disjoint_of_fst_eq hG e.2
    dartLiftCompl v (M.facePerm e.1) hd.1 hd.2
  let NonV : G.Dart → Prop := fun d ↦ ∀ e : G.Dart, M.SameFace d e → e.fst ≠ v
  have hNonV_iff : ∀ d₁ d₂ : G.Dart, M.SameFace d₁ d₂ → (NonV d₁ ↔ NonV d₂) := fun d₁ d₂ h ↦
    ⟨fun h1 e he ↦ h1 e (h.trans he), fun h2 e he ↦ h2 e (h.symm.trans he)⟩
  have hNonV_disj : ∀ d : G.Dart, NonV d → d.fst ≠ v ∧ d.snd ≠ v := fun d hd ↦
    ⟨hd d (M.sameFace_refl d), by
      rw [← M.facePerm_fst d]; exact hd (M.facePerm d) ⟨1, by simp⟩⟩
  have hφH_pow_nonV : ∀ (n : ℕ) (d : H.Dart), NonV (dartInclCompl v d) →
      dartInclCompl v ((φH ^ n) d) = (M.facePerm ^ n) (dartInclCompl v d) := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ', pow_succ', Perm.mul_apply φH, Perm.mul_apply M.facePerm]
      have hdn : NonV (dartInclCompl v ((φH ^ n) d)) := by
        rw [ih d hd]; exact (hNonV_iff _ _ ⟨(n : ℤ), by simp⟩).mp hd
      have hsnd : (M.facePerm (dartInclCompl v ((φH ^ n) d))).snd ≠ v :=
        (hNonV_disj _ ((hNonV_iff _ _ ⟨1, by simp⟩).mp hdn)).2
      rw [hφH_ne _ hsnd, ih d hd]
  have hSameCycle_nonV : ∀ d₁ d₂ : H.Dart, NonV (dartInclCompl v d₁) →
      (φH.SameCycle d₁ d₂ ↔ M.SameFace (dartInclCompl v d₁) (dartInclCompl v d₂)) := by
    intro d₁ d₂ hd₁
    constructor
    · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      exact ⟨(n : ℤ), by simpa [← hφH_pow_nonV n d₁ hd₁] using congrArg (dartInclCompl v) hn⟩
    · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      exact ⟨(n : ℤ), dartInclCompl_injective v (by simpa [hφH_pow_nonV n d₁ hd₁] using hn)⟩
  obtain ⟨⟨e₀_raw, he₀_raw⟩⟩ : Nonempty Ev := Fintype.card_pos_iff.mp (by omega)
  let e₀ : Ev := ⟨e₀_raw, he₀_raw⟩
  let ψ : Quotient (SameCycle.setoid φH) ⊕ {e : Ev // e ≠ e₀} →
      Quotient (SameCycle.setoid M.facePerm) :=
    Sum.elim
      (Quotient.lift
        (fun d : H.Dart ↦
          if NonV (dartInclCompl v d) then Quotient.mk _ (dartInclCompl v d)
          else Quotient.mk _ e₀.1)
        fun d₁ d₂ hsc ↦ by
          by_cases h1 : NonV (dartInclCompl v d₁)
          · have hface := (hSameCycle_nonV d₁ d₂ h1).mp hsc
            have h2 : NonV (dartInclCompl v d₂) := (hNonV_iff _ _ hface).mp h1
            simp only [h1, h2, ↓reduceIte]; exact Quotient.sound hface
          · have h2 : ¬ NonV (dartInclCompl v d₂) := fun h2' ↦
              h1 ((hNonV_iff _ _ ((hSameCycle_nonV d₂ d₁ h2').mp hsc.symm)).mp h2')
            simp only [h1, h2, ↓reduceIte])
      (fun e ↦ Quotient.mk _ e.1.1)
  have hψ_inj : Function.Injective ψ := by
    rintro (q₁ | ⟨e₁, he₁⟩) (q₂ | ⟨e₂, he₂⟩) h
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      dsimp only [ψ, Sum.elim_inl, Quotient.lift_mk] at h
      by_cases h1 : NonV (dartInclCompl v d₁) <;> by_cases h2 : NonV (dartInclCompl v d₂)
      · simp only [h1, h2, ↓reduceIte] at h
        exact congrArg Sum.inl (Quotient.sound ((hSameCycle_nonV d₁ d₂ h1).mpr (Quotient.exact h)))
      · simp only [h1, h2, ↓reduceIte] at h; exact (h1 e₀.1 (Quotient.exact h) e₀.2).elim
      · simp only [h1, h2, ↓reduceIte] at h; exact (h2 e₀.1 (Quotient.exact h).symm e₀.2).elim
      · simp only [h1, h2, ↓reduceIte] at h; dsimp only [NonV] at h1 h2; push Not at h1 h2
        obtain ⟨a₁, ha₁, ha₁v⟩ := h1; obtain ⟨a₂, ha₂, ha₂v⟩ := h2
        exact congrArg Sum.inl (Quotient.sound
          ((deleteVertexFace_seg_to_first hG M ha₁v d₁ ha₁).symm.trans
            ((deleteVertexFace_first_all hG M ha₁v ha₂v).trans
              (deleteVertexFace_seg_to_first hG M ha₂v d₂ ha₂))))
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      dsimp only [ψ, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk] at h
      by_cases h1 : NonV (dartInclCompl v d₁)
      · simp only [h1, ↓reduceIte] at h; exact (h1 e₂.1 (Quotient.exact h) e₂.2).elim
      · simp only [h1, ↓reduceIte] at h
        have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h) (e₀.2.trans e₂.2.symm)
        exact (he₂ (Subtype.ext heq.symm)).elim
    · induction q₂ using Quotient.inductionOn with | _ d₂ =>
      dsimp only [ψ, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk] at h
      by_cases h2 : NonV (dartInclCompl v d₂)
      · simp only [h2, ↓reduceIte] at h; exact (h2 e₁.1 (Quotient.exact h).symm e₁.2).elim
      · simp only [h2, ↓reduceIte] at h
        have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h) (e₁.2.trans e₀.2.symm)
        exact (he₁ (Subtype.ext heq)).elim
    · dsimp only [ψ, Sum.elim_inr] at h
      have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h) (e₁.2.trans e₂.2.symm)
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
  have hψ_surj : Function.Surjective ψ := by
    intro q
    induction q using Quotient.inductionOn with | _ d =>
    by_cases h : NonV d
    · let hd := hNonV_disj d h
      exact ⟨Sum.inl (Quotient.mk _ (dartLiftCompl v d hd.1 hd.2)), by simp [ψ, h]⟩
    · dsimp only [NonV] at h; push Not at h; obtain ⟨e, hde, hev⟩ := h
      by_cases he0 : (⟨e, hev⟩ : Ev) = e₀
      · refine ⟨Sum.inl (Quotient.mk _ (firstDart e₀)), ?_⟩
        have hnot : ¬ NonV (dartInclCompl v (firstDart e₀)) := fun hnv ↦
          hnv e₀.1 (M.sameFace_symm ⟨1, by simp [firstDart]⟩) e₀.2
        simp only [ψ, Sum.elim_inl, Quotient.lift_mk, hnot, ↓reduceIte]
        exact Quotient.sound (he0 ▸ hde.symm)
      · exact ⟨Sum.inr ⟨⟨e, hev⟩, he0⟩, Quotient.sound hde.symm⟩
  have hEv_sub : Fintype.card {e : Ev // e ≠ e₀} + 1 = Fintype.card Ev := by
    have hsum : Fintype.card {e : Ev // e = e₀} + Fintype.card {e : Ev // e ≠ e₀} =
        Fintype.card Ev := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· = e₀))
    have h1 : Fintype.card {e : Ev // e = e₀} = 1 := Fintype.card_unique
    omega
  have hF_count : TauCeti.orbitCount φH + (Fintype.card Ev - 1) =
      TauCeti.orbitCount M.facePerm := by
    have hcard := Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
    rw [Nat.card_sum, ← TauCeti.orbitCount_def, ← TauCeti.orbitCount_def,
      Nat.card_eq_fintype_card] at hcard
    omega
  have hV_G : TauCeti.orbitCount M.rot = Fintype.card V :=
    M.orbitCount_rot_eq_card fun w ↦ by
      have hdeg := hG.two_le_degree_of_two w
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree w]; omega)
      exact ⟨u, (mem_neighborFinset G w u).mp hu⟩
  have hV_H : TauCeti.orbitCount ρH = Fintype.card ({v}ᶜ : Set V) := by
    have hfst_zpow : ∀ (k : ℤ) (d : H.Dart), ((ρH ^ k) d).fst = d.fst := fun k ↦
      Int.induction_on k (fun d ↦ by simp)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hfst_H])
        (fun n ih d ↦ by rw [zpow_sub_one, Perm.mul_apply, ih]
                         simpa using (hfst_H (ρH⁻¹ d)).symm)
    let φV : Quotient (SameCycle.setoid ρH) → ({v}ᶜ : Set V) :=
      Quotient.lift (fun d : H.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsame_H d₁ d₂ h)
    have hsurj : Function.Surjective φV := fun ⟨w, hw⟩ ↦ by
      obtain ⟨u, huv, hwu⟩ := hG.exists_adj_compl_of_two v w
      exact ⟨Quotient.mk _ ⟨(⟨w, hw⟩, ⟨u, huv⟩), hwu⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card]
  have hV_card : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    have hsum : Fintype.card ({v} : Set V) + Fintype.card ({v}ᶜ : Set V) = Fintype.card V := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ ({v} : Set V)))
    have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
    omega
  have hD_card : Fintype.card G.Dart = Fintype.card H.Dart + 2 * Fintype.card Ev := by
    let θ : H.Dart ⊕ (Ev ⊕ Ev) → G.Dart :=
      Sum.elim (dartInclCompl v) (Sum.elim (fun e ↦ e.1) (fun e ↦ e.1.symm))
    have hinj : Function.Injective θ := by
      rintro (d₁ | (e₁ | e₁)) (d₂ | (e₂ | e₂)) h
      · exact congrArg Sum.inl (dartInclCompl_injective v h)
      · exact (d₁.fst.2 ((congrArg (fun d : G.Dart ↦ d.fst) h).trans e₂.2)).elim
      · exact (d₁.snd.2 ((congrArg (fun d : G.Dart ↦ d.snd) h).trans e₂.2)).elim
      · exact (d₂.fst.2 ((congrArg (fun d : G.Dart ↦ d.fst) h.symm).trans e₁.2)).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
      · exact (e₁.1.adj.ne
          (e₁.2.trans ((congrArg (fun d : G.Dart ↦ d.snd) h).trans e₂.2).symm)).elim
      · exact (d₂.snd.2 ((congrArg (fun d : G.Dart ↦ d.snd) h.symm).trans e₁.2)).elim
      · exact (e₂.1.adj.ne
          (e₂.2.trans ((congrArg (fun d : G.Dart ↦ d.snd) h.symm).trans e₁.2).symm)).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (by simpa [θ] using congrArg Dart.symm h))
    have hsurj : Function.Surjective θ := by
      intro d
      by_cases h1 : d.fst = v
      · exact ⟨Sum.inr (Sum.inl ⟨d, h1⟩), rfl⟩
      · by_cases h2 : d.snd = v
        · exact ⟨Sum.inr (Sum.inr ⟨d.symm, h2⟩), Dart.symm_symm d⟩
        · exact ⟨Sum.inl (dartLiftCompl v d h1 h2), dartInclCompl_dartLiftCompl v d h1 h2⟩
    have hc := Fintype.card_congr (Equiv.ofBijective θ ⟨hinj, hsurj⟩)
    rw [Fintype.card_sum, Fintype.card_sum, ← two_mul] at hc; exact hc.symm
  have hE_G : 2 * TauCeti.orbitCount G.dartSymmPerm = Fintype.card G.Dart := by
    simpa [Nat.card_eq_fintype_card] using (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hE_H : 2 * TauCeti.orbitCount αH = Fintype.card H.Dart := by
    simpa [Nat.card_eq_fintype_card] using (H.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have h2 := M.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot, Nat.card_eq_fintype_card] at h2
  change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
    TauCeti.orbitCount M.facePerm = (Fintype.card G.Dart : ℤ) + 2 at h2
  rw [TauCeti.orbitCount_mul_comm αH ρH, Nat.card_eq_fintype_card]
  change (TauCeti.orbitCount ρH : ℤ) + TauCeti.orbitCount αH + TauCeti.orbitCount φH =
    (Fintype.card H.Dart : ℤ) + 2
  omega

/-- Deleting a vertex `v` from a `2`-vertex-connected planar map `M` produces a `PlanarMap` on
`G.induce ({v}ᶜ : Set V)`. -/
noncomputable def PlanarMap.deleteVertex [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) (v : V) :
    PlanarMap (G.induce ({v}ᶜ : Set V)) where
  rot := deleteVertexRot M v
  rot_fst := deleteVertexRot_fst M v
  sameCycle_of_fst_eq := deleteVertexRot_sameCycle_of_fst_eq M v
  euler_eq_two := M.deleteVertex_euler_eq_two hG v

theorem PlanarMap.deleteVertex_facePerm_of_snd_ne [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.facePerm (dartInclCompl v d)).snd ≠ v) :
    dartInclCompl v ((M.deleteVertex hG v).facePerm d) = M.facePerm (dartInclCompl v d) :=
  dartInclCompl_deleteVertexRot_of_snd_ne M (d := d.symm) h

theorem PlanarMap.deleteVertex_facePerm_of_snd_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.facePerm (dartInclCompl v d)).snd = v) :
    dartInclCompl v ((M.deleteVertex hG v).facePerm d) =
      M.facePerm (M.facePerm (dartInclCompl v d)).symm :=
  dartInclCompl_deleteVertexRot_of_snd_eq M (d := d.symm) h

/-- Every face of `M` not incident to `v` is preserved identically in `M.deleteVertex hG v`. -/
theorem PlanarMap.deleteVertex_pow_facePerm_of_not_incident [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart}
    (hnonV : ∀ e : G.Dart, M.SameFace (dartInclCompl v d) e → e.fst ≠ v) (n : ℕ) :
    dartInclCompl v (((M.deleteVertex hG v).facePerm ^ n) d) =
      (M.facePerm ^ n) (dartInclCompl v d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply (M.deleteVertex hG v).facePerm,
      Perm.mul_apply M.facePerm]
    have hsnd :
        (M.facePerm (dartInclCompl v (((M.deleteVertex hG v).facePerm ^ n) d))).snd ≠ v := by
      rw [ih, ← M.facePerm_fst]
      exact hnonV _ ⟨((n + 2 : ℕ) : ℤ), by
        rw [zpow_natCast, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]⟩
    rw [M.deleteVertex_facePerm_of_snd_ne hG hsnd, ih]

/-- For a dart `d` whose face in `M` is not incident to `v`, `SameFace` in `M.deleteVertex hG v`
agrees with `SameFace` in `M`. -/
theorem PlanarMap.deleteVertex_sameFace_of_not_incident [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d₁ d₂ : (G.induce ({v}ᶜ : Set V)).Dart}
    (hnonV : ∀ e : G.Dart, M.SameFace (dartInclCompl v d₁) e → e.fst ≠ v) :
    (M.deleteVertex hG v).SameFace d₁ d₂ ↔
      M.SameFace (dartInclCompl v d₁) (dartInclCompl v d₂) := by
  let _ : Finite G.Dart := G.oneBendFiniteDart
  let _ : Finite (G.induce ({v}ᶜ : Set V)).Dart := (G.induce ({v}ᶜ : Set V)).oneBendFiniteDart
  constructor
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    simpa [← M.deleteVertex_pow_facePerm_of_not_incident hG hnonV n] using
      congrArg (dartInclCompl v) hn
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), dartInclCompl_injective v ?_⟩
    simpa [M.deleteVertex_pow_facePerm_of_not_incident hG hnonV n] using hn

/-- In `M.deleteVertex hG v`, the merged boundary face containing `M.facePerm e` (for any dart `e`
leaving `v`) consists precisely of those darts of `G - v` whose original face in `M` was incident
to `v`. -/
theorem PlanarMap.deleteVertex_mem_merged_iff [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    let hdisj := M.facePerm_disjoint_of_fst_eq hG he
    (M.deleteVertex hG v).SameFace (dartLiftCompl v (M.facePerm e) hdisj.1 hdisj.2) d ↔
      ∃ e' : G.Dart, e'.fst = v ∧ M.SameFace (dartInclCompl v d) e' := by
  intro hdisj
  constructor
  · intro hsc; by_contra hnone; push Not at hnone
    have hnonV : ∀ a : G.Dart, M.SameFace (dartInclCompl v d) a → a.fst ≠ v := fun a ha hfv ↦
      hnone a hfv ha
    have hface := (M.deleteVertex_sameFace_of_not_incident hG hnonV).mp hsc.symm
    exact hnonV e (hface.trans (M.sameFace_symm ⟨1, by simp⟩)) he
  · rintro ⟨e', he', hde'⟩
    exact (deleteVertexFace_first_all hG M he he').trans
      (deleteVertexFace_seg_to_first hG M he' d hde')

end VertexDeletion

end SimpleGraph
