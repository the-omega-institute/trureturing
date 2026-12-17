/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Refine
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Refine. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Bundle
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Segment

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V]
variable {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k last : ℝ}
variable (ps : ∀ C : OffComponent s, ComponentPath s C)
variable {xs : List Attachment}

structure SpineRefinement (i : ℕ) (L : LayoutLabels (OffComponent s) (componentLength w ps) xs)
    (m : SpinalMode k last xs) where
  spine : ∀ n : ℕ, CauchyEdge k (walkEdgeLength (w := w) s n)
  pend : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C)
  left : (spine i).state 0 = m.initial
  right : (spine (s.length-1)).velocity (walkEdgeLength (w := w) s (s.length-1)) = 0
  join : ∀ n, i < n → n < s.length →
    (spine (n-1)).value (walkEdgeLength (w := w) s (n-1)) = (spine n).value 0 ∧
    (spine (n-1)).velocity (walkEdgeLength (w := w) s (n-1)) =
      (spine n).velocity 0 + RootSum ps pend (s.getVert n)
  root : ∀ C ∈ L.components, ∀ n, i < n → n < s.length → (ps C).root = s.getVert n →
    (pend C).value 0 = (spine n).value 0
  tip : ∀ C ∈ L.components, (pend C).velocity (componentLength w ps C) = 0
  spine_at : ∀ p : SpineCut last xs,
    ∃ n, i ≤ n ∧ n < s.length ∧ ∃ t ∈ Icc 0 (walkEdgeLength (w := w) s n),
      arcPrefix w s i + p.coordinate = arcPrefix w s n + t ∧
      m.valueAt (.spine p) = (spine n).value t
  pend_at : ∀ (p : ModePoint last xs) (C : OffComponent s), L.tag p = some C →
    m.valueAt p = (pend C).value p.depth

private theorem spine_value_next {g : ℝ} {ls : List ℝ} {e : CauchyEdge k g}
    {P : Pendants k ls} {m : SpinalMode k last xs} (p : SpineCut last xs) :
    (SpinalMode.cons e P m).valueAt (.spine (.next p)) = m.valueAt (.spine p) := by
  rw [SpinalMode.valueAt_spine, SpinalMode.valueAt_spine]
  rfl

include hw in
theorem refine_layout_suffix (hs : s.IsPath)
    (hroot_lt : ∀ C, componentCoordinate w ps C < walkLength w s)
    (L : LayoutLabels (OffComponent s) (componentLength w ps) xs)
    (hg : ∀ e ∈ xs, 0 < e.1) (hoc : ∀ e ∈ xs, e.2 ≠ [])
    (hN : L.components.Nodup)
    (m : SpinalMode k last xs) (hm : m.satisfies)
    (i : ℕ) (hi : i < s.length)
    (hLoc : L.located (componentCoordinate w ps) (arcPrefix w s i))
    (hrem : ∀ C, C ∈ L.components ↔ arcPrefix w s i < componentCoordinate w ps C)
    (hTot : totalLength last xs = walkLength w s - arcPrefix w s i) :
    Nonempty (SpineRefinement ps i L m) := by
  classical
  induction L generalizing i with
  | nil =>
    cases m with
    | finish e =>
      have H : arcPrefix w s s.length - arcPrefix w s i = last := by
        rw [prefix_end]
        exact hTot.symm
      let B (n : ℕ) : CauchyEdge k (walkEdgeLength (w := w) s n) :=
        if h : i ≤ n ∧ n < s.length then segmentEdge s hw e le_rfl H n h.1 h.2 else
          CauchyEdge.ofState k _ (0,0)
      let E (C : OffComponent s) : CauchyEdge k (componentLength w ps C) :=
        CauchyEdge.ofState k _ (0,0)
      have hb (n : ℕ) (h1 : i ≤ n) (h2 : n < s.length) :
          B n = segmentEdge s hw e le_rfl H n h1 h2 := by simp [B,h1,h2]
      refine ⟨⟨B,E,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · rw [hb i le_rfl hi,segmentEdge_at_start]
        rfl
      · rw [hb _ (by omega) (by omega)]
        exact (congrArg Prod.snd (segmentEdge_at_end s hw e le_rfl H hi)).trans hm
      · intro n hin hnj
        have hnone (C : OffComponent s) : (ps C).root ≠ s.getVert n := by
          intro hr
          have hc := (root_eq_iff_coord_eq hw ps hs C hnj.le).1 hr
          have he := (hrem C).2 (hc.symm ▸ prefix_strict hw s hin hnj.le)
          simp [LayoutLabels.components] at he
        rw [hb (n-1) (by omega) (by omega),hb n hin.le hnj,rootSum_empty ps E hnone,add_zero]
        have he := segmentEdge_join s hw e le_rfl H n hin hnj
        exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      · intro C hC
        simp [LayoutLabels.components] at hC
      · intro C hC
        simp [LayoutLabels.components] at hC
      · intro p
        cases p with
        | final t ht =>
          obtain ⟨n,hn,hns,u,hu,he⟩ := segment_interval_coverage s hw hi le_rfl H ht
          refine ⟨n,hn,hns,u,hu,?_,?_⟩
          · change arcPrefix w s i + t = _
            linarith
          · rw [hb n hn hns]
            exact congrArg e.value he
      · intro p C hp
        cases p with
        | spine p => simp [LayoutLabels.tag] at hp
  | @cons g cs xs L ih =>
    cases m with
    | cons e P m =>
      have hg0 : 0 < g := hg (g,cs.map (componentLength w ps)) (by simp)
      have hg' : ∀ e ∈ xs, 0 < e.1 := fun e he => hg e (by simp [he])
      have hoc' : cs ≠ [] := by simpa using hoc (g,cs.map (componentLength w ps)) (by simp)
      have hnc := List.nodup_append.mp hN
      obtain ⟨j,hij,hj,he,hgroup,hrem',hno⟩ :=
        next_attachment hw ps hs hi hg0 hoc' L hLoc hg' hrem hroot_lt
      have H : arcPrefix w s j - arcPrefix w s i = g := by linarith
      have hTot' : totalLength last xs = walkLength w s - arcPrefix w s j := by
        change g + totalLength last xs = _ at hTot
        linarith
      obtain ⟨R⟩ := ih hg' (fun e he => hoc e (by simp [he])) hnc.2.1 m hm.2.2.2 j hj
        (he ▸ hLoc.2) hrem' hTot'
      let B (n : ℕ) : CauchyEdge k (walkEdgeLength (w := w) s n) :=
        if h : i ≤ n ∧ n < j then segmentEdge s hw e hj.le H n h.1 h.2 else R.spine n
      let E := P.extend R.pend cs
      have hb (n : ℕ) (h1 : i ≤ n) (h2 : n < j) :
          B n = segmentEdge s hw e hj.le H n h1 h2 := by simp [B,h1,h2]
      have hb' (n : ℕ) (hn : j ≤ n) : B n = R.spine n := by
        simp [B,not_lt.mpr hn]
      have hE' (C : OffComponent s) (hC : C ∈ L.components) : E C = R.pend C := by
        exact P.extend_outside R.pend cs (fun hc => hnc.2.2 C hc C hC rfl)
      have hE (C : OffComponent s) (hC : C ∈ cs) :
          (E C).value 0 = e.value g ∧ (E C).velocity (componentLength w ps C) = 0 := by
        obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hC
        let J : Fin (cs.map (componentLength w ps)).length :=
          ⟨n,by simpa only [List.length_map] using hn⟩
        have Jlen : (cs.map (componentLength w ps))[J] = componentLength w ps cs[n] := by
          change (cs.map (componentLength w ps))[n]'J.isLt = _
          rw [List.getElem_map]
        have hh := P.matches_atIndex hm.2.1 J
        exact ⟨(congrArg Prod.fst (P.extend_at R.pend cs hnc.1 J 0)).trans hh.1,
          (congrArg Prod.snd (P.extend_at R.pend cs hnc.1 J (componentLength w ps cs[n]))).trans
            ((congrArg (P.atIndex J).velocity Jlen.symm).trans hh.2)⟩
      have hr (C : OffComponent s) (n : ℕ) (hn : j < n) (hl : n < s.length)
          (hc : (ps C).root = s.getVert n) : C ∈ L.components := by
        apply (hrem' C).2
        rw [(root_eq_iff_coord_eq hw ps hs C hl.le).1 hc]
        exact prefix_strict hw s hn hl.le
      refine ⟨⟨B,E,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · rw [hb i le_rfl hij,segmentEdge_at_start]
        rfl
      · rw [hb' _ (by omega)]
        exact R.right
      · intro n hin hns
        rcases lt_trichotomy n j with hn | rfl | hn
        · rw [hb (n-1) (by omega) (by omega),hb n hin.le hn,rootSum_empty ps E (hno n hin hn),add_zero]
          have eq := segmentEdge_join s hw e hj.le H n hin hn
          exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
        · rw [hb (n-1) (by omega) (by omega),hb' n le_rfl,rootSum_group ps R.pend cs hnc.1 hgroup]
          have eq := segmentEdge_at_end s hw e hns.le H hin
          refine ⟨(congrArg Prod.fst eq).trans (hm.1.symm.trans (congrArg Prod.fst R.left).symm),?_⟩
          exact (congrArg Prod.snd eq).trans (hm.2.2.1.symm.trans
            (congrArg (fun v => v + P.velocitySum) (congrArg Prod.snd R.left).symm))
        · rw [hb' (n-1) (by omega),hb' n hn.le]
          have heq : RootSum ps E (s.getVert n) = RootSum ps R.pend (s.getVert n) :=
            rootSum_congr ps (fun C hc => congrArg (fun f => f.velocity 0) (hE' C (hr C n hn hns hc)))
          rw [heq]
          exact R.join n hn hns
      · intro C hC n hin hns hc
        rcases lt_trichotomy n j with hn | rfl | hn
        · exact (hno n hin hn C hc).elim
        · rw [hb' n le_rfl]
          exact (hE C ((hgroup C).2 hc)).1.trans
            (hm.1.symm.trans (congrArg Prod.fst R.left).symm)
        · have hh := hr C n hn hns hc
          rw [hE' C hh,hb' n hn.le]
          exact R.root C hh n hn hns hc
      · intro C hC
        rcases List.mem_append.mp hC with hC | hC
        · exact (hE C hC).2
        · rw [hE' C hC]
          exact R.tip C hC
      · intro p
        cases p with
        | here t ht =>
          obtain ⟨n,hn,hns,u,hu,eq⟩ := segment_interval_coverage s hw hij hj.le H ht
          refine ⟨n,hn,by omega,u,hu,?_,?_⟩
          · change arcPrefix w s i + t = _
            linarith
          · rw [hb n hn hns]
            exact congrArg e.value eq
        | next p =>
          obtain ⟨n,hn,hns,t,ht,eq,hv⟩ := R.spine_at p
          refine ⟨n,by omega,hns,t,ht,?_,?_⟩
          · change arcPrefix w s i + (g+p.coordinate) = _
            linarith
          · rw [hb' n hn,spine_value_next]
            exact hv
      · intro p C hp
        cases p with
        | spine p => simp [LayoutLabels.tag] at hp
        | pendant h j t ht =>
          have hc : (cs[j.val]'(by simpa only [List.length_map] using j.isLt)) = C := Option.some.inj hp
          have eq := congrArg Prod.fst (P.extend_at R.pend cs hnc.1 j t)
          rw [hc] at eq
          exact eq.symm
        | later p =>
          have hn := L.tag_mem p hp
          change m.valueAt p = (E C).value p.depth
          rw [hE' C hn]
          exact R.pend_at p C hp

end Pineda42339
