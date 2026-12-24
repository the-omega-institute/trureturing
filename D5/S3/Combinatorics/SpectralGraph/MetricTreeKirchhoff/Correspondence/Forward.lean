/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Forward
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Forward. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Decomp

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k : ℝ}
variable (f : GraphMode (G := G) w k)

namespace GraphMode

theorem suppress_gap (hs : s.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ s.length)
    {g : ℝ} (hg : arcPrefix w s j - arcPrefix w s i = g)
    (hquiet : ∀ n, i < n → n < j → G.degree (s.getVert n) = 2) :
    ∃ e : CauchyEdge k g,
      e.state 0 = (f.walkEdge s i (by omega)).state 0 ∧
      e.velocity g = (f.walkEdge s (j-1) (by omega)).velocity (w s(s.getVert (j-1),s.getVert j)) ∧
      e.value g = f.vertexValue (s.getVert j) ∧
      ∀ t ∈ Icc 0 g, ∃ h : arcPrefix w s i + t ∈ Icc 0 (walkLength w s),
        e.value t = f.valueOn ht hw (pathPoint ht w hw s ⟨arcPrefix w s i+t,h⟩) := by
  subst g
  obtain ⟨e,h0,hend,hmatch⟩ := f.suppress_spine_segment hw hs hij hj hquiet
  exact ⟨e,h0,congrArg Prod.snd hend,(f.segment_end_values ht hw hs hij hj hmatch).2,
    fun t h => f.segment_value ht hw hs hij hj hmatch t h⟩

omit [DecidableEq V] in
include hw in
theorem last_spine_velocity_zero (hb : G.degree b = 1) (hn : 0 < s.length) :
    (f.walkEdge s (s.length-1) (by omega)).velocity
      (w s(s.getVert (s.length-1),s.getVert s.length)) = 0 := by
  have he : s.length-1+1 = s.length := by omega
  have hend : G.degree (s.getVert (s.length-1+1)) = 1 := by rw [he,s.getVert_length,hb]
  have h := f.leaf_velocity_end hw (s.adj_getVert_succ (i := s.length-1) (by omega)) hend
  simpa only [he] using h

variable {hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support}
variable (ps : ∀ C : OffComponent s, ComponentPath s C)

-- The recursive statement also identifies every representative on the suffix.
theorem suppress_layout_suffix (hs : s.IsPath) (hb : G.degree b = 1)
    (E : ∀ C : OffComponent s, CauchyEdge k (componentLength w ps C))
    (hEvel : ∀ C, (E C).velocity 0 = f.componentVelocity ps C)
    (hEend : ∀ C, (E C).value 0 = f.vertexValue (ps C).root ∧ (E C).velocity (componentLength w ps C) = 0)
    (hEval : ∀ C (t : Icc 0 (componentLength w ps C)),
      (E C).value t.val = f.valueOn ht hw (pathPoint ht w hw (ps C).walk t))
    (hroot_lt : ∀ C, componentCoordinate w ps C < walkLength w s)
    {last : ℝ} {xs : List Attachment}
    (L : LayoutLabels (OffComponent s) (componentLength w ps) xs)
    (_hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1) (hoc : ∀ e ∈ xs, e.2 ≠ [])
    (hN : L.components.Nodup)
    (i : ℕ) (hi : i < s.length)
    (hLoc : L.located (componentCoordinate w ps) (arcPrefix w s i))
    (hrem : ∀ C, C ∈ L.components ↔ arcPrefix w s i < componentCoordinate w ps C)
    (hTot : totalLength last xs = walkLength w s - arcPrefix w s i) :
    ∃ m : SpinalMode k last xs,
      m.satisfies ∧ m.initial = (f.walkEdge s i hi).state 0 ∧
      (∀ p : ModePoint last xs, L.tag p = none →
        ∃ h : arcPrefix w s i + p.position ∈ Icc 0 (walkLength w s),
          m.valueAt p = f.valueOn ht hw (pathPoint ht w hw s ⟨arcPrefix w s i+p.position,h⟩)) ∧
      (∀ p : ModePoint last xs, ∀ C, L.tag p = some C →
        ∃ h : p.depth ∈ Icc 0 (componentLength w ps C),
          m.valueAt p = f.valueOn ht hw (pathPoint ht w hw (ps C).walk ⟨p.depth,h⟩)) := by
  induction L generalizing i with
  | nil =>
    have hgap : arcPrefix w s s.length - arcPrefix w s i = last := by
      rw [prefix_end]; exact hTot.symm
    have hquiet (n : ℕ) (hin : i < n) (hn : n < s.length) : G.degree (s.getVert n) = 2 := by
      apply quiet_of_no_attachment ht hs ps (by omega) hn
      intro C hc
      have he := (root_eq_iff_coord_eq hw ps hs C hn.le).mp hc
      have hm := (hrem C).2 (he.symm ▸ prefix_strict hw s hin hn.le)
      simp [LayoutLabels.components] at hm
    obtain ⟨e,he0,hev,_,heval⟩ := f.suppress_gap ht hw hs hi le_rfl hgap hquiet
    refine ⟨.finish e, ?_, he0, ?_, ?_⟩
    · exact hev.trans (f.last_spine_velocity_zero hw hb (by omega))
    · intro p _
      cases p with
      | spine p =>
        cases p with
        | final t h => exact heval t h
    · intro p C hp
      cases p with
      | spine p => simp [LayoutLabels.tag] at hp
  | @cons g cs xs tail ih =>
    have hg0 := hg (g,cs.map (componentLength w ps)) (by simp)
    have hg' : ∀ e ∈ xs, 0 < e.1 := fun e he => hg e (by simp [he])
    have hoc' : cs ≠ [] := by simpa using hoc (g,cs.map (componentLength w ps)) (by simp)
    have hn := List.nodup_append.mp hN
    obtain ⟨j,hij,hj,hgap,hgroup,hrem',hno⟩ :=
      next_attachment hw ps hs hi hg0 hoc' tail hLoc hg' hrem hroot_lt
    have hquiet (n : ℕ) (hin : i < n) (hnj : n < j) : G.degree (s.getVert n) = 2 :=
      quiet_of_no_attachment ht hs ps (by omega) (by omega) (hno n hin hnj)
    have hlength : arcPrefix w s j - arcPrefix w s i = g := by
      change arcPrefix w s j = arcPrefix w s i + g at hgap
      linarith
    obtain ⟨edge,he0,hev,heend,heval⟩ := f.suppress_gap ht hw hs hij hj.le hlength hquiet
    have hLoc' : tail.located (componentCoordinate w ps) (arcPrefix w s j) := hgap ▸ hLoc.2
    have hTot' : totalLength last xs = walkLength w s - arcPrefix w s j := by
      change g + totalLength last xs = _ at hTot
      linarith
    obtain ⟨m,hm,hm0,hmval,hmP⟩ := ih hg' (fun e he => hoc e (by simp [he]))
      hn.2.1 j hj hLoc' hrem' hTot'
    let pendants := Pendants.ofList E cs
    have hp : pendants.satisfies (edge.value g) := by
      apply Pendants.ofList_satisfies
      intro C hc
      exact ⟨(hEend C).1.trans ((congrArg f.vertexValue ((hgroup C).1 hc)).trans heend.symm), (hEend C).2⟩
    have hbalance := f.component_balance ht hw hs ps (by omega : 0 < j) hj cs hn.1 hgroup
    have hvel : m.initial.2 + pendants.velocitySum = edge.velocity g := by
      rw [hm0, Pendants.ofList_sum, hev]
      simpa only [hEvel, CauchyEdge.state] using hbalance
    have hval : m.initial.1 = edge.value g := (congrArg Prod.fst hm0).trans
      ((f.starts (s.adj_getVert_succ hj)).trans heend.symm)
    refine ⟨.cons edge pendants m, ⟨hval,hp,hvel,hm⟩, he0, ?_, ?_⟩
    · intro p htag
      cases p with
      | spine p =>
        cases p with
        | here t h => exact heval t h
        | next p =>
          obtain ⟨h,hv⟩ := hmval (.spine p) (by simp [LayoutLabels.tag])
          have hcoord : arcPrefix w s i + (ModePoint.spine (SpineCut.next (g := g) (ls := cs.map (componentLength w ps)) p)).position =
              arcPrefix w s j + p.coordinate := by
            change arcPrefix w s i+(g+p.coordinate) = _
            linarith
          refine ⟨hcoord.symm ▸ h, ?_⟩
          rw [show (SpinalMode.cons edge pendants m).valueAt (.spine (.next p)) = m.valueAt (.spine p) by
            rw [SpinalMode.valueAt_spine, SpinalMode.valueAt_spine]
            rfl]
          exact hv.trans (congrArg (f.valueOn ht hw ∘ pathPoint ht w hw s) (Subtype.ext hcoord.symm))
      | pendant h j t ht' => simp [LayoutLabels.tag] at htag
      | later p =>
        obtain ⟨h,hv⟩ := hmval p htag
        have hcoord : arcPrefix w s i + (ModePoint.later (g := g) (ls := cs.map (componentLength w ps)) p).position =
            arcPrefix w s j + p.position := by
          change arcPrefix w s i+(g+p.position) = _
          linarith
        refine ⟨hcoord.symm ▸ h, ?_⟩
        change m.valueAt p = _
        exact hv.trans (congrArg (f.valueOn ht hw ∘ pathPoint ht w hw s) (Subtype.ext hcoord.symm))
    · intro p C hp'
      cases p with
      | spine p => simp [LayoutLabels.tag] at hp'
      | pendant h j t ht' =>
        have hC : cs[j.val]'(by simpa using j.isLt) = C := Option.some.inj hp'
        have hI : t ∈ Icc 0 (componentLength w ps C) := by
          have he : (cs.map (componentLength w ps))[j] = componentLength w ps C := by
            change (cs.map (componentLength w ps))[j.val] = _
            rw [List.getElem_map, hC]
          exact he ▸ ht'
        refine ⟨hI, ?_⟩
        change (pendants.atIndex j).value t = _
        have he := congrArg Prod.fst (Pendants.ofList_atIndex E cs j t)
        change (pendants.atIndex j).value t = (E (cs[j.val]'(by simpa using j.isLt))).value t at he
        rw [he]
        have aux (C' : OffComponent s) (h : C' = C) : (E C').value t = (E C).value t := by subst C'; rfl
        exact (aux _ hC).trans (hEval C ⟨t,hI⟩)
      | later p => exact hmP p C hp'

end GraphMode
end Pineda42339
