/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/MinimizerReduction
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Reduces arbitrary unicyclic minimizers to patterns and proves the five-non-cut equality case. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PatternIso
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PathConcentration

open SimpleGraph Finset
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (Pattern cycleAttachments pathAndLeaves leafSites leafSites_length)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (cutCount_iso)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (cycle_not_cut cutCount_pathAndLeaves
  card_layer)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (root root_mem_support cycleVertex cycleVertex_injective mem_cycleSupport_iff cycleVertex_adj_iff)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath (root_eq_iff_mem_attachment)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

universe u v

private theorem minimizer_concentrated_attachments {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsUnicyclic G) (hmin : IsMinimizer G) :
    ∃ (m : ℕ) (rs : List (Fin (m + 3))) (x p q : Fin (m + 3) → ℕ),
      rs.Nodup ∧ (∀ i, i ∈ rs ↔ 0 < q i) ∧
        (∀ i ∉ rs, x i = 0 ∧ p i = 0 ∧ q i = 0) ∧
        Nonempty (G ≃g (cycleAttachments rs x p q).graph) ∧
        ∀ i j, i ∈ rs → j ∈ rs → 0 < x i → 0 < x j → i = j := by
  obtain ⟨m, rs, x, p, q, hnd, hr, hz, ⟨e⟩⟩ := minimizer_cycleAttachments hG hmin
  refine ⟨m, rs, x, p, q, hnd, hr, hz, ⟨e⟩, fun i j hi hj hxi hxj => ?_⟩
  exact D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.minimizer_concentrated_of_iso G rs hnd x p q
    (fun r h => (hr r).mp h) e (by intro U _ H hU hn hc; exact hmin H hU hn hc)
    hi hj hxi hxj

private theorem isUnicyclic_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsUnicyclic G) :
    IsUnicyclic H := by
  exact ⟨e.connected_iff.mp hG.1, (Nat.card_congr e.mapEdgeSet).symm.trans
    (hG.2.trans (Nat.card_congr e.toEquiv))⟩

private def relabel {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.comap e.symm :=
  ⟨e, by simp⟩

private theorem isMinimizer_of_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : IsMinimizer G) :
    IsMinimizer H := by
  intro U _ J hJ hn hc
  let f := relabel J ((Finite.equivFin U).trans
    (Equiv.ulift : ULift.{u} (Fin (Nat.card U)) ≃ Fin (Nat.card U)).symm)
  rw [← connectedSetCount_iso e, connectedSetCount_iso f]
  exact h _ (isUnicyclic_of_iso f hJ)
    ((Nat.card_congr f.toEquiv).symm.trans (hn.trans (Nat.card_congr e.toEquiv).symm))
    ((cutCount_iso f).symm.trans (hc.trans (cutCount_iso e).symm))

/-- The universal comparison over the fixed class is invariant under relabeling. -/
theorem isMinimizer_iso_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsMinimizer G ↔ IsMinimizer H :=
  ⟨isMinimizer_of_iso e, isMinimizer_of_iso e.symm⟩

private theorem pathAndLeaves_parameters {m X : ℕ} (P : Pattern m) (hq : 0 < P.endLeaves) :
    Nat.card (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.Layer (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.Layer (Fin (m + 3)) X)
      (leafSites 0 X P.atRoot P.endLeaves).length) = m + 3 + X + P.leafCount ∧
      cutCount (pathAndLeaves (cycleGraph (m + 3)) 0 X P.atRoot P.endLeaves) =
        X + P.activeCount := by
  constructor
  · rw [Nat.card_eq_fintype_card, card_layer, card_layer, leafSites_length, Fintype.card_fin,
      Fin.sum_univ_succ]
    simp only [Pattern.atRoot, Fin.cases_zero, Fin.cases_succ, Pattern.leafCount]
    omega
  · rw [cutCount_pathAndLeaves connected_cycleGraph_add_one (cycle_not_cut m) _ _ _ _ hq]
    congr 1
    rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ]
    simp only [eq_self, true_or, ite_true, Fin.succ_ne_zero, false_or, Pattern.atRoot,
      Fin.cases_succ, Nat.pos_iff_ne_zero, Pattern.activeCount]
    rw [← sum_filter]
    simp

private theorem minimizer_pattern_small {V : Type} [Finite V] {G : SimpleGraph V} {c d : ℕ}
    (hG : IsUnicyclic G) (hmin : IsMinimizer G)
    (hn : Nat.card V = d + c) (hc : cutCount G = c) (hcpos : 0 < c) :
    ∃ (m : ℕ) (P : Pattern m), P.Fits d ∧ P.activeCount ≤ c ∧
      Nonempty (G ≃g P.graph c) := by
  obtain ⟨m, rs, x, p, q, hnd, hr, hz, ⟨e⟩, hconc⟩ :=
    minimizer_concentrated_attachments hG hmin
  have hcut := (cutCount_iso e).symm.trans hc
  have hformula := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.cycleAttachments_cutCount rs hnd x p q
    (fun i hi => (hr i).mp hi)
  have hne : rs ≠ [] := by
    intro he
    simp [he] at hformula
    omega
  have hroot : ∃ r ∈ rs, ∀ i, i ≠ r → x i = 0 := by
    by_cases hp : ∃ i ∈ rs, 0 < x i
    · obtain ⟨r, hm, hp⟩ := hp
      refine ⟨r, hm, fun i hi => Nat.eq_zero_of_not_pos (fun hp' => ?_)⟩
      by_cases hm' : i ∈ rs
      · exact hi (hconc i r hm' hm hp' hp)
      · exact (Nat.ne_of_gt hp') (hz i hm').1
    · cases rs with
      | nil => exact (hne rfl).elim
      | cons r rs =>
        refine ⟨r, by simp, fun i _ => ?_⟩
        by_cases hm : i ∈ r :: rs
        · exact Nat.eq_zero_of_not_pos (fun h => hp ⟨i, hm, h⟩)
        · exact (hz i hm).1
  obtain ⟨r, hm, hrx⟩ := hroot
  obtain ⟨P, hP, ⟨f⟩⟩ := concentrated_pattern_iso x p q r hrx
  have hp : 0 < P.endLeaves := hP ▸ (hr r).mp hm
  let g := e.trans ((listedGrowIso x p q (cycleGraph (m + 3)) rs hnd).val.symm.trans
    ((listedCycleIso x p q (cycleGraph (m + 3)) rs hz).trans f))
  obtain ⟨hn', hc'⟩ := pathAndLeaves_parameters (X := x r) P hp
  have hv := (Nat.card_congr g.toEquiv).symm.trans hn
  have hcuts := (cutCount_iso g).symm.trans hc
  rw [hn'] at hv
  rw [hc'] at hcuts
  have hx : x r = c - P.activeCount := by omega
  refine ⟨m, P, ⟨hp, by omega⟩, by omega, ⟨?_⟩⟩
  unfold Pattern.graph
  exact Eq.mp (congrArg (fun X =>
    G ≃g pathAndLeaves (cycleGraph (m + 3)) 0 X P.atRoot P.endLeaves) hx) g

/-- Every minimizer with a positive cut count is a single-path graph
in the score family at that same order and cut count. -/
theorem minimizer_pattern {V : Type*} [Finite V] {G : SimpleGraph V} {c d : ℕ}
    (hG : IsUnicyclic G) (hmin : IsMinimizer G)
    (hn : Nat.card V = d + c) (hc : cutCount G = c) (hcpos : 0 < c) :
    ∃ (m : ℕ) (P : Pattern m), P.Fits d ∧ P.activeCount ≤ c ∧
      Nonempty (G ≃g P.graph c) := by
  let e := relabel G (Finite.equivFin V)
  obtain ⟨m, P, hP, ha, ⟨f⟩⟩ := minimizer_pattern_small (isUnicyclic_of_iso e hG)
    ((isMinimizer_iso_iff e).mp hmin) ((Nat.card_congr e.toEquiv).symm.trans hn)
    ((cutCount_iso e).symm.trans hc) hcpos
  exact ⟨m, P, hP, ha, ⟨e.trans f⟩⟩

/-- Minimize over the attainable natural-valued scores of the entire
isomorphism-closed class, starting with any member. -/
theorem exists_minimizer {V : Type u} [Finite V] {G : SimpleGraph V} (hG : IsUnicyclic G) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W), IsUnicyclic H ∧
      Nat.card W = Nat.card V ∧ cutCount H = cutCount G ∧ IsMinimizer H := by
  classical
  let attainable (k : ℕ) := ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W), IsUnicyclic H ∧
    Nat.card W = Nat.card V ∧ cutCount H = cutCount G ∧ connectedSetCount H = k
  have hex : ∃ k, attainable k :=
    ⟨connectedSetCount G, V, inferInstance, G, hG, rfl, rfl, rfl⟩
  obtain ⟨W, hW, H, hu, hn, hc, hs⟩ := Nat.find_spec hex
  refine ⟨W, hW, H, hu, hn, hc, ?_⟩
  intro U hU J hJ hn' hc'
  rw [hs]
  exact Nat.find_min' hex ⟨U, hU, J, hJ, hn'.trans hn, hc'.trans hc, rfl⟩

private theorem pattern_class {m d c : ℕ} (P : Pattern m) (hP : P.Fits d)
    (ha : P.activeCount ≤ c) :
    IsUnicyclic (P.graph c) ∧ Nat.card (P.Vertex c) = d + c ∧ cutCount (P.graph c) = c := by
  obtain ⟨hn, hc⟩ := P.graph_order_cutCount hP ha
  obtain ⟨hconn, he⟩ := P.graph_connected_edgeCount hP ha
  exact ⟨⟨hconn, he.trans hn.symm⟩, hn, hc⟩

/-- Zero cuts force every vertex onto the unique cycle. -/
theorem zero_cut_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsUnicyclic G) (hcut : cutCount G = 0) :
    ∃ m : ℕ, Nat.card V = m + 3 ∧ Nonempty (G ≃g cycleGraph (m + 3)) := by
  obtain ⟨a, cycle, hcycle, huniq⟩ := exists_uniqueCycle_of_isUnicyclic hG
  have hu : UniqueCycle cycle := ⟨hcycle, huniq⟩
  have hn : cycle.length = (cycle.length - 3) + 3 := by
    have := hcycle.isCircuit.three_le_length
    omega
  have hall (v : V) : v ∈ cycle.support := by
    let r := root cycle hG.1 v
    have hr : r ∈ cycle.support := root_mem_support hG.1 v
    by_contra hv
    have hrc : D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.IsCut G r := (root_cut_iff_active hG hu hr).mpr
      ⟨v, (root_eq_iff_mem_attachment hG hu hr).mp rfl, fun he => hv (he.symm ▸ hr)⟩
    exact (Finite.card_eq_zero_iff.mp hcut).false ⟨r, hrc⟩
  let e := Equiv.ofBijective (cycleVertex cycle) ⟨cycleVertex_injective hcycle hn, fun v =>
    (mem_cycleSupport_iff hn v).mp (hall v)⟩
  let f : cycleGraph ((cycle.length - 3) + 3) ≃g G :=
    ⟨e, fun {i j} => cycleVertex_adj_iff hu hn i j⟩
  exact ⟨_, (Nat.card_congr e.symm).trans (Nat.card_fin _), ⟨f.symm⟩⟩

/-- The score minimum at every feasible positive cut count is attained by
a pattern and is a lower bound over all graphs in the class. -/
theorem least_pattern_attains {d c : ℕ} (hd : 3 ≤ d) (hc : 0 < c) :
    ∃ (m : ℕ) (P : Pattern m), m + 3 ≤ d ∧ P.Fits d ∧ P.activeCount ≤ c ∧
      IsUnicyclic (P.graph c) ∧ Nat.card (P.Vertex c) = d + c ∧ cutCount (P.graph c) = c ∧
      connectedSetCount (P.graph c) = P.score c ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), IsUnicyclic G →
        Nat.card V = d + c → cutCount G = c → P.score c ≤ connectedSetCount G := by
  let T : Pattern 0 := ⟨0, d - 2, 0⟩
  have hT : T.Fits d := by
    simp [T, Pattern.Fits, Pattern.activeCount, Pattern.leafCount]
    omega
  have ht : T.activeCount ≤ c := by simpa [T, Pattern.activeCount] using (Nat.succ_le_of_lt hc)
  obtain ⟨hU, hN, hC⟩ := pattern_class T hT ht
  obtain ⟨W, hW, H, hu, hn, hcut, hmin⟩ := exists_minimizer hU
  obtain ⟨m, P, hP, ha, ⟨e⟩⟩ := minimizer_pattern hu hmin (hn.trans hN) (hcut.trans hC) hc
  obtain ⟨hpU, hpN, hpC⟩ := pattern_class P hP ha
  have hpmin : IsMinimizer (P.graph c) := (isMinimizer_iso_iff e).mp hmin
  have hm : m + 3 ≤ d := by
    have h := (P.fits_iff.mp hP).2
    omega
  refine ⟨m, P, hm, hP, ha, hpU, hpN, hpC, P.connectedSetCount_graph c, ?_⟩
  intro V _ G hG hgN hgC
  let f := relabel G (Finite.equivFin V)
  have h := hpmin _ (isUnicyclic_of_iso f hG)
    ((Nat.card_congr f.toEquiv).symm.trans (hgN.trans hpN.symm))
    ((cutCount_iso f).symm.trans (hgC.trans hpC.symm))
  exact (P.connectedSetCount_graph c).symm.trans_le (h.trans_eq (connectedSetCount_iso f).symm)

private theorem square_class {c : ℕ} (hc : 5 ≤ c) :
    IsUnicyclic (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.graph c) ∧
      Nat.card (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.Vertex c) = 5 + c ∧
      cutCount (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.graph c) = c ∧
      connectedSetCount (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.graph c) = c.choose 2 + 10 * c + 26 := by
  obtain ⟨hconn, he, hn, hcut, hscore⟩ := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.square_attains hc
  exact ⟨⟨hconn, he.trans hn.symm⟩, hn, hcut, hscore⟩

/-- The exact graph-level bound for five non-cut vertices, with its full
equality case up to graph isomorphism. -/
theorem five_noncut_bound {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ}
    (hG : IsUnicyclic G) (hn : Nat.card V = 5 + c) (hc : cutCount G = c) (h5 : 5 ≤ c) :
    c.choose 2 + 10 * c + 26 ≤ connectedSetCount G ∧
      (connectedSetCount G = c.choose 2 + 10 * c + 26 ↔
        Nonempty (G ≃g D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.graph c)) := by
  obtain ⟨W, hW, H, hu, hwn, hwc, hmin⟩ := exists_minimizer hG
  obtain ⟨m, P, hP, _, ⟨e⟩⟩ := minimizer_pattern hu hmin (hwn.trans hn) (hwc.trans hc) (by omega)
  have hlower := (P.connectedSetCount_five_noncut hP h5).1
  have hle := hmin G hG hwn.symm hwc.symm
  have hH : c.choose 2 + 10 * c + 26 ≤ connectedSetCount H :=
    (connectedSetCount_iso e).symm ▸ hlower
  obtain ⟨_, _, _, hsquare⟩ := square_class h5
  refine ⟨hH.trans hle, ?_⟩
  constructor
  · intro heq
    have hGmin : IsMinimizer G := by
      intro U _ J hJ hJn hJc
      have hGH : connectedSetCount G ≤ connectedSetCount H := heq ▸ hH
      exact hGH.trans (hmin J hJ (hJn.trans hwn.symm) (hJc.trans hwc.symm))
    obtain ⟨j, Q, hQ, _, ⟨f⟩⟩ := minimizer_pattern hG hGmin hn hc (by omega)
    have hs : Q.IsSquare := (Q.connectedSetCount_five_noncut hQ h5).2.mp
      ((connectedSetCount_iso f).symm.trans heq)
    obtain ⟨rfl, hp, hq, ha⟩ := hs
    have hpat : Q = D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern := by
      cases Q with
      | mk rootLeaves endLeaves leaves =>
        change rootLeaves = 0 at hp
        change endLeaves = 2 at hq
        subst rootLeaves endLeaves
        exact congrArg (Pattern.mk 0 2) (funext ha)
    subst Q
    exact ⟨f⟩
  · rintro ⟨f⟩
    exact (connectedSetCount_iso f).trans hsquare

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
