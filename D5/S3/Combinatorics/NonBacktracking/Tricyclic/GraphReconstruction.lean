/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reconstruct the original simple graph from the actual suppressed strands. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.GraphCore
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.RealizationRelabel

/-! The edge slots recover adjacency in the branch and interior vertex coordinates. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open ExpandedChain
open scoped Sym2

namespace CoreLabel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {hc : G.Connected} {hd : ∀ v, 2 ≤ G.degree v}
variable {hb : Nonempty (Suppression.Branch G)} {c : Core}

local notation "O" => Suppression.orient G hc hd hb
local notation "T" => Suppression.tail G
local notation "H" => Suppression.head G hc hd hb
local notation "len" => Suppression.edgeLength G hc hd hb
local notation "vertices" => Suppression.vertexEquiv G hc hd hb
local notation "slot" => Suppression.slotDart G hc hd hb

private theorem tail_eq_branch (e : Edge c) (k : Fin 2) :
    tail c (dart c e k) = if k = 0 then (leftBranch c e).val else (rightBranch c e).val :=
  tail_dart c e k

private theorem branch_incident (v : Branch c) :
    ∃ e, v = leftBranch c e ∨ v = rightBranch c e := by
  revert v
  fin_cases c <;> decide +kernel

private theorem vertex_mem_row (L : CoreLabel G hc hd hb c) (v : Suppression.Branch G) :
    (L.vertex v).val < (endpoints c).size - 2 := by
  obtain ⟨i, hi⟩ := Suppression.exists_start_at G v
  obtain ⟨a, ha⟩ := L.strands.surjective i
  obtain ⟨⟨e, k⟩, rfl⟩ := (dartEquiv c).surjective a
  have h := L.tail_strands (dart c e k)
  change L.strands (dart c e k) = i at ha
  rw [ha, hi, tail_eq_branch] at h
  rw [h]
  split
  · exact (leftBranch c e).property
  · exact (rightBranch c e).property

private noncomputable def branchEquiv (L : CoreLabel G hc hd hb c) :
    Suppression.Branch G ≃ Branch c :=
  Equiv.ofBijective (fun v => ⟨L.vertex v, vertex_mem_row L v⟩) (by
    refine ⟨fun u v h => L.vertex.injective (congrArg Subtype.val h), ?_⟩
    intro v
    obtain ⟨e, rfl | rfl⟩ := branch_incident v
    · refine ⟨T (L.strands (dart c e 0)), Subtype.ext ?_⟩
      simpa only [tail_eq_branch, ite_true, eq_self] using L.tail_strands (dart c e 0)
    · refine ⟨T (L.strands (dart c e 1)), Subtype.ext ?_⟩
      simpa only [tail_eq_branch, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
        L.tail_strands (dart c e 1))

private theorem branch_endpoints (L : CoreLabel G hc hd hb c) (e : Edge c) :
    branchEquiv L (T (O (L.edge e, 0))) =
      (if L.reversed e then rightBranch c e else leftBranch c e) ∧
    branchEquiv L (H (O (L.edge e, 0))) =
      (if L.reversed e then leftBranch c e else rightBranch c e) := by
  have h₀ := L.tail_eq e 0
  have h₁ := L.tail_eq e 1
  have hr : T (O (L.edge e, 1)) = H (O (L.edge e, 0)) :=
    Suppression.tail_reverse G hc hd hb (O (L.edge e, 0))
  simp only [tail_eq_branch, eq_self, ite_true] at h₀
  rw [tail_eq_branch, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h₁
  have hv (v : Suppression.Branch G) : (branchEquiv L v).val = L.vertex v := rfl
  cases h : L.reversed e
  · exact ⟨Subtype.ext (by simpa [hv, h] using h₀),
      Subtype.ext (by simpa [hv, h, hr] using h₁)⟩
  · exact ⟨Subtype.ext (by simpa [hv, h] using h₁),
      Subtype.ext (by simpa [hv, h, hr] using h₀)⟩

private noncomputable def coordinates (L : CoreLabel G hc hd hb c) :
    Suppression.Branch G ⊕ Suppression.Interior G hc hd hb ≃ RealizedVertex c L.lengths :=
  Equiv.sumCongr (branchEquiv L) (Equiv.sigmaCongr L.edge.symm fun e =>
    (if L.reversed (L.edge.symm e) then Fin.revPerm else Equiv.refl _).trans
      (finCongr (by simp [lengths])))

private theorem coordinate_point (L : CoreLabel G hc hd hb c) (e : Edge c)
    (k : ℕ) (hk : k ≤ L.lengths e) :
    coordinates L
      (if h₀ : k = 0 then Sum.inl (T (O (L.edge e, 0)))
        else if hi : k < L.lengths e then Sum.inr ⟨L.edge e, ⟨k - 1, by
          change k < len (L.edge e) at hi
          omega⟩⟩ else Sum.inl (H (O (L.edge e, 0)))) =
      strandVertex c L.lengths e (if L.reversed e then L.lengths e - k else k) := by
  have hp : 0 < L.lengths e := L.admissible_lengths.1 e
  have ⟨hleft, hright⟩ := branch_endpoints L e
  let branchVertex : Branch c → RealizedVertex c L.lengths := Sum.inl
  by_cases h₀ : k = 0
  · subst k
    cases h : L.reversed e <;>
      simpa [coordinates, strandVertex, h, hp.ne', branchVertex] using congrArg branchVertex hleft
  by_cases hi : k < L.lengths e
  · have hr₀ : L.lengths e - k ≠ 0 := by omega
    have hri : L.lengths e - k < L.lengths e := by omega
    cases h : L.reversed e <;>
      simp [coordinates, Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft,
        h, strandVertex, h₀, hi, hr₀, hri, Fin.rev, finCongr]
    all_goals
      apply (Fin.heq_ext_iff
        (congrArg (fun f => L.lengths f - 1) (L.edge.symm_apply_apply e))).2
    · rfl
    · change L.lengths e - 1 - (k - 1 + 1) = L.lengths e - k - 1
      omega
  · have he : k = L.lengths e := by omega
    subst k
    cases h : L.reversed e <;>
      simpa [coordinates, strandVertex, h, hp.ne', branchVertex] using congrArg branchVertex hright

private theorem slot_points (L : CoreLabel G hc hd hb c) (e : Edge c)
    (k : Fin (L.lengths e)) :
    let φ := (vertices).symm.trans (coordinates L)
    let a := slot ⟨L.edge e, k⟩
    φ a.fst = strandVertex c L.lengths e
      (if L.reversed e then L.lengths e - k.val else k.val) ∧
    φ a.snd = strandVertex c L.lengths e
      (if L.reversed e then L.lengths e - (k.val + 1) else k.val + 1) := by
  have hk := k.isLt
  have ⟨hs, ht⟩ := Suppression.slot_endpoints G hc hd hb (L.edge e) k
  dsimp only [Equiv.trans_apply]
  constructor
  · rw [hs]
    simpa only [dite_eq_left hk] using coordinate_point L e k.val hk.le
  · rw [ht]
    have hpoint := coordinate_point L e (k.val + 1) (by omega)
    rw [dite_eq_right (by omega : k.val + 1 ≠ 0)] at hpoint
    by_cases h : k.val + 1 = L.lengths e
    · rw [dite_eq_left (show k.val + 1 = len (L.edge e) from h)]
      rwa [dite_eq_right (by omega : ¬ k.val + 1 < L.lengths e)] at hpoint
    · rw [dite_eq_right (show k.val + 1 ≠ len (L.edge e) from h)]
      rw [dite_eq_left (by omega : k.val + 1 < L.lengths e)] at hpoint
      simpa only [Nat.add_sub_cancel] using hpoint

private theorem adj_iff_slot {u v : V} :
    G.Adj u v ↔ ∃ s : Suppression.EdgeSlot G hc hd hb,
      (u = (slot s).fst ∧ v = (slot s).snd) ∨ (u = (slot s).snd ∧ v = (slot s).fst) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (Suppression.expandedEdgeEquiv G hc hd hb).surjective
      ⟨s(u, v), h⟩
    have he : s((slot s).fst, (slot s).snd) = s(u, v) := congrArg Subtype.val hs
    exact ⟨s, Sym2.eq_iff.mp he.symm⟩
  · rintro ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (slot s).adj
    · exact (slot s).adj.symm

/-- The actual directed strands yield a simple-graph isomorphism with the
listed subdivision, including when a labeled strand reverses its orientation. -/
noncomputable def realizationIso (L : CoreLabel G hc hd hb c) :
    G ≃g realization c L.lengths L.admissible_lengths where
  toEquiv := (vertices).symm.trans (coordinates L)
  map_rel_iff' := by
    let φ := (vertices).symm.trans (coordinates L)
    intro u v
    change (realization c L.lengths L.admissible_lengths).Adj (φ u) (φ v) ↔ G.Adj u v
    rw [adj_iff_slot (hc := hc) (hd := hd) (hb := hb)]
    constructor
    · rintro ⟨e, k, h⟩
      have hk := k.isLt
      by_cases hr : L.reversed e = true
      · let j : Fin (L.lengths e) := ⟨L.lengths e - (k.val + 1), by omega⟩
        have ⟨h₀, h₁⟩ := slot_points L e j
        simp only [hr, ite_true, j] at h₀ h₁
        rw [show L.lengths e - (L.lengths e - (k.val + 1)) = k.val + 1 by omega] at h₀
        rw [show L.lengths e - (L.lengths e - (k.val + 1) + 1) = k.val by omega] at h₁
        refine ⟨⟨L.edge e, j⟩, ?_⟩
        rcases h with h | h
        · exact Or.inr ⟨φ.injective (h.1.trans h₁.symm), φ.injective (h.2.trans h₀.symm)⟩
        · exact Or.inl ⟨φ.injective (h.2.trans h₀.symm), φ.injective (h.1.trans h₁.symm)⟩
      · have ⟨h₀, h₁⟩ := slot_points L e k
        simp only [hr, Bool.false_eq_true, ite_false] at h₀ h₁
        refine ⟨⟨L.edge e, k⟩, ?_⟩
        rcases h with h | h
        · exact Or.inl ⟨φ.injective (h.1.trans h₀.symm), φ.injective (h.2.trans h₁.symm)⟩
        · exact Or.inr ⟨φ.injective (h.2.trans h₁.symm), φ.injective (h.1.trans h₀.symm)⟩
    · rintro ⟨⟨f, k⟩, h⟩
      obtain ⟨e, rfl⟩ := L.edge.surjective f
      have hk : k.val < L.lengths e := k.isLt
      have ⟨h₀, h₁⟩ := slot_points L e k
      by_cases hr : L.reversed e = true
      · let j : Fin (L.lengths e) := ⟨L.lengths e - (k.val + 1), by omega⟩
        simp only [hr, ite_true] at h₀ h₁
        rw [show L.lengths e - k.val = j.val + 1 by dsimp [j]; omega] at h₀
        refine ⟨e, j, ?_⟩
        rcases h with h | h
        · exact Or.inr ⟨(congrArg φ h.2).trans h₁, (congrArg φ h.1).trans h₀⟩
        · exact Or.inl ⟨(congrArg φ h.1).trans h₁, (congrArg φ h.2).trans h₀⟩
      · simp only [hr, Bool.false_eq_true, ite_false] at h₀ h₁
        refine ⟨e, k, ?_⟩
        rcases h with h | h
        · exact Or.inl ⟨(congrArg φ h.1).trans h₀, (congrArg φ h.2).trans h₁⟩
        · exact Or.inr ⟨(congrArg φ h.2).trans h₀, (congrArg φ h.1).trans h₁⟩

end CoreLabel

/-- Every connected simple tricyclic graph of minimum degree two is the
realization of its actual normalized, classified suppression data. -/
theorem exists_normalized_realization {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 2) :
    ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
      (∀ e, base c e ≤ L.lengths e) ∧
        Nonempty (G ≃g realization c L.lengths L.admissible_lengths) := by
  have hb : Nonempty (Suppression.Branch G) :=
    Fintype.card_pos_iff.mp (Suppression.branch_card_bounds G hd (by omega)).1
  obtain ⟨c, L, hL⟩ := exists_normalized_coreLabel G hc hd hb hm
  exact ⟨hb, c, L, hL, ⟨L.realizationIso⟩⟩

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
