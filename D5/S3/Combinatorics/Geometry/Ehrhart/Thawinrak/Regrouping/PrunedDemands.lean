/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/PrunedDemands
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Pruned Demands for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.HallCounts

set_option autoImplicit false

open Finset ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

abbrev Inside {R : Type*} (H : Finset R) := {i : R // i ∈ H}
abbrev Outside {R : Type*} (H : Finset R) := {i : R // i ∉ H}

section Reserved
variable {E L R : Type*} [DecidableEq R]

private theorem restricted_union (N : E → Finset R) (H : Finset R) (e : L ↪ E)
    (B : Finset L) :
    B.biUnion (fun l => (N (e l)).subtype (· ∉ H)) =
      ((B.map e).biUnion N).subtype (· ∉ H) := by
  ext x
  simp [mem_biUnion]

/-- Remove occupied singleton coordinates and zero-demand rows. -/
theorem hall_reserved_iff (N : E → Finset R) (q : E → ℕ) (H : Finset R)
    (e : L ↪ E) (g : Inside H ↪ E)
    (hdisj : ∀ l i, e l ≠ g i)
    (hgN : ∀ i, N (g i) = {i.val}) (hgq : ∀ i, q (g i) = 1)
    (hzero : ∀ j, (∀ l, e l ≠ j) → (∀ i, g i ≠ j) → q j = 0) :
    DemandHall N q ↔
      DemandHall (fun l => (N (e l)).subtype (· ∉ H)) (q ∘ e) := by
  classical
  have hdis (B : Finset L) (F : Finset (Inside H)) : Disjoint (B.map e) (F.map g) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨l, _, rfl⟩ := mem_map.mp hj
    obtain ⟨i, _, hi⟩ := mem_map.mp hj'
    exact hdisj l i hi.symm
  have hcap (B : Finset L) :
      (B.biUnion (fun l => (N (e l)).subtype (· ∉ H))).card =
        (((B.map e).biUnion N) \ H).card := by
    rw [restricted_union, card_subtype]
    congr 1
    ext x
    simp [and_comm]
  constructor
  · intro h B
    let U := (B.map e).biUnion N
    let F := U.subtype (· ∈ H)
    have hF : (F.map g).biUnion N ⊆ U := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      rw [hgN, mem_singleton] at hx
      exact hx ▸ (by simpa [F] using hi)
    have hU : ((B.map e ∪ F.map g).biUnion N) = U := by
      rw [union_biUnion, union_eq_left.mpr hF]
    have hFcard : F.card = (U ∩ H).card := by
      change (U.subtype (· ∈ H)).card = _
      rw [card_subtype]
      congr 1
    have hs := h (B.map e ∪ F.map g)
    rw [sum_union (hdis B F), sum_map, sum_map, hU] at hs
    simp only [hgq, sum_const, smul_eq_mul, mul_one] at hs
    rw [hFcard] at hs
    rw [hcap]
    change (∑ l ∈ B, q (e l)) ≤ (U \ H).card
    have hc := card_sdiff_add_card_inter U H
    omega
  · intro h J
    let B := J.preimage e e.injective.injOn
    let F := J.preimage g g.injective.injOn
    have hJ : B.map e ∪ F.map g ⊆ J := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨l, hl, rfl⟩ := mem_map.mp hj
        simpa [B] using hl
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        simpa [F] using hi
    have hsum : (∑ j ∈ B.map e ∪ F.map g, q j) = ∑ j ∈ J, q j := by
      refine sum_subset hJ fun j hj hnot => hzero j ?_ ?_
      · intro l hl
        exact hnot (mem_union_left _ (mem_map.mpr ⟨l, by simpa [B, hl] using hj, hl⟩))
      · intro i hi
        exact hnot (mem_union_right _ (mem_map.mpr ⟨i, by simpa [F, hi] using hj, hi⟩))
    have h1 := h B
    rw [hcap] at h1
    have h2 : F.card ≤ (J.biUnion N ∩ H).card := by
      refine card_le_card_of_injOn (fun i => i.val) ?_ (fun _ _ _ _ he => Subtype.ext he)
      intro i hi
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨g i, by simpa [F] using hi, ?_⟩, i.2⟩
      rw [hgN]
      exact mem_singleton_self _
    have h3 : (((B.map e).biUnion N) \ H).card ≤ (J.biUnion N \ H).card :=
      card_le_card (sdiff_subset_sdiff (biUnion_subset_biUnion_of_subset_left N
        (Subset.trans subset_union_left hJ)) (Subset.rfl))
    have hc := card_sdiff_add_card_inter (J.biUnion N) H
    rw [← hsum, sum_union (hdis B F), sum_map, sum_map]
    simp only [hgq, sum_const, smul_eq_mul, mul_one]
    change (∑ l ∈ B, q (e l)) ≤ _ at h1
    omega

theorem sum_reserved {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq R] (q : E → ℕ) (H : Finset R) (e : L ↪ E) (g : Inside H ↪ E)
    (hdisj : ∀ l i, e l ≠ g i) (hgq : ∀ i, q (g i) = 1)
    (hzero : ∀ j, (∀ l, e l ≠ j) → (∀ i, g i ≠ j) → q j = 0) :
    (∑ j, q j) = (∑ l, q (e l)) + H.card := by
  classical
  let B : Finset E := univ.map e
  let F : Finset E := univ.map g
  have hdis : Disjoint B F := by
    refine disjoint_left.mpr ?_
    simp only [B, F, mem_map, mem_univ, true_and]
    rintro j ⟨l, rfl⟩ ⟨i, hi⟩
    exact hdisj l i hi.symm
  have hsum := sum_subset (s₁ := B ∪ F) (s₂ := univ) (f := q) (subset_univ _)
    (fun j _ hnot => hzero j
      (fun l hl => hnot (mem_union_left _ (mem_map.mpr ⟨l, mem_univ _, hl⟩)))
      (fun i hi => hnot (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, hi⟩))))
  rw [← hsum, sum_union hdis, sum_map, sum_map]
  simp [hgq]

end Reserved

section Heavy
variable {R A : Type*} [DecidableEq R] [Fintype R] [Fintype A] [DecidableEq A]

def heavy (a : R → ℕ) : Finset R := univ.filter (fun i => 2 ≤ a i)

def residual (N : R ⊕ A → Finset R) (H : Finset R) :
    Inside H ⊕ A → Finset (Outside H) :=
  fun l => (N (Sum.map Subtype.val id l)).subtype (· ∉ H)

def restore (H : Finset R) (d : Outside H → Fin 2) (q : Inside H ⊕ A → ℕ) :
    R ⊕ A → ℕ :=
  Sum.elim (fun i => if h : i ∈ H then q (.inl ⟨i,h⟩) + 1 else (d ⟨i,h⟩ : ℕ))
    (fun j => q (.inr j))

def excess (H : Finset R) (a : R ⊕ A → ℕ) : Inside H ⊕ A → ℕ :=
  Sum.elim (fun i => a (.inl i.val) - 1) (fun j => a (.inr j))

def light (H : Finset R) (a : R ⊕ A → ℕ) (hH : heavy (fun i => a (.inl i)) = H) :
    Outside H → Fin 2 :=
  fun i => ⟨a (.inl i.val), by
    have hi : i.val ∉ heavy (fun i => a (.inl i)) := fun hm => i.2 (hH ▸ hm)
    simpa [heavy, Nat.not_le] using hi⟩

omit [Fintype A] [DecidableEq A] in
theorem heavy_restore (H : Finset R) (d : Outside H → Fin 2) (q : Inside H ⊕ A → ℕ)
    (hq : ∀ i : Inside H, 0 < q (.inl i)) :
    heavy (fun i => restore H d q (.inl i)) = H := by
  ext i
  rw [heavy, mem_filter_univ]
  by_cases hi : i ∈ H
  · have hp := hq ⟨i, hi⟩
    simp [restore, hi, show 2 ≤ q (.inl ⟨i,hi⟩) + 1 by omega]
  · have hp := (d ⟨i, hi⟩).isLt
    simp [restore, hi, Nat.not_le.mpr hp]

omit [Fintype A] [DecidableEq A] in
theorem restore_light_excess (H : Finset R) (a : R ⊕ A → ℕ)
    (hH : heavy (fun i => a (.inl i)) = H) :
    restore H (light H a hH) (excess H a) = a := by
  funext l
  rcases l with i | j
  · by_cases hi : i ∈ H
    · have hp : 2 ≤ a (.inl i) := by
        have hm : i ∈ heavy (fun i => a (.inl i)) := hH ▸ hi
        simpa [heavy] using hm
      simp [restore, excess, hi, show a (.inl i) - 1 + 1 = a (.inl i) by omega]
    · simp [restore, light, hi]
  · rfl

private def fillerIn (H : Finset R) : Inside H ↪ R ⊕ (R ⊕ A) :=
  (Function.Embedding.subtype _).trans Function.Embedding.inl

private def residualIn (H : Finset R) : Outside H ⊕ (Inside H ⊕ A) ↪ R ⊕ (R ⊕ A) :=
  Function.Embedding.sumMap (Function.Embedding.subtype _)
    (Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.refl _))

omit [DecidableEq A] in
/-- The local equivalence of full Hall feasibility and the pruned squarefree fiber in (51). -/
theorem full_restore_iff (N : R ⊕ A → Finset R) (hN : Diagonal N) (H : Finset R)
    (d : Outside H → Fin 2) (q : Inside H ⊕ A → ℕ) :
    (DemandHall N (restore H d q) ∧ ∑ l, restore H d q l = Fintype.card R) ↔
      SquareOK (residual N H) d q := by
  classical
  let D (i : R) : ℕ := if h : i ∈ H then 1 else d ⟨i,h⟩
  let Q : R ⊕ A → ℕ := Sum.elim
    (fun i => if h : i ∈ H then q (.inl ⟨i,h⟩) else 0) (fun j => q (.inr j))
  let z := Sum.elim D Q
  have hm : merge D Q = restore H d q := by
    funext l
    rcases l with i | j
    · by_cases hi : i ∈ H <;> simp [D, Q, merge, restore, hi, Nat.add_comm]
    · rfl
  have hd (i : R) : D i ≤ 1 := by
    by_cases hi : i ∈ H
    · simp [D, hi]
    · simpa [D, hi] using Nat.le_of_lt_succ (d ⟨i,hi⟩).isLt
  have hdis (l : Outside H ⊕ (Inside H ⊕ A)) (i : Inside H) :
      residualIn (A := A) H l ≠ fillerIn H i := by
    rcases l with l | (l | l)
    · change Sum.inl l.val ≠ Sum.inl i.val
      intro he
      exact l.2 (Sum.inl.inj he ▸ i.2)
    · simp [residualIn, fillerIn]
    · simp [residualIn, fillerIn]
  have hg (i : Inside H) : z (fillerIn H i) = 1 := by
    change D i.val = 1
    simp [D, i.2]
  have hz (l : R ⊕ (R ⊕ A))
      (he : ∀ l', residualIn H l' ≠ l) (hg' : ∀ i, fillerIn H i ≠ l) : z l = 0 := by
    rcases l with i | (i | j)
    · by_cases hi : i ∈ H
      · exact (hg' ⟨i,hi⟩ rfl).elim
      · exact (he (.inl ⟨i,hi⟩) rfl).elim
    · by_cases hi : i ∈ H
      · exact (he (.inr (.inl ⟨i,hi⟩)) rfl).elim
      · change Q (.inl i) = 0
        simp [Q, hi]
    · exact (he (.inr (.inr j)) rfl).elim
  have hq : z ∘ residualIn H = Sum.elim (fun i => (d i : ℕ)) q := by
    funext l
    rcases l with i | (i | j)
    · change D i.val = d i
      simp [D, i.2]
    · change Q (.inl i.val) = _
      simp [Q, i.2]
    · rfl
  have hne : (fun l => ((withFillers N) (residualIn H l)).subtype (· ∉ H)) =
      withFillers (residual N H) := by
    funext l
    rcases l with i | (i | j)
    · ext x
      change x ∈ ({i.val} : Finset R).subtype (· ∉ H) ↔ x ∈ ({i} : Finset (Outside H))
      simp [Subtype.ext_iff]
    · rfl
    · rfl
  have hn : Fintype.card (Outside H) + H.card = Fintype.card R := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h := card_le_univ H
    omega
  have hs : (∑ l, restore H d q l) = ∑ l, z l := by
    rw [← hm, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [z, merge, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, add_assoc]
    rw [Fintype.sum_sum_type]
  have hs' := sum_reserved z H (residualIn H) (fillerIn H) hdis hg hz
  change (∑ l, z l) = (∑ l, (z ∘ residualIn H) l) + H.card at hs'
  rw [hq] at hs'
  conv at hs' => rhs; lhs; rw [Fintype.sum_sum_type]
  rw [← hm, hall_split N hN D hd Q]
  change (DemandHall (withFillers N) z ∧ (∑ l, merge D Q l) = _) ↔ _
  rw [hm, hs, hs', ← hn, Nat.add_right_cancel_iff]
  rw [hall_reserved_iff (withFillers N) z H (residualIn H) (fillerIn H)
    hdis (fun _ => rfl) hg hz, hne, hq]
  rfl

end Heavy
end ThawinrakRegroup
