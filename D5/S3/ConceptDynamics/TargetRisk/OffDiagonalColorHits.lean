/- GID: D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the sharp second-color hit loss of an arbitrary summary for ordered distinct pairs. -/

import Mathlib.Data.Fintype.Prod
import D5.S3.ConceptDynamics.TargetRisk.MaximumFactorCompatibleSubdomain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits

open Finset Function

universe u v w

variable {X : Type u} {Y : Type v} {M : Type w} [Fintype X]

/-- The finite set of positions whose colors belong to the designated set. -/
noncomputable def rows (f : X → Y) (A : Set Y) : Finset X := by
  classical
  exact univ.filter fun x => f x ∈ A

/-- The multiplicity of a color in the full carrier. -/
noncomputable def weight (f : X → Y) (y : Y) : ℕ := (rows f {y}).card

/-- Only realized colors can supply a positive hit count. -/
noncomputable def colors (f : X → Y) (B : Set Y) : Finset Y := by
  classical
  exact (univ.image f).filter fun y => y ∈ B

/-- The largest multiplicity among the allowed second colors. -/
noncomputable def maximum (f : X → Y) (B : Set Y) : ℕ :=
  (colors f B).sup (weight f)

/-- The set of allowed colors attaining the largest positive multiplicity. -/
noncomputable def modes (f : X → Y) (B : Set Y) : Finset Y := by
  classical
  exact (colors f B).filter fun y => weight f y = maximum f B

/-- The legal ordered pairs of positions, represented by a finite subtype. -/
def World (f : X → Y) (A B : Set Y) := {p : X × X // f p.1 ∈ A ∧ f p.2 ∈ B ∧ p.1 ≠ p.2}

noncomputable instance {f : X → Y} {A B : Set Y} : Fintype (World f A B) := by
  classical
  unfold World
  exact Subtype.fintype _

/-- Number of correctly predicted second colors among all equally weighted legal pairs. -/
noncomputable def hits (f : X → Y) (A B : Set Y) (h : Y → M) (predict : M → Y) : ℕ := by
  classical
  exact (univ.filter fun p : World f A B => predict (h (f p.val.1)) = f p.val.2).card

/-- An attained upper bound on the hit count of every decoder. -/
def Optimal (f : X → Y) (A B : Set Y) (h : Y → M) (n : ℕ) : Prop :=
  (∀ predict, hits f A B h predict ≤ n) ∧ ∃ predict, hits f A B h predict = n

variable {f : X → Y} {A B : Set Y}

private theorem mem_rows {x : X} :
    x ∈ rows f A ↔ f x ∈ A := by
  classical
  simp [rows]

private theorem mem_colors {y : Y} :
    y ∈ colors f B ↔ (∃ x, f x = y) ∧ y ∈ B := by
  classical
  simp [colors]

private theorem weight_pos {y : Y} : 0 < weight f y ↔ ∃ x, f x = y := by
  simp [weight, card_pos, Finset.Nonempty, mem_rows]

private theorem allowed_weight {y : Y} (hy : y ∈ B) : weight f y ≤ maximum f B := by
  classical
  by_cases hp : 0 < weight f y
  · exact le_sup (mem_colors.mpr ⟨weight_pos.mp hp, hy⟩)
  · omega

private theorem mem_modes {y : Y} :
    y ∈ modes f B ↔ y ∈ colors f B ∧ weight f y = maximum f B := by
  classical
  simp [modes]

private theorem modes_nonempty (h : (colors f B).Nonempty) : (modes f B).Nonempty := by
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup (colors f B) h (weight f)
  exact ⟨y, mem_modes.mpr ⟨hy, he.symm⟩⟩

/-- The count for a fixed guess on a designated set of first colors. -/
noncomputable def colorScore (f : X → Y) (A B : Set Y) (y : Y) : ℕ := by
  classical
  exact if y ∈ B then (rows f A).card * weight f y - (if y ∈ A then weight f y else 0) else 0

/-- Each blind guess counts the full rectangle of pairs and subtracts its diagonal. -/
theorem hits_constant (y : Y) :
    hits f A B (fun _ => ()) (fun _ => y) = colorScore f A B y := by
  classical
  let P := rows f A
  let Q := rows f {y}
  by_cases hy : y ∈ B
  · let R := (P ×ˢ Q).filter fun p => p.1 ≠ p.2
    have he : (univ.filter fun p : World f A B => y = f p.val.2).card = R.card := by
      refine card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hx, _, hn⟩ := p.property
        have hq : f p.val.2 = y := (mem_filter.mp hp).2.symm
        simp [R, P, Q, mem_rows, hx, hq, hn]
      · intro p _ q _ hp
        exact Subtype.ext hp
      · intro p hp
        have hr : (f p.1 ∈ A ∧ f p.2 = y) ∧ p.1 ≠ p.2 := by
          simpa [R, P, Q, mem_rows] using hp
        refine ⟨⟨p, hr.1.1, hr.1.2 ▸ hy, hr.2⟩, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, hr.1.2.symm⟩
    let Diag := (P ×ˢ Q).filter fun p => p.1 = p.2
    have hd : Diag.card = if y ∈ A then Q.card else 0 := by
      by_cases ha : y ∈ A
      · rw [ite_eq_left ha]
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          exact (mem_product.mp (mem_filter.mp hp).1).2
        · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hbd
          have hab := (mem_filter.mp hp).2
          have hcd := (mem_filter.mp hq).2
          change a = b at hab
          change c = d at hcd
          change b = d at hbd
          exact Prod.ext (hab.trans (hbd.trans hcd.symm)) hbd
        · intro x hx
          have hx' : f x = y := mem_rows.mp hx
          exact ⟨(x,x), by simp [Diag, P, Q, mem_rows, hx', ha], rfl⟩
      · rw [ite_eq_right ha]
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨a,b⟩ ha'
        have := mem_filter.mp ha'
        obtain ⟨hP,hQ⟩ := mem_product.mp this.1
        have hb : f b = y := mem_rows.mp hQ
        have hh : f a ∈ A := mem_rows.mp hP
        have hEq : a = b := this.2
        exact ha (by rw [← hb, ← hEq]; exact hh)
    have htotal := card_filter_add_card_filter_not (s := P ×ˢ Q) (p := fun p => p.1 = p.2)
    change Diag.card + R.card = (P ×ˢ Q).card at htotal
    rw [card_product, hd] at htotal
    unfold hits colorScore
    rw [ite_eq_left hy]
    change (univ.filter fun p : World f A B => y = f p.val.2).card =
      P.card * Q.card - if y ∈ A then Q.card else 0
    omega
  · simp only [hits, colorScore, ite_eq_right hy]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have he : y = f p.val.2 := (mem_filter.mp hp).2
    exact hy (he.symm ▸ p.property.2.1)

private theorem joint_count (h : Y → M) (b : M) (y : Y) :
    (by
      classical
      exact (univ.filter fun p : World f A B =>
        h (f p.val.1) = b ∧ f p.val.2 = y).card) =
      colorScore f (A ∩ {a | h a = b}) B y := by
  classical
  rw [← hits_constant]
  change (univ.filter fun p : World f A B => h (f p.val.1) = b ∧ f p.val.2 = y).card =
    (univ.filter fun p : World f (A ∩ {a | h a = b}) B => y = f p.val.2).card
  refine card_bij (fun p hp => ⟨p.val, ⟨p.property.1, (mem_filter.mp hp).2.1⟩,
    p.property.2⟩) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2.symm⟩
  · intro p _ q _ hq
    have e := congrArg (fun a : World f (A ∩ {a | h a = b}) B => a.val) hq
    exact Subtype.ext e
  · intro p hp
    refine ⟨⟨p.val, p.property.1.1, p.property.2⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, p.property.1.2, (mem_filter.mp hp).2.symm⟩

private theorem optimal_from_local [Nonempty Y] (h : Y → M) (value : M → ℕ)
    (upper : ∀ b y, colorScore f (A ∩ {a | h a = b}) B y ≤ value b)
    (attain : ∀ b, ∃ y, colorScore f (A ∩ {a | h a = b}) B y = value b) :
    Optimal f A B h (by
      classical
      exact ∑ b ∈ (rows f A).image (h ∘ f), value b) := by
  classical
  let S := World f A B
  let C : S → M := fun p => h (f p.val.1)
  let T : S → Y := fun p => f p.val.2
  let R := univ.image C
  let G := (rows f A).image (h ∘ f)
  let W : M → Finset S := fun b => univ.filter fun p => C p = b
  let count : M → Y → ℕ := fun b y => (univ.filter fun p => C p = b ∧ T p = y).card
  have hcount (b : M) (y : Y) : count b y = colorScore f (A ∩ {a | h a = b}) B y :=
    joint_count h b y
  have hv (b : M) : (W b).sup (fun p => count b (T p)) = value b := by
    apply le_antisymm
    · apply Finset.sup_le
      intro p _
      rw [hcount]
      exact upper _ _
    · obtain ⟨y, hy⟩ := attain b
      by_cases hzero : value b = 0
      · simp [hzero]
      · have hp : 0 < count b y := by rw [hcount, hy]; omega
        obtain ⟨p, hp⟩ := card_pos.mp hp
        have hm := (mem_filter.mp hp).2
        have hw : p ∈ W b := mem_filter.mpr ⟨mem_univ _, hm.1⟩
        calc
          value b = count b (T p) := by rw [hm.2, hcount, hy]
          _ ≤ (W b).sup (fun p => count b (T p)) := le_sup (f := fun p => count b (T p)) hw
  have hRG : R ⊆ G := by
    intro b hb
    obtain ⟨p, _, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨p.val.1, mem_rows.mpr p.property.1, rfl⟩
  have hs : (∑ b ∈ R, (W b).sup (fun p => count b (T p))) = ∑ b ∈ G, value b := by
    simp only [hv]
    apply sum_subset hRG
    intro b _ hb
    have w : W b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hb (mem_image.mpr ⟨p, mem_univ _, (mem_filter.mp hp).2⟩)
    rw [← hv b, w, sup_empty]
    rfl
  obtain ⟨bound, U, hU, he⟩ :=
    MaximumFactorCompatibleSubdomain.maximum_factor_compatible_subdomain C T
  change U.card = (∑ b ∈ R, (W b).sup (fun p => count b (T p))) at he
  rw [hs] at he
  have all (predict : M → Y) : hits f A B h predict ≤ ∑ b ∈ G, value b := by
    let P := univ.filter fun p : S => predict (C p) = T p
    have hp : FactorsThrough (fun p : {x // x ∈ P} => T p.val)
        (fun p : {x // x ∈ P} => C p.val) := by
      intro p q heq
      change C p.val = C q.val at heq
      change T p.val = T q.val
      rw [← (mem_filter.mp p.property).2, ← (mem_filter.mp q.property).2, heq]
    have hb := bound P hp
    change P.card ≤ (∑ b ∈ R, (W b).sup (fun p => count b (T p))) at hb
    rw [hs] at hb
    exact hb
  refine ⟨all, ?_⟩
  have ⟨decode, hdecode⟩ := (factorsThrough_iff (fun p : {x // x ∈ U} => T p.val)).mp hU
  refine ⟨decode, le_antisymm (all _) ?_⟩
  rw [← he]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (congrFun hdecode ⟨p,hp⟩).symm⟩

private def Covers (f : X → Y) (A B : Set Y) : Prop :=
  ∀ y ∈ modes f B, y ∈ A

private noncomputable def localScore (f : X → Y) (A B : Set Y) : ℕ := by
  classical
  exact (rows f A).card * maximum f B - if Covers f A B then maximum f B else 0

private theorem weight_le_rows {y : Y} (hy : y ∈ A) : weight f y ≤ (rows f A).card := by
  apply card_le_card
  intro x hx
  have he : f x = y := mem_rows.mp hx
  exact mem_rows.mpr (he.symm ▸ hy)

private theorem maximum_pos (h : (colors f B).Nonempty) : 0 < maximum f B := by
  obtain ⟨y, hy⟩ := h
  exact (weight_pos.mpr (mem_colors.mp hy).1).trans_le (le_sup hy)

private theorem mode_allowed {y : Y} (hy : y ∈ modes f B) : y ∈ B :=
  (mem_colors.mp (mem_modes.mp hy).1).2

private theorem maxRow_le (h : (colors f B).Nonempty) (ha : Covers f A B) :
    maximum f B ≤ (rows f A).card := by
  obtain ⟨y, hy⟩ := modes_nonempty h
  rw [← (mem_modes.mp hy).2]
  exact weight_le_rows (ha y hy)

private theorem local_optimum (h : (colors f B).Nonempty) :
    (∀ y, colorScore f A B y ≤ localScore f A B) ∧
    (∃ y, colorScore f A B y = localScore f A B) := by
  classical
  have hm := maximum_pos h
  have upper (y : Y) (hy : y ∈ B) := allowed_weight (f := f) hy
  by_cases hc : Covers f A B
  · have hD := maxRow_le h hc
    obtain ⟨t, ht⟩ := modes_nonempty h
    have htW := (mem_modes.mp ht).2
    refine ⟨?_, t, ?_⟩
    · intro y
      by_cases hy : y ∈ B
      · by_cases hyT : y ∈ modes f B
        · simp [colorScore, localScore, hc, hy, hc y hyT, (mem_modes.mp hyT).2]
        · have hlt : weight f y < maximum f B := by
            refine lt_of_le_of_ne (upper y hy) fun he => ?_
            exact hyT (mem_modes.mpr ⟨mem_colors.mpr ⟨weight_pos.mp (he ▸ hm), hy⟩, he⟩)
          have hmul := Nat.mul_le_mul_left (rows f A).card (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
          simp only [colorScore, localScore, ite_eq_left hy, ite_eq_left hc]
          omega
      · simp [colorScore, hy]
    · simp [colorScore, localScore, hc, mode_allowed ht, hc t ht, htW]
  · obtain ⟨t, ht, hta⟩ : ∃ t ∈ modes f B, t ∉ A := by
      simpa only [Covers, not_forall, not_imp, exists_prop] using hc
    have htW := (mem_modes.mp ht).2
    have hn : ¬ Covers f A B := fun hh => hta (hh t ht)
    refine ⟨?_, t, ?_⟩
    · intro y
      by_cases hy : y ∈ B
      · simp only [colorScore, localScore, ite_eq_left hy, ite_eq_right hn, Nat.sub_zero]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (upper y hy))
      · simp [colorScore, hy]
    · simp [colorScore, localScore, hn, mode_allowed ht, hta, htW]

/-- Every maximizing second color is admitted first and has the same observation. -/
def CommonMode (f : X → Y) (A B : Set Y) (h : Y → M) : Prop :=
  ∃ b, ∀ y ∈ modes f B, y ∈ A ∧ h y = b

private theorem group_rows (h : Y → M) (b : M) :
    rows f (A ∩ {a | h a = b}) = (by
      classical
      exact (rows f A).filter fun x => (h ∘ f) x = b) := by
  classical
  ext x
  rw [mem_filter, mem_rows, mem_rows]
  rfl

/-- Exact and attained best hit count for an arbitrary summary of the first color. -/
theorem summary_optimum (h : Y → M) (available : Nonempty (M → Y)) :
    Optimal f A B h (by
      classical
      exact (rows f A).card * maximum f B - if CommonMode f A B h then maximum f B else 0) := by
  classical
  by_cases hB : (colors f B).Nonempty
  swap
  · have hz : colors f B = ∅ := not_nonempty_iff_eq_empty.mp hB
    have hm : maximum f B = 0 := by simp [maximum, hz]
    simp only [hm, Nat.mul_zero, Nat.zero_sub]
    have hzero (predict : M → Y) : hits f A B h predict = 0 := by
      unfold hits
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p _
      have hp : f p.val.2 ∈ colors f B :=
        mem_colors.mpr ⟨⟨p.val.2, rfl⟩, p.property.2.1⟩
      simp [hz] at hp
    obtain ⟨predict⟩ := available
    exact ⟨fun g => (hzero g).le, predict, hzero predict⟩
  let m := maximum f B
  let G := (rows f A).image (h ∘ f)
  let S (b : M) : Set Y := A ∩ {a | h a = b}
  let charge (b : M) : ℕ := if Covers f (S b) B then m else 0
  obtain ⟨t, ht⟩ := modes_nonempty hB
  have hcharge (b : M) : charge b ≤ (rows f (S b)).card * m := by
    by_cases hc : Covers f (S b) B
    · rw [show charge b = m from ite_eq_left hc]
      exact Nat.le_mul_of_pos_left _ ((maximum_pos hB).trans_le (maxRow_le hB hc))
    · simp [charge, hc]
  have htotal : (∑ b ∈ G, (rows f (S b)).card) = (rows f A).card := by
    simpa only [S, group_rows] using (card_eq_sum_card_image (h ∘ f) (rows f A)).symm
  have hs : (∑ b ∈ G, charge b) = if CommonMode f A B h then m else 0 := by
    by_cases hc : CommonMode f A B h
    · rw [ite_eq_left hc]
      obtain ⟨b, hb⟩ := hc
      have hc : Covers f (S b) B := hb
      have hmem : b ∈ G := by
        obtain ⟨x, hx⟩ := (mem_colors.mp (mem_modes.mp ht).1).1
        exact mem_image.mpr ⟨x, mem_rows.mpr (hx.symm ▸ (hb t ht).1),
          by change h (f x) = b; rw [hx]; exact (hb t ht).2⟩
      rw [sum_eq_single b, show charge b = m from ite_eq_left hc]
      · intro c _ hcb
        have hn : ¬ Covers f (S c) B := by
          intro hn
          exact hcb (((hn t ht).2).symm.trans (hb t ht).2)
        simp [charge, hn]
      · exact fun hn => (hn hmem).elim
    · rw [ite_eq_right hc]
      apply sum_eq_zero
      intro b _
      have hn : ¬ Covers f (S b) B := fun hb => hc ⟨b, hb⟩
      simp [charge, hn]
  have he : (∑ b ∈ G, localScore f (S b) B) =
      (rows f A).card * m - if CommonMode f A B h then m else 0 := by
    change (∑ b ∈ G, ((rows f (S b)).card * m - charge b)) = _
    rw [sum_tsub_distrib G (fun b _ => hcharge b), ← sum_mul, htotal, hs]
  have hn : Nonempty Y := ⟨t⟩
  have opt := @optimal_from_local X Y M _ f A B hn h (fun b => localScore f (S b) B)
    (fun b => (local_optimum (A := S b) hB).1) (fun b => (local_optimum (A := S b) hB).2)
  change Optimal f A B h (∑ b ∈ G, localScore f (S b) B) at opt
  rw [he] at opt
  exact opt

private theorem optimal_unique (h : Y → M) {k l : ℕ}
    (hk : Optimal f A B h k) (hl : Optimal f A B h l) : k = l := by
  obtain ⟨pk, hpk⟩ := hk.2
  obtain ⟨pl, hpl⟩ := hl.2
  exact le_antisymm (hpk ▸ hl.1 pk) (hpl ▸ hk.1 pl)

private theorem common_id (hB : (colors f B).Nonempty) (h : Y → M) :
    CommonMode f A B id ↔ CommonMode f A B h ∧ (modes f B).card ≤ 1 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨⟨h b, fun y hy => ⟨(hb y hy).1, congrArg h (hb y hy).2⟩⟩, ?_⟩
    exact card_le_one.mpr fun y hy z hz => ((hb y hy).2).trans (hb z hz).2.symm
  · rintro ⟨⟨b, hb⟩, hcard⟩
    obtain ⟨t, ht⟩ := modes_nonempty hB
    exact ⟨t, fun y hy => ⟨(hb y hy).1, card_le_one.mp hcard y hy t ht⟩⟩

/-- The loss from summarizing the first color is the largest multiplicity
exactly in the tied case when the maximizing colors are all admitted first
and share a message. Otherwise the two optimum hit counts agree. -/
theorem hit_loss (hB : (colors f B).Nonempty) (h : Y → M) (full reduced : ℕ)
    (hf : Optimal f A B id full) (hr : Optimal f A B h reduced) :
    (full = reduced + maximum f B ↔ (modes f B).Nontrivial ∧ CommonMode f A B h) ∧
      (full = reduced ↔ ¬ ((modes f B).Nontrivial ∧ CommonMode f A B h)) := by
  classical
  have heF := optimal_unique id hf (summary_optimum id ⟨hf.2.choose⟩)
  have heR := optimal_unique h hr (summary_optimum h ⟨hr.2.choose⟩)
  rw [heF, heR, common_id hB h, ← one_lt_card_iff_nontrivial]
  have hm := maximum_pos hB
  by_cases hc : CommonMode f A B h
  · have hd : maximum f B ≤ (rows f A).card := by
      obtain ⟨b, hb⟩ := hc
      exact maxRow_le hB (fun y hy => (hb y hy).1)
    have hb := Nat.le_mul_of_pos_left (maximum f B) ((maximum_pos hB).trans_le hd)
    by_cases ht : 1 < (modes f B).card
    · have hn : ¬ (modes f B).card ≤ 1 := not_le_of_gt ht
      simp [hc, ht, hn, Nat.sub_add_cancel hb]
      omega
    · have hle := Nat.le_of_not_gt ht
      simp [hc, ht, hle]
      omega
  · simp [hc]
    omega

end D5.S3.ConceptDynamics.TargetRisk.OffDiagonalColorHits
