/- GID: D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubsetSums/SignedSubsetBounds
   mirror-E: none(waiver:symbolic-two-weight-sign-bounds)
   anchors: []
   utility: none
   digest: Sharp failure counts for two strict sign tests on the triple and quadruple layers. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Omega original.

Sharp sign bounds for the three- and four-element subsets of six labels.
The upper bounds use an antichain of failures and the incidence sets of its
members. The directional inequalities also use the consequences of a direction
in which every adjoining step succeeds.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds

open Finset
open scoped BigOperators

/-- A fixed labeling of the six-element carrier. -/
abbrev Ground := Fin 6
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign test on the two relevant layers. On triples the product must
be strictly negative, and on quadruples it must be strictly positive. -/
noncomputable def Success (u v : Ground → K) (S : Finset Ground) : Prop :=
  let p := (∑ i ∈ S, u i) * (∑ i ∈ S, v i)
  if S.card = 3 then p < 0 else 0 < p

omit [IsStrictOrderedRing K] in
private theorem triple (u v : Ground → K) (S : Finset Ground) (h : S.card = 3) :
    Success u v S ↔ (∑ i ∈ S, u i) * (∑ i ∈ S, v i) < 0 := by
  simp [Success,h]

omit [IsStrictOrderedRing K] in
private theorem quad (u v : Ground → K) (S : Finset Ground) (h : S.card = 4) :
    Success u v S ↔ 0 < (∑ i ∈ S, u i) * (∑ i ∈ S, v i) := by
  simp [Success,h]

private theorem add_mixed (u v : Ground → K) {a b : Ground} {T : Finset Ground}
    (ha : a ∉ T) (hb : b ∉ T) (hT : T.card = 3)
    (hua : 0 ≤ u a) (hva : v a ≤ 0) (hub : u b ≤ 0) (hvb : 0 ≤ v b) :
    ∃ S : Finset Ground, (S = T ∨ S = insert a T ∨ S = insert b T) ∧
      (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S := by
  by_cases h : Success u v T
  · rcases mul_neg_iff.mp ((triple u v T hT).mp h) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hTa : (insert a T).card = 4 := by rw [card_insert_of_notMem ha,hT]
      refine ⟨insert a T, Or.inr (Or.inl rfl), Or.inr hTa, ?_⟩
      rw [quad u v _ hTa, sum_insert ha,sum_insert ha]
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
        (add_pos_of_nonneg_of_pos hua hu).le (add_neg_of_nonpos_of_neg hva hv).le)
    · have hTb : (insert b T).card = 4 := by rw [card_insert_of_notMem hb,hT]
      refine ⟨insert b T, Or.inr (Or.inr rfl), Or.inr hTb, ?_⟩
      rw [quad u v _ hTb,sum_insert hb,sum_insert hb]
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (add_neg_of_nonpos_of_neg hub hu).le (add_pos_of_nonneg_of_pos hvb hv).le)
  · exact ⟨T, Or.inl rfl, Or.inl hT,h⟩

private theorem erase_equal (u v : Ground → K) {a b : Ground} {Q : Finset Ground}
    (ha : a ∈ Q) (hb : b ∈ Q) (hQ : Q.card = 4)
    (hua : 0 ≤ u a) (hva : 0 ≤ v a) (hub : u b ≤ 0) (hvb : v b ≤ 0) :
    ∃ S : Finset Ground, (S = Q ∨ S = Q.erase a ∨ S = Q.erase b) ∧
      (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S := by
  by_cases h : Success u v Q
  · rcases mul_pos_iff.mp ((quad u v Q hQ).mp h) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hTb : (Q.erase b).card = 3 := by simp [card_erase_of_mem hb,hQ]
      refine ⟨Q.erase b, Or.inr (Or.inr rfl), Or.inl hTb, ?_⟩
      rw [triple u v _ hTb]
      have he (w : Ground → K) := sum_erase_add Q w hb
      exact not_lt_of_ge (mul_nonneg (by linarith only [hu,hub,he u])
        (by linarith only [hv,hvb,he v]))
    · have hTa : (Q.erase a).card = 3 := by simp [card_erase_of_mem ha,hQ]
      refine ⟨Q.erase a, Or.inr (Or.inl rfl), Or.inl hTa, ?_⟩
      rw [triple u v _ hTa]
      have he (w : Ground → K) := sum_erase_add Q w ha
      exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
        (by linarith only [hu,hua,he u]) (by linarith only [hv,hva,he v]))
  · exact ⟨Q,Or.inl rfl,Or.inr hQ,h⟩

omit [IsStrictOrderedRing K] in
private theorem fromTraces (u v : Ground → K) (B : Finset Ground)
    (traces : Finset (Finset Ground)) (hc : 4 ≤ traces.card)
    (equalSize : ∀ R ∈ traces, ∀ T ∈ traces, R.card = T.card)
    (chooseFailure : ∀ T ∈ traces, ∃ S : Finset Ground, S \ B = T ∧
      (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S) :
    ∃ F : Finset (Finset Ground), 4 ≤ F.card ∧
      (∀ S ∈ F, (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S) ∧
      (∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ⊆ T → S = T) := by
  classical
  let select (T : traces) := Classical.choose (chooseFailure T T.property)
  have spec (T : traces) := Classical.choose_spec (chooseFailure T T.property)
  have inj : Function.Injective select := by
    intro R T h
    apply Subtype.ext
    exact ((spec R).1.symm.trans (congrArg (fun S => S \ B) h)).trans (spec T).1
  let F := traces.attach.map ⟨select,inj⟩
  refine ⟨F, by simpa [F] using hc, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, _, rfl⟩ := mem_map.mp hS
    exact (spec T).2
  · intro S hS T hT hST
    obtain ⟨R, _, rfl⟩ := mem_map.mp hS
    obtain ⟨U, _, rfl⟩ := mem_map.mp hT
    change select R ⊆ select U at hST
    have hsub : R.val ⊆ U.val := by
      rw [← (spec R).1, ← (spec U).1]
      exact sdiff_subset_sdiff_left _ hST
    have h : R = U := Subtype.ext (eq_of_subset_of_card_le hsub
      (equalSize U U.property R R.property).le)
    change select R = select U
    exact congrArg select h

private theorem outside_pair_card (a b : Ground) (h : a ≠ b) :
    (univ \ {a,b}).card = 4 := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair h,Fintype.card_fin]

private theorem mixed (u v : Ground → K) (a b : Ground) (hne : a ≠ b)
    (hua : 0 ≤ u a) (hva : v a ≤ 0) (hub : u b ≤ 0) (hvb : 0 ≤ v b) :
    ∃ F : Finset (Finset Ground), 4 ≤ F.card ∧
      (∀ S ∈ F, (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S) ∧
      (∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ⊆ T → S = T) := by
  let B : Finset Ground := {a,b}
  apply fromTraces u v B ((univ \ B).powersetCard 3)
  · rw [card_powersetCard,outside_pair_card a b hne]
    decide
  · intro R hR T hT
    rw [(mem_powersetCard.mp hR).2,(mem_powersetCard.mp hT).2]
  · intro T hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    have ha : a ∉ T := fun h => (mem_sdiff.mp (hsub h)).2 (by simp [B])
    have hb : b ∉ T := fun h => (mem_sdiff.mp (hsub h)).2 (by simp [B])
    have hdis : Disjoint T B := (subset_sdiff.mp hsub).2
    obtain ⟨S,hS,hs⟩ := add_mixed u v ha hb hcard hua hva hub hvb
    refine ⟨S, ?_, hs⟩
    rcases hS with rfl | rfl | rfl
    · exact Finset.sdiff_eq_self_iff_disjoint.mpr hdis
    · rw [insert_sdiff_of_mem _ (by simp [B]), Finset.sdiff_eq_self_iff_disjoint.mpr hdis]
    · rw [insert_sdiff_of_mem _ (by simp [B]), Finset.sdiff_eq_self_iff_disjoint.mpr hdis]

private theorem equalSigns (u v : Ground → K) (a b : Ground) (hne : a ≠ b)
    (hua : 0 ≤ u a) (hva : 0 ≤ v a) (hub : u b ≤ 0) (hvb : v b ≤ 0) :
    ∃ F : Finset (Finset Ground), 4 ≤ F.card ∧
      (∀ S ∈ F, (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S) ∧
      (∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ⊆ T → S = T) := by
  let B : Finset Ground := {a,b}
  apply fromTraces u v B ((univ \ B).powersetCard 2)
  · rw [card_powersetCard,outside_pair_card a b hne]
    decide
  · intro R hR T hT
    rw [(mem_powersetCard.mp hR).2,(mem_powersetCard.mp hT).2]
  · intro T hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    have hdis : Disjoint T B := (subset_sdiff.mp hsub).2
    let Q := T ∪ B
    have ha : a ∈ Q := mem_union_right _ (by simp [B])
    have hb : b ∈ Q := mem_union_right _ (by simp [B])
    have hQ : Q.card = 4 := by rw [card_union_of_disjoint hdis,hcard,card_pair hne]
    obtain ⟨S,hS,hs⟩ := erase_equal u v ha hb hQ hua hva hub hvb
    refine ⟨S, ?_, hs⟩
    have he (c : Ground) (hc : c ∈ B) : (Q.erase c) \ B = Q \ B := by
      ext i
      simp only [mem_sdiff,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun e => h.2 (e.symm ▸ hc),h.1⟩,h.2⟩⟩
    rcases hS with rfl | rfl | rfl
    · exact union_sdiff_cancel_right hdis
    · rw [he _ (by simp [B])]
      exact union_sdiff_cancel_right hdis
    · rw [he _ (by simp [B])]
      exact union_sdiff_cancel_right hdis

private def FailureFamily (u v : Ground → K) : Prop :=
  ∃ F : Finset (Finset Ground), 4 ≤ F.card ∧
    (∀ S ∈ F, (S.card = 3 ∨ S.card = 4) ∧ ¬ Success u v S) ∧
    (∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ⊆ T → S = T)

omit [IsStrictOrderedRing K] in
private theorem transfer {u v u' v' : Ground → K}
    (h : ∀ S : Finset Ground, Success u v S ↔ Success u' v' S) :
    FailureFamily u v → FailureFamily u' v' := by
  rintro ⟨F,hF,hmem,hanti⟩
  exact ⟨F,hF,fun S hS => ⟨(hmem S hS).1, (h S).not.mp (hmem S hS).2⟩,hanti⟩

omit [IsStrictOrderedRing K] in
private theorem swapSuccess (u v : Ground → K) (S : Finset Ground) :
    Success u v S ↔ Success v u S := by
  simp [Success,mul_comm]

omit [IsStrictOrderedRing K] in
private theorem negSuccess (u v : Ground → K) (S : Finset Ground) :
    Success u v S ↔ Success (-u) (-v) S := by
  simp [Success,Finset.sum_neg_distrib]

private theorem nonnegFirst (u v : Ground → K) (hu : ∀ i, 0 ≤ u i) :
    FailureFamily u v := by
  by_cases hv : ∃ a, v a ≤ 0
  · obtain ⟨a,ha⟩ := hv
    let B : Finset Ground := {a}
    apply fromTraces u v B ((univ \ B).powersetCard 3)
    · have hC : (univ \ B).card = 5 := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        simp [B]
      rw [card_powersetCard,hC]
      decide
    · intro R hR T hT
      rw [(mem_powersetCard.mp hR).2,(mem_powersetCard.mp hT).2]
    · intro T hT
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
      have hnot : a ∉ T := fun h => (mem_sdiff.mp (hsub h)).2 (by simp [B])
      have htrace : T \ B = T := Finset.sdiff_eq_self_iff_disjoint.mpr
        ((subset_sdiff.mp hsub).2)
      by_cases h : Success u v T
      · have hvT : (∑ i ∈ T, v i) < 0 := by
          rcases mul_neg_iff.mp ((triple u v T hcard).mp h) with h | h
          · exact h.2
          · exact (not_lt_of_ge (sum_nonneg (fun i _ => hu i)) h.1).elim
        have hi : (insert a T).card = 4 := by rw [card_insert_of_notMem hnot,hcard]
        refine ⟨insert a T, ?_, Or.inr hi, ?_⟩
        · rw [insert_sdiff_of_mem _ (by simp [B]), htrace]
        · rw [quad u v _ hi, sum_insert hnot, sum_insert hnot]
          exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
            (add_nonneg (hu a) (sum_nonneg (fun i _ => hu i)))
            (add_neg_of_nonpos_of_neg ha hvT).le)
      · exact ⟨T,htrace,Or.inl hcard,h⟩
  · have hv' (i : Ground) : 0 ≤ v i := (lt_of_not_ge (fun h => hv ⟨i,h⟩)).le
    let F := (univ : Finset Ground).powersetCard 3
    refine ⟨F, by decide, ?_, ?_⟩
    · intro S hS
      have hc := (mem_powersetCard.mp hS).2
      exact ⟨Or.inl hc, fun h => (not_lt_of_ge
        (mul_nonneg (sum_nonneg (fun i _ => hu i)) (sum_nonneg (fun i _ => hv' i))))
          ((triple u v S hc).mp h)⟩
    · intro S hS T hT hsub
      exact eq_of_subset_of_card_le hsub
        (by rw [(mem_powersetCard.mp hT).2,(mem_powersetCard.mp hS).2])

private theorem failure_antichain (u v : Ground → K) : FailureFamily u v := by
  by_cases hmix : (∃ a, 0 ≤ u a ∧ v a < 0) ∧ (∃ b, u b < 0 ∧ 0 ≤ v b)
  · obtain ⟨⟨a,hua,hva⟩,b,hub,hvb⟩ := hmix
    exact mixed u v a b (fun e => (not_lt_of_ge (e ▸ hua)) hub) hua hva.le hub.le hvb
  by_cases heq : (∃ a, 0 ≤ u a ∧ 0 ≤ v a) ∧ (∃ b, u b < 0 ∧ v b < 0)
  · obtain ⟨⟨a,hua,hva⟩,b,hub,hvb⟩ := heq
    exact equalSigns u v a b (fun e => (not_lt_of_ge (e ▸ hua)) hub)
      hua hva hub.le hvb.le
  by_cases hu : ∀ i, 0 ≤ u i
  · exact nonnegFirst u v hu
  by_cases hnu : ∀ i, u i ≤ 0
  · exact transfer (fun S => (negSuccess u v S).symm)
      (nonnegFirst (-u) (-v) (by simpa using hnu))
  by_cases hv : ∀ i, 0 ≤ v i
  · exact transfer (swapSuccess v u) (nonnegFirst v u hv)
  by_cases hnv : ∀ i, v i ≤ 0
  · exact transfer (fun S => (negSuccess u v S).symm)
      (transfer (swapSuccess (-v) (-u)) (nonnegFirst (-v) (-u) (by simpa using hnv)))
  push Not at hu hnu hv hnv
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hnu
  obtain ⟨c,hc⟩ := hv
  obtain ⟨d,hd⟩ := hnv
  by_cases hva : 0 ≤ v a
  · have hvb : 0 ≤ v b := le_of_not_gt (fun h => hmix ⟨⟨b,hb.le,h⟩,a,ha,hva⟩)
    exact (heq ⟨⟨b,hb.le,hvb⟩,c,lt_of_not_ge
      (fun h => hmix ⟨⟨c,h,hc⟩,a,ha,hva⟩),hc⟩).elim
  · have hub : v a < 0 := lt_of_not_ge hva
    have hvb : v b < 0 := lt_of_not_ge (fun h => heq ⟨⟨b,hb.le,h⟩,a,ha,hub⟩)
    exact (heq ⟨⟨d,le_of_not_gt (fun h => hmix ⟨⟨b,hb.le,hvb⟩,d,h,hd.le⟩),hd.le⟩,
      a,ha,hub⟩).elim

/-- The two layers of the subset lattice. -/
def layers : Finset (Finset Ground) :=
  (univ.powersetCard 3) ∪ (univ.powersetCard 4)

/-- The three-element subsets that avoid the added index. -/
def starts (b : Ground) : Finset (Finset Ground) := (univ.erase b).powersetCard 3

/-- Edges represented by their added index and lower endpoint. -/
def edges (r : Ground) : Finset (Σ _ : Ground, Finset Ground) :=
  (univ.erase r).sigma starts

private theorem mem_layers (S : Finset Ground) : S ∈ layers ↔ S.card = 3 ∨ S.card = 4 := by
  simp [layers]

private theorem mem_edges (r b : Ground) (T : Finset Ground) :
    (⟨b,T⟩ : Σ _ : Ground, Finset Ground) ∈ edges r ↔ b ≠ r ∧ b ∉ T ∧ T.card = 3 := by
  simp only [edges, starts, mem_sigma, mem_erase, mem_univ, and_true, mem_powersetCard]
  have h : T ⊆ univ.erase b ↔ b ∉ T := by
    constructor
    · exact fun h hb => (mem_erase.mp (h hb)).1 rfl
    · exact fun h i hi => mem_erase.mpr ⟨fun e => h (e ▸ hi), mem_univ _⟩
  rw [h]

private theorem card_layers : layers.card = 35 := by
  have h : Disjoint ((univ : Finset Ground).powersetCard 3) (univ.powersetCard 4) := by
    refine disjoint_left.mpr fun S hS hT => ?_
    have h₁ := (mem_powersetCard.mp hS).2
    have h₂ := (mem_powersetCard.mp hT).2
    omega
  unfold layers
  rw [card_union_of_disjoint h,card_powersetCard,card_powersetCard,card_univ]
  decide

private theorem card_starts (b : Ground) : (starts b).card = 10 := by
  rw [starts,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
  decide

private theorem card_edges (r : Ground) : (edges r).card = 50 := by
  rw [edges,card_sigma]
  simp only [card_starts,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul]
  decide

/-- Whether both endpoints of an adjacent pair are successful. -/
def EdgeSuccess (u v : Ground → K) (e : Σ _ : Ground, Finset Ground) : Prop :=
  Success u v e.2 ∧ Success u v (insert e.1 e.2)

private def Incides (S : Finset Ground) (e : Σ _ : Ground, Finset Ground) : Prop :=
  S = e.2 ∨ S = insert e.1 e.2

private instance (S : Finset Ground) (e : Σ _ : Ground, Finset Ground) :
    Decidable (Incides S e) := by unfold Incides; infer_instance

private def incident (r : Ground) (S : Finset Ground) : Finset (Σ _ : Ground, Finset Ground) :=
  (edges r).filter (Incides S)

private theorem incident_lower (r : Ground) (S : Finset Ground) (hS : S ∈ layers) :
    2 ≤ (incident r S).card := by
  rcases (mem_layers S).mp hS with h₃ | h₄
  · let B := univ \ insert r S
    have hB : 2 ≤ B.card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := card_insert_le r S
      omega
    let f (b : Ground) : (Σ _ : Ground, Finset Ground) := ⟨b,S⟩
    have hi : Function.Injective f := fun _ _ h => congrArg Sigma.fst h
    have hle : B.image f ⊆ incident r S := by
      intro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      have hm : b ≠ r ∧ b ∉ S := by simpa [B,not_or] using (mem_sdiff.mp hb).2
      exact mem_filter.mpr ⟨(mem_edges r b S).mpr ⟨hm.1,hm.2,h₃⟩,Or.inl rfl⟩
    have h := card_le_card hle
    rw [card_image_of_injective _ hi] at h
    exact hB.trans h
  · let B := S.erase r
    have hB : 2 ≤ B.card := by
      by_cases hr : r ∈ S
      · dsimp only [B]
        rw [card_erase_of_mem hr,h₄]
        decide
      · dsimp only [B]
        rw [erase_eq_of_notMem hr,h₄]
        decide
    let f (b : Ground) : (Σ _ : Ground, Finset Ground) := ⟨b,S.erase b⟩
    have hi : Function.Injective f := fun _ _ h => congrArg Sigma.fst h
    have hle : B.image f ⊆ incident r S := by
      intro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      obtain ⟨hbr,hbS⟩ := mem_erase.mp hb
      have hh : (S.erase b).card = 3 := by rw [card_erase_of_mem hbS,h₄]
      exact mem_filter.mpr ⟨(mem_edges r b _).mpr ⟨hbr,notMem_erase _ _,hh⟩,
        Or.inr (insert_erase hbS).symm⟩
    have h := card_le_card hle
    rw [card_image_of_injective _ hi] at h
    exact hB.trans h

private theorem disjoint_incident (r : Ground) (F : Finset (Finset Ground))
    (hanti : ∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ⊆ T → S = T)
    {S T : Finset Ground} (hS : S ∈ F) (hT : T ∈ F) (hne : S ≠ T) :
    Disjoint (incident r S) (incident r T) := by
  refine disjoint_left.mpr ?_
  rintro ⟨b,U⟩ hs ht
  rcases (mem_filter.mp hs).2 with (rfl|rfl) <;> rcases (mem_filter.mp ht).2 with (rfl|rfl)
  · exact hne rfl
  · exact hne (hanti hS hT (subset_insert _ _))
  · exact hne (hanti hT hS (subset_insert _ _)).symm
  · exact hne rfl

noncomputable def successfulSets (u v : Ground → K) : Finset (Finset Ground) := by
  classical exact layers.filter (Success u v)

noncomputable def successfulEdges (u v : Ground → K) (r : Ground) :
    Finset (Σ _ : Ground, Finset Ground) := by
  classical exact (edges r).filter (EdgeSuccess u v)

/-- The set bound and the excluded-direction edge bound hold simultaneously. -/
theorem success_bounds (u v : Ground → K) (r : Ground) :
    (successfulSets u v).card ≤ 31 ∧ (successfulEdges u v r).card ≤ 42 ∧
      layers.card = 35 ∧ ((univ.erase r).sigma starts).card = 50 := by
  classical
  obtain ⟨F,hF,hmem,hanti⟩ := failure_antichain u v
  refine ⟨?_, ?_, card_layers, card_edges r⟩
  · have hFS : F ⊆ layers \ successfulSets u v := by
      intro S hS
      exact mem_sdiff.mpr ⟨(mem_layers _).mpr (hmem _ hS).1,
        fun hs => (hmem _ hS).2 (mem_filter.mp hs).2⟩
    have hsets := hF.trans (card_le_card hFS)
    have hsubset : successfulSets u v ⊆ layers := filter_subset _ _
    rw [card_sdiff_of_subset hsubset,card_layers] at hsets
    omega
  · have hFE : F.biUnion (incident r) ⊆ edges r \ successfulEdges u v r := by
      intro e he
      obtain ⟨S,hS,hI⟩ := mem_biUnion.mp he
      obtain ⟨he,hi⟩ := mem_filter.mp hI
      refine mem_sdiff.mpr ⟨he,fun h => (hmem S hS).2 ?_⟩
      have good := (mem_filter.mp h).2
      rcases hi with rfl | rfl
      · exact good.1
      · exact good.2
    have hcard : 8 ≤ (F.biUnion (incident r)).card := by
      rw [card_biUnion (fun S hS T hT hne => disjoint_incident r F hanti hS hT hne)]
      calc
        8 ≤ F.card * 2 := by omega
        _ = ∑ _ ∈ F, 2 := by simp
        _ ≤ _ := sum_le_sum (fun S hS => incident_lower r S ((mem_layers _).mpr (hmem _ hS).1))
    have hedges := hcard.trans (card_le_card hFE)
    have hesub : successfulEdges u v r ⊆ edges r := filter_subset _ _
    rw [card_sdiff_of_subset hesub,card_edges] at hedges
    omega

/-- Count failures among all pairs with this added index. -/
noncomputable def missed (u v : Ground → K) (b : Ground) : ℕ := by
  classical exact ((starts b).filter (fun T => ¬ EdgeSuccess u v ⟨b,T⟩)).card

omit [IsStrictOrderedRing K] in
private theorem miss_lower (u v : Ground → K) (b : Ground) (F : Finset (Finset Ground))
    (hf : ∀ T ∈ F, T ∈ starts b ∧ ¬ EdgeSuccess u v ⟨b,T⟩) :
    F.card ≤ missed u v b := by
  classical
  exact card_le_card fun T ht => mem_filter.mpr (hf T ht)

private theorem mem_starts (b : Ground) (T : Finset Ground) :
    T ∈ starts b ↔ b ∉ T ∧ T.card = 3 := by
  rw [starts, mem_powersetCard]
  have h : T ⊆ univ.erase b ↔ b ∉ T := by
    constructor
    · exact fun h hb => (mem_erase.mp (h hb)).1 rfl
    · exact fun h i hi => mem_erase.mpr ⟨fun e => h (e ▸ hi), mem_univ _⟩
  rw [h]

private theorem unanimous_faces (u : Ground → K) (Q : Finset Ground) (hQ : Q.card = 4)
    (h : ∀ a ∈ Q, 0 < ∑ j ∈ Q.erase a, u j) : 0 < ∑ j ∈ Q, u j := by
  have nonempty := card_pos.mp (by omega : 0 < Q.card)
  have hp := sum_pos (fun a ha => h a ha) nonempty
  have he (a : Ground) (ha : a ∈ Q) :
      (∑ j ∈ Q.erase a, u j) = (∑ j ∈ Q, u j) - u a := by
    rw [eq_sub_iff_add_eq]
    exact sum_erase_add Q u ha
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,hQ] at hp
  norm_num at hp
  linarith only [hp]

private theorem same_sign_faces (u v : Ground → K) (Q : Finset Ground) (hQ : Q.card = 4)
    (h : ∀ a ∈ Q, (∑ j ∈ Q.erase a, u j) < 0 ∧ 0 < ∑ j ∈ Q.erase a, v j) :
    ¬ Success u v Q := by
  rw [quad u v Q hQ]
  have hu := unanimous_faces (-u) Q hQ (by
    intro a ha
    simpa [sum_neg_distrib] using (h a ha).1)
  have hv := unanimous_faces v Q hQ (fun a ha => (h a ha).2)
  simp only [Pi.neg_apply,sum_neg_distrib,neg_pos] at hu
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu.le hv.le)

omit [IsStrictOrderedRing K] in
private theorem good_of_no_miss {u v : Ground → K} {a : Ground}
    (h : missed u v a = 0) {T : Finset Ground} (ha : a ∉ T) (hT : T.card = 3) :
    EdgeSuccess u v ⟨a,T⟩ := by
  classical
  by_contra hf
  have hT' : T ∈ starts a := (mem_starts a T).mpr ⟨ha,hT⟩
  have hn : (((starts a).filter (fun U => ¬ EdgeSuccess u v ⟨a,U⟩))).Nonempty :=
    ⟨T,mem_filter.mpr ⟨hT',hf⟩⟩
  have hp := card_pos.mpr hn
  change 0 < missed u v a at hp
  omega

private theorem misses_of_face_direction (u v : Ground → K) {a b : Ground} (hab : a ≠ b)
    (h : ∀ T : Finset Ground, a ∉ T → T.card = 3 →
      (∑ j ∈ T, u j) < 0 ∧ 0 < ∑ j ∈ T, v j) :
    4 ≤ missed u v b := by
  let F := (univ \ ({a,b} : Finset Ground)).powersetCard 3
  have hf : F.card = 4 := by rw [card_powersetCard, outside_pair_card a b hab]; decide
  rw [← hf]
  apply miss_lower u v b F
  intro T hT
  obtain ⟨hsub,h₃⟩ := mem_powersetCard.mp hT
  have ha : a ∉ T := fun ht => (mem_sdiff.mp (hsub ht)).2 (by simp)
  have hb : b ∉ T := fun ht => (mem_sdiff.mp (hsub ht)).2 (by simp)
  refine ⟨(mem_starts b T).mpr ⟨hb,h₃⟩,fun hs => ?_⟩
  have hq : (insert b T).card = 4 := by rw [card_insert_of_notMem hb,h₃]
  exact same_sign_faces u v _ hq
    (fun c hc => h _ (fun hz => (show a ∉ insert b T from by simp [hab,ha]) (mem_of_mem_erase hz))
      (by rw [card_erase_of_mem hc,hq])) hs.2

private theorem off_axis_sign {u v : Ground → K} {a : Ground}
    (h : missed u v a = 0) (hua : 0 ≤ u a) (hva : v a ≤ 0)
    (T : Finset Ground) (ha : a ∉ T) (hT : T.card = 3) :
    (∑ j ∈ T, u j) < 0 ∧ 0 < ∑ j ∈ T, v j := by
  have good := good_of_no_miss h ha hT
  rcases mul_neg_iff.mp ((triple u v _ hT).mp good.1) with hp | hp
  · have hq : (insert a T).card = 4 := by rw [card_insert_of_notMem ha,hT]
    have hgood := (quad u v _ hq).mp good.2
    rw [sum_insert ha,sum_insert ha] at hgood
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg hua hp.1.le) (add_nonpos hva hp.2.le)) hgood).elim
  · exact hp

omit [IsStrictOrderedRing K] in
private theorem missed_swap (u v : Ground → K) (b : Ground) : missed u v b = missed v u b := by
  classical
  unfold missed
  congr 1
  ext T
  simp only [mem_filter]
  unfold EdgeSuccess
  rw [swapSuccess u v T,swapSuccess u v (insert b T)]

omit [IsStrictOrderedRing K] in
private theorem missed_neg (u v : Ground → K) (b : Ground) :
    missed u v b = missed (-u) (-v) b := by
  classical
  unfold missed
  congr 1
  ext T
  simp only [mem_filter]
  unfold EdgeSuccess
  rw [negSuccess u v T,negSuccess u v (insert b T)]

private theorem positive_quads {u v : Ground → K} {a : Ground}
    (h : missed u v a = 0) (hua : 0 ≤ u a) (hva : 0 ≤ v a)
    (Q : Finset Ground) (ha : a ∈ Q) (hQ : Q.card = 4) :
    0 < (∑ i ∈ Q, u i) ∧ 0 < (∑ i ∈ Q, v i) := by
  have hg := good_of_no_miss h (notMem_erase a Q)
    (show (Q.erase a).card = 3 by rw [card_erase_of_mem ha,hQ])
  unfold EdgeSuccess at hg
  simp only [insert_erase ha] at hg
  have tu := sum_erase_add Q u ha
  have tv := sum_erase_add Q v ha
  rcases mul_neg_iff.mp ((triple u v _ (by rw [card_erase_of_mem ha,hQ])).mp hg.1)
      with ⟨ht, _⟩ | ⟨_, ht⟩
  · have hu : 0 < ∑ i ∈ Q, u i := by linarith only [tu,ht,hua]
    exact ⟨hu,(mul_pos_iff_of_pos_left hu).mp ((quad u v Q hQ).mp hg.2)⟩
  · have hv : 0 < ∑ i ∈ Q, v i := by linarith only [tv,ht,hva]
    exact ⟨(mul_pos_iff_of_pos_right hv).mp ((quad u v Q hQ).mp hg.2),hv⟩

private noncomputable def negativeSites (w : Ground → K) (a : Ground) : Finset Ground := by
  classical exact (univ.erase a).filter fun i => w i < 0

private theorem through_good {u v : Ground → K} {a : Ground}
    (h : missed u v a = 0) (hua : 0 ≤ u a) (hva : 0 ≤ v a)
    (T : Finset Ground) (ha : a ∈ T) (hT : T.card = 3) (hgood : Success u v T) :
    negativeSites u a ⊆ T ∨ negativeSites v a ⊆ T := by
  have hsub (w : Ground → K) (hw : (∑ j ∈ T, w j) < 0)
      (hpos : ∀ c ∉ T, 0 < ∑ j ∈ insert c T, w j) : negativeSites w a ⊆ T := by
    intro c hc
    by_contra hn
    have hneg := (mem_filter.mp hc).2
    have hp := hpos c hn
    rw [sum_insert hn] at hp
    linarith only [hp,hneg,hw]
  have hp (c : Ground) (hc : c ∉ T) :
      0 < (∑ j ∈ insert c T, u j) ∧ 0 < (∑ j ∈ insert c T, v j) := by
    exact positive_quads h hua hva _ (mem_insert_of_mem ha)
      (by rw [card_insert_of_notMem hc,hT])
  rcases mul_neg_iff.mp ((triple u v T hT).mp hgood) with ⟨_,hv⟩ | ⟨hu,_⟩
  · exact Or.inr (hsub v hv fun c hc => (hp c hc).2)
  · exact Or.inl (hsub u hu fun c hc => (hp c hc).1)

private theorem at_most_one (a : Ground) (N : Finset Ground)
    (ha : a ∉ N) (hN : 2 ≤ N.card) (F : Finset (Finset Ground))
    (hF : ∀ T ∈ F, a ∈ T ∧ T.card = 3) :
    ((F.filter fun T => N ⊆ T)).card ≤ 1 := by
  have hn : 3 ≤ (insert a N).card := by rw [card_insert_of_notMem ha]; omega
  have hsub : (F.filter fun T => N ⊆ T) ⊆ {insert a N} := by
    intro T hT
    obtain ⟨hT,hNT⟩ := mem_filter.mp hT
    obtain ⟨haa,hc⟩ := hF T hT
    exact mem_singleton.mpr (eq_of_subset_of_card_le (insert_subset haa hNT)
      (by omega)).symm
  exact (card_le_card hsub).trans (by simp)

private def containing (a : Ground) (D : Finset Ground) : Finset (Finset Ground) :=
  (D.powersetCard 2).image (insert a)

private theorem containing_card (a : Ground) (D : Finset Ground) (ha : a ∉ D) :
    (containing a D).card = D.card.choose 2 := by
  unfold containing
  rw [card_image_of_injOn,card_powersetCard]
  intro S hs T ht eq
  have hS : a ∉ S := fun h => ha ((mem_powersetCard.mp hs).1 h)
  have hT : a ∉ T := fun h => ha ((mem_powersetCard.mp ht).1 h)
  simpa [erase_insert hS,erase_insert hT] using congrArg (fun U : Finset Ground => U.erase a) eq

private theorem mem_containing (a : Ground) (D : Finset Ground) (ha : a ∉ D)
    (T : Finset Ground) (hT : T ∈ containing a D) :
    a ∈ T ∧ T.card = 3 ∧ (∀ i ∈ T, i = a ∨ i ∈ D) := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
  obtain ⟨hSD,hc⟩ := mem_powersetCard.mp hS
  have hna : a ∉ S := fun h => ha (hSD h)
  exact ⟨mem_insert_self _ _,by rw [card_insert_of_notMem hna,hc],
    fun i hi => (mem_insert.mp hi).imp_right fun h => hSD h⟩

omit [IsStrictOrderedRing K] in
private theorem miss_through (u v : Ground → K) (b : Ground)
    (F : Finset (Finset Ground)) (P : Finset Ground → Prop) [DecidablePred P]
    (hstart : F ⊆ starts b) (hg : ∀ T ∈ F, Success u v T → P T) :
    F.card - (F.filter P).card ≤ missed u v b := by
  classical
  have h : (F \ F.filter P).card ≤ missed u v b := by
    apply miss_lower u v b
    intro T hT
    obtain ⟨hF,hP⟩ := mem_sdiff.mp hT
    exact ⟨hstart hF,fun he => hP (mem_filter.mpr ⟨hF,hg T hF he.1⟩)⟩
  rwa [card_sdiff_of_subset (filter_subset _ _)] at h

private theorem misses_two_large (u v : Ground → K) {a b : Ground} (hab : a ≠ b)
    (h : missed u v a = 0) (hua : 0 ≤ u a) (hva : 0 ≤ v a)
    (hu : 2 ≤ (negativeSites u a).card) (hv : 2 ≤ (negativeSites v a).card) :
    4 ≤ missed u v b := by
  classical
  let D := univ \ ({a,b} : Finset Ground)
  have ha : a ∉ D := by simp [D]
  have hb : b ∉ D := by simp [D]
  let F := containing a D
  have hc : F.card = 6 := by
    rw [containing_card a D ha, outside_pair_card a b hab]
    decide
  have hF : ∀ T ∈ F, a ∈ T ∧ T.card = 3 :=
    fun T hT => ⟨(mem_containing a D ha T hT).1,(mem_containing a D ha T hT).2.1⟩
  have hstart : F ⊆ starts b := by
    intro T hT
    apply (mem_starts b T).mpr
    exact ⟨fun h => (mem_containing a D ha T hT).2.2 b h |>.elim (Ne.symm hab) hb, (hF T hT).2⟩
  have hsmall_u := at_most_one a (negativeSites u a) (by simp [negativeSites]) hu F hF
  have hsmall_v := at_most_one a (negativeSites v a) (by simp [negativeSites]) hv F hF
  have hP : (F.filter (fun T => negativeSites u a ⊆ T ∨ negativeSites v a ⊆ T)).card ≤ 2 := by
    rw [filter_or]
    exact (card_union_le _ _).trans (add_le_add hsmall_u hsmall_v)
  have hh := miss_through u v b F
    (fun T => negativeSites u a ⊆ T ∨ negativeSites v a ⊆ T) hstart (fun T hT hg =>
      through_good h hua hva T (hF T hT).1 (hF T hT).2 hg)
  omega

private theorem three_negative_sites (u v : Ground → K) (a : Ground)
    (h : missed u v a = 0) :
    3 ≤ (negativeSites u a ∪ negativeSites v a).card := by
  classical
  let N := negativeSites u a ∪ negativeSites v a
  by_contra! hlt
  change N.card < 3 at hlt
  let J := (univ.erase a) \ N
  have hsub (w : Ground → K) : negativeSites w a ⊆ univ.erase a := filter_subset _ _
  have hcard : 3 ≤ J.card := by
    dsimp only [J]
    rw [card_sdiff_of_subset (union_subset (hsub u) (hsub v)),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    dsimp only [N] at hlt
    omega
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hcard
  have ha : a ∉ T := fun ha => (mem_erase.mp (mem_sdiff.mp (hT ha)).1).1 rfl
  have hs := (triple u v T hTc).mp (good_of_no_miss h ha hTc).1
  have hn (w : Ground → K) (hw : negativeSites w a ⊆ N) :
      0 ≤ ∑ i ∈ T, w i := by
    apply sum_nonneg
    intro i hi
    apply le_of_not_gt
    intro hn
    have hJ := mem_sdiff.mp (hT hi)
    exact hJ.2 (hw (mem_filter.mpr ⟨hJ.1,hn⟩))
  exact (not_lt_of_ge (mul_nonneg (hn u subset_union_left) (hn v subset_union_right))) hs

private theorem misses_single_negative (u v : Ground → K) {a p b : Ground}
    (hab : a ≠ b) (h : missed u v a = 0)
    (hua : 0 ≤ u a) (hva : 0 ≤ v a) (hu : negativeSites u a = {p})
    (hv : 2 ≤ (negativeSites v a).card) :
    3 ≤ missed u v b := by
  classical
  have hpa : p ≠ a := by
    have hp : p ∈ negativeSites u a := by rw [hu]; exact mem_singleton_self _
    exact (mem_erase.mp (mem_filter.mp hp).1).1
  let D := univ \ ({a,p,b} : Finset Ground)
  have ha : a ∉ D := by simp [D]
  have hpb : p ∉ D := by simp [D]
  have hb : b ∉ D := by simp [D]
  let F := containing a D
  have hF : ∀ T ∈ F, a ∈ T ∧ T.card = 3 :=
    fun T hT => ⟨(mem_containing a D ha T hT).1,(mem_containing a D ha T hT).2.1⟩
  have hstart : F ⊆ starts b := by
    intro T hT
    apply (mem_starts b T).mpr
    exact ⟨fun h => (mem_containing a D ha T hT).2.2 b h |>.elim (Ne.symm hab) hb, (hF T hT).2⟩
  let P (T : Finset Ground) : Prop := negativeSites v a ⊆ T
  let _ (T : Finset Ground) : Decidable (P T) := inferInstanceAs (Decidable (negativeSites v a ⊆ T))
  have hsmall : (F.filter P).card ≤ 1 :=
    at_most_one a (negativeSites v a) (by simp [negativeSites]) hv F hF
  have hg (T : Finset Ground) (hT : T ∈ F) (hgood : Success u v T) : P T := by
    rcases through_good h hua hva T (hF T hT).1 (hF T hT).2 hgood with huT | hvT
    · have hpT : p ∈ T := huT (by simp [hu])
      exact False.elim ((mem_containing a D ha T hT).2.2 p hpT |>.elim hpa hpb)
    · exact hvT
  by_cases e : b = p
  · have hcard : F.card = 6 := by
      rw [containing_card a D ha]
      change (univ \ ({a,p,b} : Finset Ground)).card.choose 2 = 6
      rw [e, show ({a,p,p} : Finset Ground) = {a,p} by ext i; simp,
        outside_pair_card a p (Ne.symm hpa)]
      decide
    have hl := miss_through u v b F P hstart hg
    omega
  · let Q : Finset Ground := univ \ {a,p}
    have hQ : Q.card = 4 := outside_pair_card a p (Ne.symm hpa)
    have bQ : b ∈ Q := by simp [Q,hab.symm,e]
    have haQ : a ∉ Q := by simp [Q]
    have hpos_u (j : Ground) (hj : j ∈ Q) : 0 ≤ u j := by
      have hc : j ∉ ({a,p} : Finset Ground) := (mem_sdiff.mp hj).2
      apply le_of_not_gt
      intro hneg
      have hjN : j ∈ negativeSites u a := mem_filter.mpr
        ⟨mem_erase.mpr ⟨fun he => hc (by simp [he]),mem_univ _⟩, hneg⟩
      exact hc (mem_insert_of_mem ((hu ▸ hjN) : j ∈ ({p} : Finset Ground)))
    have hn_v : (∑ j ∈ Q, v j) < 0 := by
      have hh := unanimous_faces (-v) Q hQ (by
        intro c hc
        simp only [Pi.neg_apply,sum_neg_distrib,neg_pos]
        have hT : (Q.erase c).card = 3 := by rw [card_erase_of_mem hc,hQ]
        have hx := (triple u v _ hT).mp (good_of_no_miss h
          (fun ha => haQ (mem_of_mem_erase ha)) hT).1
        rcases mul_neg_iff.mp hx with h | h
        · exact h.2
        · exact (not_lt_of_ge (sum_nonneg (fun j hj => hpos_u j (mem_of_mem_erase hj))) h.1).elim)
      simpa only [Pi.neg_apply,sum_neg_distrib,neg_pos] using hh
    have hbadQ : ¬ Success u v Q := by
      rw [quad u v Q hQ]
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sum_nonneg hpos_u) hn_v.le)
    let T₀ := Q.erase b
    have hT₀ : T₀ ∈ starts b := (mem_starts b _).mpr
      ⟨notMem_erase _ _,by rw [show T₀ = Q.erase b from rfl,card_erase_of_mem bQ,hQ]⟩
    have ha₀ : a ∉ T₀ := fun h => haQ (mem_of_mem_erase h)
    have he₀ : ¬ EdgeSuccess u v ⟨b,T₀⟩ := by
      intro hh
      exact hbadQ (insert_erase bQ ▸ hh.2)
    let Fail := F \ F.filter P
    have hf₀ : T₀ ∉ Fail := by
      intro h
      exact ha₀ (hF _ (mem_sdiff.mp h).1).1
    have hlarge : 3 ≤ (insert T₀ Fail).card := by
      have hcard : F.card = 3 := by
        rw [containing_card a D ha]
        have hD : D.card = 3 := by
          dsimp only [D]
          rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
          rw [card_insert_of_notMem (show a ∉ ({p,b} : Finset Ground) by simp [hpa.symm,hab]),
            card_pair (Ne.symm e)]
        rw [hD]
        decide
      have hSub : F.filter P ⊆ F := filter_subset _ _
      rw [card_insert_of_notMem hf₀]
      change 3 ≤ (F \ F.filter P).card + 1
      rw [card_sdiff_of_subset hSub]
      omega
    apply hlarge.trans (miss_lower u v b (insert T₀ Fail) ?_)
    intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · exact ⟨hT₀,he₀⟩
    · obtain ⟨hTF,hP⟩ := mem_sdiff.mp hT
      exact ⟨hstart hTF,fun he => hP (mem_filter.mpr ⟨hTF,hg _ hTF he.1⟩)⟩

private theorem misses_when_nonnegative (u v : Ground → K) {a b : Ground} (hab : a ≠ b)
    (h : missed u v a = 0) (hu : ∀ j, j ≠ a → 0 ≤ u j) : 4 ≤ missed u v b := by
  rw [missed_swap u v b]
  apply misses_of_face_direction v u hab
  intro T ha hT
  rcases mul_neg_iff.mp ((triple u v T hT).mp (good_of_no_miss h ha hT).1) with h | h
  · exact ⟨h.2,h.1⟩
  · exact (not_lt_of_ge (sum_nonneg (fun j hj => hu j fun e => ha (e ▸ hj))) h.1).elim

private theorem zero_direction_nonneg (u v : Ground → K) {a b : Ground} (hab : a ≠ b)
    (h : missed u v a = 0) (hua : 0 ≤ u a) (hva : 0 ≤ v a) :
    3 ≤ missed u v b := by
  classical
  have hu (w : Ground → K) (he : (negativeSites w a).card = 0) :
      ∀ i, i ≠ a → 0 ≤ w i := by
    intro i hi
    apply le_of_not_gt
    intro hp
    have hiN : i ∈ negativeSites w a := mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,hp⟩
    have hpos := card_pos.mpr (show (negativeSites w a).Nonempty from ⟨i,hiN⟩)
    omega
  by_cases ez : (negativeSites u a).card = 0
  · exact (by decide : 3 ≤ 4).trans (misses_when_nonnegative u v hab h (hu u ez))
  by_cases fz : (negativeSites v a).card = 0
  · rw [missed_swap u v a] at h
    rw [missed_swap u v b]
    exact (by decide : 3 ≤ 4).trans (misses_when_nonnegative v u hab h (hu v fz))
  by_cases eu : (negativeSites u a).card = 1
  · obtain ⟨p,hp⟩ := card_eq_one.mp eu
    have hg := three_negative_sites u v a h
    have hl := card_union_le (negativeSites u a) (negativeSites v a)
    exact misses_single_negative u v hab h hua hva hp (by omega)
  by_cases ev : (negativeSites v a).card = 1
  · obtain ⟨p,hp⟩ := card_eq_one.mp ev
    have hg := three_negative_sites u v a h
    have hl := card_union_le (negativeSites u a) (negativeSites v a)
    rw [missed_swap u v a] at h
    rw [missed_swap u v b]
    exact misses_single_negative v u hab h hva hua hp (by omega)
  exact (by decide : 3 ≤ 4).trans (misses_two_large u v hab h hua hva (by omega) (by omega))

private theorem zero_direction (u v : Ground → K) {a b : Ground} (hab : a ≠ b)
    (h : missed u v a = 0) : 3 ≤ missed u v b := by
  rcases le_total 0 (u a) with hu | hu
  · rcases le_total 0 (v a) with hv | hv
    · exact zero_direction_nonneg u v hab h hu hv
    · exact (by decide : 3 ≤ 4).trans (misses_of_face_direction u v hab (off_axis_sign h hu hv))
  · rcases le_total 0 (v a) with hv | hv
    · rw [missed_swap u v a] at h
      rw [missed_swap u v b]
      exact (by decide : 3 ≤ 4).trans (misses_of_face_direction v u hab (off_axis_sign h hv hu))
    · rw [missed_neg u v a] at h
      rw [missed_neg u v b]
      exact zero_direction_nonneg (-u) (-v) hab h (by simpa using hu) (by simpa using hv)

omit [IsStrictOrderedRing K] in
private theorem sum_missed (u v : Ground → K) (r : Ground) :
    (∑ b ∈ univ.erase r, missed u v b) = 50 - (successfulEdges u v r).card := by
  classical
  have he : (univ.erase r).sigma (fun b => (starts b).filter (fun T => ¬ EdgeSuccess u v ⟨b,T⟩)) =
      edges r \ successfulEdges u v r := by
    ext e
    obtain ⟨b,T⟩ := e
    simp only [mem_sigma,mem_filter,mem_sdiff,edges,successfulEdges]
    tauto
  have hc := congrArg Finset.card he
  rw [card_sigma,card_sdiff_of_subset
    (show successfulEdges u v r ⊆ edges r from filter_subset _ _),card_edges] at hc
  exact hc

/-- The inequality for the five retained directions holds for any extra
direction. Distinct directions contribute at least two failures together.
If a direction has no failures, every distinct direction contributes at least three. -/
theorem direction_bounds (u v : Ground → K) (r a b : Ground) :
    11 ≤ (∑ i ∈ univ.erase r, missed u v i) + 3 * missed u v a ∧
      (a ≠ b → 2 ≤ missed u v a + missed u v b) ∧
      (missed u v a = 0 → a ≠ b → 3 ≤ missed u v b) := by
  classical
  have hl : 8 ≤ ∑ i ∈ univ.erase r, missed u v i := by
    rw [sum_missed]
    have h := (success_bounds u v r).2.1
    omega
  refine ⟨?_, ?_, fun ha hab => zero_direction u v hab ha⟩
  · by_cases ha : missed u v a = 0
    · let J := (univ.erase r).erase a
      have hJ : 4 ≤ J.card := by
        dsimp only [J]
        have h₀ : (univ.erase r).card = 5 := by
          rw [card_erase_of_mem (mem_univ r),card_univ]
          decide
        by_cases hm : a ∈ univ.erase r
        · rw [card_erase_of_mem hm,h₀]
        · rw [erase_eq_of_notMem hm,h₀]
          decide
      have hc : J.card * 3 ≤ ∑ i ∈ univ.erase r, missed u v i := by
        calc
          J.card * 3 = ∑ _ ∈ J, 3 := by simp
          _ ≤ ∑ i ∈ J, missed u v i := sum_le_sum fun i hi =>
            zero_direction u v (Ne.symm (mem_erase.mp hi).1) ha
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
      omega
    · omega
  · intro hab
    by_cases ha : missed u v a = 0
    · have h := zero_direction u v hab ha
      omega
    · by_cases hb : missed u v b = 0
      · have h := zero_direction u v hab.symm hb
        omega
      · omega

private def sharpU (a b : Ground) (i : Ground) : K :=
  2 - (if i = a then 7 else 0) + (if i = b then 2 else 0)

private def sharpV (b : Ground) (i : Ground) : K :=
  2 - (if i = b then 7 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sharp_sum (a b : Ground) (S : Finset Ground) :
    (∑ i ∈ S, (sharpU a b i : K)) = 2 * S.card - (if a ∈ S then 7 else 0) +
      (if b ∈ S then 2 else 0) ∧
    (∑ i ∈ S, (sharpV b i : K)) = 2 * S.card - (if b ∈ S then 7 else 0) := by
  constructor <;> simp [sharpU,sharpV,sum_add_distrib,sum_sub_distrib,nsmul_eq_mul,mul_comm]

private theorem sharp_success (a b : Ground) (S : Finset Ground) (h : S ∈ layers) :
    Success (sharpU (K := K) a b) (sharpV b) S ↔ S.card = 4 ∨ a ∈ S ∨ b ∈ S := by
  obtain ⟨hu,hv⟩ := sharp_sum (K := K) a b S
  have hn : (3 : ℕ) ≠ 4 := by decide
  rcases (mem_layers S).mp h with hc | hc <;>
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [Success, hu, hv, hc, ha, hb]

private theorem count_sharp_sets (a b : Ground) (hne : a ≠ b) :
    (successfulSets (sharpU (K := K) a b) (sharpV b)).card = 31 := by
  classical
  let F := (univ \ ({a,b} : Finset Ground)).powersetCard 3
  have he : layers \ successfulSets (sharpU (K := K) a b) (sharpV b) = F := by
    ext S
    unfold successfulSets F
    simp only [mem_sdiff,mem_filter,mem_powersetCard,subset_sdiff,subset_univ,true_and]
    have hd : Disjoint S ({a,b} : Finset Ground) ↔ a ∉ S ∧ b ∉ S := by
      rw [disjoint_insert_right, disjoint_singleton_right]
    rw [hd]
    by_cases h : S ∈ layers
    · rw [sharp_success a b S h]
      rcases (mem_layers S).mp h with hc | hc
      · simp [h,hc,not_or]
      · simp [h,hc]
    · have hn := (mem_layers S).not.mp h
      simp [h,(not_or.mp hn).1]
  have hc := congrArg Finset.card he
  rw [card_sdiff_of_subset (show successfulSets (sharpU (K := K) a b) (sharpV b) ⊆ layers from
    filter_subset _ _),card_layers,card_powersetCard,outside_pair_card a b hne] at hc
  norm_num at hc
  have hle := (success_bounds (sharpU (K := K) a b) (sharpV b) a).1
  omega

private theorem sharp_direction (a b i : Ground) (hne : a ≠ b) :
    missed (sharpU (K := K) a b) (sharpV b) i =
      if i = a ∨ i = b then 4 else 1 := by
  classical
  let D : Finset Ground := univ \ ({a,b} : Finset Ground)
  have he : (starts i).filter (fun T => ¬ EdgeSuccess (sharpU (K := K) a b) (sharpV b) ⟨i,T⟩) =
      (D.erase i).powersetCard 3 := by
    ext T
    rw [mem_filter,mem_starts,mem_powersetCard]
    by_cases h₃ : T.card = 3
    · by_cases hi : i ∈ T
      · have hn : ¬ T ⊆ D.erase i := fun h => (notMem_erase i D) (h hi)
        simp [hi,h₃,hn]
      · have h4 : (insert i T).card = 4 := by rw [card_insert_of_notMem hi,h₃]
        have hq := (sharp_success (K := K) a b _ ((mem_layers _).mpr (Or.inr h4))).mpr (Or.inl h4)
        have hs := sharp_success (K := K) a b T ((mem_layers _).mpr (Or.inl h₃))
        unfold EdgeSuccess
        simp only [hi,h₃,not_false_eq_true,true_and,and_true,hq,hs,(by decide : (3 : ℕ) ≠ 4),false_or]
        dsimp only [D]
        constructor
        · rintro h j hj
          exact mem_erase.mpr ⟨fun e => hi (e ▸ hj),mem_sdiff.mpr ⟨mem_univ _,
            fun hbad => (mem_insert.mp hbad).elim
              (fun e => h (Or.inl (e ▸ hj))) (fun e => h (Or.inr ((mem_singleton.mp e) ▸ hj)))⟩⟩
        · rintro h (ha | hb)
          · exact (mem_sdiff.mp (mem_erase.mp (h ha)).2).2 (by simp)
          · exact (mem_sdiff.mp (mem_erase.mp (h hb)).2).2 (by simp)
    · simp [h₃]
  unfold missed
  rw [he,card_powersetCard]
  have hc := outside_pair_card a b hne
  by_cases hi : i = a ∨ i = b
  · have hiD : i ∉ D := by simp [D, hi]
    rw [erase_eq_of_notMem hiD,hc,ite_eq_left hi]
    decide
  · have hiD : i ∈ D := by simp [D,hi]
    rw [card_erase_of_mem hiD,hc,ite_eq_right hi]
    decide

/-- There is one pair of weightings attaining the two main bounds and both
direction-wise inequalities at once, for any excluded direction. -/
theorem simultaneous_sharpness (r : Ground) :
    ∃ u v : Ground → K, ∃ a b : Ground, a ≠ b ∧
      (successfulSets u v).card = 31 ∧ (successfulEdges u v r).card = 42 ∧
      (∑ i ∈ univ.erase r, missed u v i) = 8 ∧
      (∑ i ∈ univ.erase r, missed u v i) + 3 * missed u v a = 11 ∧
      missed u v a + missed u v b = 2 ∧
      (∃ p : Ground, r ≠ p ∧ ∀ i, missed u v i = if i = r ∨ i = p then 4 else 1) := by
  classical
  let p := r + 1
  have hp : r ≠ p := by
    have h : ∀ i : Ground, i ≠ i+1 := by decide
    exact h r
  let D : Finset Ground := univ \ ({r,p} : Finset Ground)
  have hc := outside_pair_card r p hp
  have h2 : 2 ≤ D.card := by dsimp only [D]; omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
  let u : Ground → K := sharpU r p
  let v : Ground → K := sharpV p
  have hdir (i : Ground) : missed u v i = if i = r ∨ i = p then 4 else 1 :=
    sharp_direction r p i hp
  have ha' : missed u v a = 1 := by rw [hdir,ite_eq_right (by simpa [D] using ha)]
  have hb' : missed u v b = 1 := by rw [hdir,ite_eq_right (by simpa [D] using hb)]
  have hp' : missed u v p = 4 := by simp [hdir]
  have hd : (univ.erase r).erase p = D := by ext i; simp [D]; grind
  have hsum : (∑ i ∈ univ.erase r, missed u v i) = 8 := by
    rw [← sum_erase_add _ _ (mem_erase.mpr ⟨hp.symm,mem_univ p⟩), hd,hp']
    have he : (∑ _ ∈ D, (1 : ℕ)) = 4 := by simp [D,hc]
    have hs : (∑ i ∈ D, missed u v i) = ∑ _ ∈ D, (1 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [hdir,ite_eq_right (by simpa [D] using hi)]
    rw [hs, he]
  have hdiff := sum_missed u v r
  rw [hsum] at hdiff
  exact ⟨u,v,a,b,hab,count_sharp_sets r p hp,by omega,hsum,by rw [hsum,ha'],by rw [ha',hb'],⟨p,hp,hdir⟩⟩

end D5.S3.Combinatorics.SubsetSums.SignedSubsetBounds
