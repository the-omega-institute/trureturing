/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation
   mirror-E: none(waiver:finite-cap-moment-law)
   anchors: []
   utility: none
   digest: Lift disjoint OR inequalities to increasing events supported on at most two caps. -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TwoCapNegativeAssociation
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def perSite (p q a : F) := p-(a-1)*q/2
def orNumerator (p q a b : F) := q-perSite p q a*perSite p q b

theorem ambient_complement_dominates (m a b p q : F)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a+b ≤ m) (hq : 0 ≤ q)
    (hp : (m-1)*q ≤ p) : orNumerator p q a b ≤ orNumerator p q a (m-a) := by
  have hfac : 0 ≤ perSite p q a := by
    have h1 := mul_nonneg (show 0 ≤ m-a by linarith) hq
    have h2 := mul_nonneg (sub_nonneg.mpr ha) hq
    unfold perSite
    nlinarith only [h1,h2,hp]
  have hprod := mul_nonneg hfac (mul_nonneg (show 0 ≤ m-a-b by linarith) hq)
  unfold orNumerator perSite at *
  nlinarith only [hprod]

theorem singleton_dominates_partition (m a p q : F)
    (ha : 1 ≤ a) (hb : 1 ≤ m-a) :
    orNumerator p q a (m-a) ≤ orNumerator p q 1 (m-1) := by
  have hf := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ m-a-1 by linarith)
  have hg := mul_nonneg hf (sq_nonneg q)
  unfold orNumerator perSite
  nlinarith only [hg]

theorem all_disjoint_or_iff_singleton (m p q : F)
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hp : (m-1)*q ≤ p) :
    (∀ a b : F, 1 ≤ a → 1 ≤ b → a+b ≤ m → orNumerator p q a b ≤ 0) ↔
      orNumerator p q 1 (m-1) ≤ 0 := by
  constructor
  · intro h
    exact h 1 (m-1) le_rfl (by linarith) (by linarith)
  · intro h a b ha hb hab
    exact (ambient_complement_dominates m a b p q ha hb hab hq hp).trans
      ((singleton_dominates_partition m a p q ha (by linarith)).trans h)

/-- Extending the probability of each event while preserving their joint mass
can only decrease covariance. The cap-two lift justifies exactly these inputs. -/
theorem lift_from_or (x y X Y joint : F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y)
    (hjoint : joint ≤ x*y) : joint ≤ X*Y := by
  exact hjoint.trans (mul_le_mul hX hY hy (hx.trans hX))

def singleHit {I : Type*} (P : Finset I → Prop) (S : Finset I) : Prop :=
  ∃ i ∈ S, P ({i} : Finset I)

/-- On a literal two-cap configuration, intersecting block events coincide
pointwise with intersecting their singleton-hit events. Each event may
also contain additional two-cap configurations inside its own block. -/
theorem joint_equals_single_hits {I : Type*} [DecidableEq I]
    (P Q : Finset I → Prop) (A B S : Finset I)
    (hd : Disjoint A B) (hs : S.card ≤ 2)
    (hP0 : ¬ P ∅) (hQ0 : ¬ Q ∅)
    (hPmono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (hQmono : ∀ {X Y}, X ⊆ Y → Q X → Q Y)
    (hP : P S → P (S ∩ A)) (hQ : Q S → Q (S ∩ B)) :
    (P S ∧ Q S) ↔ (singleHit P S ∧ singleHit Q S) := by
  constructor
  · rintro ⟨hPS,hQS⟩
    have hPA := hP hPS
    have hQB := hQ hQS
    have hnP : 0 < (S∩A).card := Finset.card_pos.mpr (by
      by_contra h
      exact hP0 (Finset.not_nonempty_iff_eq_empty.mp h ▸ hPA))
    have hnQ : 0 < (S∩B).card := Finset.card_pos.mpr (by
      by_contra h
      exact hQ0 (Finset.not_nonempty_iff_eq_empty.mp h ▸ hQB))
    have hi : Disjoint (S∩A) (S∩B) := hd.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsub : (S∩A)∪(S∩B) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hi] at hcard
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (S∩A).card=1 by omega)
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show (S∩B).card=1 by omega)
    have haS : a ∈ S := (Finset.mem_inter.mp (by rw [ha]; exact Finset.mem_singleton_self a)).1
    have hbS : b ∈ S := (Finset.mem_inter.mp (by rw [hb]; exact Finset.mem_singleton_self b)).1
    exact ⟨⟨a,haS,ha ▸ hPA⟩,⟨b,hbS,hb ▸ hQB⟩⟩
  · rintro ⟨⟨a,ha,hpa⟩,⟨b,hb,hqb⟩⟩
    exact ⟨hPmono (Finset.singleton_subset_iff.mpr ha) hpa,
      hQmono (Finset.singleton_subset_iff.mpr hb) hqb⟩

noncomputable def mass {I : Type*} (U : Finset (Finset I)) (w : Finset I → F)
    (P : Finset I → Prop) : F := by
  classical
  exact ∑ S ∈ U, if P S then w S else 0

theorem cap_two_event_lift {I : Type*} [DecidableEq I] (U : Finset (Finset I))
    (w : Finset I → F) (P Q : Finset I → Prop) (A B : Finset I)
    (hd : Disjoint A B) (hs : ∀ S ∈ U, S.card ≤ 2) (hw : ∀ S ∈ U, 0 ≤ w S)
    (hP0 : ¬ P ∅) (hQ0 : ¬ Q ∅)
    (hPmono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (hQmono : ∀ {X Y}, X ⊆ Y → Q X → Q Y)
    (hP : ∀ S ∈ U, P S → P (S ∩ A))
    (hQ : ∀ S ∈ U, Q S → Q (S ∩ B))
    (hOr : mass U w (fun S => singleHit P S ∧ singleHit Q S) ≤
      mass U w (singleHit P)*mass U w (singleHit Q)) :
    mass U w (fun S => P S ∧ Q S) ≤ mass U w P * mass U w Q := by
  classical
  have hcopy : mass U w (fun S => P S ∧ Q S) =
    mass U w (fun S => singleHit P S ∧ singleHit Q S) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro S hS
    have hh := joint_equals_single_hits P Q A B S hd (hs S hS)
      hP0 hQ0 hPmono hQmono (hP S hS) (hQ S hS)
    by_cases he : P S ∧ Q S
    · simp [he,hh.mp he]
    · simp [he,show ¬ (singleHit P S ∧ singleHit Q S) from fun h => he (hh.mpr h)]
  have hnon (R : Finset I → Prop) : 0 ≤ mass U w R := by
    apply Finset.sum_nonneg
    intro S hS
    split
    · exact hw S hS
    · exact le_rfl
  have hmono (R : Finset I → Prop) (hR : ∀ {X Y}, X ⊆ Y → R X → R Y) :
      mass U w (singleHit R) ≤ mass U w R := by
    apply Finset.sum_le_sum
    intro S hS
    by_cases h : singleHit R S
    · obtain ⟨i,hi,hri⟩ := h
      have hR' : R S := hR (Finset.singleton_subset_iff.mpr hi) hri
      simp [hR', show singleHit R S from ⟨i,hi,hri⟩]
    · by_cases hR' : R S
      · simpa [h,hR'] using hw S hS
      · simp [h,hR']
  rw [hcopy]
  exact lift_from_or _ _ _ _ _ (hnon _) (hnon _) (hmono _ hPmono) (hmono _ hQmono) hOr

def normZ (K C m μ M : F) := K+C*m*μ+m*(m-1)/2*M

theorem normalized_singleton_sign (K C m μ M : F) (hZ : normZ K C m μ M ≠ 0) :
    orNumerator ((C*μ+(m-1)*M)/normZ K C m μ M) (M/normZ K C m μ M) 1 (m-1) =
      ((K-C*(m-2)*μ/2)*M-C^2*μ^2)/(normZ K C m μ M)^2 := by
  unfold orNumerator perSite
  field_simp [hZ]
  unfold normZ
  ring

#print axioms normalized_singleton_sign
#print axioms cap_two_event_lift
#print axioms joint_equals_single_hits
#print axioms all_disjoint_or_iff_singleton
#print axioms lift_from_or
end TwoCapNegativeAssociation
