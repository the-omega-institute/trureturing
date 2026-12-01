/- GID: D5/S3/Combinatorics/Graph/Reliability/UnequalProbabilities
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/UnequalProbabilities
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compatible two-edge cuts sharpen reliability bounds for unequal failure probabilities. -/

import D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli

/-! Weighted cycle-basis bounds for spanning connectivity under independent edge failures. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts

namespace D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities

open Finset
open scoped BigOperators Classical
noncomputable section

variable {V E I : Type*} {G : Graph V E}
variable [DecidableEq I] [DecidableEq (Edges G)]

/-- The mass of the exact deletion event, including the two endpoint probabilities. -/
def bernoulliMass [Fintype (Edges G)] (p : Edges G → ℝ) (S : Finset (Edges G)) : ℝ :=
  (∏ e ∈ S, p e) * ∏ e ∈ univ \ S, (1 - p e)

def exactReliability [Fintype (Edges G)] (p : Edges G → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Edges G)).powerset.filter
      (fun S => (spanningDeletion G S).toSimpleGraph.Connected), bernoulliMass p S

def rawChoices (C : I → Finset (Edges G)) : (I ⊕ (I × I)) → Finset (Finset (Edges G))
  | .inl j => singleChoices (C j)
  | .inr (j, k) => singleChoices (C j ∪ C k) ∪ compatible (C j) (C k)

/-- The correction tests actual spanning connectivity for each local choice. -/
def choices (C : I → Finset (Edges G)) (corrected : Bool) (B : I ⊕ (I × I)) :
    Finset (Finset (Edges G)) :=
  if corrected then (rawChoices C B).filter (fun S =>
    (spanningDeletion G S).toSimpleGraph.Connected) else rawChoices C B

/-- A list records one choice per block. Equal unions can occur in distinct lists. -/
def disjointProfiles {α : Type*} [DecidableEq α] (L : List (Finset (Finset α))) :
    Finset (List (Finset α)) :=
  (profiles L).filter (fun P => P.Pairwise Disjoint)

def bound [Fintype (Edges G)] (p : Edges G → ℝ) (C : I → Finset (Edges G))
    (corrected : Bool) (L : List (I ⊕ (I × I))) : ℝ :=
  ∑ P ∈ disjointProfiles (L.map (choices C corrected)), bernoulliMass p (recover P)

private theorem mem_profiles_iff {α : Type*} [DecidableEq α]
    {P : List α} {L : List (Finset α)} :
    P ∈ profiles L ↔ List.Forall₂ (fun a A => a ∈ A) P L := by
  induction L generalizing P with
  | nil => simp [profiles]
  | cons A L ih =>
    cases P with
    | nil => simp [profiles, mem_map]
    | cons a P =>
      rw [profiles, mem_map, List.forall₂_cons]
      constructor
      · rintro ⟨⟨x, xs⟩, h, he⟩
        change x :: xs = a :: P at he
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨(mem_product.mp h).1, ih.mp (mem_product.mp h).2⟩
      · rintro ⟨ha, hP⟩
        exact ⟨(a, P), mem_product.mpr ⟨ha, ih.mpr hP⟩, rfl⟩

omit [DecidableEq I] in
private theorem empty_mem_raw (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) :
    ∅ ∈ rawChoices C B := by
  rcases B with j | ⟨j, k⟩ <;> simp [rawChoices, singleChoices]

omit [DecidableEq I] in
private theorem raw_of_blockChoices {C : I → Finset (Edges G)} {B : I ⊕ (I × I)}
    {S : Finset (Edges G)} (h : S ∈ blockChoices C B) : S ∈ rawChoices C B := by
  rcases B with j | ⟨j, k⟩
  · exact h
  · change S ∈ singleChoices (C j ∪ C k) ∪
      (@Finset.filter _ (fun T => ¬ DisconnectedAfter G T)
        (fun _ => Classical.propDecidable _) (compatible (C j) (C k))) at h
    change S ∈ singleChoices (C j ∪ C k) ∪ compatible (C j) (C k)
    exact mem_union.mpr ((mem_union.mp h).imp id fun hs => by
      exact (@Finset.mem_filter _ (fun T => ¬ DisconnectedAfter G T)
        (fun T => Classical.propDecidable _) _ _).mp hs |>.1)

private theorem nonneg_mass [Fintype (Edges G)] {p : Edges G → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (S : Finset (Edges G)) :
    0 ≤ bernoulliMass p S :=
  mul_nonneg (prod_nonneg fun e _ => hp0 e) (prod_nonneg fun e _ => sub_nonneg.mpr (hp1 e))

private theorem matching_profile {C : I → Finset (Edges G)} {S : Finset (Edges G)}
    [Nonempty (Vertices G)] (f : S ↪ I) (hf : ∀ e : S, e.1 ∈ C (f e))
    (hS : ¬ DisconnectedAfter G S) (L : List (I ⊕ (I × I)))
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B))) :
    L.map (part S f) ∈ disjointProfiles (L.map (choices C true)) := by
  classical
  apply mem_filter.mpr
  constructor
  · apply mem_profiles_iff.mpr
    have hadm := mem_profiles_iff.mp (profile_admissible f hf hS L)
    induction L with
    | nil => exact .nil
    | cons B L ih =>
      rw [List.map_cons, List.map_cons] at hadm ⊢
      obtain ⟨hhead, htail⟩ := List.forall₂_cons.mp hadm
      refine .cons ?_ (ih (List.pairwise_cons.mp hDisj).2 htail)
      refine mem_filter.mpr ⟨raw_of_blockChoices hhead, ?_⟩
      apply (deletable_iff_connected _).mp
      exact fun h => hS (disconnected_mono (fun _ he => (mem_part.mp he).choose) h)
  · rw [List.pairwise_map]
    apply hDisj.imp
    intro A B hab
    apply disjoint_left.mpr
    intro e ha hb
    exact disjoint_left.mp hab (mem_part.mp ha).choose_spec (mem_part.mp hb).choose_spec

omit [DecidableEq I] in
private theorem corrected_subset_raw (C : I → Finset (Edges G))
    (L : List (I ⊕ (I × I))) :
    disjointProfiles (L.map (choices C true)) ⊆ disjointProfiles (L.map (choices C false)) := by
  classical
  intro P hP
  obtain ⟨hm, hd⟩ := mem_filter.mp hP
  apply mem_filter.mpr ⟨mem_profiles_iff.mpr ?_, hd⟩
  have h := mem_profiles_iff.mp hm
  clear hP hm hd
  induction L generalizing P with
  | nil => simpa using h
  | cons B L ih =>
    cases P with
    | nil => cases h
    | cons S P =>
      obtain ⟨hhead, htail⟩ := List.forall₂_cons.mp h
      exact .cons (mem_filter.mp hhead).1 (ih htail)

omit [DecidableEq I] in
private theorem one_choice_profile {C : I → Finset (Edges G)} {B : I ⊕ (I × I)}
    {S : Finset (Edges G)} (hS : S ∈ rawChoices C B)
    (L : List (I ⊕ (I × I))) (hB : B ∈ L) :
    ∃ P ∈ disjointProfiles (L.map (choices C false)), recover P = S ∧ S ∈ P := by
  classical
  have prepend (D : I ⊕ (I × I)) {T : Finset (Edges G)}
      {K : List (I ⊕ (I × I))} {P : List (Finset (Edges G))}
      (hT : T ∈ rawChoices C D)
      (hP : P ∈ disjointProfiles (K.map (choices C false)))
      (hDisj : ∀ U ∈ P, Disjoint T U) :
      (T :: P) ∈ disjointProfiles ((D :: K).map (choices C false)) := by
    obtain ⟨hmem, hp⟩ := mem_filter.mp hP
    exact mem_filter.mpr
      ⟨mem_profiles_iff.mpr (.cons hT (mem_profiles_iff.mp hmem)),
       List.pairwise_cons.mpr ⟨hDisj, hp⟩⟩
  have all_empty (K : List (I ⊕ (I × I))) :
      ∃ P ∈ disjointProfiles (K.map (choices C false)), ∀ U ∈ P, U = ∅ := by
    induction K with
    | nil => exact ⟨[], by simp [disjointProfiles, profiles], by simp⟩
    | cons D K ih =>
      obtain ⟨P, hP, he⟩ := ih
      exact ⟨∅ :: P, prepend D (empty_mem_raw C D) hP (by simp),
        by simpa using he⟩
  induction L with
  | nil => cases hB
  | cons D L ih =>
    rcases List.mem_cons.mp hB with rfl | hB'
    · obtain ⟨P, hP, he⟩ := all_empty L
      have hr : recover P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e hm
        obtain ⟨U, hU, hmem⟩ := mem_recover.mp hm
        simp [he U hU] at hmem
      exact ⟨S :: P, prepend B hS hP (by intro U hU; simp [he U hU]),
        by change S ∪ recover P = S; rw [hr, union_empty], by simp⟩
    · obtain ⟨P, hP, hr, hm⟩ := ih hB'
      exact ⟨∅ :: P, prepend D (empty_mem_raw C D) hP (by simp),
        by change ∅ ∪ recover P = S; rw [empty_union, hr], List.mem_cons_of_mem _ hm⟩

omit [DecidableEq I] in
private theorem locally_connected_of_profile {C : I → Finset (Edges G)}
    {L : List (I ⊕ (I × I))} {P : List (Finset (Edges G))}
    (hP : P ∈ disjointProfiles (L.map (choices C true))) :
    ∀ S ∈ P, (spanningDeletion G S).toSimpleGraph.Connected := by
  have h := mem_profiles_iff.mp (mem_filter.mp hP).1
  clear hP
  induction L generalizing P with
  | nil =>
    cases h
    simp
  | cons B L ih =>
    cases P with
    | nil => cases h
    | cons T P =>
      obtain ⟨hhead, htail⟩ := List.forall₂_cons.mp h
      intro S hS
      rcases List.mem_cons.mp hS with rfl | hS'
      · exact (mem_filter.mp hhead).2
      · exact ih htail S hS'

/-- The first two comparisons and positive-mass strictness, for the closed probability cube. -/
private theorem reliability_le_corrected_le_raw [Fintype (Edges G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ)
    (p : Edges G → ℝ) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    exactReliability p ≤ bound p C true L ∧ bound p C true L ≤ bound p C false L ∧
    ((∃ j k, Sum.inr (j, k) ∈ L ∧
      ∃ S ∈ compatible (C j) (C k), ¬ (spanningDeletion G S).toSimpleGraph.Connected ∧
        0 < bernoulliMass p S) → bound p C true L < bound p C false L) := by
  classical
  let : Nonempty (Vertices G) := hG.nonempty
  refine ⟨?_, ?_, ?_⟩
  · let D := (univ : Finset (Edges G)).powerset.filter
        (fun S => (spanningDeletion G S).toSimpleGraph.Connected)
    have getMatch (S : D) : ∃ f : S.1 ↪ I, ∀ e : S.1, e.1 ∈ C (f e) :=
      hC.matching hG S.1 ((deletable_iff_connected _).mpr (mem_filter.mp S.2).2)
    let g (S : D) := L.map (part S.1 (getMatch S).choose)
    have hg (S : D) : g S ∈ disjointProfiles (L.map (choices C true)) :=
      matching_profile _ (getMatch S).choose_spec
        ((deletable_iff_connected _).mpr (mem_filter.mp S.2).2) _ hDisj
    have hrec (S : D) : recover (g S) = S.1 := profile_recovers _ _ L hCover
    let emb : D ↪ List (Finset (Edges G)) :=
      ⟨g, fun a b hab => Subtype.ext ((hrec a).symm.trans ((congrArg recover hab).trans (hrec b)))⟩
    change (∑ S ∈ D, bernoulliMass p S) ≤ _
    rw [← sum_attach]
    calc
      _ = ∑ P ∈ D.attach.map emb, bernoulliMass p (recover P) := by
        rw [sum_map]
        exact sum_congr rfl fun S _ => congrArg (bernoulliMass p) (hrec S).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by intro P hP; obtain ⟨S, _, rfl⟩ := mem_map.mp hP; exact hg S)
        (fun P _ _ => nonneg_mass hp0 hp1 (recover P))
  · exact sum_le_sum_of_subset_of_nonneg (corrected_subset_raw C L)
      (fun P _ _ => nonneg_mass hp0 hp1 (recover P))
  · rintro ⟨j, k, hB, S, hS, hcut, hmass⟩
    have hraw : S ∈ rawChoices C (.inr (j, k)) := mem_union_right _ hS
    obtain ⟨P, hP, hr, hm⟩ := one_choice_profile hraw L hB
    have hout : P ∉ disjointProfiles (L.map (choices C true)) :=
      fun hc => hcut (locally_connected_of_profile hc S hm)
    let A := disjointProfiles (L.map (choices C true))
    let B := disjointProfiles (L.map (choices C false))
    have hsubset : insert P A ⊆ B := insert_subset hP (corrected_subset_raw C L)
    have hpos : 0 < bernoulliMass p (recover P) := by rwa [hr]
    change (∑ Q ∈ A, bernoulliMass p (recover Q)) < ∑ Q ∈ B, bernoulliMass p (recover Q)
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg hsubset
      (fun Q _ _ => nonneg_mass hp0 hp1 (recover Q)))
    rw [sum_insert hout]
    exact lt_add_of_pos_left _ hpos

end

end D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities

namespace D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities

open Finset
open scoped BigOperators Classical
noncomputable section

variable {V E I : Type*} {G : Graph V E}
variable [DecidableEq (Edges G)]

def odds {α : Type*} (p : α → ℝ) (e : α) : ℝ := p e / (1 - p e)

private theorem mass_factorization [Fintype (Edges G)] (p : Edges G → ℝ)
    (hp : ∀ e, p e < 1) (S : Finset (Edges G)) :
    bernoulliMass p S = (∏ e : Edges G, (1 - p e)) * ∏ e ∈ S, odds p e := by
  rw [← prod_sdiff (subset_univ S)]
  unfold bernoulliMass
  rw [mul_assoc, ← prod_mul_distrib]
  rw [mul_comm]
  refine congrArg (fun x : ℝ => (∏ e ∈ univ \ S, (1 - p e)) * x) ?_
  apply prod_congr rfl
  intro e _
  exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hp e)))).symm

theorem bound_eq_odds_sum [Fintype (Edges G)] (p : Edges G → ℝ)
    (hp : ∀ e, p e < 1) (C : I → Finset (Edges G))
    (corrected : Bool) (L : List (I ⊕ (I × I))) :
    bound p C corrected L = (∏ e : Edges G, (1 - p e)) *
      ∑ P ∈ disjointProfiles (L.map (choices C corrected)), ∏ e ∈ recover P, odds p e := by
  rw [bound, Finset.mul_sum]
  exact sum_congr rfl fun P _ => mass_factorization p hp (recover P)

/-- Accumulate the labels with repetition before extracting squarefree monomials. -/
def profileLabels {α : Type*} (P : List (Finset α)) : Multiset α := (P.map Finset.val).sum

def profileExponent {α : Type*} [DecidableEq α] (P : List (Finset α)) : α →₀ ℕ :=
  (profileLabels P).toFinsupp

def isSquarefree {α : Type*} (d : α →₀ ℕ) : Prop := ∀ e, d e ≤ 1

/-- Keep coefficients at exponent vectors with every exponent at most one. -/
def squarefreePart {α : Type*} (f : MvPolynomial α ℝ) : MvPolynomial α ℝ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter isSquarefree f.coeff)

def localChoicePolynomial {α : Type*} [DecidableEq α] (A : Finset (Finset α)) :
    MvPolynomial α ℝ :=
  ∑ S ∈ A, MvPolynomial.monomial S.val.toFinsupp 1

private theorem mem_profileLabels {P : List (Finset (Edges G))} {e : Edges G} :
    e ∈ profileLabels P ↔ e ∈ recover P := by
  induction P with
  | nil => simp [profileLabels, recover]
  | cons S P ih =>
    change e ∈ S.val + profileLabels P ↔ e ∈ S ∪ recover P
    rw [Multiset.mem_add, Finset.mem_union, ih]
    rfl

private theorem exponent_squarefree_iff (P : List (Finset (Edges G))) :
    isSquarefree (profileExponent P) ↔ P.Pairwise Disjoint := by
  change (∀ e, (profileLabels P).count e ≤ 1) ↔ _
  rw [← Multiset.nodup_iff_count_le_one]
  induction P with
  | nil => simp [profileLabels]
  | cons S P ih =>
    change (S.val + profileLabels P).Nodup ↔ (S :: P).Pairwise Disjoint
    rw [Multiset.nodup_add, List.pairwise_cons, ih, and_iff_right S.nodup, and_comm]
    refine and_congr_left fun _ => ?_
    rw [Multiset.disjoint_left]
    constructor
    · intro hd T hT
      exact disjoint_left.mpr fun e he hT' => hd he
        (mem_profileLabels.mpr (mem_recover.mpr ⟨T, hT, hT'⟩))
    · intro hd e he hm
      obtain ⟨T, hT, hTe⟩ := mem_recover.mp (mem_profileLabels.mp hm)
      exact disjoint_left.mp (hd T hT) he hTe

private theorem exponent_of_disjoint {P : List (Finset (Edges G))}
    (hP : P.Pairwise Disjoint) : profileExponent P = (recover P).val.toFinsupp := by
  ext e
  have hn := Multiset.nodup_iff_count_le_one.mpr ((exponent_squarefree_iff P).mpr hP)
  change (profileLabels P).count e = (recover P).val.count e
  by_cases he : e ∈ recover P
  · rw [Multiset.count_eq_one_of_mem hn (mem_profileLabels.mpr he),
      Multiset.count_eq_one_of_mem (recover P).nodup he]
  · rw [Multiset.count_eq_zero.mpr (fun h => he (mem_profileLabels.mp h)),
      Multiset.count_eq_zero.mpr he]

private theorem prod_localChoicePolynomial (L : List (Finset (Finset (Edges G)))) :
    (L.map localChoicePolynomial).prod =
      ∑ P ∈ profiles L, MvPolynomial.monomial (profileExponent P) (1 : ℝ) := by
  induction L with
  | nil =>
    simp [profiles, profileExponent, profileLabels, Multiset.toFinsupp_zero,
      MvPolynomial.monomial_zero']
  | cons A L ih =>
    simp only [List.map_cons, List.prod_cons, ih, localChoicePolynomial, profiles, sum_map]
    rw [Finset.sum_mul, Finset.sum_product]
    apply sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro P _
    have hAdd : profileExponent (S :: P) = S.val.toFinsupp + profileExponent P :=
      Multiset.toFinsupp_add _ _
    change _ = MvPolynomial.monomial (profileExponent (S :: P)) _
    rw [MvPolynomial.monomial_mul_monomial, hAdd, mul_one]

/-- Coefficient extraction preserves one summand for each disjoint profile. -/
theorem squarefree_local_product (L : List (Finset (Finset (Edges G)))) :
    squarefreePart (L.map localChoicePolynomial).prod =
      ∑ P ∈ disjointProfiles L, MvPolynomial.monomial (recover P).val.toFinsupp 1 := by
  rw [prod_localChoicePolynomial]
  unfold squarefreePart disjointProfiles
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.filter_sum, AddMonoidAlgebra.ofCoeff_sum, sum_filter]
  apply sum_congr rfl
  intro P _
  by_cases hP : P.Pairwise Disjoint
  · have hs := (exponent_squarefree_iff P).mpr hP
    rw [ite_eq_left hP]
    change AddMonoidAlgebra.ofCoeff ((Finsupp.single (profileExponent P) (1 : ℝ)).filter _) = _
    rw [Finsupp.filter_single_of_pos _ hs, exponent_of_disjoint hP]
    rfl
  · have hs := fun h => hP ((exponent_squarefree_iff P).mp h)
    rw [ite_eq_right hP]
    change AddMonoidAlgebra.ofCoeff ((Finsupp.single (profileExponent P) (1 : ℝ)).filter _) = 0
    rw [Finsupp.filter_single_of_neg _ hs, AddMonoidAlgebra.ofCoeff_zero]

private theorem eval_choice_monomial (x : Edges G → ℝ) (S : Finset (Edges G)) :
    MvPolynomial.eval x (MvPolynomial.monomial S.val.toFinsupp 1) = ∏ e ∈ S, x e := by
  rw [MvPolynomial.eval_monomial, one_mul]
  unfold Finsupp.prod
  have hs : S.val.toFinsupp.support = S := by simp
  rw [hs]
  apply prod_congr rfl
  intro e he
  simp only [Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem S.nodup he, pow_one]

theorem bound_eq_eval_squarefree_product [Fintype (Edges G)] (p : Edges G → ℝ)
    (hp : ∀ e, p e < 1) (C : I → Finset (Edges G))
    (corrected : Bool) (L : List (I ⊕ (I × I))) :
    bound p C corrected L = (∏ e : Edges G, (1 - p e)) *
      MvPolynomial.eval (odds p)
        (squarefreePart ((L.map (localChoicePolynomial ∘ choices C corrected)).prod)) := by
  rw [bound_eq_odds_sum p hp, ← List.map_map, squarefree_local_product, map_sum]
  exact congrArg _ (sum_congr rfl fun P _ => (eval_choice_monomial _ _).symm)

end

end D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities

namespace D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities

open Finset
open scoped BigOperators Classical

variable {V E I : Type*} {G : Graph V E}
variable [DecidableEq (Edges G)]

theorem mass_zero_of_chosen_zero [Fintype (Edges G)] (p : Edges G → ℝ)
    (S : Finset (Edges G)) {e : Edges G} (he : e ∈ S) (hp : p e = 0) :
    bernoulliMass p S = 0 := by
  rw [bernoulliMass, prod_eq_zero he hp, zero_mul]

theorem mass_zero_of_unchosen_one [Fintype (Edges G)] (p : Edges G → ℝ)
    (S : Finset (Edges G)) {e : Edges G} (he : e ∉ S) (hp : p e = 1) :
    bernoulliMass p S = 0 := by
  have hmem : e ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, he⟩
  rw [bernoulliMass, prod_eq_zero hmem (by rw [hp, sub_self]), mul_zero]

theorem squarefree_coefficient_counts_profiles
    (L : List (Finset (Finset (Edges G)))) (S : Finset (Edges G)) :
    (squarefreePart (L.map localChoicePolynomial).prod).coeff S.val.toFinsupp =
      ((disjointProfiles L).filter fun P => recover P = S).card := by
  rw [squarefree_local_product, MvPolynomial.coeff_sum]
  have hexp (P : List (Finset (Edges G))) :
      (recover P).val.toFinsupp = S.val.toFinsupp ↔ recover P = S :=
    Multiset.toFinsupp.injective.eq_iff.trans Finset.val_injective.eq_iff
  simp only [MvPolynomial.coeff_monomial, hexp]
  rw [← sum_filter]
  simp

/-- The preregistered weighted event on a partition into singletons and distinct pairs. -/
theorem weighted_reliability_event [DecidableEq I] [Fintype I] [Fintype (Edges G)]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I))) (_hPairs : ∀ j k, Sum.inr (j, k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ)
    (p : Edges G → ℝ) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    exactReliability p ≤ bound p C true L ∧ bound p C true L ≤ bound p C false L ∧
    ((∃ j k, Sum.inr (j, k) ∈ L ∧ ∃ a ∈ C j, ∃ b ∈ C k, a ≠ b ∧
      ¬ (spanningDeletion G {a, b}).toSimpleGraph.Connected ∧
      0 < bernoulliMass p {a, b}) → bound p C true L < bound p C false L) ∧
    ((∀ e, p e < 1) → ∀ corrected : Bool,
      bound p C corrected L =
        (∏ e : Edges G, (1 - p e)) *
          (∑ P ∈ disjointProfiles (L.map (choices C corrected)), ∏ e ∈ recover P, odds p e) ∧
      bound p C corrected L =
        (∏ e : Edges G, (1 - p e)) * MvPolynomial.eval (odds p)
          (squarefreePart ((L.map (localChoicePolynomial ∘ choices C corrected)).prod))) := by
  obtain ⟨hR, hB, hlt⟩ := reliability_le_corrected_le_raw hC hG L hDisj hCover p hp0 hp1
  refine ⟨hR, hB, ?_, fun hp corrected =>
    ⟨bound_eq_odds_sum p hp C corrected L, bound_eq_eval_squarefree_product p hp C corrected L⟩⟩
  rintro ⟨j, k, hjk, a, ha, b, hb, hab, hcut, hmass⟩
  exact hlt ⟨j, k, hjk, {a, b}, mem_compatible.mpr ⟨a, ha, b, hb, hab, rfl⟩, hcut, hmass⟩

section BernoulliThinning

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators unitInterval

variable {V E : Type*} {G : Graph V E} [Fintype (Edges G)] [DecidableEq (Edges G)]

/-- Each coordinate records whether its edge label fails. -/
noncomputable def thinningMeasure (p : Edges G → I) : Measure (Edges G → Bool) :=
  Measure.pi (fun e => bernoulliMeasure true false (p e))

private def failedLabels (b : Edges G → Bool) : Finset (Edges G) :=
  univ.filter fun e => b e = true

private theorem thinning_fiber (S : Finset (Edges G)) :
    failedLabels ⁻¹' ({S} : Set (Finset (Edges G))) =
      {fun e => decide (e ∈ S)} := by
  ext b
  change failedLabels b = S ↔ b = _
  constructor
  · intro h
    funext e
    have he := congrArg (fun T : Finset (Edges G) => e ∈ T) h
    simp only [failedLabels, mem_filter, mem_univ, true_and] at he
    cases hb : b e <;> simp_all
  · rintro rfl
    ext e
    simp [failedLabels]

private theorem thinning_mass (p : Edges G → I) (S : Finset (Edges G)) :
    (thinningMeasure p).real (failedLabels ⁻¹' ({S} : Set (Finset (Edges G)))) =
      bernoulliMass (fun e => (p e : ℝ)) S := by
  rw [thinning_fiber, thinningMeasure, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [bernoulliMass]
  rw [← prod_sdiff (subset_univ S)]
  conv_rhs => rw [mul_comm]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro e he
    have hn := (mem_sdiff.mp he).2
    rw [decide_eq_false hn]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp)
  · apply prod_congr rfl
    intro e he
    rw [decide_eq_true he]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp)

/-- Exact reliability is the probability that the independently thinned graph stays connected
on its original vertices. -/
theorem exactReliability_eq_thinningProbability (p : Edges G → I) :
    exactReliability (fun e => (p e : ℝ)) =
      (thinningMeasure p).real {b | (spanningDeletion G (failedLabels b)).toSimpleGraph.Connected} := by
  classical
  let D := (univ : Finset (Edges G)).powerset.filter
    (fun S => (spanningDeletion G S).toSimpleGraph.Connected)
  change (∑ S ∈ D, bernoulliMass (fun e => (p e : ℝ)) S) = _
  have hEvent : failedLabels ⁻¹' (D : Set (Finset (Edges G))) =
      {b | (spanningDeletion G (failedLabels b)).toSimpleGraph.Connected} := by
    ext b
    simp [D]
  rw [← hEvent, ← sum_measureReal_preimage_singleton D
    (fun S _ => (measurable_of_countable failedLabels) (measurableSet_singleton S))
    (fun _ _ => by
      letI : IsProbabilityMeasure (thinningMeasure p) := by unfold thinningMeasure; infer_instance
      exact measure_ne_top _ _)]
  exact sum_congr rfl fun S _ => (thinning_mass p S).symm

end BernoulliThinning

end D5.S3.Combinatorics.Graph.Reliability.UnequalProbabilities
