/- GID: D5/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/ExtensiveFullBlockFibers
   mirror-E: none(waiver:symbolic-iterated-block-fiber-classification)
   anchors: []
   utility: none
   digest: Classify attainable fine outputs and exact auxiliary alphabets under extensive full-block evolution. -/

import D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservationUniqueness
import D5.S3.ConceptDynamics.Appeal.MinimalAppealLabelCount
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Fine-state fibers of iterated extensive full-block observation. -/

set_option autoImplicit false

open scoped BigOperators
open Function

namespace D5.S3.ConceptDynamics.Sufficiency.ExtensiveFullBlockFibers

open D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
open D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservationUniqueness
open D5.S3.ConceptDynamics.Appeal.MinimalAppealLabelCount
open D5.S3.ConceptDynamics.Coding.FiberBinaryIdentification
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {X I : Type*}

/-- The full-block record of a fine state. -/
noncomputable def fullBits (b : X → I) (x : X → Bool) (i : I) : Bool := by
  classical
  exact decide (full b x i)

/-- A coarse bit becomes true if one of its participating bits was true. -/
noncomputable def coarseStep (J : I → I → Prop) (r : I → Bool) (i : I) : Bool := by
  classical
  exact decide (∃ j, J i j ∧ r j = true)

private theorem fullBits_true (b : X → I) (x : X → Bool) (i : I) :
    fullBits b x i = true ↔ full b x i := by
  classical
  simp [fullBits]

private theorem coarseStep_true (J : I → I → Prop) (r : I → Bool) (i : I) :
    coarseStep J r i = true ↔ ∃ j, J i j ∧ r j = true := by
  classical
  simp [coarseStep]

private theorem step_laws (b : X → I) (J : I → I → Prop) :
    Extensive (rule b J) ∧ ∀ x i, coarse b J x i → full b (rule b J x) i :=
  ((canonical_rule b J (fun _ => Set.univ)).2.2.2 (rule b J)).mp (fun _ _ h => h)

private theorem step_cases (b : X → I) (J : I → I → Prop) (x : X → Bool) (p : X)
    (h : rule b J x p = true) : x p = true ∨ coarse b J x (b p) := by
  classical
  simp only [rule, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, he⟩ | hp | ⟨j, hj, _, hf⟩
  · exact Or.inr ⟨j, hj, fun q hq => (he q hq).elim⟩
  · exact Or.inl hp
  · exact Or.inr ⟨j, hj, hf⟩

/-- Full-block observation semiconjugates the fine rule and its coarse step. -/
private theorem coarse_commutes (b : X → I) (J : I → I → Prop) (hJ : AdmissibleParticipation b J) :
    Semiconj (fullBits b) (rule b J) (coarseStep J) := by
  have hcomm := (canonical_conditions b J (fun _ => Set.univ)).2.mpr hJ
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [fullBits_true, hcomm x i, coarseStep_true]
  exact exists_congr (fun j => and_congr_right (fun _ => (fullBits_true b x j).symm))

/-- A point is true after finitely many steps exactly when it was initially
true or its block is full at that time. -/
theorem iterate_point (b : X → I) (J : I → I → Prop)
    (t : ℕ) (x : X → Bool) (p : X) :
    (rule b J)^[t] x p = true ↔ x p = true ∨ full b ((rule b J)^[t] x) (b p) := by
  induction t with
  | zero =>
    simpa only [iterate_zero_apply] using
      (or_iff_left_of_imp (fun (h : full b x (b p)) => h p rfl)).symm
  | succ t ih =>
    rw [iterate_succ_apply']
    constructor
    · intro h
      rcases step_cases b J _ _ h with hp | hc
      · exact (ih.mp hp).imp_right (fun hf q hq =>
          (step_laws b J).1 _ q (hf q hq))
      · exact Or.inr ((step_laws b J).2 _ _ hc)
    · rintro (hp | hf)
      · exact (step_laws b J).1 _ p (ih.mpr (Or.inl hp))
      · exact hf p rfl

private theorem coarse_iterate_extensive (J : I → I → Prop) (hJ : ∀ i, J i i)
    (t : ℕ) (r : I → Bool) (i : I) (hi : r i = true) :
    ((coarseStep J)^[t] r) i = true := by
  induction t with
  | zero => exact hi
  | succ t ih =>
    rw [iterate_succ_apply']
    exact (coarseStep_true _ _ _).mpr ⟨i, hJ i, ih⟩

/-- Every fine state with the prescribed final full-block vector is attainable
from some fine initial state with the prescribed initial full-block vector. -/
theorem attainable_iff (b : X → I) (hb : Surjective b) (J : I → I → Prop)
    (hJ : ∀ i, J i i) (t : ℕ) (r : I → Bool) (y : X → Bool) :
    (∃ x, fullBits b x = r ∧ (rule b J)^[t] x = y) ↔
      fullBits b y = (coarseStep J)^[t] r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(coarse_commutes b J (fun i => Or.inr (hJ i)) |>.iterate_right t) x, hx]
  · intro hy
    let R := (coarseStep J)^[t] r
    let x (p : X) : Bool := if r (b p) then true else if R (b p) then false else y p
    have hinitial : fullBits b x = r := by
      funext i
      cases hri : r i with
      | true =>
        apply (fullBits_true b x i).mpr
        intro p hp
        simp [x, hp, hri]
      | false =>
        apply Bool.eq_false_iff.mpr
        intro hf
        have hx := (fullBits_true b x i).mp hf
        cases hRi : R i with
        | true =>
          obtain ⟨p, hp⟩ := hb i
          have := hx p hp
          simp [x, hp, hri, hRi] at this
        | false =>
          have hyi : fullBits b y i = false := (congrFun hy i).trans hRi
          apply Bool.false_ne_true ∘ (hyi.symm.trans ·)
          apply (fullBits_true b y i).mpr
          intro p hp
          simpa [x, hp, hri, hRi] using hx p hp
    refine ⟨x, hinitial, ?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [iterate_point b J, ← fullBits_true b ((rule b J)^[t] x) (b p),
      (coarse_commutes b J (fun i => Or.inr (hJ i)) |>.iterate_right t) x, hinitial]
    change (x p = true ∨ R (b p) = true) ↔ y p = true
    cases hR : R (b p) with
    | false =>
      have hr : r (b p) = false := Bool.eq_false_iff.mpr (fun h =>
        Bool.false_ne_true (hR.symm.trans (coarse_iterate_extensive J hJ t r (b p) h)))
      simp [x, hr, hR]
    | true =>
      have hfy := (fullBits_true b y (b p)).mp ((congrFun hy (b p)).trans hR) p rfl
      simp [hfy]

private theorem card_fullBits_fiber [Fintype I] [Finite X] (b : X → I) (r : I → Bool) :
    Nat.card {y : X → Bool // fullBits b y = r} =
      ∏ i, if r i then 1 else 2 ^ Nat.card {p : X // b p = i} - 1 := by
  classical
  let B (i : I) := {p : X // b p = i}
  let e : (X → Bool) ≃ (∀ i, B i → Bool) :=
    Equiv.piCongrFiberwise (f := b) (fun _ => Equiv.refl _)
  let valid (i : I) (f : B i → Bool) := if r i then f = fun _ => true else f ≠ fun _ => true
  have hiff (y : X → Bool) : fullBits b y = r ↔ ∀ i, valid i (e y i) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    have hlocal : full b y i ↔ e y i = fun _ => true := by
      constructor
      · intro h; funext p; exact h p.val p.property
      · intro h p hp; exact congrFun h ⟨p, hp⟩
    cases hr : r i
    · rw [show valid i (e y i) ↔ ¬ full b y i by simp [valid, hr, ← hlocal]]
      exact ⟨fun h hf => Bool.false_ne_true (h.symm.trans ((fullBits_true b y i).mpr hf)),
        fun h => Bool.eq_false_iff.mpr (fun hf => h ((fullBits_true b y i).mp hf))⟩
    · simpa [valid, hr, ← hlocal] using fullBits_true b y i
  let eqv : {y : X → Bool // fullBits b y = r} ≃ ∀ i, {f : B i → Bool // valid i f} :=
    (e.subtypeEquiv hiff).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr eqv, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let top : B i → Bool := fun _ => true
  cases hr : r i
  · have htype : valid i = fun f => f ≠ top := by funext f; simp [valid, hr, top]
    rw [Nat.card_congr (Equiv.subtypeEquivProp htype)]
    change Nat.card {f : {p : X // b p = i} → Bool // f ≠ (fun _ => true)} = _
    let _ := Fintype.ofFinite {p : X // b p = i}
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_bool, Bool.false_eq_true, ite_false]
  · have htype : valid i = fun f => f = top := by funext f; simp [valid, hr, top]
    rw [Nat.card_congr (Equiv.subtypeEquivProp htype)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_eq, ite_true]

/-- The fiber of possible fine outputs has one choice on each full block and
all assignments except the all-true assignment on each remaining block. -/
theorem attained_card [Fintype I] [Finite X] (b : X → I) (hb : Surjective b)
    (J : I → I → Prop) (hJ : ∀ i, J i i) (t : ℕ) (r : I → Bool) :
    Nat.card {y : X → Bool // ∃ x, fullBits b x = r ∧ (rule b J)^[t] x = y} =
      ∏ i, if ((coarseStep J)^[t] r) i then 1 else 2 ^ Nat.card {p : X // b p = i} - 1 := by
  have h : (fun y => ∃ x, fullBits b x = r ∧ (rule b J)^[t] x = y) =
      (fun y => fullBits b y = (coarseStep J)^[t] r) :=
    funext fun y => propext (attainable_iff b hb J hJ t r y)
  rw [Nat.card_congr (Equiv.subtypeEquivProp h), card_fullBits_fiber]

private theorem diversity_eq [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] (b : X → I) (hb : Surjective b)
    (J : I → I → Prop) (hJ : ∀ i, J i i) (t : ℕ) (r : I → Bool) :
    fiberTargetDiversity (fullBits b) ((rule b J)^[t]) r =
      ∏ i, if ((coarseStep J)^[t] r) i then 1 else 2 ^ Nat.card {p : X // b p = i} - 1 := by
  classical
  let s := fiberTargetValues (fullBits b) ((rule b J)^[t]) r
  have h : (fun y => y ∈ s) = (fun y => ∃ x, fullBits b x = r ∧ (rule b J)^[t] x = y) := by
    funext y
    exact propext (by simp [s, fiberTargetValues, Finset.mem_image])
  unfold fiberTargetDiversity
  change s.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivProp h)]
  exact attained_card b hb J hJ t r

private theorem worst_diversity_reflexive [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (b : X → I) (hb : Surjective b)
    (J : I → I → Prop) (hJ : ∀ i, J i i) (t : ℕ) :
    worstFiberDiversity (fullBits b) ((rule b J)^[t]) =
      (∏ i, (2 ^ Nat.card {p : X // b p = i} - 1)) ∧
    fiberTargetDiversity (fullBits b) ((rule b J)^[t]) (fun _ => false) =
      ∏ i, (2 ^ Nat.card {p : X // b p = i} - 1) := by
  classical
  let zero : I → Bool := fun _ => false
  have hzero : coarseStep J zero = zero := by
    funext i
    apply Bool.eq_false_iff.mpr
    simp [coarseStep_true, zero]
  have hmax : fiberTargetDiversity (fullBits b) ((rule b J)^[t]) zero =
      ∏ i, (2 ^ Nat.card {p : X // b p = i} - 1) := by
    rw [diversity_eq b hb J hJ, iterate_fixed hzero]
    rfl
  refine ⟨le_antisymm ?_ ?_, hmax⟩
  · apply Finset.sup_le
    intro r _
    rw [diversity_eq b hb J hJ]
    apply Finset.prod_le_prod
    intro i _
    have hne : Nonempty {p : X // b p = i} := by
      obtain ⟨p, hp⟩ := hb i
      exact ⟨⟨p, hp⟩⟩
    have hpos : 0 < Nat.card {p : X // b p = i} := Nat.card_pos
    have ht : 2 ≤ 2 ^ Nat.card {p : X // b p = i} := by
      simpa only [pow_one] using (pow_le_pow_right₀ (a := (2 : ℕ)) (by decide) (Nat.succ_le_of_lt hpos))
    split <;> omega
  · have hm := Finset.le_sup (f := fiberTargetDiversity (fullBits b) ((rule b J)^[t]))
      (Finset.mem_univ zero)
    rwa [hmax] at hm

-- The fine rule does not test self-participation in its update formula.
private theorem rule_add_diagonal (b : X → I) (J : I → I → Prop) :
    rule b (fun i j => J i j ∨ i = j) = rule b J := by
  classical
  funext x p
  apply Bool.eq_iff_iff.mpr
  have empty_iff : EmptyParticipant b (fun i j => J i j ∨ i = j) (b p) ↔
      EmptyParticipant b J (b p) := by
    constructor
    · rintro ⟨j, hj | hj, hnone⟩
      · exact ⟨j, hj, hnone⟩
      · exact (hnone p hj).elim
    · rintro ⟨j, hj, hnone⟩
      exact ⟨j, Or.inl hj, hnone⟩
  simp only [rule, decide_eq_true_eq, empty_iff]
  constructor
  · rintro (h | h | ⟨j, hj | heq, hne, hf⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, hj, hne, hf⟩)
    · exact (hne heq.symm).elim
  · rintro (h | h | ⟨j, hj, hne, hf⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, Or.inl hj, hne, hf⟩)

/-- The all-false full-block record attains the greatest fine-output diversity. -/
theorem worst_diversity [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (b : X → I) (hb : Surjective b) (J : I → I → Prop) (t : ℕ) :
    worstFiberDiversity (fullBits b) ((rule b J)^[t]) =
      (∏ i, (2 ^ Nat.card {p : X // b p = i} - 1)) ∧
    fiberTargetDiversity (fullBits b) ((rule b J)^[t]) (fun _ => false) =
      ∏ i, (2 ^ Nat.card {p : X // b p = i} - 1) := by
  have h := worst_diversity_reflexive b hb (fun i j => J i j ∨ i = j) (fun _ => Or.inr rfl) t
  rw [rule_add_diagonal b J] at h
  exact h

/-- An auxiliary alphabet of size `m` suffices to answer every point query
at time `t` from the initial full-block record exactly at the stated threshold. -/
theorem point_decoder_iff [Finite X] [Fintype I] (b : X → I) (hb : Surjective b)
    (J : I → I → Prop) (t m : ℕ) :
    (∃ (encode : (X → Bool) → Fin m) (decode : (I → Bool) → Fin m → X → Bool),
      ∀ (x : X → Bool) (p : X), decode (fullBits b x) (encode x) p = (rule b J)^[t] x p) ↔
      (∏ i, (2 ^ Nat.card {p : X // b p = i} - 1)) ≤ m := by
  classical
  let _ := Fintype.ofFinite X
  let target := (rule b J)^[t]
  have hdiv := (worst_diversity b hb J t).1
  obtain ⟨⟨optimal, hoptimal⟩, hlower⟩ := minimal_appeal_label_count (fullBits b) target
  constructor
  · rintro ⟨encode, decode, hdecode⟩
    rw [← hdiv]
    apply hlower encode
    intro x y hread hcode
    funext p
    change (rule b J)^[t] x p = (rule b J)^[t] y p
    rw [← hdecode x p, ← hdecode y p, hread, hcode]
  · intro h
    have hsize : worstFiberDiversity (fullBits b) target ≤ m := hdiv.trans_le h
    let encode : (X → Bool) → Fin m := fun x => Fin.castLE hsize (optimal x)
    let readout (x : X → Bool) := (fullBits b x, encode x)
    have hconst ⦃x y : X → Bool⦄ (hread : readout x = readout y) : target x = target y :=
      hoptimal x y (congrArg Prod.fst hread) (Fin.castLE_injective hsize (congrArg Prod.snd hread))
    obtain ⟨decode, hdecode⟩ := (target_recovery_criterion readout target).1.mpr hconst
    refine ⟨encode, fun r k => decode (r, k), fun x p => ?_⟩
    exact congrFun (congrFun hdecode x) p |>.symm

end D5.S3.ConceptDynamics.Sufficiency.ExtensiveFullBlockFibers
