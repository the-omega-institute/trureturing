/- GID: D5/S3/Algebra/AxiswiseAffineIdempotents
   generality: G
   mirror-B: D5/B/S3/Algebra/AxiswiseAffineIdempotents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Idempotents of axiswise affine monoids, their counts, images and commuting families. -/

import Mathlib.Algebra.Order.Ring.Idempotent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.NAry
import Mathlib.Order.Minimal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Idempotents of axiswise affine monoids

An element `P : ι → K × K` acts on `ι → K` by `x ↦ a x + b` on each axis. An
idempotent operator is determined by its range over every commutative ring, two
idempotents commute exactly when their ranges meet, and the idempotents through a
point form a Boolean algebra. Over a ring whose only idempotents are zero and one,
these families are exactly the maximal commuting ones.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.AxiswiseAffineIdempotents

variable {ι K : Type*}

section Ring

variable [Ring K]

/-- Axiswise composition of affine maps, `(a, b) ⋆ (c, d) = (a c, a d + b)`. -/
def comp (P Q : ι → K × K) : ι → K × K :=
  fun i => ((P i).1 * (Q i).1, (P i).1 * (Q i).2 + (P i).2)

/-- The operator `x ↦ a x + b` on each axis. -/
def act (P : ι → K × K) (x : ι → K) : ι → K := fun i => (P i).1 * x i + (P i).2

/-- Composition of coefficient pairs is composition of operators. -/
theorem act_comp (P Q : ι → K × K) (x : ι → K) : act (comp P Q) x = act P (act Q x) := by
  funext i
  simp only [act, comp]
  noncomm_ring

/-- Coordinate criterion for idempotence over an arbitrary ring. -/
theorem idempotent_iff (P : ι → K × K) :
    comp P P = P ↔ ∀ i, IsIdempotentElem (P i).1 ∧ (P i).1 * (P i).2 = 0 := by
  simp only [funext_iff, comp, Prod.ext_iff, add_eq_right, IsIdempotentElem]

/-- The idempotent operators are exactly those that keep or pin each axis if and only if
zero and one are the only idempotent scalars. -/
theorem keep_or_pin_iff [Nonempty ι] :
    (∀ P : ι → K × K, comp P P = P ↔ ∀ i, P i = (1, 0) ∨ (P i).1 = 0) ↔
      ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h e he
    have hP : comp (fun _ : ι => (e, (0 : K))) (fun _ => (e, 0)) = fun _ => (e, 0) :=
      (idempotent_iff _).2 fun _ => ⟨he, mul_zero e⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    rcases (h _).1 hP i with h1 | h0
    · exact Or.inr (congrArg Prod.fst h1)
    · exact Or.inl h0
  · intro hK P
    rw [idempotent_iff]
    refine forall_congr' fun i => ⟨fun ⟨h, h'⟩ => ?_, ?_⟩
    · rcases hK _ h with h0 | h1
      · exact Or.inr h0
      · exact Or.inl (Prod.ext h1 (by simpa [h1] using h'))
    · rintro (h | h) <;> simp [h, IsIdempotentElem]

/-- The number of idempotents that keep exactly `r` axes. -/
theorem card_idempotents_of_rank [Fintype ι] [Finite K] [Nontrivial K]
    (hK : ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) (r : ℕ) :
    Nat.card {P : ι → K × K // comp P P = P ∧ {i | (P i).1 = 1}.ncard = r} =
      (Fintype.card ι).choose r * Nat.card K ^ (Fintype.card ι - r) := by
  classical
  have := Fintype.ofFinite K
  let e : {P : ι → K × K // comp P P = P ∧ {i | (P i).1 = 1}.ncard = r} ≃
      Σ S : {S : Finset ι // S.card = r}, ({i // i ∈ S.1ᶜ} → K) :=
    { toFun := fun P => ⟨⟨Finset.univ.filter fun i => (P.1 i).1 = 1, by
          refine Eq.trans ?_ P.2.2
          rw [Set.ncard_eq_toFinset_card']
          congr 1
          ext i
          simp⟩, fun i => (P.1 i).2⟩
      invFun := fun s => ⟨fun i => if h : i ∈ s.1.1ᶜ then (0, s.2 ⟨i, h⟩) else (1, 0), by
          rw [idempotent_iff]
          intro i
          by_cases h : i ∈ s.1.1 <;> simp [h, IsIdempotentElem], by
          refine Eq.trans ?_ s.1.2
          rw [Set.ncard_eq_toFinset_card']
          congr 1
          ext i
          by_cases h : i ∈ s.1.1 <;> simp [h]⟩
      left_inv := by
        rintro ⟨P, hP, hr⟩
        apply Subtype.ext
        funext i
        have : Nonempty ι := ⟨i⟩
        rcases (keep_or_pin_iff.2 hK P).1 hP i with h | h
        · simp [h]
        · have : P i = (0, (P i).2) := Prod.ext h rfl
          simp [h, ← this]
      right_inv := by
        rintro ⟨⟨S, hS⟩, f⟩
        have hset : (Finset.univ.filter fun i =>
            (if h : i ∈ Sᶜ then ((0 : K), f ⟨i, h⟩) else (1, 0)).1 = 1) = S := by
          ext i
          by_cases h : i ∈ S <;> simp [h]
        refine Sigma.ext (Subtype.ext hset) ?_
        refine Function.hfunext (by simp only [hset]) ?_
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have : i = j := (Subtype.heq_iff_coe_eq fun x => by simp only [hset]).1 hij
        subst this
        simp [Finset.mem_compl.1 hj] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hf (S : {S : Finset ι // S.card = r}) :
      Fintype.card ({i // i ∈ S.1ᶜ} → K) = Fintype.card K ^ (Fintype.card ι - r) := by
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, S.2]
  rw [Finset.sum_congr rfl fun S _ => hf S, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, smul_eq_mul]

/-- The standard count of idempotents holds exactly for nontrivial rings whose only
idempotents are zero and one. -/
theorem card_idempotents_eq_iff [Fintype ι] [Nonempty ι] [Finite K] :
    Nat.card {P : ι → K × K // comp P P = P} = (1 + Nat.card K) ^ Fintype.card ι ↔
      Nontrivial K ∧ ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  classical
  let A := {v : K × K // IsIdempotentElem v.1 ∧ v.1 * v.2 = 0}
  have hcard : Nat.card {P : ι → K × K // comp P P = P} = Nat.card A ^ Fintype.card ι := by
    rw [Nat.card_congr ((Equiv.subtypeEquivRight idempotent_iff).trans
      (Equiv.subtypePiEquivPi (p := fun _ (v : K × K) => IsIdempotentElem v.1 ∧ v.1 * v.2 = 0))),
      Nat.card_pi, Finset.prod_const, Finset.card_univ]
  rw [hcard, Nat.pow_left_inj Fintype.card_ne_zero]
  let f : Option K → A := fun o => o.elim ⟨(1, 0), .one, mul_zero _⟩
    fun b => ⟨(0, b), .zero, zero_mul _⟩
  have hinj (_ : Nontrivial K) : Function.Injective f := by
    rintro (_ | b) (_ | c) hbc
    · rfl
    · exact absurd (congrArg (fun v : A => v.1.1) hbc) one_ne_zero
    · exact absurd (congrArg (fun v : A => v.1.1) hbc) zero_ne_one
    · exact congrArg some (congrArg (fun v : A => v.1.2) hbc)
  have hopt : Nat.card (Option K) = 1 + Nat.card K := by
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} K), Nat.card_sum,
      Nat.card_unique (α := PUnit.{1}), add_comm]
  constructor
  · intro h
    have hn : Nontrivial K := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      have h1 : Nat.card K = 1 := Nat.card_unique
      have h2 : Nat.card A = 1 := by
        have : Nonempty A := ⟨f none⟩
        exact Nat.card_unique
      omega
    have hbij := (Nat.bijective_iff_injective_and_card f).2 ⟨hinj hn, hopt.trans h.symm⟩
    refine ⟨hn, fun e he => ?_⟩
    obtain ⟨o, ho⟩ := hbij.2 ⟨(e, 0), he, mul_zero _⟩
    have h1 : (f o).1.1 = e := congrArg (fun v : A => v.1.1) ho
    rcases o with _ | b
    · exact Or.inr h1.symm
    · exact Or.inl h1.symm
  · rintro ⟨hn, hK⟩
    rw [← hopt]
    refine (Nat.card_congr (Equiv.ofBijective f ⟨hinj hn, ?_⟩)).symm
    rintro ⟨⟨a, b⟩, ha, hab⟩
    rcases hK a ha with h | h
    · exact ⟨some b, Subtype.ext (Prod.ext h.symm rfl)⟩
    · refine ⟨none, Subtype.ext (Prod.ext h.symm ?_)⟩
      change 0 = b
      simpa [h] using hab.symm

/-- The range of an idempotent operator is its set of fixed points. -/
theorem mem_range_act_iff {P : ι → K × K} (hP : comp P P = P) (x : ι → K) :
    x ∈ Set.range (act P) ↔ act P x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  rw [← act_comp, hP]

private theorem act_injective : Function.Injective (act : (ι → K × K) → (ι → K) → ι → K) := by
  intro P Q h
  funext i
  have h0 := congrFun (congrFun h 0) i
  have h1 := congrFun (congrFun h 1) i
  simp only [act, Pi.zero_apply, Pi.one_apply, mul_zero, zero_add, mul_one] at h0 h1
  rw [h0] at h1
  exact Prod.ext (add_right_cancel h1) h0

/-- One range is contained in the range of an idempotent operator exactly when
composition with that idempotent on the left changes nothing. -/
theorem range_subset_iff (P : ι → K × K) {Q : ι → K × K} (hQ : comp Q Q = Q) :
    Set.range (act P) ⊆ Set.range (act Q) ↔ comp Q P = P := by
  constructor
  · intro h
    refine act_injective (funext fun x => ?_)
    rw [act_comp]
    exact (mem_range_act_iff hQ _).1 (h ⟨x, rfl⟩)
  · rintro h _ ⟨x, rfl⟩
    exact ⟨act P x, by rw [← act_comp, h]⟩

/-- Composition on the right with an idempotent changes nothing exactly when its
multiplier absorbs, and exactly when it identifies no more points. -/
theorem absorb_tfae (P : ι → K × K) {Q : ι → K × K} (hQ : comp Q Q = Q) :
    List.TFAE [comp P Q = P, ∀ i, (P i).1 * (Q i).1 = (P i).1,
      ∀ x y, act Q x = act Q y → act P x = act P y] := by
  tfae_have 1 → 2 := fun h i => congrArg Prod.fst (congrFun h i)
  tfae_have 2 → 3 := by
    intro h x y hxy
    funext i
    have hi := congrFun hxy i
    simp only [act, add_left_inj] at hi ⊢
    rw [← h i, mul_assoc, hi, ← mul_assoc]
  tfae_have 3 → 1 := by
    intro h
    refine act_injective (funext fun x => ?_)
    rw [act_comp]
    exact h _ _ (by rw [← act_comp, hQ])
  tfae_finish

end Ring

section CommRing

variable [CommRing K]

/-- Idempotents are closed under composition and form a left regular band. -/
theorem left_regular_band {P Q : ι → K × K} (hP : comp P P = P) (hQ : comp Q Q = Q) :
    comp (comp P Q) (comp P Q) = comp P Q ∧ comp (comp P Q) P = comp P Q := by
  rw [idempotent_iff] at hP hQ
  constructor
  · rw [idempotent_iff]
    intro i
    refine ⟨(hP i).1.mul (hQ i).1, ?_⟩
    simp only [comp]
    linear_combination (P i).1 * (P i).1 * (hQ i).2 + (Q i).1 * (hP i).2
  · funext i
    refine Prod.ext ?_ ?_
    · simp only [comp]
      linear_combination (Q i).1 * (hP i).1.eq
    · simp only [comp]
      linear_combination (Q i).1 * (hP i).2

/-- Over every commutative ring an idempotent operator is determined by its range. -/
theorem range_injOn :
    Set.InjOn (fun P : ι → K × K => Set.range (act P)) {P | comp P P = P} := by
  intro P hP Q hQ h
  have h1 : comp Q P = P := (range_subset_iff P hQ).1 h.subset
  have h2 : comp P Q = Q := (range_subset_iff Q hP).1 h.symm.subset
  have h3 := (left_regular_band hP hQ).2
  rw [h2, h1] at h3
  exact h3

/-- Over a ring with only the trivial idempotents, idempotent operators correspond to
the sets obtained by prescribing the values of some coordinates. -/
theorem range_bijOn_axis_flats (hK : ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Set.BijOn (fun P : ι → K × K => Set.range (act P)) {P | comp P P = P}
      {S | ∃ (J : Set ι) (c : ι → K), S = {x | ∀ i ∈ J, x i = c i}} := by
  classical
  refine ⟨fun P hP => ⟨{i | (P i).1 = 0}, fun i => (P i).2, ?_⟩, range_injOn, ?_⟩
  · ext x
    change x ∈ Set.range (act P) ↔ _
    rw [mem_range_act_iff hP, funext_iff]
    refine forall_congr' fun i => ?_
    have : Nonempty ι := ⟨i⟩
    rcases (keep_or_pin_iff.2 hK P).1 hP i with h | h
    · simp only [act, h, one_mul, add_zero, Set.mem_ofPred_eq, true_iff]
      intro h10
      rw [← one_mul (x i), h10, zero_mul]
    · simp [act, h, eq_comm]
  · rintro _ ⟨J, c, rfl⟩
    let P : ι → K × K := fun i => if i ∈ J then (0, c i) else (1, 0)
    have hP : comp P P = P := by
      rw [idempotent_iff]
      intro i
      by_cases h : i ∈ J <;> simp [P, h, IsIdempotentElem]
    refine ⟨P, hP, ?_⟩
    ext x
    change x ∈ Set.range (act P) ↔ _
    rw [mem_range_act_iff hP, funext_iff]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ J <;> simp [P, act, h, eq_comm]

/-- Two idempotents commute exactly when their ranges meet, and then composition is
intersection of ranges. -/
theorem commute_tfae {P Q : ι → K × K} (hP : comp P P = P) (hQ : comp Q Q = Q) :
    List.TFAE [comp P Q = comp Q P,
      (Set.range (act P) ∩ Set.range (act Q)).Nonempty,
      Set.range (act (comp P Q)) = Set.range (act P) ∩ Set.range (act Q)] := by
  tfae_have 1 → 3 := by
    intro h
    ext x
    rw [Set.mem_inter_iff, mem_range_act_iff (left_regular_band hP hQ).1, mem_range_act_iff hP,
      mem_range_act_iff hQ, act_comp]
    refine ⟨fun hx => ?_, fun hx => by rw [hx.2, hx.1]⟩
    have hx' : act Q (act P x) = x := by rw [← act_comp, ← h, act_comp, hx]
    constructor
    · rw [← hx, ← act_comp P P, hP]
    · rw [← hx', ← act_comp Q Q, hQ]
  tfae_have 3 → 2 := fun h => h ▸ ⟨_, 0, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨c, hc, hc'⟩
    rw [mem_range_act_iff hP] at hc
    rw [mem_range_act_iff hQ] at hc'
    funext i
    have h := congrFun hc i
    have h' := congrFun hc' i
    simp only [act] at h h'
    refine Prod.ext (mul_comm _ _) ?_
    simp only [comp]
    linear_combination (1 - (Q i).1) * h - (1 - (P i).1) * h'
  tfae_finish

/-- The idempotent with multiplier `e` that fixes the point `c`. -/
def through (c : ι → K) (e : ι → {e : K // IsIdempotentElem e}) : ι → K × K :=
  fun i => ((e i : K), (1 - (e i : K)) * c i)

/-- The idempotents fixing a point form a Boolean algebra: multipliers correspond to
axiswise idempotent scalars, meet is composition, and joins of ranges are affine sums. -/
theorem through_boolean (c : ι → K) :
    Set.BijOn (through c) Set.univ {P | comp P P = P ∧ act P c = c} ∧
      (∀ e f, through c (e ⊓ f) = comp (through c e) (through c f)) ∧
      (∀ e, through c eᶜ = fun i => (1 - (through c e i).1, (through c e i).1 * c i)) ∧
      (∀ e f, e ≤ f ↔ Set.range (act (through c e)) ⊆ Set.range (act (through c f))) ∧
      (∀ e f, Set.range (act (through c (e ⊓ f))) =
        Set.range (act (through c e)) ∩ Set.range (act (through c f))) ∧
      (∀ e f, Set.range (act (through c (e ⊔ f))) =
        Set.image2 (fun x y => x + y - c)
          (Set.range (act (through c e))) (Set.range (act (through c f)))) := by
  have hidem (e : ι → {e : K // IsIdempotentElem e}) :
      comp (through c e) (through c e) = through c e := by
    rw [idempotent_iff]
    refine fun i => ⟨(e i).2, ?_⟩
    simp only [through]
    linear_combination -(c i) * (e i).2.eq
  have hfix (e : ι → {e : K // IsIdempotentElem e}) : act (through c e) c = c := by
    funext i
    simp only [act, through]
    ring
  have hinj : Function.Injective (through (K := K) c) := fun e f h =>
    funext fun i => Subtype.ext (congrArg Prod.fst (congrFun h i))
  have hmeet (e f : ι → {e : K // IsIdempotentElem e}) :
      through c (e ⊓ f) = comp (through c e) (through c f) := by
    funext i
    refine Prod.ext rfl ?_
    change (1 - (e i : K) * (f i : K)) * c i =
      (e i : K) * ((1 - (f i : K)) * c i) + (1 - (e i : K)) * c i
    ring
  have hmem (e : ι → {e : K // IsIdempotentElem e}) (x : ι → K) :
      x ∈ Set.range (act (through c e)) ↔ ∀ i, (1 - (e i : K)) * (x i - c i) = 0 := by
    rw [mem_range_act_iff (hidem e), funext_iff]
    refine forall_congr' fun i => ?_
    simp only [act, through]
    constructor <;> intro h <;> linear_combination -h
  refine ⟨⟨fun e _ => ⟨hidem e, hfix e⟩, hinj.injOn, ?_⟩, hmeet, ?_, ?_, ?_, ?_⟩
  · rintro P ⟨hP, hc⟩
    rw [idempotent_iff] at hP
    refine ⟨fun i => ⟨(P i).1, (hP i).1⟩, Set.mem_univ _, funext fun i => Prod.ext rfl ?_⟩
    have h := congrFun hc i
    simp only [act] at h
    simp only [through]
    linear_combination -h
  · intro e
    funext i
    refine Prod.ext rfl ?_
    change (1 - (1 - (e i : K))) * c i = (e i : K) * c i
    ring
  · intro e f
    rw [range_subset_iff _ (hidem f), ← hmeet, hinj.eq_iff, inf_eq_right]
  · intro e f
    rw [hmeet]
    have h := (commute_tfae (hidem e) (hidem f)).out 2 3
    exact h.1 ⟨c, ⟨c, hfix e⟩, ⟨c, hfix f⟩⟩
  · intro e f
    ext x
    rw [hmem, Set.mem_image2]
    have hsup (i : ι) : (((e ⊔ f) i : {e : K // IsIdempotentElem e}) : K) =
        (e i : K) + (f i : K) - (e i : K) * (f i : K) := rfl
    simp only [hsup, hmem]
    constructor
    · intro hx
      refine ⟨fun i => c i + (e i : K) * (x i - c i), ?_,
        fun i => c i + (1 - (e i : K)) * (x i - c i), ?_, ?_⟩
      · intro i
        linear_combination -(x i - c i) * (e i).2.eq
      · intro i
        linear_combination hx i
      · funext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      simp only [Pi.add_apply, Pi.sub_apply]
      linear_combination (1 - (f i : K)) * hy i + (1 - (e i : K)) * hz i

private theorem exists_common_fixed_point
    (hK : (∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) ∨ Finite (ι → K))
    {C : Set (ι → K × K)} (hC : ∀ P ∈ C, comp P P = P)
    (hcomm : ∀ P ∈ C, ∀ Q ∈ C, comp P Q = comp Q P) :
    ∃ c : ι → K, ∀ P ∈ C, act P c = c := by
  classical
  rcases hK with hK | hfin
  · refine ⟨fun i => if h : ∃ P ∈ C, (P i).1 = 0 then (h.choose i).2 else 0, ?_⟩
    intro P hP
    funext i
    simp only [act]
    have : Nonempty ι := ⟨i⟩
    rcases (keep_or_pin_iff.2 hK P).1 (hC P hP) i with h | h
    · simp only [h, one_mul, add_zero]
    · have hex : ∃ P ∈ C, (P i).1 = 0 := ⟨P, hP, h⟩
      rw [dite_eq_left hex, h, zero_mul, zero_add]
      have hpq := congrArg Prod.snd (congrFun (hcomm P hP _ hex.choose_spec.1) i)
      simpa [comp, h, hex.choose_spec.2] using hpq
  · have : Finite (ι → K × K) :=
      Finite.of_injective (fun P => ((fun i => (P i).1, fun i => (P i).2) : (ι → K) × (ι → K)))
        fun P Q h => funext fun i => Prod.ext (congrFun (congrArg Prod.fst h) i)
          (congrFun (congrArg Prod.snd h) i)
    induction C, C.toFinite using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert P C _ _ ih =>
      obtain ⟨c, hc⟩ := ih (fun Q hQ => hC Q (Set.mem_insert_of_mem _ hQ))
        fun Q hQ R hR => hcomm Q (Set.mem_insert_of_mem _ hQ) R (Set.mem_insert_of_mem _ hR)
      refine ⟨act P c, ?_⟩
      rintro Q (rfl | hQ)
      · rw [← act_comp, hC Q (Set.mem_insert _ _)]
      · rw [← act_comp, hcomm Q (Set.mem_insert_of_mem _ hQ) P (Set.mem_insert _ _), act_comp,
          hc Q hQ]

/-- The maximal families of pairwise commuting idempotents are exactly the families of
idempotents through a point, and distinct points give distinct families. -/
theorem maximal_commuting_bijOn
    (hK : (∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) ∨ Finite (ι → K)) :
    Set.BijOn (fun c : ι → K => {P : ι → K × K | comp P P = P ∧ act P c = c}) Set.univ
      {C | Maximal (fun C : Set (ι → K × K) =>
        (∀ P ∈ C, comp P P = P) ∧ ∀ P ∈ C, ∀ Q ∈ C, comp P Q = comp Q P) C} := by
  have hkernel (c : ι → K) : (∀ P ∈ {P : ι → K × K | comp P P = P ∧ act P c = c}, comp P P = P) ∧
      ∀ P ∈ {P : ι → K × K | comp P P = P ∧ act P c = c},
        ∀ Q ∈ {P : ι → K × K | comp P P = P ∧ act P c = c}, comp P Q = comp Q P := by
    refine ⟨fun P hP => hP.1, fun P hP Q hQ => ?_⟩
    have h := (commute_tfae hP.1 hQ.1).out 1 2
    exact h.2 ⟨c, ⟨c, hP.2⟩, ⟨c, hQ.2⟩⟩
  have hconst (c : ι → K) : (fun i => (0, c i)) ∈
      {P : ι → K × K | comp P P = P ∧ act P c = c} := by
    constructor <;> funext i <;> simp [comp, act]
  refine ⟨fun c _ => ⟨hkernel c, ?_⟩, ?_, ?_⟩
  · intro C hC hle P hP
    refine ⟨hC.1 P hP, ?_⟩
    have h := hC.2 P hP _ (hle (hconst c))
    funext i
    simpa [comp, act] using congrArg Prod.snd (congrFun h i)
  · intro c _ d _ h
    have hc : (fun i => (0, c i)) ∈ {P : ι → K × K | comp P P = P ∧ act P d = d} := by
      exact (Set.ext_iff.1 h _).1 (hconst c)
    funext i
    simpa [act] using congrFun hc.2 i
  · intro C hC
    rw [Set.mem_ofPred_eq] at hC
    obtain ⟨c, hc⟩ := exists_common_fixed_point hK hC.prop.1 hC.prop.2
    refine ⟨c, Set.mem_univ _, ?_⟩
    exact (hC.eq_of_le (hkernel c) fun P hP => (⟨hC.prop.1 P hP, hc P hP⟩ :
      comp P P = P ∧ act P c = c)).symm

/-- Every operator shares its range with exactly one idempotent if and only if the scalar
ring is von Neumann regular. -/
theorem existsUnique_idempotent_range_iff [Nonempty ι] :
    (∀ P : ι → K × K,
      ∃! E : ι → K × K, comp E E = E ∧ Set.range (act E) = Set.range (act P)) ↔
      ∀ a : K, ∃ x, a * x * a = a := by
  constructor
  · intro h a
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨E, ⟨hE, hr⟩, -⟩ := h fun _ => (a, 0)
    have h0 := congrFun ((mem_range_act_iff hE _).1 (hr.symm.subset ⟨0, rfl⟩)) i
    have h1 := congrFun ((mem_range_act_iff hE _).1 (hr.symm.subset ⟨1, rfl⟩)) i
    obtain ⟨y, hy⟩ := hr.subset ⟨1, rfl⟩
    have h2 := congrFun hy i
    simp only [act, Pi.zero_apply, Pi.one_apply, mul_zero, add_zero, zero_add, mul_one]
      at h0 h1 h2
    exact ⟨y i, by linear_combination a * h2 + h1 + (a - 1) * h0⟩
  · intro h P
    choose x hx using h
    let E : ι → K × K := fun i =>
      ((P i).1 * x (P i).1, (1 - (P i).1 * x (P i).1) * (P i).2)
    have hE : comp E E = E := by
      rw [idempotent_iff]
      intro i
      have hi : IsIdempotentElem ((P i).1 * x (P i).1) := by
        unfold IsIdempotentElem
        linear_combination x (P i).1 * hx (P i).1
      refine ⟨hi, ?_⟩
      simp only [E]
      linear_combination -(P i).2 * hi.eq
    have hr : Set.range (act E) = Set.range (act P) := by
      ext z
      rw [mem_range_act_iff hE]
      constructor
      · intro hz
        refine ⟨fun i => x (P i).1 * (z i - (P i).2), funext fun i => ?_⟩
        have hi := congrFun hz i
        simp only [act, E] at hi ⊢
        linear_combination hi
      · rintro ⟨y, rfl⟩
        funext i
        simp only [act, E]
        linear_combination y i * hx (P i).1
    exact ⟨E, ⟨hE, hr⟩, fun F hF => range_injOn hF.1 hE (hF.2.trans hr.symm)⟩

end CommRing

end D5.S3.Algebra.AxiswiseAffineIdempotents
