/- GID: D5/S3/Algebra/AxiswiseAffineIdempotents
   generality: G
   mirror-B: D5/B/S3/Algebra/AxiswiseAffineIdempotents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Axiswise affine idempotents commute iff ranges meet when idempotent scalars are central. -/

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

An element `P : ι → K × K` acts on `ι → K` by `x ↦ a x + b` on each axis. When the
idempotents of `K` are central, an idempotent operator is determined by its range and
two of them commute exactly when their ranges meet. Over a commutative ring the
idempotents through a point form a Boolean algebra. If `K` has finitely many
idempotents, all central, these families are exactly the maximal commuting ones.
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

/-- Over a nontrivial ring with only the idempotents zero and one, the number of
idempotents that keep exactly `r` axes. For infinite `K` this uses `Nat.card = 0`. -/
theorem card_idempotents_of_rank [Fintype ι] [Nontrivial K]
    (hK : ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) (r : ℕ) :
    Nat.card {P : ι → K × K // comp P P = P ∧ {i | (P i).1 = 1}.ncard = r} =
      (Fintype.card ι).choose r * Nat.card K ^ (Fintype.card ι - r) := by
  classical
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
  rw [Nat.card_congr e]
  have g : (Σ S : {S : Finset ι // S.card = r}, ({i // i ∈ S.1ᶜ} → K)) ≃
      {S : Finset ι // S.card = r} × (Fin (Fintype.card ι - r) → K) :=
    (Equiv.sigmaCongrRight fun S => Equiv.arrowCongr
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, S.2]))
      (Equiv.refl K)).trans (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr g, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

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

/-- Two idempotents whose multipliers commute on every axis commute exactly when their
ranges meet, and then composition is intersection of ranges. -/
theorem commute_tfae {P Q : ι → K × K} (hP : comp P P = P) (hQ : comp Q Q = Q)
    (hPQ : ∀ i, Commute (P i).1 (Q i).1) :
    List.TFAE [comp P Q = comp Q P,
      (Set.range (act P) ∩ Set.range (act Q)).Nonempty,
      Set.range (act (comp P Q)) = Set.range (act P) ∩ Set.range (act Q)] := by
  tfae_have 1 → 3 := by
    intro h
    have hc (x : ι → K) : act P (act Q x) = act Q (act P x) := by
      rw [← act_comp, h, act_comp]
    have hP' (x : ι → K) : act P (act P x) = act P x := by rw [← act_comp, hP]
    have hQ' (x : ι → K) : act Q (act Q x) = act Q x := by rw [← act_comp, hQ]
    ext x
    rw [Set.mem_inter_iff, mem_range_act_iff hP, mem_range_act_iff hQ]
    constructor
    · rintro ⟨y, rfl⟩
      rw [act_comp]
      exact ⟨hP' _, by rw [← hc, hQ']⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x, by rw [act_comp, h2, h1]⟩
  tfae_have 3 → 2 := fun h => h ▸ ⟨_, 0, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨c, hc, hc'⟩
    rw [mem_range_act_iff hP] at hc
    rw [mem_range_act_iff hQ] at hc'
    funext i
    have h1 := congrFun hc i
    have h2 := congrFun hc' i
    simp only [act] at h1 h2
    refine Prod.ext (hPQ i).eq ?_
    simp only [comp]
    rw [eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h2, mul_sub, mul_sub, ← mul_assoc,
      ← mul_assoc, (hPQ i).eq]
    abel
  tfae_finish

/-- Idempotent scalars are central exactly when ranges determine idempotent operators,
when idempotents with meeting ranges commute, when idempotents are closed under
composition, and when they satisfy the left regular law. -/
theorem central_idempotents_tfae [Nonempty ι] : List.TFAE [
    ∀ e : K, IsIdempotentElem e → ∀ x, Commute e x,
    Set.InjOn (fun P : ι → K × K => Set.range (act P)) {P | comp P P = P},
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      (Set.range (act P) ∩ Set.range (act Q)).Nonempty → comp P Q = comp Q P,
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      comp (comp P Q) (comp P Q) = comp P Q,
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      comp (comp P Q) P = comp P Q] := by
  have cen (H : ∀ e x : K, IsIdempotentElem e → e * x * (1 - e) = 0) :
      ∀ e : K, IsIdempotentElem e → ∀ x, Commute e x := by
    intro e he x
    have a := H e x he
    have b := H (1 - e) x he.one_sub
    have a' : e * x = e * x * e := by
      rw [mul_sub, mul_one, sub_eq_zero] at a; exact a
    have b' : x * e = e * x * e := by
      rw [sub_sub_cancel, sub_mul, one_mul, sub_mul, sub_eq_zero] at b; exact b
    rw [Commute, SemiconjBy, a', ← b']
  have idm (e x : K) (he : IsIdempotentElem e) :
      e * (e + e * x * (1 - e)) = e + e * x * (1 - e) ∧ (e + e * x * (1 - e)) * e = e := by
    constructor
    · rw [mul_add, he.eq, ← mul_assoc, ← mul_assoc, he.eq]
    · rw [add_mul, he.eq, mul_assoc (e * x), sub_mul, one_mul, he.eq, sub_self, mul_zero, add_zero]
  have idm' (e x : K) (he : IsIdempotentElem e) : IsIdempotentElem (e + e * x * (1 - e)) := by
    obtain ⟨h1, h2⟩ := idm e x he
    generalize e + e * x * (1 - e) = f at h1 h2
    unfold IsIdempotentElem
    calc f * f = f * (e * f) := by rw [h1]
      _ = f := by rw [← mul_assoc, h2, h1]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hI (e : K) (he : IsIdempotentElem e) :
      comp (fun _ : ι => (e, (0 : K))) (fun _ => (e, 0)) = fun _ => (e, 0) :=
    (idempotent_iff _).2 fun _ => ⟨he, mul_zero e⟩
  tfae_have 1 → 3 := by
    intro h P Q hP hQ
    have ht := (commute_tfae hP hQ fun i => h _ ((idempotent_iff P).1 hP i).1 _).out 1 2
    exact ht.2
  tfae_have 3 → 2 := by
    intro h P hP Q hQ e
    have h1 : comp Q P = P := (range_subset_iff P hQ).1 e.subset
    have h2 : comp P Q = Q := (range_subset_iff Q hP).1 e.symm.subset
    have := h P Q hP hQ ⟨act P 0, ⟨0, rfl⟩, e.subset ⟨0, rfl⟩⟩
    rw [h1, h2] at this
    exact this.symm
  tfae_have 2 → 1 := by
    intro h
    refine cen fun e x he => ?_
    have h' := idm e x he
    have := h (hI e he) (hI _ (idm' e x he)) (Set.Subset.antisymm
      ((range_subset_iff _ (hI _ (idm' e x he))).2 (by funext; simp [comp, h'.2]))
      ((range_subset_iff _ (hI e he)).2 (by funext; simp [comp, h'.1])))
    have h3 : e = e + e * x * (1 - e) := congrArg Prod.fst (congrFun this i)
    simpa using h3
  tfae_have 1 → 4 := by
    intro h P Q hP hQ
    rw [idempotent_iff] at hP hQ ⊢
    intro i
    have hc : ∀ x, (P i).1 * x = x * (P i).1 := fun x => (h _ (hP i).1 x).eq
    have hd : ∀ x, (Q i).1 * x = x * (Q i).1 := fun x => (h _ (hQ i).1 x).eq
    refine ⟨(hP i).1.mul_of_commute (h _ (hP i).1 _) (hQ i).1, ?_⟩
    simp only [comp]
    rw [mul_add, mul_assoc, ← mul_assoc (Q i).1, hd (P i).1, mul_assoc (P i).1 (Q i).1,
      (hQ i).2, mul_zero, mul_zero, zero_add, mul_assoc, hd, ← mul_assoc, (hP i).2, zero_mul]
  tfae_have 4 → 1 := by
    intro h
    refine cen fun e x he => ?_
    have h' := idm e x he
    have h1 := congrArg Prod.fst (congrFun
      (h _ _ (hI _ (idm' e x he)) (hI (1 - e) he.one_sub)) i)
    have h2 : (e + e * x * (1 - e)) * (1 - e) = e * x * (1 - e) := by
      rw [mul_sub, mul_one, h'.2, add_sub_cancel_left]
    simp only [comp, h2] at h1
    rw [← h1, mul_assoc, ← mul_assoc (1 - e), ← mul_assoc (1 - e), sub_mul, one_mul, he.eq,
      sub_self, zero_mul, zero_mul, mul_zero]
  tfae_have 1 → 5 := by
    intro h P Q hP hQ
    rw [idempotent_iff] at hP hQ
    funext i
    have hd : ∀ x, (Q i).1 * x = x * (Q i).1 := fun x => (h _ (hQ i).1 x).eq
    refine Prod.ext ?_ ?_
    · simp only [comp]
      rw [mul_assoc, hd, ← mul_assoc, (hP i).1.eq]
    · simp only [comp]
      rw [mul_assoc, hd, ← mul_assoc, (hP i).2, zero_mul, zero_add]
  tfae_have 5 → 1 := by
    intro h
    refine cen fun e x he => ?_
    have h' := idm e x he
    have h1 := congrArg Prod.fst (congrFun (h _ _ (hI e he) (hI _ (idm' e x he))) i)
    simp only [comp] at h1
    rw [h'.1, h'.2] at h1
    simpa using h1
  tfae_finish

/-- Idempotent operators correspond through their ranges to the sets obtained by
prescribing the values of some coordinates exactly when zero and one are the only
idempotent scalars. -/
theorem range_bijOn_axis_flats_iff [Nonempty ι] :
    Set.BijOn (fun P : ι → K × K => Set.range (act P)) {P | comp P P = P}
      {S | ∃ (J : Set ι) (c : ι → K), S = {x | ∀ i ∈ J, x i = c i}} ↔
    ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  classical
  constructor
  · intro h e he
    have hP : comp (fun _ : ι => (e, (0 : K))) (fun _ => (e, 0)) = fun _ => (e, 0) :=
      (idempotent_iff _).2 fun _ => ⟨he, mul_zero e⟩
    obtain ⟨J, c, hS⟩ := h.mapsTo hP
    obtain ⟨i⟩ := ‹Nonempty ι›
    have m (x : ι → K) := (mem_range_act_iff hP x).symm.trans (Set.ext_iff.1 hS x)
    have m0 := (m 0).1 (by funext; simp [act])
    by_cases hi : i ∈ J
    · have me := (m fun _ => e).1 (by funext; simp [act, he.eq])
      exact Or.inl ((me i hi).trans (m0 i hi).symm)
    · have m1 := (m (Function.update 0 i 1)).2 (by
        intro j hj; rw [Function.update_of_ne (by rintro rfl; exact hi hj)]; exact m0 j hj)
      exact Or.inr (by simpa [act] using congrFun m1 i)
  · intro hK
    have hinj := ((central_idempotents_tfae (ι := ι) (K := K)).out 1 2).1 fun e he x => by
      rcases hK e he with rfl | rfl
      · exact Commute.zero_left x
      · exact Commute.one_left x
    refine ⟨fun P hP => ⟨{i | (P i).1 = 0}, fun i => (P i).2, ?_⟩, hinj, ?_⟩
    · ext x
      change x ∈ Set.range (act P) ↔ _
      rw [mem_range_act_iff hP, funext_iff]
      refine forall_congr' fun i => ?_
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

/-- An operator has the range of some idempotent exactly when its multiplier is von
Neumann regular on every axis. -/
theorem exists_idempotent_range_iff (P : ι → K × K) :
    (∃ E : ι → K × K, comp E E = E ∧ Set.range (act E) = Set.range (act P)) ↔
      ∀ i, ∃ x, (P i).1 * x * (P i).1 = (P i).1 := by
  constructor
  · rintro ⟨E, hE, hr⟩ i
    have h0 := congrFun ((mem_range_act_iff hE _).1 (hr.symm.subset ⟨0, rfl⟩)) i
    have h1 := congrFun ((mem_range_act_iff hE _).1 (hr.symm.subset ⟨1, rfl⟩)) i
    obtain ⟨y, hy⟩ := hr.subset ⟨0, rfl⟩
    obtain ⟨z, hz⟩ := hr.subset ⟨1, rfl⟩
    have h2 := congrFun hy i
    have h3 := congrFun hz i
    simp only [act, Pi.zero_apply, Pi.one_apply, mul_zero, zero_add, mul_one] at h0 h1 h2 h3
    have ha : (E i).1 * (P i).1 = (P i).1 := by
      rw [mul_add, add_assoc, h0] at h1
      exact add_right_cancel h1
    have he : (P i).1 * (z i - y i) = (E i).1 := by
      rw [mul_sub, eq_sub_of_add_eq h3, eq_sub_of_add_eq h2]
      abel
    exact ⟨z i - y i, by rw [he, ha]⟩
  · intro h
    choose x hx using h
    let E : ι → K × K := fun i => ((P i).1 * x i, (1 - (P i).1 * x i) * (P i).2)
    have hE : comp E E = E := (idempotent_iff _).2 fun i => by
      have hi : IsIdempotentElem ((P i).1 * x i) := by
        rw [IsIdempotentElem, ← mul_assoc, hx i]
      exact ⟨hi, by simp only [E]; rw [← mul_assoc, hi.mul_one_sub_self, zero_mul]⟩
    refine ⟨E, hE, ?_⟩
    ext z
    rw [mem_range_act_iff hE]
    constructor
    · intro hz
      refine ⟨fun i => x i * (z i - (P i).2), funext fun i => ?_⟩
      have hi := congrFun hz i
      simp only [act, E] at hi ⊢
      rw [← mul_assoc, mul_sub]
      rw [sub_mul, one_mul] at hi
      rw [sub_add_eq_add_sub, add_sub_assoc]
      exact hi
    · rintro ⟨y, rfl⟩
      funext i
      simp only [act, E]
      rw [mul_add, ← mul_assoc, hx i, sub_mul, one_mul]
      abel

private theorem exists_common_fixed_point [Finite {e : K // IsIdempotentElem e}]
    {C : Set (ι → K × K)} (hC : ∀ P ∈ C, comp P P = P)
    (hcomm : ∀ P ∈ C, ∀ Q ∈ C, comp P Q = comp Q P) :
    ∃ c : ι → K, ∀ P ∈ C, act P c = c := by
  have key (i : ι) : ∃ c : K, ∀ v ∈ (fun P : ι → K × K => P i) '' C, v.1 * c + v.2 = c := by
    have h1 : ∀ v ∈ (fun P : ι → K × K => P i) '' C, IsIdempotentElem v.1 ∧ v.1 * v.2 = 0 := by
      rintro _ ⟨P, hP, rfl⟩
      exact (idempotent_iff P).1 (hC P hP) i
    have h2 : ∀ v ∈ (fun P : ι → K × K => P i) '' C, ∀ w ∈ (fun P : ι → K × K => P i) '' C,
        v.1 * w.1 = w.1 * v.1 ∧ v.1 * w.2 + v.2 = w.1 * v.2 + w.2 := by
      rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
      exact Prod.ext_iff.1 (congrFun (hcomm P hP Q hQ) i)
    generalize (fun P : ι → K × K => P i) '' C = D at h1 h2 ⊢
    have hfin : D.Finite := by
      refine Set.Finite.of_injOn (f := Prod.fst) (t := {e : K | IsIdempotentElem e})
        (fun v hv => (h1 v hv).1) (fun v hv w hw h => Prod.ext h ?_)
        (Set.finite_coe_iff.1 ‹Finite {e : K // IsIdempotentElem e}›)
      have h' := (h2 v hv w hw).2
      change v.1 = w.1 at h
      rw [h, (h1 w hw).2, ← h, (h1 v hv).2, zero_add, zero_add] at h'
      exact h'
    induction D, hfin using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert v E _ _ ih =>
      obtain ⟨c, hc⟩ := ih (fun w hw => h1 w (.inr hw))
        fun w hw u hu => h2 w (.inr hw) u (.inr hu)
      refine ⟨v.1 * c + v.2, ?_⟩
      rintro w (rfl | hw)
      · rw [mul_add, ← mul_assoc, (h1 w (.inl rfl)).1.eq, (h1 w (.inl rfl)).2, add_zero]
      · have h3 := h2 w (.inr hw) v (.inl rfl)
        rw [mul_add, ← mul_assoc, h3.1, mul_assoc, add_assoc, h3.2, ← add_assoc, ← mul_add,
          hc w hw]
  choose c hc using key
  exact ⟨c, fun P hP => funext fun i => hc i _ ⟨P, hP, rfl⟩⟩

/-- Over a ring with finitely many idempotents, points correspond to the maximal families
of pairwise commuting idempotent operators exactly when idempotent scalars are central.
The family of a point consists of the idempotents fixing it. -/
theorem maximal_commuting_bijOn_iff [Nonempty ι] [Finite {e : K // IsIdempotentElem e}] :
    Set.BijOn (fun c : ι → K => {P : ι → K × K | comp P P = P ∧ act P c = c}) Set.univ
      {C | Maximal (fun C : Set (ι → K × K) =>
        (∀ P ∈ C, comp P P = P) ∧ ∀ P ∈ C, ∀ Q ∈ C, comp P Q = comp Q P) C} ↔
    ∀ e : K, IsIdempotentElem e → ∀ x, Commute e x := by
  have ht := (central_idempotents_tfae (ι := ι) (K := K)).out 1 3
  constructor
  · intro h
    refine ht.2 fun P Q hP hQ => ?_
    rintro ⟨c, hc, hc'⟩
    have hmax := h.mapsTo (Set.mem_univ c)
    rw [Set.mem_ofPred_eq] at hmax
    exact hmax.prop.2 P ⟨hP, (mem_range_act_iff hP c).1 hc⟩ Q
      ⟨hQ, (mem_range_act_iff hQ c).1 hc'⟩
  intro hK
  have hkernel (c : ι → K) : (∀ P ∈ {P : ι → K × K | comp P P = P ∧ act P c = c}, comp P P = P) ∧
      ∀ P ∈ {P : ι → K × K | comp P P = P ∧ act P c = c},
        ∀ Q ∈ {P : ι → K × K | comp P P = P ∧ act P c = c}, comp P Q = comp Q P := by
    refine ⟨fun P hP => hP.1, fun P hP Q hQ => ?_⟩
    exact ht.1 hK P Q hP.1 hQ.1 ⟨c, ⟨c, hP.2⟩, ⟨c, hQ.2⟩⟩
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
    obtain ⟨c, hc⟩ := exists_common_fixed_point hC.prop.1 hC.prop.2
    refine ⟨c, Set.mem_univ _, ?_⟩
    exact (hC.eq_of_le (hkernel c) fun P hP => (⟨hC.prop.1 P hP, hc P hP⟩ :
      comp P P = P ∧ act P c = c)).symm

end Ring

section CommRing

variable [CommRing K]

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
    have h := (commute_tfae (hidem e) (hidem f) fun _ => Commute.all _ _).out 2 3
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

end CommRing

end D5.S3.Algebra.AxiswiseAffineIdempotents
