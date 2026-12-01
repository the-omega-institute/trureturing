/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/Construction
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/Construction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construction of groups with property D from a prime-order irreducible residue action. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.SplitAction
import D5.S3.FiniteGroups.NormalSubgroupOrders.PrimePowerLayers
import D5.S3.FiniteGroups.CyclicPrimePowerAction

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open D5.S3.FiniteGroups.CyclicPrimePowerAction (Cyclic cyclic_card generator generator_order
  generator_generates)
open D5.S3.FiniteGroups.SubgroupConjugacyRatio (FiniteGroup)
open MonoidHom SemidirectProduct AddSubgroup

set_option autoImplicit false

abbrev KernelGroup (p k f : ℕ) := Multiplicative (Vectors (p ^ k) f)

/-- Datum for the first factor, acting by an automorphism of order q. -/
structure LayerAction (p q k f : ℕ) (hk : 0 < k) where
  automorphism : MulAut (KernelGroup p k f)
  residue : Vectors p f →+ Vectors p f
  reduction : ∀ x, reduce (dvd_pow_self p hk.ne') (automorphism x) =
    residue (reduce (dvd_pow_self p hk.ne') x)
  irreducible : ∀ B : AddSubgroup (Vectors p f),
    (∀ x ∈ B, residue x ∈ B) → B = ⊥ ∨ B = ⊤
  order : orderOf automorphism = q
  free : FixedPointFree automorphism

/-- The cyclic acting group sends its generator to the specified order-q automorphism. -/
noncomputable def cyclicAction {p q k f b : ℕ} {hk : 0 < k}
    (data : LayerAction p q k f hk) (hb : 0 < b) :
    Cyclic (q ^ b) →* MulAut (KernelGroup p k f) :=
  monoidHomOfForallMemZpowers (generator_generates _)
    (by rw [data.order, generator_order]; exact dvd_pow_self _ hb.ne')

private theorem action_generator {p q k f b : ℕ} {hk : 0 < k}
    (data : LayerAction p q k f hk) (hb : 0 < b) :
    cyclicAction data hb (generator (q ^ b)) = data.automorphism :=
  monoidHomOfForallMemZpowers_apply_gen ..

private theorem proper_acts_trivially {p q k f b : ℕ} {hk : 0 < k} [NeZero (q ^ b)]
    (data : LayerAction p q k f hk) (hq : q.Prime) (hb : 0 < b)
    (B : Subgroup (Cyclic (q ^ b))) (hB : B ≠ ⊤) :
    ∀ x ∈ B, cyclicAction data hb x = 1 := by
  intro x hx
  obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow hq).mp
    (cyclic_card (q ^ b) ▸ Subgroup.card_subgroup_dvd_card B)
  have hj' : j < b := lt_of_le_of_ne hj fun he => hB
    ((IsCyclic.subgroup_eq_iff_card_eq).2 (by rw [hcard, he, Subgroup.card_top, cyclic_card]))
  obtain ⟨z, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (generator_generates _ x)
  have he := pow_card_eq_one' (x := (⟨generator (q ^ b) ^ z, hx⟩ : B))
  have he' := congrArg Subtype.val he
  change (generator (q ^ b) ^ z) ^ Nat.card B = 1 at he'
  rw [hcard, ← pow_mul] at he'
  have hd := orderOf_dvd_of_pow_eq_one he'
  rw [generator_order] at hd
  have hd' : q ∣ z := by
    rw [← Nat.mul_dvd_mul_iff_right (pow_pos hq.pos j), Nat.mul_comm q, ← pow_succ]
    exact (pow_dvd_pow q (Nat.succ_le_of_lt hj')).trans hd
  rw [map_pow, action_generator]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rwa [data.order]

private theorem layer_is_stable {p k f j : ℕ} (T : MulAut (KernelGroup p k f)) :
    ∀ v ∈ (layer p k f j).toSubgroup, T v ∈ (layer p k f j).toSubgroup := by
  rintro _ ⟨w, rfl⟩
  refine ⟨T w, ?_⟩
  exact (map_pow T (Multiplicative.ofAdd w) (p ^ j)).symm

/-- The normal subgroup coordinates are a full invariant p-layer and a subgroup
of each cyclic factor. A full image in the acting factor forces the full p-layer. -/
theorem classify_normal {p q k f r b : ℕ} {hk : 0 < k}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 0 < b)
    (data : LayerAction p q k f hk)
    (N : Subgroup (Extension (A := Cyclic (p ^ r)) (cyclicAction data hb))) (hN : N.Normal) :
    ∃ (i : ℕ) (C : Subgroup (Cyclic (p ^ r))) (B : Subgroup (Cyclic (q ^ b))),
      i ≤ k ∧ (B = ⊤ → i = 0) ∧
      (∀ x : Extension (A := Cyclic (p ^ r)) (cyclicAction data hb),
        x ∈ N ↔ x.left.1 ∈ (layer p k f i).toSubgroup ∧ x.left.2 ∈ C ∧ x.right ∈ B) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcop := (Nat.coprime_primes hp hq).2 hpq
  obtain ⟨U, C, B, hU, hsplit, hcomm⟩ := normal_coordinates (cyclicAction data hb)
    (generator (q ^ b)) (by rw [action_generator]; exact data.free)
    (by rw [cyclic_card, cyclic_card]; exact (hcop.pow_left r).pow_right b) N hN
  let T : Vectors (p ^ k) f →+ Vectors (p ^ k) f := data.automorphism.toAdditive.toAddMonoidHom
  obtain ⟨i, hi, hLayer⟩ := invariant_eq_layer hk T data.residue data.reduction
    data.irreducible U.toAddSubgroup (by
      intro x hx
      have he := hU (generator (q ^ b)) x hx
      rwa [action_generator] at he)
  have hLayer' : U = (layer p k f i).toSubgroup := congrArg (fun S => S.toSubgroup) hLayer
  refine ⟨i, C, B, hi, ?_, fun x => (hsplit x).trans (by rw [hLayer'])⟩
  intro hB
  have hUtop : U = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨w, hw⟩ := data.free.commutatorMap_surjective v
    have hh := hcomm (generator (q ^ b)) (hB ▸ Subgroup.mem_top _) w
    rwa [action_generator, show w / data.automorphism w = v from hw] at hh
  have hV : Nat.card (KernelGroup p k f) = p ^ (f * k) := by
    change Nat.card (Vectors (p ^ k) f) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, Nat.mul_comm]
  have hf : f ≠ 0 := by
    intro he
    subst f
    have hs : Subsingleton (MulAut (KernelGroup p k 0)) := ⟨fun x y =>
      MulEquiv.ext fun _ => Subsingleton.elim _ _⟩
    have ho := data.order
    rw [Subsingleton.elim data.automorphism 1, orderOf_one] at ho
    exact hq.ne_one ho.symm
  have hcard := congrArg (fun S : Subgroup (KernelGroup p k f) => Nat.card S) hLayer'
  rw [hUtop, Subgroup.card_top, hV] at hcard
  change p ^ (f * k) = Nat.card (layer p k f i) at hcard
  rw [card_layer hp hi] at hcard
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf)
    ((Nat.pow_right_injective hp.one_lt) hcard)
  omega

/-- Every permitted choice of coordinates gives a normal subgroup. -/
theorem normal_coordinates_realized {p q k f r b : ℕ} {hk : 0 < k}
    (hq : q.Prime) (hb : 0 < b) (data : LayerAction p q k f hk)
    (i : ℕ) (C : Subgroup (Cyclic (p ^ r))) (B : Subgroup (Cyclic (q ^ b)))
    (hfull : B = ⊤ → i = 0) :
    ∃ N : Subgroup (Extension (A := Cyclic (p ^ r)) (cyclicAction data hb)), N.Normal ∧
      ∀ x : Extension (A := Cyclic (p ^ r)) (cyclicAction data hb),
        x ∈ N ↔ x.left.1 ∈ (layer p k f i).toSubgroup ∧ x.left.2 ∈ C ∧ x.right ∈ B := by
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let U := (layer p k f i).toSubgroup
  have stable (q' : Cyclic (q ^ b)) (v : KernelGroup p k f) (hv : v ∈ U) :
      cyclicAction data hb q' v ∈ U := layer_is_stable _ _ hv
  have comm (q' : Cyclic (q ^ b)) (hq' : q' ∈ B) (v : KernelGroup p k f) :
      v / cyclicAction data hb q' v ∈ U := by
    by_cases hB : B = ⊤
    · have hi := hfull hB
      change v / cyclicAction data hb q' v ∈ (layer p k f i).toSubgroup
      rw [hi]
      exact ⟨(v / cyclicAction data hb q' v).toAdd, by simp⟩
    · rw [proper_acts_trivially data hq hb B hB q' hq']
      simp
  let N : Subgroup (Extension (A := Cyclic (p ^ r)) (cyclicAction data hb)) :=
    { carrier := {x | x.left.1 ∈ U ∧ x.left.2 ∈ C ∧ x.right ∈ B}
      one_mem' := ⟨U.one_mem, C.one_mem, B.one_mem⟩
      mul_mem' := fun hx hy =>
        ⟨U.mul_mem hx.1 (stable _ _ hy.1), C.mul_mem hx.2.1 hy.2.1, B.mul_mem hx.2.2 hy.2.2⟩
      inv_mem' := fun hx =>
        ⟨stable _ _ (U.inv_mem hx.1), C.inv_mem hx.2.1, B.inv_mem hx.2.2⟩ }
  exact ⟨N, normal_of_coordinates _ N U C B stable (fun _ => Iff.rfl) comm, fun _ => Iff.rfl⟩

/-- The constructed semidirect product has property D for the full range r < f. -/
theorem extension_propertyD {p q k f r b : ℕ} {hk : 0 < k}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 0 < b) (hr : r < f)
    (data : LayerAction p q k f hk) :
    PropertyD (Extension (A := Cyclic (p ^ r)) (cyclicAction data hb)) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  intro N N' hN hN' he
  obtain ⟨i, C, B, hi, _, h⟩ := classify_normal hp hq hpq hb data N hN
  obtain ⟨i', C', B', hi', _, h'⟩ := classify_normal hp hq hpq hb data N' hN'
  obtain ⟨t, ht, hC⟩ := (Nat.dvd_prime_pow hp).mp
    (cyclic_card (p ^ r) ▸ Subgroup.card_subgroup_dvd_card C)
  obtain ⟨t', ht', hC'⟩ := (Nat.dvd_prime_pow hp).mp
    (cyclic_card (p ^ r) ▸ Subgroup.card_subgroup_dvd_card C')
  obtain ⟨j, _, hB⟩ := (Nat.dvd_prime_pow hq).mp
    (cyclic_card (q ^ b) ▸ Subgroup.card_subgroup_dvd_card B)
  obtain ⟨j', _, hB'⟩ := (Nat.dvd_prime_pow hq).mp
    (cyclic_card (q ^ b) ▸ Subgroup.card_subgroup_dvd_card B')
  have hcard : Nat.card N = p ^ (f * (k - i) + t) * q ^ j := by
    rw [card_of_coordinates _ _ _ _ _ h, hC, hB, pow_add]
    change Nat.card (layer p k f i) * p ^ t * q ^ j = _
    rw [card_layer hp hi]
  have hcard' : Nat.card N' = p ^ (f * (k - i') + t') * q ^ j' := by
    rw [card_of_coordinates _ _ _ _ _ h', hC', hB', pow_add]
    change Nat.card (layer p k f i') * p ^ t' * q ^ j' = _
    rw [card_layer hp hi']
  obtain ⟨hiEq, rfl, rfl⟩ := recover_exponents hp hq hpq (ht.trans_lt hr) (ht'.trans_lt hr)
    (hcard.symm.trans (he.trans hcard'))
  have hii : i = i' := by omega
  have hCC := (IsCyclic.subgroup_eq_iff_card_eq).2 (hC.trans hC'.symm)
  have hBB := (IsCyclic.subgroup_eq_iff_card_eq).2 (hB.trans hB'.symm)
  ext x
  rw [h x, h' x, hii, hCC, hBB]

private theorem extension_not_cyclic {p q k f r b : ℕ} {hk : 0 < k}
    (hq : q.Prime) (data : LayerAction p q k f hk) (hb : 0 < b) :
    ¬ IsCyclic (Extension (A := Cyclic (p ^ r)) (cyclicAction data hb)) := by
  intro hcyc
  let := hcyc
  let := IsCyclic.commGroup (α := Extension (A := Cyclic (p ^ r)) (cyclicAction data hb))
  have h : data.automorphism = 1 := by
    apply MulEquiv.ext
    intro v
    let x : Extension (A := Cyclic (p ^ r)) (cyclicAction data hb) := inr (generator (q ^ b))
    let y : Extension (A := Cyclic (p ^ r)) (cyclicAction data hb) := inl (v, 1)
    have e := congrArg (fun t : Extension (A := Cyclic (p ^ r)) (cyclicAction data hb) =>
      t.left.1) (mul_comm x y)
    change 1 * cyclicAction data hb (generator (q ^ b)) v = v * cyclicAction data hb 1 1 at e
    simpa [action_generator] using e
  have ho := data.order
  rw [h, orderOf_one] at ho
  exact hq.ne_one ho.symm

/-- Realize the prescribed order, with an arbitrary coprime cyclic factor. -/
theorem exists_group_of_layer_action {p q k f r b m : ℕ} {hk : 0 < k}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 0 < b) (hr : r < f)
    (hcop : (p ^ (f * k + r) * q ^ b).Coprime m)
    (data : LayerAction p q k f hk) :
    ∃ G : FiniteGroup, Nat.card G.Carrier = p ^ (f * k + r) * q ^ b * m ∧
      ¬ IsCyclic G.Carrier ∧ PropertyD G.Carrier := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    have hOne : p ^ (f * k + r) * q ^ b = 1 := by simpa using hcop
    exact hq.not_dvd_one (hOne ▸ Nat.dvd_mul_left_of_dvd (dvd_pow_self q hb.ne') _)
  let : NeZero m := ⟨hm.ne'⟩
  let F := Extension (A := Cyclic (p ^ r)) (cyclicAction data hb)
  have hF : Finite F := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let := hF
  have hcard : Nat.card F = p ^ (f * k + r) * q ^ b := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod, cyclic_card,
      cyclic_card, pow_add]
    change Nat.card (Vectors (p ^ k) f) * p ^ r * q ^ b = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, Nat.mul_comm k]
  refine ⟨⟨F × Cyclic m, inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · change Nat.card (F × Cyclic m) = _
    rw [Nat.card_prod, hcard, cyclic_card]
  · intro h
    let := h
    exact extension_not_cyclic (r := r) hq data hb (isCyclic_left_of_prod F (Cyclic m))
  · have hc : (Nat.card F).Coprime (Nat.card (Cyclic m)) := by
      rwa [hcard, cyclic_card]
    exact (propertyD_prod_iff hc).2 ⟨extension_propertyD hp hq hpq hb hr data,
      fun _ _ _ _ he => IsCyclic.subgroup_eq_iff_card_eq.2 he⟩

end D5.S3.FiniteGroups.NormalSubgroupOrders
