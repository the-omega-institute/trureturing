/- GID: D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Seven elements in a finite group admit a distinct-power enumeration when orders two through eight are excluded. -/

/- admission_basis: open-problem-resolution (GitHub #38571)
   result proof_shape: content
   Large generator classes are realized by full-order modular arrangements.
   The frozen MaDistinctPowersFour.result covers the other class partitions. -/

import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven.SevenCollision
import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersFour
import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersFour.LocalPowers

namespace D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven

open D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersFour
  (noSmallOrders coprime_of_bound order_gt_one_of_distinct_generators cyclic_coordinates
    zpowers_pow_of_bound arrange_pair)

section GroupCoordinates

variable {G : Type*} [Group G] [Finite G]

private theorem order_coprime_210 (h : noSmallOrders 7 G) (g : G) : (orderOf g).Coprime 210 := by
  have h2 := coprime_of_bound h g (k := 2) (by decide) (by decide)
  have h3 := coprime_of_bound h g (k := 3) (by decide) (by decide)
  have h5 := coprime_of_bound h g (k := 5) (by decide) (by decide)
  have h7 := coprime_of_bound h g (k := 7) (by decide) (by decide)
  exact (h2.mul_left (h3.mul_left (h5.mul_left h7))).symm

/-- Lift any full-order modular assignment to a block of powers in the group. -/
private theorem arrange_generator_block {n : ℕ} (g : G) (x : Fin n → G)
    (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g)
    (b : Fin n → ℕ)
    (assign : ∀ u : Fin n → (ZMod (orderOf g))ˣ, Function.Injective u →
      ∃ π : Equiv.Perm (Fin n), Function.Injective
        (fun i => (b i : ZMod (orderOf g)) * (u (π i) : ZMod (orderOf g)))) :
    ∃ π : Equiv.Perm (Fin n), Function.Injective (fun i => x (π i) ^ b i) := by
  obtain ⟨u, hu, hpow⟩ := cyclic_coordinates g x hx hz
  obtain ⟨π, hπ⟩ := assign u hu
  exact ⟨π, fun i j hij => hπ ((hpow (π i) (π j) (b i) (b j)).mp hij)⟩

private theorem generator_order_gt_one {n : ℕ} (g : G) (x : Fin n → G)
    (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g)
    (i j : Fin n) (hij : i ≠ j) : 1 < orderOf g := by
  have hxg : g = x i ∨ g ≠ x i := eq_or_ne _ _
  rcases hxg with he | hn
  · rw [he]
    exact order_gt_one_of_distinct_generators (fun h => hij (hx h)) ((hz i).trans (hz j).symm)
  · exact order_gt_one_of_distinct_generators hn (hz i).symm

variable {G : Type*} [Group G] [Finite G]

private theorem arrange_small_generators5 (h : noSmallOrders 7 G) (g : G)
    (hlt : orderOf g < 49) (x : Fin 5 → G) (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g) :
    ∃ π : Equiv.Perm (Fin 5), Function.Injective (fun i => x (π i) ^ block5 i) :=
  arrange_generator_block g x hx hz block5
    (arrange_small5 (generator_order_gt_one g x hx hz 0 1 (by decide)) hlt
      (order_coprime_210 h g))

private theorem arrange_small_generators6 (h : noSmallOrders 7 G) (g : G)
    (hlt : orderOf g < 49) (x : Fin 6 → G) (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g) :
    ∃ π : Equiv.Perm (Fin 6), Function.Injective (fun i => x (π i) ^ block6 i) :=
  arrange_generator_block g x hx hz block6
    (arrange_small6 (generator_order_gt_one g x hx hz 0 1 (by decide)) hlt
      (order_coprime_210 h g))

private theorem arrange_small_generators7 (h : noSmallOrders 7 G) (g : G)
    (hlt : orderOf g < 49) (x : Fin 7 → G) (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g) :
    ∃ π : Equiv.Perm (Fin 7), Function.Injective (fun i => x (π i) ^ block7 i) :=
  arrange_generator_block g x hx hz block7
    (arrange_small7 (generator_order_gt_one g x hx hz 0 1 (by decide)) hlt
      (order_coprime_210 h g))

omit [Finite G] in

private theorem arrange_generators5 {G : Type*} [Group G] [Finite G]
    (h : noSmallOrders 7 G) (g : G) (x : Fin 5 → G) (hx : Function.Injective x)
    (hz : ∀ i, Subgroup.zpowers (x i) = Subgroup.zpowers g) :
    ∃ π : Equiv.Perm (Fin 5), Function.Injective (fun i => x (π i) ^ block5 i) := by
  by_cases hlt : orderOf g < 49
  · exact arrange_small_generators5 h g hlt x hx hz
  · exact arrange_generator_block g x hx hz block5
      (fun u _ => arrange_large5 (Nat.le_of_not_gt hlt) (order_coprime_210 h g) u)
 
end GroupCoordinates

private noncomputable def placeFive : Fin 5 ⊕ Fin 2 ≃ Fin 7 :=
  Equiv.ofBijective (fun
    | .inl i => ⟨i.val + 2, by omega⟩
    | .inr i => ⟨i.val, by omega⟩) (by decide)

private noncomputable def placeSixSmall : Fin 6 ⊕ Fin 1 ≃ Fin 7 :=
  Equiv.ofBijective (fun
    | .inl i => if i = 0 then 0 else ⟨i.val + 1, by omega⟩
    | .inr _ => 1) (by decide)

private noncomputable def placeSixLarge : Fin 6 ⊕ Fin 1 ≃ Fin 7 :=
  Equiv.ofBijective (fun
    | .inl i => ⟨i.val + 1, by omega⟩
    | .inr _ => 0) (by decide)

private noncomputable def placeSeven : Fin 7 ⊕ Fin 0 ≃ Fin 7 :=
  Equiv.ofBijective (fun
    | .inl i => i
    | .inr i => Fin.elim0 i) (by decide)

variable {G : Type} [Group G] [Finite G]

private theorem arrange_two (h : noSmallOrders 7 G) (y : Fin 2 → G)
    (hy : Function.Injective y) :
    ∃ ρ : Equiv.Perm (Fin 2), Function.Injective (fun i => y (ρ i) ^ (i.val + 1)) := by
  by_cases hz : Subgroup.zpowers (y 0) = Subgroup.zpowers (y 1)
  · have h₂ : noSmallOrders 2 G := fun x k hk hle => h x k hk (by omega)
    exact arrange_pair h₂ (r := 1) (s := 2) (by decide) (by decide) (by decide)
      (fun i => i.val + 1) rfl rfl y hy (by
        intro i j
        fin_cases i <;> fin_cases j <;> simp_all)
  · refine ⟨Equiv.refl _, ?_⟩
    intro i j he
    have hsame : Subgroup.zpowers (y i) = Subgroup.zpowers (y j) :=
      (zpowers_pow_of_bound h (y i) (Nat.succ_pos _) (by have := i.isLt; omega)).symm.trans
        ((congrArg Subgroup.zpowers he).trans
          (zpowers_pow_of_bound h (y j) (Nat.succ_pos _) (by have := j.isLt; omega)))
    fin_cases i <;> fin_cases j <;> simp_all

/-- Place the elements of one generator class and its complement in their assigned slots. -/
private theorem assemble {A : Finset G} (h : noSmallOrders 7 G) (g : G)
    {s t : ℕ}
    (left : Fin s ≃ {a : ↥A // Subgroup.zpowers (a : G) = Subgroup.zpowers g})
    (right : Fin t ≃ {a : ↥A // Subgroup.zpowers (a : G) ≠ Subgroup.zpowers g})
    (place : Fin s ⊕ Fin t ≃ Fin 7)
    (hleft : Function.Injective
      (fun i => (left i).val.val ^ ((place (.inl i)).val + 1)))
    (hright : Function.Injective
      (fun j => (right j).val.val ^ ((place (.inr j)).val + 1))) :
    ∃ a : Fin 7 ≃ ↥A, Function.Injective (fun i => (a i : G) ^ (i.val + 1)) := by
  classical
  let ordered := (Equiv.sumCongr left right).trans
    (Equiv.sumCompl fun a : ↥A => Subgroup.zpowers (a : G) = Subgroup.zpowers g)
  let a := place.symm.trans ordered
  let power (p : Fin s ⊕ Fin t) := (ordered p : G) ^ ((place p).val + 1)
  have hcross (i : Fin s) (j : Fin t) : power (.inl i) ≠ power (.inr j) := by
    intro he
    change (left i).val.val ^ ((place (.inl i)).val + 1) =
      (right j).val.val ^ ((place (.inr j)).val + 1) at he
    have hl := zpowers_pow_of_bound h (left i).val.val
      (Nat.succ_pos _) (place (.inl i)).isLt
    have hr := zpowers_pow_of_bound h (right j).val.val
      (Nat.succ_pos _) (place (.inr j)).isLt
    have hz := hl.symm.trans ((congrArg Subgroup.zpowers he).trans hr)
    exact (right j).property (hz.symm.trans (left i).property)
  have hinj : Function.Injective power := by
    intro p q he
    cases p with
    | inl i =>
      cases q with
      | inl j => exact congrArg Sum.inl (hleft he)
      | inr j => exact (hcross i j he).elim
    | inr i =>
      cases q with
      | inl j => exact (hcross j i he.symm).elim
      | inr j => exact congrArg Sum.inr (hright he)
  refine ⟨a, fun i j he => place.symm.injective (hinj ?_)⟩
  simpa only [power, a, Equiv.trans_apply, Equiv.apply_symm_apply] using he

/-- Ma's unrestricted seven-element distinct-powers assertion. -/
theorem result (G : Type) [Group G] [Finite G] (A : Finset G) (hA : A.card = 7)
    (h : ∀ (x : G) (k : ℕ), 2 ≤ k → k ≤ 8 → orderOf x ≠ k) :
    ∃ a : Fin 7 ≃ {x : G // x ∈ A},
      Function.Injective (fun i : Fin 7 => (a i : G) ^ (i.val + 1)) := by
  classical
  by_cases small : ∀ x : G, x ∈ A →
      Nat.card {y : G // y ∈ A ∧ Subgroup.zpowers y = Subgroup.zpowers x} ≤ 4
  · exact D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersFour.result 7 G A (by decide) hA h small
  push Not at small
  obtain ⟨g, _, hlarge⟩ := small
  let P (a : ↥A) := Subgroup.zpowers (a : G) = Subgroup.zpowers g
  let classEquiv : {a : ↥A // P a} ≃
      {y : G // y ∈ A ∧ Subgroup.zpowers y = Subgroup.zpowers g} :=
    { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsize : 4 < Fintype.card {a : ↥A // P a} := by
    rwa [← Nat.card_congr classEquiv, Nat.card_eq_fintype_card] at hlarge
  have htotal : Fintype.card {a : ↥A // P a} + Fintype.card {a : ↥A // ¬ P a} = 7 := by
    simpa only [Fintype.card_sum, Fintype.card_coe, hA] using
      Fintype.card_congr (Equiv.sumCompl P)
  have enumerate {s t : ℕ} (hs : Fintype.card {a : ↥A // P a} = s)
      (ht : Fintype.card {a : ↥A // ¬ P a} = t) :
      ∃ (left : Fin s ≃ {a : ↥A // P a}) (right : Fin t ≃ {a : ↥A // ¬ P a}),
        Function.Injective (fun i => (left i).val.val) ∧
        (∀ i, Subgroup.zpowers (left i).val.val = Subgroup.zpowers g) ∧
        Function.Injective (fun j => (right j).val.val) := by
    let left := (Fintype.equivFinOfCardEq hs).symm
    let right := (Fintype.equivFinOfCardEq ht).symm
    exact ⟨left, right, Subtype.val_injective.comp
      (Subtype.val_injective.comp left.injective), fun i => (left i).property,
      Subtype.val_injective.comp (Subtype.val_injective.comp right.injective)⟩
  have hs : Fintype.card {a : ↥A // P a} = 5 ∨
      Fintype.card {a : ↥A // P a} = 6 ∨ Fintype.card {a : ↥A // P a} = 7 := by omega
  rcases hs with hs | hs | hs
  · obtain ⟨left, right, hx, hz, hy⟩ := enumerate hs (show _ = 2 by omega)
    obtain ⟨π, hπ⟩ := arrange_generators5 h g (fun i => (left i).val.val) hx hz
    obtain ⟨ρ, hρ⟩ := arrange_two h (fun j => (right j).val.val) hy
    exact assemble h g (π.trans left) (ρ.trans right) placeFive hπ hρ
  · obtain ⟨left, right, hx, hz, _⟩ := enumerate hs (show _ = 1 by omega)
    by_cases hlt : orderOf g < 49
    · obtain ⟨π, hπ⟩ := arrange_small_generators6 h g hlt (fun i => (left i).val.val) hx hz
      refine assemble h g (π.trans left) right placeSixSmall ?_ (fun _ _ _ => Subsingleton.elim _ _)
      intro i j he
      apply hπ
      have hexp (k : Fin 6) : (placeSixSmall (.inl k)).val + 1 = block6 k := by
        by_cases hk : k = 0 <;> simp [placeSixSmall, block6, hk]
      simpa only [Equiv.trans_apply, hexp] using he
    · obtain ⟨π, hπ⟩ := arrange_generator_block g (fun i => (left i).val.val) hx hz consecutive6
        (arrange_large6 (Nat.le_of_not_lt hlt) (order_coprime_210 h g))
      exact assemble h g (π.trans left) right placeSixLarge hπ (fun _ _ _ => Subsingleton.elim _ _)
  · obtain ⟨left, right, hx, hz, _⟩ := enumerate hs (show _ = 0 by omega)
    have hperm : ∃ π : Equiv.Perm (Fin 7),
        Function.Injective (fun i => (left (π i)).val.val ^ block7 i) := by
      by_cases hlt : orderOf g < 49
      · exact arrange_small_generators7 h g hlt (fun i => (left i).val.val) hx hz
      · exact arrange_generator_block g (fun i => (left i).val.val) hx hz block7
          (arrange_large7 (Nat.le_of_not_lt hlt) (order_coprime_210 h g))
    obtain ⟨π, hπ⟩ := hperm
    exact assemble h g (π.trans left) right placeSeven hπ (fun _ _ _ => Subsingleton.elim _ _)

end D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
