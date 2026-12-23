/- GID: D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Permutation collision counting and the large-order five- and six-coordinate bounds. -/

/- admission_basis: escape-witness (GitHub #38571)
   Counting permutations through each collision with factorial multiplicity
   gives a strict sufficient bound. Rational exponent ratios and unit
   multipliers bound the full-modulus collision mass. -/

/- The §3.9 escape audit for the supporting theorems is unfinished.
   See https://github.com/the-omega-institute/trureturing/issues/41053. -/

import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven.VandermondeBlocks
import Mathlib.Logic.Equiv.Fintype

namespace D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven

open scoped BigOperators

section Counting

open Equiv Finset

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun ij => ij.1 < ij.2)

private def collisionPerms {A : Type*} [DecidableEq A] {n : ℕ}
    (F : Fin n → Fin n → A) (ij : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun π => F ij.1 (π ij.1) = F ij.2 (π ij.2))

/-- A strict union bound for the bad permutations produces an injective assignment. -/
private theorem exists_injective_of_collision_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (F : Fin n → Fin n → A)
    (h : (∑ ij ∈ pairs n, (collisionPerms F ij).card) < n.factorial) :
    ∃ π : Equiv.Perm (Fin n), Function.Injective (fun i => F i (π i)) := by
  classical
  let bad := (pairs n).biUnion (collisionPerms F)
  have hc : bad.card < (univ : Finset (Equiv.Perm (Fin n))).card := by
    simpa only [card_univ, Fintype.card_perm, Fintype.card_fin] using
      (card_biUnion_le (s := pairs n) (t := collisionPerms F)).trans_lt h
  obtain ⟨π, _, hπ⟩ := exists_mem_notMem_of_card_lt_card hc
  have hne (i j : Fin n) (hij : i < j) : F i (π i) ≠ F j (π j) := by
    intro he
    apply hπ
    exact mem_biUnion.mpr ⟨(i, j), by simp [pairs, hij], by simp [collisionPerms, he]⟩
  refine ⟨π, ?_⟩
  intro i j hij
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (hne i j hlt hij).elim
  · exact he
  · exact (hne j i hgt hij.symm).elim

/-- Pinning the images of 0 and 1 leaves one freely permuted tail. -/
private theorem card_pin_zero_one {n : ℕ} (a b : Fin (n + 2)) (hab : a ≠ b) :
    (univ.filter fun π : Equiv.Perm (Fin (n + 2)) => π 0 = a ∧ π 1 = b).card =
      n.factorial := by
  classical
  let e : Equiv.Perm (Fin (n + 2)) ≃ Fin (n + 2) × (Fin (n + 1) × Equiv.Perm (Fin n)) :=
    Equiv.Perm.decomposeFin'.trans (Equiv.prodCongr (Equiv.refl _) Equiv.Perm.decomposeFin)
  have e0 (a' : Fin (n + 2)) (b' : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
      e.symm (a', b', τ) 0 = a' := by simp [e]
  have e1 (a' : Fin (n + 2)) (b' : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
      e.symm (a', b', τ) 1 = a'.succAbove b' := by
    change Equiv.Perm.decomposeFin'Symm a' (Equiv.Perm.decomposeFin.symm (b', τ))
      (Fin.succ 0) = _
    rw [Equiv.Perm.decomposeFin'Symm_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
  obtain ⟨c, hc⟩ : b ∈ Set.range a.succAbove := by simpa [Fin.range_succAbove] using hab.symm
  have hcPerm : (univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp only [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcPerm]
  symm
  apply card_bij (fun τ _ => e.symm (a, c, τ))
  · intro τ _
    simp [e0, e1, hc]
  · intro τ _ τ' _ hh
    exact congrArg (fun z => z.2.2) (e.symm.injective hh)
  · intro π hπ
    obtain ⟨ha, hb⟩ := (mem_filter.mp hπ).2
    rcases hEq : e π with ⟨a', c', τ⟩
    have he : e.symm (a', c', τ) = π := by rw [← hEq, e.symm_apply_apply]
    have hfirst : a' = a := by rw [← e0 a' c' τ, he, ha]
    subst a'
    have hsecond : c' = c := Fin.succAbove_right_injective
      (by rw [← e1 a c' τ, he, hb, hc])
    subst c'
    exact ⟨τ, mem_univ _, he⟩

/-- For distinct source and target positions the ordered-pair fiber has size `n!`. -/
private theorem card_pin_pair {n : ℕ} {i j a b : Fin (n + 2)} (hij : i ≠ j) (hab : a ≠ b) :
    (univ.filter fun π : Equiv.Perm (Fin (n + 2)) => π i = a ∧ π j = b).card =
      n.factorial := by
  classical
  let f (t : Bool) : Fin (n + 2) := if t then 1 else 0
  let g (t : Bool) : Fin (n + 2) := if t then j else i
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f, Fin.ext_iff]
  have hg : Function.Injective g := by
    intro x y h
    cases x <;> cases y <;> simp_all [g, Ne.symm hij]
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have h0 : ρ 0 = i := hρ false
  have h1 : ρ 1 = j := hρ true
  let E := Equiv.mulRight ρ
  have hmap :
      (univ.filter fun π : Equiv.Perm (Fin (n + 2)) => π i = a ∧ π j = b).map E.toEmbedding =
      univ.filter (fun π : Equiv.Perm (Fin (n + 2)) => π 0 = a ∧ π 1 = b) := by
    ext π
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and, E, Equiv.mulRight_symm,
      Equiv.coe_mulRight, Equiv.Perm.mul_apply, ← h0, ← h1]
    change (π (ρ.symm (ρ 0)) = a ∧ π (ρ.symm (ρ 1)) = b) ↔ _
    rw [ρ.symm_apply_apply, ρ.symm_apply_apply]
  rw [← card_map E.toEmbedding, hmap, card_pin_zero_one a b hab]

/-- The number of ordered, distinct assignments that cause this collision. -/
def pairWeight {A : Type*} [DecidableEq A] {n : ℕ}
    (F : Fin n → Fin n → A) (ij : Fin n × Fin n) : ℕ :=
  (univ.filter fun ab : Fin n × Fin n => ab.1 ≠ ab.2 ∧ F ij.1 ab.1 = F ij.2 ab.2).card

private theorem card_collisionPerms {A : Type*} [DecidableEq A] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 2) → A) {ij : Fin (n + 2) × Fin (n + 2)}
    (hij : ij.1 ≠ ij.2) :
    (collisionPerms F ij).card = pairWeight F ij * n.factorial := by
  classical
  let t := univ.filter (fun ab : Fin (n + 2) × Fin (n + 2) =>
    ab.1 ≠ ab.2 ∧ F ij.1 ab.1 = F ij.2 ab.2)
  let e (π : Equiv.Perm (Fin (n + 2))) := (π ij.1, π ij.2)
  have he (π : Equiv.Perm (Fin (n + 2))) : e π ∈ t ↔ π ∈ collisionPerms F ij := by
    simp [t, e, collisionPerms, π.injective.ne hij]
  have hs := sum_card_fiberwise_eq_card_filter
    (univ : Finset (Equiv.Perm (Fin (n + 2)))) t e
  have hfilter : univ.filter (fun π => e π ∈ t) = collisionPerms F ij := by
    ext π
    simpa using he π
  rw [hfilter] at hs
  rw [← hs]
  change (∑ ab ∈ t, (univ.filter fun π => e π = ab).card) = t.card * n.factorial
  apply sum_const_nat
  intro ab hab
  have hne := (mem_filter.mp hab).2.1
  simpa only [e, Prod.ext_iff] using card_pin_pair hij hne

/-- The sum of collision weights can be compared directly with the number of ordered pairs. -/
private theorem exists_injective_of_pair_weight_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 2) → A)
    (h : (∑ ij ∈ pairs (n + 2), pairWeight F ij) < (n + 2) * (n + 1)) :
    ∃ π : Equiv.Perm (Fin (n + 2)), Function.Injective (fun i => F i (π i)) := by
  apply exists_injective_of_collision_sum F
  have he : (∑ ij ∈ pairs (n + 2), (collisionPerms F ij).card) =
      (∑ ij ∈ pairs (n + 2), pairWeight F ij) * n.factorial := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    exact card_collisionPerms F (Finset.mem_filter.mp hij).2.ne
  rw [he, Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _)

end Counting

/-- Two colliding assignments for the same pair have equal cross-products over ℕ. -/
private theorem cross_products_eq_of_collisions {m a b c d : ℕ}
    (had : a * d < m) (hcb : c * b < m) (x y : (ZMod m)ˣ)
    (h₁ : (a : ZMod m) * x = (b : ZMod m) * y)
    (h₂ : (c : ZMod m) * x = (d : ZMod m) * y) :
    a * d = c * b := by
  have hcross : ((a : ZMod m) * d) * x = ((c : ZMod m) * b) * x := by
    calc
      _ = (d : ZMod m) * (a * x) := by ac_rfl
      _ = (d : ZMod m) * (b * y) := by rw [h₁]
      _ = (b : ZMod m) * (d * y) := by ac_rfl
      _ = (b : ZMod m) * (c * x) := by rw [h₂]
      _ = _ := by ac_rfl
  have he := x.isUnit.mul_right_cancel hcross
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt had, Nat.mod_eq_of_lt hcb] at he
  exact he

private theorem block5_ratio_inj : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    block5 a * block5 d = block5 c * block5 b → a = c ∧ b = d := by decide

private theorem block5_cross_bound : ∀ a b : Fin 5, block5 a * block5 b ≤ 49 := by decide

theorem arrange_large5 {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (u : Fin 5 → (ZMod m)ˣ) :
    ∃ π : Equiv.Perm (Fin 5), Function.Injective
      (fun i => (block5 i : ZMod m) * (u (π i) : ZMod m)) := by
  have hm' : 49 < m := lt_of_le_of_ne hm (fun e => (by decide : ¬ (49 : ℕ).Coprime 210) (e ▸ hcop))
  let F (i j : Fin 5) := (block5 j : ZMod m) * (u i : ZMod m)
  have hw (ij : Fin 5 × Fin 5) : pairWeight F ij ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro ab hab cd hcd
    obtain ⟨hab', h₁⟩ := (Finset.mem_filter.mp hab).2
    obtain ⟨hcd', h₂⟩ := (Finset.mem_filter.mp hcd).2
    have he := cross_products_eq_of_collisions
      ((block5_cross_bound ab.1 cd.2).trans_lt hm')
      ((block5_cross_bound cd.1 ab.2).trans_lt hm') (u ij.1) (u ij.2) h₁ h₂
    exact Prod.ext_iff.mpr (block5_ratio_inj _ _ _ _ hab' hcd' he)
  have hs : (∑ ij ∈ pairs 5, pairWeight F ij) < 5 * 4 := by
    calc
      _ ≤ ∑ _ij ∈ pairs 5, 1 := Finset.sum_le_sum (fun ij _ => hw ij)
      _ < _ := by decide
  obtain ⟨σ, hσ⟩ := exists_injective_of_pair_weight_sum (n := 3) F hs
  refine ⟨σ.symm, ?_⟩
  intro i j hij
  apply σ.symm.injective
  apply hσ
  simpa only [F, σ.apply_symm_apply] using hij

def consecutive6 (i : Fin 6) : ℕ := i.val + 2

def productTable {m s : ℕ} (b : Fin s → ℕ) (u : Fin s → (ZMod m)ˣ)
    (i a : Fin s) : ZMod m :=
  (b a : ZMod m) * (u i : ZMod m)

/-- The number of distinct exponent pairs representing a specified rational ratio. -/
def ratioMultiplicity {s : ℕ} (b : Fin s → ℕ) (r t : ℕ) : ℕ :=
  (Finset.univ.filter fun ab : Fin s × Fin s =>
    ab.1 ≠ ab.2 ∧ b ab.1 * t = r * b ab.2).card

def sameRatio (a b c d : ℕ) : Bool :=
  decide (a * d = c * b ∨ a * c = d * b)

private theorem consecutive6_ratio_bound : ∀ a b : Fin 6, a ≠ b →
    ratioMultiplicity consecutive6 (consecutive6 a) (consecutive6 b) ≤
      1 + (if sameRatio (consecutive6 a) (consecutive6 b) 2 1 then 1 else 0) +
        (if sameRatio (consecutive6 a) (consecutive6 b) 3 2 then 1 else 0) := by decide

theorem pairWeight_le_ratioMultiplicity {m s : ℕ} (b : Fin s → ℕ)
    (u : Fin s → (ZMod m)ˣ) (hbound : ∀ a c, b a * b c < m)
    (ij ab : Fin s × Fin s)
    (hab : productTable b u ij.1 ab.1 = productTable b u ij.2 ab.2) :
    pairWeight (productTable b u) ij ≤ ratioMultiplicity b (b ab.1) (b ab.2) := by
  apply Finset.card_le_card
  intro cd hcd
  obtain ⟨hne, hh⟩ := (Finset.mem_filter.mp hcd).2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hne, cross_products_eq_of_collisions
    (hbound cd.1 ab.2) (hbound ab.1 cd.2) (u ij.1) (u ij.2) hh hab⟩

theorem arrange_of_modular_weight {m n : ℕ} (b : Fin (n + 2) → ℕ)
    (u : Fin (n + 2) → (ZMod m)ˣ)
    (h : (∑ ij ∈ pairs (n + 2), pairWeight (productTable b u) ij) < (n + 2) * (n + 1)) :
    ∃ π : Equiv.Perm (Fin (n + 2)), Function.Injective
      (fun i => (b i : ZMod m) * (u (π i) : ZMod m)) := by
  obtain ⟨σ, hσ⟩ := exists_injective_of_pair_weight_sum (productTable b u) h
  refine ⟨σ.symm, ?_⟩
  intro i j hij
  apply σ.symm.injective
  apply hσ
  simpa only [productTable, σ.apply_symm_apply] using hij

/-- Edges joining two indexed coordinates when one is the left translate of the other.
Each edge occurs once, with its smaller index first. -/
def multiplierEdges {U : Type*} [Mul U] [DecidableEq U] {n : ℕ}
    (u : Fin n → U) (v : U) : Finset (Fin n × Fin n) :=
  (pairs n).filter fun ij => v * u ij.1 = u ij.2 ∨ v * u ij.2 = u ij.1

/-- Injective coordinates give at most one outgoing directed edge per index.
Sorting the endpoints maps these directed edges onto the multiplier edges. -/
theorem card_multiplierEdges_le {U : Type*} [Mul U] [DecidableEq U] {n : ℕ}
    (u : Fin n → U) (hu : Function.Injective u) (v : U) :
    (multiplierEdges u v).card ≤ n := by
  let directed := Finset.univ.filter fun ij : Fin n × Fin n => v * u ij.1 = u ij.2
  let sortEndpoints (ij : Fin n × Fin n) := if ij.1 < ij.2 then ij else (ij.2, ij.1)
  have hcover : multiplierEdges u v ⊆ directed.image sortEndpoints := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hij, hdir⟩ := Finset.mem_filter.mp hij
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    rcases hdir with hf | hb
    · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩,
        by simp [sortEndpoints, hlt]⟩
    · exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
        by simp [sortEndpoints, not_lt_of_ge hlt.le]⟩
  have hcard : directed.card ≤ (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
    intro ij hij kl hkl hfirst
    have hij' := (Finset.mem_filter.mp (show ij ∈ directed from hij)).2
    have hkl' := (Finset.mem_filter.mp (show kl ∈ directed from hkl)).2
    exact Prod.ext hfirst (hu (hij'.symm.trans (by rw [hfirst, hkl'])))
  exact (Finset.card_le_card hcover).trans
    (Finset.card_image_le.trans (hcard.trans (by simp)))

theorem sum_multiplierEdges_indicator {U : Type*} [Mul U] [DecidableEq U] {n : ℕ}
    (u : Fin n → U) (v : U) :
    (∑ ij ∈ pairs n, if ij ∈ multiplierEdges u v then (1 : ℕ) else 0) =
      (multiplierEdges u v).card := by
  rw [← Finset.sum_filter]
  have he : (pairs n).filter (fun ij => ij ∈ multiplierEdges u v) =
      multiplierEdges u v := by
    ext ij
    simp only [Finset.mem_filter, multiplierEdges]
    tauto
  rw [he]
  calc
    _ = (multiplierEdges u v).card * 1 := Finset.sum_const_nat (fun _ _ => rfl)
    _ = _ := Nat.mul_one _

/-- If the exponent pair of a collision represents either orientation of a
unit ratio, the corresponding coordinate pair is a multiplier edge. -/
theorem mem_multiplierEdges_of_collision {m s : ℕ}
    (b : Fin s → ℕ) (u : Fin s → (ZMod m)ˣ)
    {ij ab : Fin s × Fin s} (hij : ij ∈ pairs s)
    (hb : IsUnit (b ab.2 : ZMod m))
    (hcollision : productTable b u ij.1 ab.1 = productTable b u ij.2 ab.2)
    (numerator denominator : (ZMod m)ˣ)
    (hratio : (b ab.1 : ZMod m) * denominator = numerator * b ab.2 ∨
      (b ab.1 : ZMod m) * numerator = denominator * b ab.2) :
    ij ∈ multiplierEdges u (numerator * denominator⁻¹) := by
  change (b ab.1 : ZMod m) * u ij.1 = (b ab.2 : ZMod m) * u ij.2 at hcollision
  have transfer (r t : (ZMod m)ˣ)
      (h : (b ab.1 : ZMod m) * t = r * b ab.2) : r * u ij.1 = t * u ij.2 := by
    apply Units.ext
    simp only [Units.val_mul]
    apply hb.mul_left_cancel
    calc
      (b ab.2 : ZMod m) * ((r : ZMod m) * u ij.1) =
          ((r : ZMod m) * b ab.2) * u ij.1 := by ac_rfl
      _ = ((b ab.1 : ZMod m) * t) * u ij.1 := by rw [h]
      _ = (t : ZMod m) * ((b ab.1 : ZMod m) * u ij.1) := by ac_rfl
      _ = (t : ZMod m) * ((b ab.2 : ZMod m) * u ij.2) := by rw [hcollision]
      _ = _ := by ac_rfl
  refine Finset.mem_filter.mpr ⟨hij, ?_⟩
  rcases hratio with h | h
  · left
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z => denominator⁻¹ * z) (transfer numerator denominator h)
  · right
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z => denominator⁻¹ * z) (transfer denominator numerator h).symm

private theorem consecutive6_cross_le : ∀ a c : Fin 6, consecutive6 a * consecutive6 c ≤ 49 :=
  by decide

private theorem consecutive6_dvd_210_sq : ∀ a : Fin 6, consecutive6 a ∣ 210 ^ 2 := by decide

private theorem largeWeights6 :
  ∀ m : ℕ, 49 ≤ m → m.Coprime 210 →
    ∀ u : Fin 6 → (ZMod m)ˣ, Function.Injective u →
      (∑ ij ∈ pairs 6, pairWeight (productTable consecutive6 u) ij) ≤ 27 := by
  intro m hm hcop u hu
  have hm' : 49 < m := lt_of_le_of_ne hm
    (fun he => (by decide : ¬ (49 : ℕ).Coprime 210) (he ▸ hcop))
  have hbound (a c : Fin 6) : consecutive6 a * consecutive6 c < m :=
    (consecutive6_cross_le a c).trans_lt hm'
  let two : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (hcop.symm.of_dvd_left (by decide))
  let three : (ZMod m)ˣ := ZMod.unitOfCoprime 3 (hcop.symm.of_dvd_left (by decide))
  let edgesTwo := multiplierEdges u two
  let edgesThreeHalves := multiplierEdges u (three * two⁻¹)
  have hpair (ij : Fin 6 × Fin 6) (hij : ij ∈ pairs 6) :
      pairWeight (productTable consecutive6 u) ij ≤
        1 + (if ij ∈ edgesTwo then 1 else 0) + (if ij ∈ edgesThreeHalves then 1 else 0) := by
    let collisions := Finset.univ.filter fun ab : Fin 6 × Fin 6 =>
      ab.1 ≠ ab.2 ∧ productTable consecutive6 u ij.1 ab.1 = productTable consecutive6 u ij.2 ab.2
    by_cases hnonempty : collisions.Nonempty
    · obtain ⟨ab, hab⟩ := hnonempty
      obtain ⟨hne, hcollision⟩ := (Finset.mem_filter.mp hab).2
      have hb : IsUnit (consecutive6 ab.2 : ZMod m) := by
        simpa using (ZMod.unitOfCoprime (consecutive6 ab.2)
          ((hcop.symm.pow_left 2).of_dvd_left (consecutive6_dvd_210_sq ab.2))).isUnit
      have edge_of_ratio (r t : ℕ) (numerator denominator : (ZMod m)ˣ)
          (hr : (numerator : ZMod m) = r) (ht : (denominator : ZMod m) = t)
          (he : consecutive6 ab.1 * t = r * consecutive6 ab.2 ∨
            consecutive6 ab.1 * r = t * consecutive6 ab.2) :
          ij ∈ multiplierEdges u (numerator * denominator⁻¹) := by
        apply mem_multiplierEdges_of_collision consecutive6 u hij hb hcollision
        rw [hr, ht]
        rcases he with he | he
        · exact Or.inl (by simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ZMod m)) he)
        · exact Or.inr (by simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ZMod m)) he)
      have hratio := consecutive6_ratio_bound ab.1 ab.2 hne
      let a := consecutive6 ab.1
      let b := consecutive6 ab.2
      change ratioMultiplicity consecutive6 a b ≤
        1 + (if decide (a * 1 = 2 * b ∨ a * 2 = 1 * b) then 1 else 0) +
          (if decide (a * 2 = 3 * b ∨ a * 3 = 2 * b) then 1 else 0) at hratio
      simp only [decide_eq_true_eq] at hratio
      have htwo : (if a * 1 = 2 * b ∨ a * 2 = 1 * b then 1 else 0) ≤
          (if ij ∈ edgesTwo then 1 else 0) := by
        by_cases he : a * 1 = 2 * b ∨ a * 2 = 1 * b
        · rw [ite_eq_left he]
          have hmem : ij ∈ edgesTwo := by
            simpa [edgesTwo] using edge_of_ratio 2 1 two 1 (by simp [two]) (by simp) he
          simp [hmem]
        · rw [ite_eq_right he]
          exact Nat.zero_le _
      have hthree : (if a * 2 = 3 * b ∨ a * 3 = 2 * b then 1 else 0) ≤
          (if ij ∈ edgesThreeHalves then 1 else 0) := by
        by_cases he : a * 2 = 3 * b ∨ a * 3 = 2 * b
        · rw [ite_eq_left he]
          have hmem : ij ∈ edgesThreeHalves :=
            edge_of_ratio 3 2 three two (by simp [three]) (by simp [two]) he
          simp [hmem]
        · rw [ite_eq_right he]
          exact Nat.zero_le _
      exact (pairWeight_le_ratioMultiplicity consecutive6 u hbound ij ab hcollision).trans
        (hratio.trans (Nat.add_le_add (Nat.add_le_add_left htwo 1) hthree))
    · change collisions.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty]
      exact Nat.zero_le _
  have edge_sum (v : (ZMod m)ˣ) :
      (∑ ij ∈ pairs 6, if ij ∈ multiplierEdges u v then 1 else 0) ≤ 6 := by
    rw [sum_multiplierEdges_indicator]
    exact card_multiplierEdges_le u hu v
  calc
    _ ≤ ∑ ij ∈ pairs 6,
        (1 + (if ij ∈ edgesTwo then 1 else 0) + (if ij ∈ edgesThreeHalves then 1 else 0)) :=
      Finset.sum_le_sum hpair
    _ ≤ 15 + 6 + 6 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (by decide) (edge_sum two)) (edge_sum (three * two⁻¹))
    _ = 27 := rfl

theorem arrange_large6 {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (u : Fin 6 → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin 6), Function.Injective
      (fun i => (consecutive6 i : ZMod m) * (u (π i) : ZMod m)) :=
  arrange_of_modular_weight (n := 4) consecutive6 u
    ((largeWeights6 m hm hcop u hu).trans_lt (by decide))

end D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
