/- GID: D5/S3/FiniteGroups/WreathProducts/McCullochLee
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/WreathProducts/McCullochLee
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A monolithic wreath-product family with a majority of elements of order sixty. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.SemidirectProduct

/-!
# A monolithic regular wreath-product family

The family is the regular wreath product of the alternating group on five letters
by the elementary abelian group of rank n. The base is the least nontrivial
normal subgroup. The order count uses two-point translation orbits and the
distribution of orders in the alternating factor.

Both parts of [McCulloch–Lee, Question 6.1(5)](https://arxiv.org/html/2602.19340v2#S6.Thmthm1)
follow with k = 60 and r = 1/2 for ranks at least four.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.FiniteGroups.WreathProducts.McCullochLee

open scoped commutatorElement

local notation "A₅" => alternatingGroup (Fin 5)
local notation "Eₙ" => (fun n : ℕ => Multiplicative (Fin n → ZMod 2))
local notation "Gₙ" => (fun n : ℕ => A₅ ≀ᵣ Eₙ n)

section Structure
variable {S E : Type*} [Group S] [Group E]

/-- The full base, consisting of the elements with identity shift. -/
private abbrev base (S E : Type*) [Group S] [Group E] : Subgroup (S ≀ᵣ E) :=
  RegularWreathProduct.rightHom.ker

private def baseHom : (E → S) →* S ≀ᵣ E where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

private def coordinate [DecidableEq E] (i : E) : S →* S ≀ᵣ E :=
  baseHom.comp (MonoidHom.mulSingle (fun _ : E => S) i)

@[simp]
private theorem coordinate_left [DecidableEq E] (i : E) (a : S) :
    (coordinate i a).left = Pi.mulSingle i a := rfl

@[simp]
private theorem coordinate_right [DecidableEq E] (i : E) (a : S) :
    (coordinate i a).right = 1 := rfl

private theorem coordinate_mem_base [DecidableEq E] (i : E) (a : S) :
    coordinate i a ∈ base S E := rfl

private theorem conjugate_coordinate [DecidableEq E] (q i : E) (a : S) :
    (RegularWreathProduct.inl q : S ≀ᵣ E) * coordinate i a *
        (RegularWreathProduct.inl q)⁻¹ = coordinate (q * i) a := by
  ext j
  · have shift : q⁻¹ * j = i ↔ j = q * i := inv_mul_eq_iff_eq_mul
    by_cases hj : j = q * i
    · simp [hj]
    · simp [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne (mt shift.mp hj)]
  · simp

/-- A nontrivial centerless factor gives a trivial centralizer of the base. -/
private theorem centralizer_base_eq_bot [Nontrivial S] (hcenter : Subgroup.center S = ⊥) :
    Subgroup.centralizer (base S E : Set (S ≀ᵣ E)) = ⊥ := by
  classical
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  have commute := Subgroup.mem_centralizer_iff.mp hz
  have right_eq_one : z.right = 1 := by
    by_contra hq
    have hqinv : z.right⁻¹ ≠ 1 := by simpa using hq
    obtain ⟨a, ha⟩ := exists_ne (1 : S)
    have heval := congrArg (fun w : S ≀ᵣ E => w.left 1)
      (commute (coordinate 1 a) (coordinate_mem_base 1 a))
    have hcancel : a * z.left 1 = 1 * z.left 1 := by
      simpa [Pi.mulSingle_eq_of_ne hqinv] using heval
    exact ha (mul_right_cancel hcancel)
  ext i
  · change z.left i = 1
    have hi : z.left i ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun a => by
      have heval := congrArg (fun w : S ≀ᵣ E => w.left i)
        (commute (coordinate i a) (coordinate_mem_base i a))
      simpa [right_eq_one] using heval
    rwa [hcenter, Subgroup.mem_bot] at hi
  · exact right_eq_one

private theorem commutator_baseHom_coordinate [DecidableEq E] (f : E → S) (i : E) (a : S) :
    ⁅baseHom f, coordinate i a⁆ = coordinate i ⁅f i, a⁆ := by
  change ⁅baseHom f, baseHom (Pi.mulSingle i a)⁆ =
    baseHom (Pi.mulSingle (M := fun _ : E => S) i ⁅f i, a⁆)
  rw [← map_commutatorElement]
  congr 1
  funext j
  change ⁅f j, Pi.mulSingle (M := fun _ : E => S) i a j⁆ =
    Pi.mulSingle (M := fun _ : E => S) i ⁅f i, a⁆ j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne hj]

private theorem base_ne_bot [Nontrivial S] : base S E ≠ ⊥ := by
  classical
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  have heq := (Subgroup.eq_bot_iff_forall (base S E)).mp h _ (coordinate_mem_base (1 : E) a)
  exact ha (by simpa using congrArg (fun w : S ≀ᵣ E => w.left 1) heq)

private theorem base_le_of_normal_of_center_eq_bot [Finite E] [IsSimpleGroup S]
    (hcenter : Subgroup.center S = ⊥) (N : Subgroup (S ≀ᵣ E)) [N.Normal]
    (hN : N ≠ ⊥) : base S E ≤ N := by
  classical
  have hinter : N ⊓ base S E ≠ ⊥ := by
    intro h
    have hcomm : ⁅N, base S E⁆ = ⊥ :=
      le_bot_iff.mp (h ▸ Subgroup.commutator_le_inf N (base S E))
    have hcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
    rw [centralizer_base_eq_bot hcenter, le_bot_iff] at hcentral
    exact hN hcentral
  obtain ⟨b, hb, hbne⟩ : ∃ b ∈ N ⊓ base S E, b ≠ 1 := by
    by_contra! h
    exact hinter ((Subgroup.eq_bot_iff_forall (N ⊓ base S E)).mpr h)
  have hb_base : b = baseHom b.left := by
    ext i
    · rfl
    · exact hb.2
  have hbN : baseHom b.left ∈ N := hb_base ▸ hb.1
  obtain ⟨i, hi⟩ : ∃ i, b.left i ≠ 1 := by
    by_contra! h
    apply hbne
    ext i
    · exact h i
    · exact hb.2
  obtain ⟨a, ha⟩ : ∃ a : S, ⁅b.left i, a⁆ ≠ 1 := by
    by_contra! h
    have hm : b.left i ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun a =>
      (commutatorElement_eq_one_iff_mul_comm.mp (h a)).symm
    exact hi (by simpa only [hcenter, Subgroup.mem_bot] using hm)
  have hcomm : ⁅baseHom b.left, coordinate i a⁆ ∈ N :=
    Subgroup.commutator_le_left N ⊤
      (Subgroup.commutator_mem_commutator hbN (Subgroup.mem_top _))
  rw [commutator_baseHom_coordinate] at hcomm
  have hcoord : N.comap (coordinate i) = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left fun h =>
      ha ((Subgroup.eq_bot_iff_forall (N.comap (coordinate i))).mp h ⁅b.left i, a⁆ hcomm)
  have all_coordinates (j : E) (s : S) : coordinate j s ∈ N := by
    have hs : coordinate i s ∈ N := by
      change s ∈ N.comap (coordinate i)
      rw [hcoord]
      exact Subgroup.mem_top _
    have hc := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ hs
      (RegularWreathProduct.inl (j * i⁻¹))
    simpa only [conjugate_coordinate, inv_mul_cancel_right] using hc
  intro w hw
  have hw_base : w = baseHom w.left := by
    ext i
    · rfl
    · exact hw
  rw [hw_base]
  change w.left ∈ N.comap baseHom
  exact Subgroup.pi_mem_of_mulSingle_mem w.left fun i => all_coordinates i (w.left i)

private theorem center_eq_bot_of_simple_noncommutative [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) : Subgroup.center S = ⊥ :=
  (Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center S)).resolve_right
    (fun h => hS (Subgroup.center_eq_top_iff.mp h))

/-- Every nontrivial normal subgroup contains the full base. -/
private theorem base_le_of_normal [Finite E] [IsSimpleGroup S] (hS : ¬ IsMulCommutative S)
    (N : Subgroup (S ≀ᵣ E)) [N.Normal] (hN : N ≠ ⊥) : base S E ≤ N :=
  base_le_of_normal_of_center_eq_bot (center_eq_bot_of_simple_noncommutative hS) N hN

/-- The base is the least nontrivial normal subgroup, hence the unique minimal one. -/
private theorem base_isLeast [Finite E] [IsSimpleGroup S] (hS : ¬ IsMulCommutative S) :
    IsLeast {N : Subgroup (S ≀ᵣ E) | N.Normal ∧ N ≠ ⊥} (base S E) := by
  refine ⟨⟨inferInstance, base_ne_bot⟩, ?_⟩
  rintro N ⟨hNormal, hN⟩
  exact base_le_of_normal hS N hN

end Structure

/-- In characteristic two, the inverse shift in the wreath multiplication is addition. -/
private theorem wreath_mul_left {n : ℕ} (f g : Gₙ n) (x : Fin n → ZMod 2) :
    (f * g).left (Multiplicative.ofAdd x) =
      f.left (Multiplicative.ofAdd x) *
        g.left (Multiplicative.ofAdd (x + f.right.toAdd)) := by
  rw [RegularWreathProduct.mul_left, Pi.mul_apply]
  congr 2
  change -f.right.toAdd + x = x + f.right.toAdd
  rw [add_comm x]
  congr 1
  funext i
  exact ZMod.neg_eq_self_mod_two _

private theorem a5_noncommutative : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
  simp [alternatingGroup.isMulCommutative_iff_card_le_three]

/-- Each group in the construction contains an isomorphic copy of the nonsolvable factor. -/
private theorem wreath_not_solvable (n : ℕ) : ¬ Group.IsSolvable (Gₙ n) := by
  classical
  intro h
  let f : alternatingGroup (Fin 5) →* Gₙ n := coordinate 1
  have hf : Function.Injective f := by
    intro a b hab
    simpa [f] using congrArg (fun w : Gₙ n => w.left 1) hab
  exact a5_noncommutative (isMulCommutative_iff.mpr
    (IsSimpleGroup.comm_iff_isSolvable.mpr (Group.isSolvable_of_isSolvable_injective hf)))

/-- The base in this family is the unique minimal nontrivial normal subgroup. -/
private theorem wreath_base_isLeast (n : ℕ) :
    IsLeast {N : Subgroup (Gₙ n) | N.Normal ∧ N ≠ ⊥}
      (base (alternatingGroup (Fin 5)) (Eₙ n)) :=
  base_isLeast a5_noncommutative

/-- The quotient by the base is the elementary abelian acting group. -/
private def wreath_quotient_base_equiv (n : ℕ) :
    Gₙ n ⧸ base (alternatingGroup (Fin 5)) (Eₙ n) ≃* Eₙ n :=
  QuotientGroup.quotientKerEquivOfRightInverse RegularWreathProduct.rightHom
    RegularWreathProduct.inl RegularWreathProduct.fun_id

private theorem a5_card : Fintype.card A₅ = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

-- Enumerate the concrete finite group using computable prime-power tests.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the permutations on five letters.
private theorem a5_pow2_count :
    (Finset.univ.filter (fun g : A₅ => g ^ 2 = 1 ∧ g ≠ 1)).card = 15 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the permutations on five letters.
private theorem a5_pow3_count :
    (Finset.univ.filter (fun g : A₅ => g ^ 3 = 1 ∧ g ≠ 1)).card = 20 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the permutations on five letters.
private theorem a5_pow5_count :
    (Finset.univ.filter (fun g : A₅ => g ^ 5 = 1 ∧ g ≠ 1)).card = 24 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the permutations on five letters.
private theorem a5_pow30 : ∀ g : A₅, g ^ 30 = 1 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates the permutations on five letters.
private theorem a5_power_cases : ∀ g : A₅, g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by
  decide

private theorem prime_order_iff {G : Type*} [Group G] {g : G} {p : ℕ}
    [Fact (Nat.Prime p)] : orderOf g = p ↔ g ^ p = 1 ∧ g ≠ 1 := by
  constructor
  · intro h
    constructor
    · rw [← h, pow_orderOf_eq_one]
    · intro hg
      rw [hg, orderOf_one] at h
      exact (Fact.out : Nat.Prime p).ne_one h.symm
  · rintro ⟨hp, hg⟩
    exact orderOf_eq_prime hp hg

private theorem a5_order_count_two : Nat.card {g : A₅ // orderOf g = 2} = 15 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => prime_order_iff)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact a5_pow2_count

private theorem a5_order_count_three : Nat.card {g : A₅ // orderOf g = 3} = 20 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => prime_order_iff)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact a5_pow3_count

private theorem a5_order_count_five : Nat.card {g : A₅ // orderOf g = 5} = 24 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => prime_order_iff)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact a5_pow5_count

private theorem a5_order_cases (g : A₅) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases h : g = 1
  · exact Or.inl (orderOf_eq_one_iff.mpr h)
  · rcases a5_power_cases g with hg | hg | hg | hg
    · exact (h hg).elim
    · exact Or.inr (Or.inl (orderOf_eq_prime hg h))
    · exact Or.inr (Or.inr (Or.inl (orderOf_eq_prime hg h)))
    · exact Or.inr (Or.inr (Or.inr (orderOf_eq_prime hg h)))

private def Good {ι : Type*} (f : ι → A₅) : Prop :=
  (∃ i, orderOf (f i) = 2) ∧
  (∃ i, orderOf (f i) = 3) ∧
  (∃ i, orderOf (f i) = 5)

private theorem a5_nat_card : Nat.card A₅ = 60 := by
  rw [Nat.card_eq_fintype_card, a5_card]

private theorem card_avoiding_order (q p : ℕ) :
    Nat.card {f : Fin q → A₅ // ∀ i, orderOf (f i) ≠ p} =
      (60 - Nat.card {g : A₅ // orderOf g = p}) ^ q := by
  classical
  let e : {f : Fin q → A₅ // ∀ i, orderOf (f i) ≠ p} ≃
      (Fin q → {g : A₅ // orderOf g ≠ p}) :=
    { toFun := fun f i => ⟨f.1 i, f.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun]
  have hc : Nat.card {g : A₅ // orderOf g ≠ p} =
      60 - Nat.card {g : A₅ // orderOf g = p} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, a5_card]
  rw [hc]
  simp

/-- Integer form of the union bound, valid for every number of coordinates. -/
private theorem good_card_union_bound (q : ℕ) :
    60 ^ q ≤ Nat.card {f : Fin q → A₅ // Good f} + 45 ^ q + 40 ^ q + 36 ^ q := by
  classical
  let bad (p : ℕ) : Finset (Fin q → A₅) :=
    Finset.univ.filter (fun f => ∀ i, orderOf (f i) ≠ p)
  let good : Finset (Fin q → A₅) := Finset.univ.filter Good
  have card_bad (p : ℕ) :
      (bad p).card = (60 - Nat.card {g : A₅ // orderOf g = p}) ^ q := by
    rw [← card_avoiding_order q p, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have card_good : good.card = Nat.card {f : Fin q → A₅ // Good f} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : (bad 2).card = 45 ^ q := by rw [card_bad, a5_order_count_two]
  have h3 : (bad 3).card = 40 ^ q := by rw [card_bad, a5_order_count_three]
  have h5 : (bad 5).card = 36 ^ q := by rw [card_bad, a5_order_count_five]
  have cover : (Finset.univ : Finset (Fin q → A₅)) ⊆ good ∪ bad 2 ∪ bad 3 ∪ bad 5 := by
    intro f _
    simp only [Finset.mem_union, good, bad, Finset.mem_filter, Finset.mem_univ, true_and, Good]
    by_cases h2 : ∃ i, orderOf (f i) = 2
    · by_cases h3 : ∃ i, orderOf (f i) = 3
      · by_cases h5 : ∃ i, orderOf (f i) = 5
        · exact Or.inl (Or.inl (Or.inl ⟨h2, h3, h5⟩))
        · exact Or.inr (not_exists.mp h5)
      · exact Or.inl (Or.inr (not_exists.mp h3))
    · exact Or.inl (Or.inl (Or.inr (not_exists.mp h2)))
  calc
    60 ^ q = (Finset.univ : Finset (Fin q → A₅)).card := by
      rw [Finset.card_univ, Fintype.card_pi_const, a5_card]
    _ ≤ (good ∪ bad 2 ∪ bad 3 ∪ bad 5).card := Finset.card_le_card cover
    _ ≤ (good ∪ bad 2 ∪ bad 3).card + (bad 5).card := Finset.card_union_le _ _
    _ ≤ ((good ∪ bad 2).card + (bad 3).card) + (bad 5).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ good.card + (bad 2).card + (bad 3).card + (bad 5).card := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ = _ := by rw [card_good, h2, h3, h5]

/-- The union bound expressed as a rational proportion. -/
private theorem good_fraction_union_bound (q : ℕ) :
    1 - (3 / 4 : ℚ) ^ q - (2 / 3 : ℚ) ^ q - (3 / 5 : ℚ) ^ q ≤
      (Nat.card {f : Fin q → A₅ // Good f} : ℚ) / (60 : ℚ) ^ q := by
  have h : (60 : ℚ) ^ q ≤ (Nat.card {f : Fin q → A₅ // Good f} : ℚ) +
      (45 : ℚ) ^ q + (40 : ℚ) ^ q + (36 : ℚ) ^ q := by
    exact_mod_cast good_card_union_bound q
  have hp : 0 < (60 : ℚ) ^ q := pow_pos (by norm_num) _
  have hdiv := (div_le_div_iff_of_pos_right hp).mpr h
  rw [div_self hp.ne', add_div, add_div, add_div, ← div_pow, ← div_pow, ← div_pow] at hdiv
  have h45 : (45 / 60 : ℚ) = 3 / 4 := by norm_num
  have h40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num
  have h36 : (36 / 60 : ℚ) = 3 / 5 := by norm_num
  rw [h45, h40, h36] at hdiv
  linarith

private theorem good_fraction_gt (q : ℕ) (hq : 8 ≤ q) :
    (5 / 8 : ℚ) < (Nat.card {f : Fin q → A₅ // Good f} : ℚ) / (60 : ℚ) ^ q := by
  have h2 : (3 / 4 : ℚ) ^ q ≤ (3 / 4 : ℚ) ^ 8 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h3 : (2 / 3 : ℚ) ^ q ≤ (3 / 4 : ℚ) ^ q :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h5 : (3 / 5 : ℚ) ^ q ≤ (3 / 4 : ℚ) ^ q :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h8 : (3 / 4 : ℚ) ^ 8 < 1 / 8 := by norm_num
  linarith [good_fraction_union_bound q]

private theorem good_card_gt (q : ℕ) (hq : 8 ≤ q) :
    5 * 60 ^ q < 8 * Nat.card {f : Fin q → A₅ // Good f} := by
  have h := (lt_div_iff₀ (pow_pos (show (0 : ℚ) < 60 by norm_num) q)).mp
    (good_fraction_gt q hq)
  have hc : (5 : ℚ) * 60 ^ q < 8 * (Nat.card {f : Fin q → A₅ // Good f} : ℚ) := by
    linarith
  exact_mod_cast hc

section PairProducts

variable {ι : Type*} {q : ℕ}

/-- Choose an orientation for each two-point orbit. -/
private def pairProduct (e : Fin q × Bool ≃ ι) (f : ι → A₅) : Fin q → A₅ :=
  fun i => f (e (i, false)) * f (e (i, true))

/-- The first values and the products uniquely determine the original function. -/
private def pairEquiv (e : Fin q × Bool ≃ ι) :
    (ι → A₅) ≃ (Fin q → A₅) × (Fin q → A₅) where
  toFun f := (fun i => f (e (i, false)), pairProduct e f)
  invFun ac x := if (e.symm x).2 then
      (ac.1 (e.symm x).1)⁻¹ * ac.2 (e.symm x).1 else ac.1 (e.symm x).1
  left_inv f := by
    funext x
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
    cases b <;> simp [pairProduct]
  right_inv ac := by
    apply Prod.ext <;> funext i <;> simp [pairProduct]

private theorem pair_product_fiber_card (e : Fin q × Bool ≃ ι) (c : Fin q → A₅) :
    Nat.card {f : ι → A₅ // pairProduct e f = c} = 60 ^ q := by
  let E := pairEquiv e
  let equiv : {f : ι → A₅ // pairProduct e f = c} ≃ (Fin q → A₅) :=
    { toFun := fun f => (E f.1).1
      invFun := fun a => ⟨E.symm (a, c), by
        change (E (E.symm (a, c))).2 = c
        simp⟩
      left_inv := by
        intro f
        apply Subtype.ext
        change E.symm ((E f.1).1, c) = f.1
        calc
          E.symm ((E f.1).1, c) = E.symm (E f.1) :=
            congrArg E.symm (Prod.ext rfl f.2.symm)
          _ = f.1 := E.symm_apply_apply f.1
      right_inv := fun a => by simp }
  rw [Nat.card_congr equiv, Nat.card_fun, a5_nat_card]
  simp

/-- The total count of functions with good products is the number of
good product vectors multiplied by the constant fiber cardinal. -/
private theorem good_pair_product_card (e : Fin q × Bool ≃ ι) :
    Nat.card {f : ι → A₅ // Good (pairProduct e f)} =
      60 ^ q * Nat.card {c : Fin q → A₅ // Good c} := by
  let E := pairEquiv e
  let equiv : {f : ι → A₅ // Good (pairProduct e f)} ≃
      (Fin q → A₅) × {c : Fin q → A₅ // Good c} :=
    { toFun := fun f => ((E f.1).1, ⟨(E f.1).2, f.2⟩)
      invFun := fun ac => ⟨E.symm (ac.1, ac.2.1), by
        change Good (E (E.symm (ac.1, ac.2.1))).2
        simpa using ac.2.2⟩
      left_inv := fun f => Subtype.ext (E.symm_apply_apply f.1)
      right_inv := by
        intro ac
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp }
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, a5_nat_card]
  simp

private theorem orderOf_pair_reverse (a b : A₅) : orderOf (a * b) = orderOf (b * a) :=
  SemiconjBy.orderOf_eq b (by simp [SemiconjBy, mul_assoc])

private theorem a5_vector_order_thirty_iff {κ : Type*} (c : κ → A₅) :
    orderOf c = 30 ↔ Good c := by
  have hp (n : ℕ) : orderOf c ∣ n ↔ ∀ i, orderOf (c i) ∣ n := by
    simp only [orderOf_dvd_iff_pow_eq_one, funext_iff, Pi.pow_apply, Pi.one_apply]
  have hd30 : orderOf c ∣ 30 := (hp 30).mpr fun i =>
    orderOf_dvd_of_pow_eq_one (a5_pow30 (c i))
  constructor
  · intro h
    have get (p n : ℕ) (hn : ¬ 30 ∣ n) (hpn : ∀ g : A₅, orderOf g ≠ p → orderOf g ∣ n) :
        ∃ i, orderOf (c i) = p := by
      by_contra hnone
      apply hn
      rw [← h]
      apply (hp n).mpr
      intro i
      exact hpn (c i) (fun hi => hnone ⟨i, hi⟩)
    refine ⟨get 2 15 (by decide) ?_, get 3 10 (by decide) ?_, get 5 6 (by decide) ?_⟩
    all_goals
      intro g hg
      rcases a5_order_cases g with h' | h' | h' | h' <;> rw [h'] at hg ⊢ <;>
        first | contradiction | decide
  · rintro ⟨⟨i2, hi2⟩, ⟨i3, hi3⟩, ⟨i5, hi5⟩⟩
    have h2 : 2 ∣ orderOf c := by
      simpa only [hi2] using (hp (orderOf c)).mp dvd_rfl i2
    have h3 : 3 ∣ orderOf c := by
      simpa only [hi3] using (hp (orderOf c)).mp dvd_rfl i3
    have h5 : 5 ∣ orderOf c := by
      simpa only [hi5] using (hp (orderOf c)).mp dvd_rfl i5
    have h6 : 6 ∣ orderOf c := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
    have h30 : 30 ∣ orderOf c := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5
    exact Nat.dvd_antisymm hd30 h30

section Semidirect

variable {E : Type*} [Group E] {φ : E →* MulAut (ι → A₅)}

/-- The action of the nontrivial coset representative swaps the orientations
of all pairs, as a regular order-two translation does. -/
private def SwapsPairs (e : Fin q × Bool ≃ ι) (t : E) (φ : E →* MulAut (ι → A₅)) : Prop :=
  ∀ (f : ι → A₅) (i : Fin q) (b : Bool), φ t f (e (i, b)) = f (e (i, !b))

private theorem square_order_eq_products (e : Fin q × Bool ≃ ι) (t : E)
    (ht : t ^ 2 = 1) (hs : SwapsPairs e t φ) (f : ι → A₅) :
    orderOf ((⟨f, t⟩ : (ι → A₅) ⋊[φ] E) ^ 2) = orderOf (pairProduct e f) := by
  have hsq : (⟨f, t⟩ : (ι → A₅) ⋊[φ] E) ^ 2 =
      SemidirectProduct.inl (f * φ t f) := by
    apply SemidirectProduct.ext
    · simp [pow_two]
    · simpa [pow_two] using ht
  rw [hsq, orderOf_injective _ SemidirectProduct.inl_injective]
  rw [orderOf_eq_orderOf_iff]
  intro n
  simp only [funext_iff, Pi.pow_apply, Pi.mul_apply, Pi.one_apply]
  constructor
  · intro h i
    simpa [pairProduct, hs f i false] using h (e (i, false))
  · intro h x
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
    cases b
    · simpa [pairProduct, hs f i false] using h i
    · rw [hs f i true]
      change (f (e (i, true)) * f (e (i, false))) ^ n = 1
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_pair_reverse,
        orderOf_dvd_iff_pow_eq_one]
      exact h i

private theorem coset_order_sixty_iff (e : Fin q × Bool ≃ ι) (t : E)
    (ht : orderOf t = 2) (hs : SwapsPairs e t φ) (f : ι → A₅) :
    orderOf (⟨f, t⟩ : (ι → A₅) ⋊[φ] E) = 60 ↔ Good (pairProduct e f) := by
  let g : (ι → A₅) ⋊[φ] E := ⟨f, t⟩
  have htwo : 2 ∣ orderOf g := ht ▸ orderOf_map_dvd SemidirectProduct.rightHom g
  have ht2 : t ^ 2 = 1 := by rw [← ht, pow_orderOf_eq_one]
  have hsq := square_order_eq_products (φ := φ) e t ht2 hs f
  change orderOf g = 60 ↔ Good (pairProduct e f)
  change orderOf (g ^ 2) = orderOf (pairProduct e f) at hsq
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) htwo] at hsq
  rw [← a5_vector_order_thirty_iff, ← hsq]
  omega

private theorem coset_order_sixty_card (e : Fin q × Bool ≃ ι) (t : E)
    (ht : orderOf t = 2) (hs : SwapsPairs e t φ) :
    Nat.card {f : ι → A₅ // orderOf (⟨f, t⟩ : (ι → A₅) ⋊[φ] E) = 60} =
      60 ^ q * Nat.card {c : Fin q → A₅ // Good c} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (coset_order_sixty_iff e t ht hs)),
    good_pair_product_card]

end Semidirect

end PairProducts

/-- Every fixed-point-free involution on a finite type admits a pairing
with exactly half as many pairs as points. -/
private theorem exists_pairing {ι : Type*} [Fintype ι] (s : ι → ι)
    (hs : Function.Involutive s) (hfree : ∀ x, s x ≠ x)
    (q : ℕ) (hcard : Fintype.card ι = 2 * q) :
    ∃ e : Fin q × Bool ≃ ι, ∀ i b, s (e (i, b)) = e (i, !b) := by
  classical
  let key := Fintype.equivFin ι
  let R := {x : ι // key x < key (s x)}
  have hne (x : ι) : key x ≠ key (s x) :=
    fun h => hfree x (key.injective h.symm)
  let eR : R × Bool ≃ ι :=
    { toFun := fun p => if p.2 then s p.1.1 else p.1.1
      invFun := fun x => if h : key x < key (s x) then (⟨x, h⟩, false) else
        (⟨s x, by
          rw [hs x]
          exact lt_of_le_of_ne (le_of_not_gt h) (hne x).symm⟩, true)
      left_inv := by
        rintro ⟨r, b⟩
        have h := r.2
        cases b
        · simp [h]
        · simp [hs r.1, h.le]
      right_inv := by
        intro x
        by_cases h : key x < key (s x) <;> simp [h, hs x] }
  have hR : Fintype.card R = q := by
    have h := Fintype.card_congr eR
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  let eFin : Fin q ≃ R := (Fintype.equivFinOfCardEq hR).symm
  let e := (Equiv.prodCongr eFin (Equiv.refl Bool)).trans eR
  refine ⟨e, ?_⟩
  intro i b
  cases b
  · simp [e, eR]
  · simpa [e, eR] using hs (eFin i).1

/-- The orbit pairing for a regular translation by any nonidentity element
of order two. -/
private theorem regular_pairing {E : Type*} [Group E] [Fintype E]
    (t : E) (ht : orderOf t = 2) (q : ℕ) (hcard : Fintype.card E = 2 * q) :
    ∃ e : Fin q × Bool ≃ E, ∀ i b, e (i, b) * t = e (i, !b) := by
  have ht2 : t * t = 1 := by
    simpa [pow_two, ht] using pow_orderOf_eq_one t
  have htne : t ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ht
    contradiction
  apply exists_pairing (fun x : E => x * t) _ _ q hcard
  · intro x
    simp [mul_assoc, ht2]
  · intro x h
    apply htne
    exact mul_left_cancel (show x * t = x * 1 by simpa using h)

/-- Exact cardinal count in a nonidentity regular translation coset. -/
private theorem regular_coset_order_sixty_card {E : Type*} [Group E] [Fintype E]
    (φ : E →* MulAut (E → A₅)) (t : E) (ht : orderOf t = 2)
    (q : ℕ) (hcard : Fintype.card E = 2 * q)
    (htranslation : ∀ (f : E → A₅) (x : E), φ t f x = f (x * t)) :
    Nat.card {f : E → A₅ // orderOf (⟨f, t⟩ : (E → A₅) ⋊[φ] E) = 60} =
      60 ^ q * Nat.card {c : Fin q → A₅ // Good c} := by
  obtain ⟨e, he⟩ := regular_pairing t ht q hcard
  apply coset_order_sixty_card e t ht
  intro f i b
  rw [htranslation, he]

section Total

variable {E : Type*} [Group E] [Fintype E] (φ : E →* MulAut (E → A₅))

omit [Group E] [Fintype E] in
private theorem base_pow_thirty (f : E → A₅) : f ^ 30 = 1 := by
  funext x
  exact a5_pow30 (f x)

omit [Fintype E] in
private theorem zero_coset_order_ne_sixty (f : E → A₅) :
    orderOf (⟨f, 1⟩ : (E → A₅) ⋊[φ] E) ≠ 60 := by
  change orderOf (SemidirectProduct.inl f : (E → A₅) ⋊[φ] E) ≠ 60
  rw [orderOf_injective _ SemidirectProduct.inl_injective]
  intro h
  have hd := orderOf_dvd_of_pow_eq_one (base_pow_thirty f)
  rw [h] at hd
  exact (by decide : ¬ 60 ∣ 30) hd

omit [Fintype E] in
private theorem group_pow_sixty (hexp : ∀ t : E, t ^ 2 = 1) (g : (E → A₅) ⋊[φ] E) :
    g ^ 60 = 1 := by
  have hs : g ^ 2 = SemidirectProduct.inl (g.left * φ g.right g.left) := by
    apply SemidirectProduct.ext
    · simp [pow_two]
    · simpa [pow_two] using hexp g.right
  rw [show 60 = 2 * 30 by decide, pow_mul, hs, ← map_pow, base_pow_thirty, map_one]

private theorem order_sixty_total_card (q : ℕ) (hcard : Fintype.card E = 2 * q)
    (hexp : ∀ t : E, t ^ 2 = 1)
    (htranslation : ∀ (t : E) (f : E → A₅) (x : E), φ t f x = f (x * t)) :
    Nat.card {g : (E → A₅) ⋊[φ] E // orderOf g = 60} =
      (Fintype.card E - 1) * (60 ^ q * Nat.card {c : Fin q → A₅ // Good c}) := by
  classical
  let fiber (t : E) := {f : E → A₅ // orderOf (⟨f, t⟩ : (E → A₅) ⋊[φ] E) = 60}
  let e : {g : (E → A₅) ⋊[φ] E // orderOf g = 60} ≃ (Σ t : E, fiber t) :=
    { toFun := fun g => ⟨g.1.right, ⟨g.1.left, g.2⟩⟩
      invFun := fun z => ⟨⟨z.2.1, z.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  let N := 60 ^ q * Nat.card {c : Fin q → A₅ // Good c}
  have hf (t : E) : Nat.card (fiber t) = if t = 1 then 0 else N := by
    split_ifs with ht
    · subst t
      have : IsEmpty (fiber 1) := ⟨fun f => zero_coset_order_ne_sixty φ f.1 f.2⟩
      exact Nat.card_of_isEmpty
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact regular_coset_order_sixty_card φ t (orderOf_eq_prime (hexp t) ht) q hcard
        (htranslation t)
  simp_rw [hf]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  simp only [nsmul_eq_mul]
  congr 1
  have hfilter : (Finset.univ.filter (fun t : E => t ≠ 1)).card = Fintype.card E - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  exact hfilter

private theorem order_sixty_total_gt_half (q : ℕ) (hq : 8 ≤ q) (hcard : Fintype.card E = 2 * q)
    (hexp : ∀ t : E, t ^ 2 = 1)
    (htranslation : ∀ (t : E) (f : E → A₅) (x : E), φ t f x = f (x * t)) :
    Nat.card ((E → A₅) ⋊[φ] E) <
      2 * Nat.card {g : (E → A₅) ⋊[φ] E // orderOf g = 60} := by
  rw [order_sixty_total_card φ q hcard hexp htranslation,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, a5_nat_card]
  have hE : Nat.card E = Fintype.card E := Nat.card_eq_fintype_card
  rw [hE]
  let m := Fintype.card E
  let B := 60 ^ q
  let N := Nat.card {c : Fin q → A₅ // Good c}
  have hm : 16 ≤ m := by dsimp [m]; omega
  have hm5 : 4 * m ≤ 5 * (m - 1) := by omega
  have hpow : 60 ^ m = B * B := by rw [show m = 2 * q from hcard, two_mul, pow_add]
  rw [show Fintype.card E = m from rfl, hpow]
  change B * B * m < 2 * ((m - 1) * (B * N))
  have hB : 0 < B := pow_pos (by decide) _
  have hG : 5 * B < 8 * N := good_card_gt q hq
  have h1 : 4 * m * B ≤ 5 * (m - 1) * B := Nat.mul_le_mul_right B hm5
  have h2 : 5 * (m - 1) * B < 8 * ((m - 1) * N) := by
    have h := Nat.mul_lt_mul_of_pos_left hG (show 0 < m - 1 by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have h4 : 4 * (m * B) < 8 * ((m - 1) * N) := by
    rw [← Nat.mul_assoc]
    exact h1.trans_lt h2
  have h3 : m * B < 2 * ((m - 1) * N) := by omega
  have h := Nat.mul_lt_mul_of_pos_left h3 hB
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end Total

/-- Right translation of coordinates acts by multiplicative automorphisms. -/
private def countRegularAction (E : Type*) [Group E] : E →* MulAut (E → A₅) where
  toFun t :=
    { toFun := fun f x => f (x * t)
      invFun := fun f x => f (x * t⁻¹)
      left_inv := by intro f; funext x; simp [mul_assoc]
      right_inv := by intro f; funext x; simp [mul_assoc]
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro t u; ext f x; simp [mul_assoc]

private abbrev CountWreath (n : ℕ) :=
  (Eₙ n → A₅) ⋊[countRegularAction (Eₙ n)] (Eₙ n)

private theorem translation_card (n : ℕ) : Fintype.card (Eₙ n) = 2 ^ n := by
  rw [Fintype.card_multiplicative, Fintype.card_pi_const, ZMod.card]

private theorem translation_pow_two (n : ℕ) (t : Eₙ n) : t ^ 2 = 1 := by
  change (2 • (Multiplicative.toAdd t)) = 0
  funext x
  rw [Pi.smul_apply, two_nsmul, ← two_mul]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  rfl

private theorem countWreath_pow_sixty (n : ℕ) (g : CountWreath n) : g ^ 60 = 1 :=
  group_pow_sixty (countRegularAction _) (translation_pow_two n) g

private theorem countWreath_order_sixty_gt_half (n : ℕ) (hn : 4 ≤ n) :
    Nat.card (CountWreath n) < 2 * Nat.card {g : CountWreath n // orderOf g = 60} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply order_sixty_total_gt_half _ (2 ^ k) _ _ (translation_pow_two _) (fun _ _ _ => rfl)
  · have hk : 3 ≤ k := by omega
    exact (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) hk
  · rw [translation_card, pow_succ, Nat.mul_comm]

/-- The two actions agree on these coordinates because every shift is its own inverse
and the translation group is abelian. -/
private def countWreathEquiv (n : ℕ) : Gₙ n ≃* CountWreath n where
  toFun g := ⟨g.left, g.right⟩
  invFun g := ⟨g.left, g.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · funext t
      exact wreath_mul_left x y t.toAdd
    · rfl

private theorem gn_card (n : ℕ) : Nat.card (Gₙ n) = 60 ^ (2 ^ n) * 2 ^ n := by
  rw [RegularWreathProduct.card, a5_nat_card, Nat.card_eq_fintype_card,
    translation_card]

private theorem gn_card_strictMono : StrictMono (fun n => Nat.card (Gₙ n)) := by
  intro m n hmn
  change Nat.card (Gₙ m) < Nat.card (Gₙ n)
  rw [gn_card, gn_card]
  have hshift : (2 : ℕ) ^ m < 2 ^ n := pow_lt_pow_right₀ (by decide) hmn
  have hbase : (60 : ℕ) ^ (2 ^ m) ≤ 60 ^ (2 ^ n) :=
    Nat.pow_le_pow_right (by decide) hshift.le
  exact (Nat.mul_le_mul_right _ hbase).trans_lt
    (Nat.mul_lt_mul_of_pos_left hshift (Nat.pow_pos (by decide)))

private theorem gn_order_divides_sixty (n : ℕ) (g : Gₙ n) : orderOf g ∣ 60 := by
  rw [← (countWreathEquiv n).orderOf_eq g]
  exact orderOf_dvd_iff_pow_eq_one.mpr (countWreath_pow_sixty n _)

private theorem gn_order_sixty_fraction (n : ℕ) (hn : 4 ≤ n) :
    (1 / 2 : ℚ) < (Nat.card {g : Gₙ n // orderOf g = 60} : ℚ) / Nat.card (Gₙ n) := by
  let e := countWreathEquiv n
  have hExact :
      Nat.card {g : Gₙ n // orderOf g = 60} =
        Nat.card {g : CountWreath n // orderOf g = 60} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv (fun g => by
      change orderOf g = 60 ↔ orderOf (e g) = 60
      rw [e.orderOf_eq g]))
  have hCount : Nat.card (Gₙ n) < 2 * Nat.card {g : Gₙ n // orderOf g = 60} := by
    rw [hExact, Nat.card_congr e.toEquiv]
    exact countWreath_order_sixty_gt_half n hn
  have hPos : (0 : ℚ) < Nat.card (Gₙ n) := by
    exact_mod_cast (Nat.card_pos (α := Gₙ n))
  have hCountQ : (Nat.card (Gₙ n) : ℚ) < 2 * Nat.card {g : Gₙ n // orderOf g = 60} := by
    exact_mod_cast hCount
  apply (lt_div_iff₀ hPos).2
  linarith

/-- Both proportions in Question 6.1(5) have the same witnesses. The base is the least
nontrivial normal subgroup and the quotient by it is the abelian group `Eₙ n`. -/
theorem question_6_1_5 :
    ∃ (k : ℕ) (r : ℚ), k = 60 ∧ 0 < k ∧ r = 1 / 2 ∧ 0 < r ∧ r < 1 ∧
      Infinite {n : ℕ // 4 ≤ n} ∧
      StrictMono (fun n => Nat.card (Gₙ n)) ∧
      (∀ ⦃m n : ℕ⦄, m ≠ n → ¬ Nonempty (Gₙ m ≃* Gₙ n)) ∧
      ∀ n : ℕ, 4 ≤ n →
        Finite (Gₙ n) ∧
        ¬ Group.IsSolvable (Gₙ n) ∧
        IsLeast {N : Subgroup (Gₙ n) | N.Normal ∧ N ≠ ⊥}
          (RegularWreathProduct.rightHom : Gₙ n →* Eₙ n).ker ∧
        Nonempty ((Gₙ n ⧸ (RegularWreathProduct.rightHom : Gₙ n →* Eₙ n).ker) ≃* Eₙ n) ∧
        (∀ g : Gₙ n, orderOf g ∣ k) ∧
        r < (Nat.card {g : Gₙ n // orderOf g = k} : ℚ) / Nat.card (Gₙ n) := by
  refine ⟨60, 1 / 2, rfl, by decide, rfl, by norm_num, by norm_num, ?_, gn_card_strictMono,
    ?_, ?_⟩
  · exact Infinite.of_injective (fun n : ℕ => (⟨n + 4, by omega⟩ : {n : ℕ // 4 ≤ n}))
      (fun _ _ h => Nat.add_right_cancel (congrArg Subtype.val h))
  · intro m n hmn ⟨e⟩
    exact hmn (gn_card_strictMono.injective (Nat.card_congr e.toEquiv))
  · intro n hn
    exact ⟨inferInstance, wreath_not_solvable n, wreath_base_isLeast n,
      ⟨wreath_quotient_base_equiv n⟩, gn_order_divides_sixty n, gn_order_sixty_fraction n hn⟩

end D5.S3.FiniteGroups.WreathProducts.McCullochLee
