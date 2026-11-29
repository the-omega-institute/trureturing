/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights
   mirror-E: none(waiver:ordinary-power-graph-counts)
   anchors: []
   utility: none
   digest: Exact local weights and order-and-height cardinalities for ordinary power graphs. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

open AddSubgroup Finset
attribute [local instance] Classical.propDecidable

abbrev Primary (p u v : ℕ) := ZMod (p ^ u) × ZMod (p ^ v)
abbrev Group (p q u v a : ℕ) := Primary p u v × ZMod (q ^ a)

private instance primePowerNeZero {p j : ℕ} [Fact p.Prime] : NeZero (p ^ j) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Comparable cyclic subgroups give ordinary power adjacency at a nonzero displacement. -/
def weight {G : Type*} [AddCommGroup G] [Fintype G] (s : G) : ℕ :=
  #{x ∈ (univ : Finset G) | AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples (x + s) ∨
    AddSubgroup.zmultiples (x + s) ≤ AddSubgroup.zmultiples x}

/-- Connection sets in Definition 1.4. -/
def admissible {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  (0 : G) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ AddSubgroup.closure (S : Set G) = ⊤

/-- Definition 1.4 in rational arithmetic. -/
def density {G : Type*} [AddCommGroup G] [Fintype G] (S : Finset G) : ℚ :=
  (∑ s ∈ S, (weight s : ℚ)) / (Fintype.card G * (#S : ℚ))

/-- The maximum of the densities of inverse-closed generating connection sets. -/
def connectedDensity {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G] : ℚ :=
  ((univ : Finset (Finset G)).filter admissible).sup'
    (by
      classical
      refine ⟨univ.erase 0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      refine ⟨notMem_erase _ _, ?_, ?_⟩
      · intro s hs
        exact mem_erase.mpr ⟨by simpa using (mem_erase.mp hs).1, mem_univ _⟩
      · apply top_unique
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · exact AddSubgroup.subset_closure (mem_erase.mpr ⟨hx, mem_univ _⟩)) density

/-- Number of elements of height at least h and order dividing p^r. -/
def killedAtHeight (p u v r h : ℕ) : ℕ :=
  p ^ (min r (u - h) + min r (v - h))

/-- Number of elements of exact order p^r and exact height h. -/
def multiplicity (p u v r h : ℕ) : ℕ :=
  killedAtHeight p u v r h - killedAtHeight p u v (r - 1) h -
    (killedAtHeight p u v r (h + 1) - killedAtHeight p u v (r - 1) (h + 1))

/-- Ordinary power-graph count in the rank-two primary group. -/
def primaryWeight (p u v r h : ℕ) : ℕ :=
  p ^ r + (p - 1) * p ^ (r - 1) *
    ∑ j ∈ Icc 1 h, p ^ (min j u + min j v)

/-- Number of elements of order q^b in the cyclic factor. -/
def cyclicMultiplicity (q b : ℕ) : ℕ :=
  if b = 0 then 1 else (q - 1) * q ^ (b - 1)

/-- Count of strict inclusions in one direction in the cyclic factor. -/
def cyclicStrict (q b : ℕ) : ℕ :=
  if b = 0 then 0 else q ^ (b - 1)

/-- Weight after subtracting both strict opposite-direction products. -/
def layerWeight (p q u v a r h b : ℕ) : ℕ :=
  q ^ a * primaryWeight p u v r h - 2 * p ^ (r - 1) * cyclicStrict q b

abbrev groupSize (p q u v a : ℕ) : ℕ := p ^ (u + v) * q ^ a
abbrev primitiveBound (p q v a : ℕ) : ℕ := p ^ v * q ^ a
abbrev Layer := ℕ × ℕ × ℕ

/-- Attained parameter types with positive primary height. -/
def layers (p u v a : ℕ) : Finset Layer :=
  (Icc 1 v ×ˢ Icc 1 (v - 1) ×ˢ Icc 0 a).filter
    (fun i => 0 < multiplicity p u v i.1 i.2.1)

/-- Possible thresholds above the primitive bound, together with the group size. -/
def thresholds (p q u v a : ℕ) : Finset ℕ :=
  insert (groupSize p q u v a)
    (((layers p u v a).image (fun i => layerWeight p q u v a i.1 i.2.1 i.2.2)).filter
      (primitiveBound p q v a < ·))

/-- Possible pairs of cardinality and total weight for the primitive part. -/
def generatorPatterns (p q u v a : ℕ) : Finset (ℕ × ℕ) :=
  insert (4, 4 * primitiveBound p q v a)
    (if p = 2 ∧ u = 1 then {(3, 2 * primitiveBound p q v a + 2 * q ^ a)} else ∅)

/-- The threshold count M and the corresponding weight sum Z. -/
def thresholdTotals (p q u v a t : ℕ) : ℕ × ℕ :=
  let selected := (layers p u v a).filter (fun i => t ≤ layerWeight p q u v a i.1 i.2.1 i.2.2)
  let count := fun i : Layer => multiplicity p u v i.1 i.2.1 * cyclicMultiplicity q i.2.2
  (q ^ a - 1 + ∑ i ∈ selected, count i,
   groupSize p q u v a * (q ^ a - 1) +
     ∑ i ∈ selected, count i * layerWeight p q u v a i.1 i.2.1 i.2.2)

/-- The indexed finite set over which the closed formula takes its maximum. -/
def candidateIndices (p q u v a : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  thresholds p q u v a ×ˢ generatorPatterns p q u v a

/-- The candidate (Z(t) + β) / (N (M(t) + k)). -/
def candidate (p q u v a : ℕ) (i : ℕ × (ℕ × ℕ)) : ℚ :=
  let totals := thresholdTotals p q u v a i.1
  ((totals.2 : ℚ) + i.2.2) / ((groupSize p q u v a : ℚ) * ((totals.1 : ℚ) + i.2.1))

/-- The preregistered parameter-only maximum. -/
def closedDensity (p q u v a : ℕ) : ℚ :=
  (candidateIndices p q u v a).sup'
    ⟨(groupSize p q u v a, (4, 4 * primitiveBound p q v a)),
      by simp [candidateIndices, thresholds, generatorPatterns]⟩
    (candidate p q u v a)

section PrimaryGroup

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {p d : ℕ} [Fact p.Prime]

local notation "C" => zmultiples

/-- The subgroup of elements divisible by the specified power of p. -/
abbrev divisible (p h : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (p ^ h)).range

omit [Fintype A] in
theorem divisible_antitone (p : ℕ) : Antitone (fun h => divisible p h A) := by
  intro i j hij x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨p ^ (j - i) • y, ?_⟩
  change p ^ i • (p ^ (j - i) • y) = p ^ j • y
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hij]

omit [Fintype A] in
private theorem exponent_le {x : A} {r : ℕ} (hx : addOrderOf x = p ^ r)
    {j : ℕ} : p ^ j • x = 0 ↔ r ≤ j := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx,
    Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]

private theorem subgroup_le_of_order_le {g x y : A}
    (hx : x ∈ C g) (hy : y ∈ C g) (hxy : addOrderOf x ∣ addOrderOf y) :
    C x ≤ C y := by
  let x' : C g := ⟨x, hx⟩
  let y' : C g := ⟨y, hy⟩
  have hle : C x' ≤ C y' := by
    rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, Nat.card_zmultiples, Nat.card_zmultiples]
    simpa [x', y', AddSubgroup.addOrderOf_coe] using hxy
  apply zmultiples_le.mpr
  obtain ⟨n, hn⟩ := mem_zmultiples_iff.mp (hle (mem_zmultiples x'))
  exact mem_zmultiples_iff.mpr ⟨n, congrArg Subtype.val hn⟩

private theorem cyclic_comparable (kill : ∀ x : A, p ^ d • x = 0) {g x y : A}
    (hx : x ∈ C g) (hy : y ∈ C g) : C x ≤ C y ∨ C y ≤ C x := by
  have hp : p.Prime := Fact.out
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill x))
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill y))
  rcases le_total i j with hij | hji
  · exact Or.inl (subgroup_le_of_order_le hx hy (by simpa [hi, hj] using pow_dvd_pow p hij))
  · exact Or.inr (subgroup_le_of_order_le hy hx (by simpa [hi, hj] using pow_dvd_pow p hji))

/-- Power adjacency at a displacement in a primary group reduces to comparability with it. -/
private theorem comparable_displacement (kill : ∀ x : A, p ^ d • x = 0) (x z : A) :
    (C x ≤ C (x + z) ∨ C (x + z) ≤ C x) ↔ (C x ≤ C z ∨ C z ≤ C x) := by
  constructor
  · rintro (h | h)
    · exact cyclic_comparable kill (h (mem_zmultiples x))
        (by simpa using (C (x + z)).sub_mem (mem_zmultiples (x + z)) (h (mem_zmultiples x)))
    · apply Or.inr
      apply zmultiples_le.mpr
      simpa using (C x).sub_mem (h (mem_zmultiples (x + z))) (mem_zmultiples x)
  · rintro (h | h)
    · exact cyclic_comparable kill (h (mem_zmultiples x))
        ((C z).add_mem (h (mem_zmultiples x)) (mem_zmultiples z))
    · exact Or.inr (zmultiples_le.mpr ((C x).add_mem (mem_zmultiples x) (h (mem_zmultiples z))))

private theorem gcd_prime_powers (p i j : ℕ) : (p ^ i).gcd (p ^ j) = p ^ min i j := by
  rcases le_total i j with h | h
  · rw [Nat.min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
  · rw [Nat.min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]

private theorem div_prime_powers (p i j : ℕ) (hp : 0 < p) :
    p ^ i / (p ^ i).gcd (p ^ j) = p ^ (i - j) := by
  rw [gcd_prime_powers, Nat.pow_div (Nat.min_le_left ..) hp]
  congr 1
  omega

private theorem order_nsmul_prime_pow {x : A} {r j : ℕ} (hx : addOrderOf x = p ^ r) :
    addOrderOf (p ^ j • x) = p ^ (r - j) := by
  rw [addOrderOf_nsmul, hx, div_prime_powers _ _ _ (Fact.out : p.Prime).pos]

private theorem proper_eq_lower (kill : ∀ x : A, p ^ d • x = 0) {x g : A} {r : ℕ}
    (hg : addOrderOf g = p ^ (r + 1)) :
    C x < C g ↔ x ∈ C (p • g) := by
  have hl : C (p • g) ≤ C g := zmultiples_le.mpr ((C g).nsmul_mem (mem_zmultiples _) _)
  have ho : addOrderOf (p • g) = p ^ r := by
    simpa using (order_nsmul_prime_pow (j := 1) hg)
  have hp : p.Prime := Fact.out
  have hlt : C (p • g) < C g := by
    refine lt_of_le_of_ne hl fun he => ?_
    have hc := congrArg (fun H : AddSubgroup A => Nat.card H) he
    rw [Nat.card_zmultiples, Nat.card_zmultiples, ho, hg] at hc
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)).ne hc
  refine ⟨fun h => ?_, fun h => (zmultiples_le.mpr h).trans_lt hlt⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill x))
  have hxr : i ≤ r := by
    have hd := addOrderOf_dvd_of_mem_zmultiples (h.le (mem_zmultiples x))
    rw [hi, hg, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd
    rcases eq_or_lt_of_le hd with he | he
    · exfalso
      have hd' : addOrderOf g ∣ addOrderOf x := by simp [hi, hg, he]
      exact h.not_ge (subgroup_le_of_order_le (mem_zmultiples g) (h.le (mem_zmultiples x)) hd')
    · omega
  exact subgroup_le_of_order_le (h.le (mem_zmultiples x))
    (hl (mem_zmultiples _)) (by simpa [hi, ho] using pow_dvd_pow p hxr) (mem_zmultiples x)

/-- One strict inclusion occurs exactly on the maximal proper subgroup of the displacement. -/
private theorem strict_up_iff (kill : ∀ x : A, p ^ d • x = 0) {x z : A} {r : ℕ}
    (hz : addOrderOf z = p ^ (r + 1)) :
    C x < C (x + z) ↔ x ∈ C (p • z) := by
  have hp : p.Prime := Fact.out
  have hz0 : z ≠ 0 := by
    intro h
    have := Nat.one_lt_pow (n := r + 1) (by omega) hp.one_lt
    simp [h] at hz
    omega
  constructor
  · intro h
    have hz' : z ∈ C (x + z) := by
      simpa using (C (x + z)).sub_mem (mem_zmultiples (x + z)) (h.le (mem_zmultiples x))
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill (x + z)))
    cases i with
    | zero =>
      have hzero : x + z = 0 := by
        have hz' := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x + z) (n := 1)).mp
          (by simp [hi])
        simpa using hz'
      exact False.elim (hz0 (by simpa [hzero] using hz'))
    | succ i =>
      have hx' := (proper_eq_lower kill hi).mp h
      have hEq : C z = C (x + z) := by
        apply le_antisymm (zmultiples_le.mpr hz')
        by_contra hn
        have hz'' := (proper_eq_lower kill hi).mp
          (lt_of_le_not_ge (zmultiples_le.mpr hz') hn)
        have hmem : x + z ∈ C (p • (x + z)) := (C (p • (x + z))).add_mem hx' hz''
        exact (lt_irrefl (C (x + z))) ((proper_eq_lower kill hi).mpr hmem)
      exact (proper_eq_lower kill hz).mp (hEq.symm ▸ h)
  · intro hx
    have hx' := (proper_eq_lower kill hz).mpr hx
    have hs : C (x + z) ≤ C z :=
      zmultiples_le.mpr ((C z).add_mem (hx'.le (mem_zmultiples x)) (mem_zmultiples z))
    have hEq : C (x + z) = C z := by
      apply le_antisymm hs
      by_contra hn
      have hsum := (proper_eq_lower kill hz).mp (lt_of_le_not_ge hs hn)
      have hz' : z ∈ C (p • z) := by simpa using (C (p • z)).sub_mem hsum hx
      exact (lt_irrefl (C z)) ((proper_eq_lower kill hz).mpr hz')
    exact hEq.symm ▸ hx'

private theorem cyclicCard (x : A) : #{y ∈ (univ : Finset A) | y ∈ C x} = addOrderOf x := by
  rw [← Fintype.card_zmultiples]
  exact (Set.toFinset_ofPred (fun y => y ∈ C x)).symm ▸ Set.toFinset_card (C x : Set A)

/-- The upward and downward strict counts are equal, each p^(r−1). -/
private theorem strict_counts (kill : ∀ x : A, p ^ d • x = 0) {z : A} {r : ℕ}
    (hz : addOrderOf z = p ^ (r + 1)) :
    #{x ∈ (univ : Finset A) | C x < C (x + z)} = p ^ r ∧
    #{x ∈ (univ : Finset A) | C (x + z) < C x} = p ^ r := by
  have hup : #{x ∈ (univ : Finset A) | C x < C (x + z)} = p ^ r := by
    simp_rw [strict_up_iff kill hz]
    rw [cyclicCard]
    simpa using order_nsmul_prime_pow (j := 1) hz
  refine ⟨hup, ?_⟩
  rw [← hup]
  refine card_bij' (fun x _ => -(x + z)) (fun x _ => -(x + z)) ?_ ?_ ?_ ?_
  · intro x hx
    have he : -(x + z) + z = -x := by abel
    simpa only [mem_filter, mem_univ, true_and, he, zmultiples_neg] using hx
  · intro x hx
    have he : -(x + z) + z = -x := by abel
    simpa only [mem_filter, mem_univ, true_and, he, zmultiples_neg] using hx
  · intros; abel
  · intros; abel

end PrimaryGroup

section Coordinates

variable {p u v r h : ℕ} [Fact p.Prime]

theorem primary_killed (huv : u ≤ v) (x : Primary p u v) : p ^ v • x = 0 := by
  apply Prod.ext
  · exact (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((by simpa using addOrderOf_dvd_natCard x.1 : addOrderOf x.1 ∣ p ^ u).trans
        (pow_dvd_pow _ huv)))
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by simpa using addOrderOf_dvd_natCard x.2)

theorem cyclic_killed (x : ZMod (p ^ v)) : p ^ v • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (by simpa using addOrderOf_dvd_natCard x)

/-- The coordinate count is the cardinality of the kernel on the divisible subgroup. -/
private theorem card_cyclic_divisible_killed (d h r : ℕ) :
    #{x ∈ (univ : Finset (ZMod (p ^ d))) | x ∈ divisible p h (ZMod (p ^ d)) ∧ p ^ r • x = 0} =
      p ^ min r (d - h) := by
  let H := divisible p h (ZMod (p ^ d))
  let K := (nsmulAddMonoidHom (α := H) (p ^ r)).ker
  have hH : Nat.card H = p ^ (d - h) := by
    dsimp [H]
    rw [IsAddCyclic.card_nsmulAddMonoidHom_range, Nat.card_zmod,
      div_prime_powers _ _ _ (Fact.out : p.Prime).pos]
  have hK : Nat.card K = p ^ min r (d - h) := by
    dsimp [K]
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, hH, gcd_prime_powers]
    rw [min_comm]
  refine Eq.trans ?_ hK
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).2.1⟩,
        Subtype.ext (mem_filter.mp x.property).2.2⟩
      invFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_univ _, x.val.property,
        congrArg Subtype.val x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fact p.Prime] in
private theorem divisible_prod (x : Primary p u v) :
    x ∈ divisible p h (Primary p u v) ↔
    x.1 ∈ divisible p h (ZMod (p ^ u)) ∧ x.2 ∈ divisible p h (ZMod (p ^ v)) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

private theorem card_primary_divisible_killed :
    #{x ∈ (univ : Finset (Primary p u v)) | x ∈ divisible p h (Primary p u v) ∧ p ^ r • x = 0} =
      killedAtHeight p u v r h := by
  simp only [killedAtHeight, pow_add]
  rw [← card_cyclic_divisible_killed (p := p) u h r,
    ← card_cyclic_divisible_killed (p := p) v h r]
  rw [← card_product]
  apply congrArg Finset.card
  ext x
  simp only [mem_product, mem_filter, mem_univ, true_and, divisible_prod, Prod.ext_iff]
  tauto

theorem card_order_height (hr : 1 ≤ r) (huv : u ≤ v) :
    #{x ∈ (univ : Finset (Primary p u v)) |
      addOrderOf x = p ^ r ∧ x ∈ divisible p h (Primary p u v) ∧
        x ∉ divisible p (h + 1) (Primary p u v)} = multiplicity p u v r h := by
  have hp : p.Prime := Fact.out
  have horder (x : Primary p u v) :
      addOrderOf x = p ^ r ↔ p ^ r • x = 0 ∧ p ^ (r - 1) • x ≠ 0 := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primary_killed huv x))
    simp only [ne_eq, exponent_le hi, hi]
    constructor
    · intro he
      have := (Nat.pow_right_injective hp.one_lt) he
      omega
    · intro he
      have : i = r := by omega
      rw [this]
  let orderAt := fun j => (univ : Finset (Primary p u v)).filter
    (fun x => addOrderOf x = p ^ r ∧ x ∈ divisible p j (Primary p u v))
  have hcard (j : ℕ) : #(orderAt j) =
      killedAtHeight p u v r j - killedAtHeight p u v (r - 1) j := by
    rw [← card_primary_divisible_killed (p := p) (u := u) (v := v) (h := j) (r := r),
      ← card_primary_divisible_killed (p := p) (u := u) (v := v) (h := j) (r := r - 1)]
    rw [← card_sdiff_of_subset]
    · congr 1
      ext x
      simp only [orderAt, horder, mem_sdiff, mem_filter, mem_univ, true_and]
      tauto
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primary_killed huv x))
      exact (exponent_le hi).mpr (le_trans ((exponent_le hi).mp hx.2) (Nat.sub_le _ _))
  unfold multiplicity
  rw [← hcard h, ← hcard (h + 1), ← card_sdiff_of_subset]
  · congr 1
    ext x
    simp only [orderAt, mem_sdiff, mem_filter, mem_univ, true_and]
    tauto
  · intro x hx
    simp only [orderAt, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, divisible_antitone _ (Nat.le_succ h) hx.2⟩

theorem card_cyclic_order (hb : r ≤ v) :
    #{x ∈ (univ : Finset (ZMod (p ^ v))) | addOrderOf x = p ^ r} = cyclicMultiplicity p r := by
  rw [IsAddCyclic.card_addOrderOf_eq_totient (d := p ^ r) (by simpa using pow_dvd_pow p hb)]
  by_cases hr : r = 0
  · simp [hr, cyclicMultiplicity]
  · simp [Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.pos_of_ne_zero hr), hr, cyclicMultiplicity, mul_comm]

end Coordinates


private theorem primary_order_exists {p u v : ℕ} [Fact p.Prime] (huv : u ≤ v)
    (x : Primary p u v) : ∃ r ≤ v, addOrderOf x = p ^ r :=
  (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primary_killed huv x))

section PrimaryWeight

variable {p u v : ℕ} [Fact p.Prime]
local notation "C" => zmultiples

private theorem card_generators {z : Primary p u v} {r : ℕ} (hr : 0 < r)
    (hz : addOrderOf z = p ^ r) :
    #{y ∈ (univ : Finset (Primary p u v)) | C y = C z} = (p - 1) * p ^ (r - 1) := by
  let F := (univ : Finset (Primary p u v)).filter (fun y => C y = C z)
  let J := (univ : Finset (C z)).filter (fun y => addOrderOf y = p ^ r)
  have hF : F.card = J.card := by
    refine card_bij' (fun y hy => ⟨y, (mem_filter.mp hy).2 ▸ mem_zmultiples y⟩)
      (fun y _ => y.val) ?_ ?_ ?_ ?_
    · intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [← AddSubgroup.addOrderOf_coe, ← Nat.card_zmultiples]
      exact (congrArg (fun H : AddSubgroup (Primary p u v) => Nat.card H)
        (mem_filter.mp hy).2).trans (by rw [Nat.card_zmultiples, hz])
    · intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _, le_antisymm (zmultiples_le.mpr y.property) ?_⟩
      apply subgroup_le_of_order_le (mem_zmultiples z) y.property
      rw [AddSubgroup.addOrderOf_coe, hz, (mem_filter.mp hy).2]
    · intros; rfl
    · intros; rfl
  rw [show #{y ∈ (univ : Finset (Primary p u v)) | C y = C z} = F.card from rfl, hF]
  unfold J
  rw [IsAddCyclic.card_addOrderOf_eq_totient (by rw [Fintype.card_zmultiples, hz]),
    Nat.totient_prime_pow (Fact.out : p.Prime) hr, mul_comm]

private theorem card_smul_fiber {y : Primary p u v} {j : ℕ}
    (hy : y ∈ divisible p j (Primary p u v)) :
    #{x ∈ (univ : Finset (Primary p u v)) | p ^ j • x = y} =
      p ^ (min j u + min j v) := by
  obtain ⟨z, rfl⟩ := hy
  let f := nsmulAddMonoidHom (α := Primary p u v) (p ^ j)
  let F := (univ : Finset (Primary p u v)).filter (fun x => p ^ j • x = f z)
  have e : (↑F : Set (Primary p u v)) = f ⁻¹' {f z} := by
    ext x
    simp [F, f]
  calc
    F.card = Nat.card F := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card f.ker := by
      have hEquiv : F ≃ f ⁻¹' {f z} := by
        change (↑F : Set (Primary p u v)) ≃ f ⁻¹' {f z}
        rw [e]
      exact Nat.card_congr (hEquiv.trans (f.fiberEquivKer z))
    _ = p ^ (min j u + min j v) := by
      change Nat.card f.ker = killedAtHeight p u v j 0
      rw [← card_primary_divisible_killed (p := p) (u := u) (v := v) (r := j) (h := 0)]
      have e' : (↑((univ : Finset (Primary p u v)).filter
          (fun x => x ∈ divisible p 0 (Primary p u v) ∧ p ^ j • x = 0)) :
          Set (Primary p u v)) = f.ker := by
        ext x
        simp [f]
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      congr 1
      exact congrArg (fun S : Set (Primary p u v) => ↥S) e'.symm

omit [Fact p.Prime] in
private theorem range_generator_iff {y z : Primary p u v} {j : ℕ}
    (he : C y = C z) :
    y ∈ divisible p j (Primary p u v) ↔ z ∈ divisible p j (Primary p u v) := by
  rw [← zmultiples_le, he, zmultiples_le]

private theorem upper_fiber {x z : Primary p u v} {r i j : ℕ}
    (hx : addOrderOf x = p ^ i) (hz : addOrderOf z = p ^ r)
    (hr : 0 < r) (hj : 0 < j) :
    C (p ^ j • x) = C z ↔ C z < C x ∧ i - r = j := by
  have hp : p.Prime := Fact.out
  have hl : C (p ^ j • x) ≤ C x :=
    zmultiples_le.mpr ((C x).nsmul_mem (mem_zmultiples x) _)
  have ho : addOrderOf (p ^ j • x) = p ^ (i - j) := order_nsmul_prime_pow hx
  constructor
  · intro he
    have hc := congrArg (fun H : AddSubgroup (Primary p u v) => Nat.card H) he
    simp only [Nat.card_zmultiples, hz, ho] at hc
    have hir := Nat.pow_right_injective hp.one_lt hc
    refine ⟨lt_of_le_of_ne (he ▸ hl) ?_, by omega⟩
    intro h
    have hs := congrArg (fun H : AddSubgroup (Primary p u v) => Nat.card H) h
    simp only [Nat.card_zmultiples, hz, hx] at hs
    have := Nat.pow_right_injective hp.one_lt hs
    omega
  · rintro ⟨hlt, hj'⟩
    have hri : i - j = r := by omega
    have ho' : addOrderOf (p ^ j • x) = addOrderOf z := by rw [ho, hri, hz]
    have h₁ := hl (mem_zmultiples (p ^ j • x))
    have h₂ := hlt.le (mem_zmultiples z)
    exact le_antisymm (subgroup_le_of_order_le h₁ h₂ (dvd_of_eq ho'))
      (subgroup_le_of_order_le h₂ h₁ (dvd_of_eq ho'.symm))

/-- The sum over proper cyclic overgroups counts all remaining adjacent vertices. -/
private theorem weight_primary {z : Primary p u v} {r h : ℕ} (huv : u ≤ v) (hr : 0 < r)
    (hz : addOrderOf z = p ^ r) (hh : z ∈ divisible p h (Primary p u v))
    (hh' : z ∉ divisible p (h + 1) (Primary p u v)) :
    weight z = primaryWeight p u v r h := by
  have hp : p.Prime := Fact.out
  let above := (univ : Finset (Primary p u v)).filter (fun x => C z < C x)
  let below := (univ : Finset (Primary p u v)).filter (fun x => x ∈ C z)
  let exponent := fun x : Primary p u v => (primary_order_exists huv x).choose
  have horder (x : Primary p u v) : addOrderOf x = p ^ exponent x :=
    (primary_order_exists huv x).choose_spec.2
  have hcard : weight z = below.card + above.card := by
    rw [← card_union_of_disjoint]
    · apply congrArg Finset.card
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union, above, below]
      rw [comparable_displacement (primary_killed huv), ← zmultiples_le]
      exact ⟨fun h => h.elim Or.inl (fun h => (lt_or_eq_of_le h).elim Or.inr
        (fun h => Or.inl h.ge)), fun h => h.elim Or.inl (fun h => Or.inr h.le)⟩
    · rw [disjoint_left]
      intro x hx hx'
      exact (mem_filter.mp hx').2.not_ge (zmultiples_le.mpr (mem_filter.mp hx).2)
  have hrng : Set.MapsTo (fun x => exponent x - r) (above : Set (Primary p u v))
      (Icc 1 h : Set ℕ) := by
    intro x hx
    have hlt := (mem_filter.mp hx).2
    have hi : r < exponent x := by
      have hd := addOrderOf_dvd_of_mem_zmultiples (hlt.le (mem_zmultiples z))
      rw [hz, horder x, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd
      rcases lt_or_eq_of_le hd with hl | he
      · exact hl
      · exact False.elim (hlt.not_ge (subgroup_le_of_order_le (mem_zmultiples x)
          (hlt.le (mem_zmultiples z)) (by rw [hz, horder x, he])))
    let j := exponent x - r
    have hj : 0 < j := Nat.sub_pos_of_lt hi
    have he := (upper_fiber (horder x) hz hr hj).mpr ⟨hlt, rfl⟩
    have hy := (range_generator_iff he).mp ⟨x, rfl⟩
    exact mem_Icc.mpr ⟨hj, le_of_not_gt (fun hn => hh'
      (divisible_antitone p (Nat.succ_le_iff.mpr hn) hy))⟩
  rw [hcard, show below.card = p ^ r from (cyclicCard z).trans hz,
    card_eq_sum_card_fiberwise hrng, primaryWeight]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_Icc.mp hj
  let G := (univ : Finset (Primary p u v)).filter (fun y => C y = C z)
  let F := (univ : Finset (Primary p u v)).filter (fun x => C (p ^ j • x) = C z)
  have hF : (above.filter (fun x => exponent x - r = j)) = F := by
    ext x
    simp only [above, F, mem_filter, mem_univ, true_and, upper_fiber (horder x) hz hr hj'.1]
  rw [hF, card_eq_sum_card_fiberwise (f := fun x : Primary p u v => p ^ j • x) (t := G)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)]
  have hsum (y : Primary p u v) (hy : y ∈ G) :
      (F.filter (fun x => p ^ j • x = y)).card = p ^ (min j u + min j v) := by
    have he := (mem_filter.mp hy).2
    have hhj := divisible_antitone p hj'.2 hh
    rw [← card_smul_fiber ((range_generator_iff he).mpr hhj)]
    apply congrArg Finset.card
    ext x
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ he, h⟩⟩
  rw [sum_congr rfl hsum, sum_const, smul_eq_mul, card_generators hr hz]

end PrimaryWeight

section ProductWeight

local notation "C" => zmultiples

private theorem cyclic_prod_of_coprime {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {x : A} {y : B} (h : (addOrderOf x).Coprime (addOrderOf y)) :
    C (x, y) = (C x).prod (C y) := by
  apply AddSubgroup.eq_of_le_of_card_ge
  · exact zmultiples_le.mpr ⟨mem_zmultiples x, mem_zmultiples y⟩
  · rw [Nat.card_congr ((C x).prodEquiv (C y)).toEquiv, Nat.card_prod, Nat.card_zmultiples,
      Nat.card_zmultiples, Nat.card_zmultiples, Prod.addOrderOf_mk, h.lcm_eq_mul]

private theorem prod_le_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {H H' : AddSubgroup A} {K K' : AddSubgroup B} :
    H.prod K ≤ H'.prod K' ↔ H ≤ H' ∧ K ≤ K' := by
  constructor
  · intro h
    exact ⟨fun x hx => (h (show (x, 0) ∈ H.prod K from ⟨hx, K.zero_mem⟩)).1,
      fun y hy => (h (show (0, y) ∈ H.prod K from ⟨H.zero_mem, hy⟩)).2⟩
  · rintro ⟨hH, hK⟩ x hx
    exact ⟨hH hx.1, hK hx.2⟩

private theorem card_filter_product {A B : Type*} [Fintype A] [Fintype B]
    (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q] :
    #{x ∈ (univ : Finset (A × B)) | P x.1 ∧ Q x.2} =
      #{x ∈ (univ : Finset A) | P x} * #{y ∈ (univ : Finset B) | Q y} := by
  rw [← card_product]
  apply congrArg Finset.card
  ext x
  simp

private theorem opposite_filter_count {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (z : A) (y : B)
    (split : ∀ x : A × B, C x = (C x.1).prod (C x.2)) :
    weight (z, y) = weight z * weight y -
      (#{x ∈ (univ : Finset A) | C x < C (x + z)} *
        #{w ∈ (univ : Finset B) | C (w + y) < C w} +
       #{x ∈ (univ : Finset A) | C (x + z) < C x} *
        #{w ∈ (univ : Finset B) | C w < C (w + y)}) := by
  let U := (univ : Finset (A × B)).filter (fun x =>
    C x.1 < C (x.1 + z) ∧ C (x.2 + y) < C x.2)
  let D := (univ : Finset (A × B)).filter (fun x =>
    C (x.1 + z) < C x.1 ∧ C x.2 < C (x.2 + y))
  let T := (univ : Finset (A × B)).filter (fun x =>
    (C x.1 ≤ C (x.1 + z) ∨ C (x.1 + z) ≤ C x.1) ∧
    (C x.2 ≤ C (x.2 + y) ∨ C (x.2 + y) ≤ C x.2))
  have hdis : Disjoint U D := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_filter.mp hx).2.1.not_ge (mem_filter.mp hx').2.1.le
  have hsub : U ∪ D ⊆ T := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hx | hx
    · exact ⟨Or.inl (mem_filter.mp hx).2.1.le, Or.inr (mem_filter.mp hx).2.2.le⟩
    · exact ⟨Or.inr (mem_filter.mp hx).2.1.le, Or.inl (mem_filter.mp hx).2.2.le⟩
  have he : ((univ : Finset (A × B)).filter (fun x =>
      C x ≤ C (x + (z, y)) ∨ C (x + (z, y)) ≤ C x)) = T \ (U ∪ D) := by
    ext x
    simp only [U, D, T, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, split x,
      split (x + (z, y)), Prod.fst_add, Prod.snd_add, prod_le_iff, lt_iff_le_not_ge]
    tauto
  unfold weight
  rw [he, card_sdiff_of_subset hsub, card_union_of_disjoint hdis]
  dsimp only [T, U, D]
  rw [card_filter_product (fun x : A => C x ≤ C (x + z) ∨ C (x + z) ≤ C x)
        (fun w : B => C w ≤ C (w + y) ∨ C (w + y) ≤ C w),
      card_filter_product (fun x : A => C x < C (x + z)) (fun w : B => C (w + y) < C w),
      card_filter_product (fun x : A => C (x + z) < C x) (fun w : B => C w < C (w + y))]

section GroupWeight

variable {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem split_for_group (hpq : p ≠ q) (huv : u ≤ v) (x : Group p q u v a) :
    C x = (C x.1).prod (C x.2) := by
  exact cyclic_prod_of_coprime
    ((Nat.coprime_pow_primes v a (Fact.out : p.Prime) (Fact.out : q.Prime) hpq).coprime_dvd_left
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primary_killed huv x.1)) |>.coprime_dvd_right
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed x.2)))

private theorem weight_cyclic (y : ZMod (q ^ a)) : weight y = q ^ a := by
  have hcmp (x : ZMod (q ^ a)) :
      C x ≤ C (x + y) ∨ C (x + y) ≤ C x := by
    have hq : q.Prime := Fact.out
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hq).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed x))
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hq).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed (x + y)))
    simp only [IsAddCyclic.addSubgroup_le_iff_card_dvd, Nat.card_zmultiples, hr, hs,
      Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    exact le_total r s
  unfold weight
  rw [filter_true_of_mem (fun x _ => hcmp x), card_univ, ZMod.card]

private theorem strict_cyclic {y : ZMod (q ^ a)} {b : ℕ} (hy : addOrderOf y = q ^ b) :
    #{x ∈ (univ : Finset (ZMod (q ^ a))) | C x < C (x + y)} = cyclicStrict q b ∧
    #{x ∈ (univ : Finset (ZMod (q ^ a))) | C (x + y) < C x} = cyclicStrict q b := by
  cases b with
  | zero =>
    have hy0 : y = 0 := by
      have := (addOrderOf_dvd_iff_nsmul_eq_zero (x := y) (n := 1)).mp (by simp [hy])
      simpa using this
    simp [hy0, cyclicStrict]
  | succ b =>
    simpa [cyclicStrict] using strict_counts (p := q) cyclic_killed hy

/-- Pure cyclic-factor displacements are adjacent at every vertex. -/
theorem weight_pure_cyclic (hpq : p ≠ q) (huv : u ≤ v) (y : ZMod (q ^ a)) :
    weight ((0, y) : Group p q u v a) = groupSize p q u v a := by
  rw [opposite_filter_count _ _ (split_for_group hpq huv), weight_cyclic]
  simp [weight, Fintype.card_prod, ZMod.card, pow_add]

/-- The ordinary power-graph weight for an exact order and height layer. -/
theorem weight_layer (hpq : p ≠ q) (huv : u ≤ v) {r h b : ℕ} {z : Primary p u v}
    {y : ZMod (q ^ a)} (hr : 0 < r) (hz : addOrderOf z = p ^ r)
    (hh : z ∈ divisible p h (Primary p u v)) (hh' : z ∉ divisible p (h + 1) (Primary p u v))
    (hy : addOrderOf y = q ^ b) :
    weight (z, y) = layerWeight p q u v a r h b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hstrict := strict_counts (primary_killed huv) hz
  have hstrict' := strict_cyclic hy
  rw [opposite_filter_count _ _ (split_for_group hpq huv), weight_primary huv hr hz hh hh',
    weight_cyclic, hstrict.1, hstrict.2, hstrict'.1, hstrict'.2, layerWeight]
  rw [Nat.mul_comm (q ^ a), two_mul, Nat.add_mul, Nat.succ_sub_one]

end GroupWeight

end ProductWeight

end D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
