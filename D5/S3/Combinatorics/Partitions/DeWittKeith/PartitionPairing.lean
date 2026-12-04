/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-size partitions, Ferrers conjugation, and factor-pair fixed points. -/

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-!
# Two-size partitions and rank parity

Tuple conventions and ranks follow DeWitt–Keith, arXiv:2507.13566v1, §§2 and 5.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

@[ext]
structure Partition where
  a : ℕ
  b : ℕ
  m : ℕ
  k : ℕ
  size_lt : b < a
  b_pos : 0 < b
  m_pos : 0 < m
  k_pos : 0 < k
  deriving DecidableEq

namespace Partition

def weight (x : Partition) : ℕ := x.a * x.m + x.b * x.k

def dyson (x : Partition) : ℤ := (x.a : ℤ) - x.m - x.k

def rankTwo (x : Partition) : ℤ := (x.a : ℤ) + x.b - 2 * x.m - x.k

def conjugate (x : Partition) : Partition where
  a := x.m + x.k
  b := x.m
  m := x.b
  k := x.a - x.b
  size_lt := Nat.lt_add_of_pos_right x.k_pos
  b_pos := x.m_pos
  m_pos := x.b_pos
  k_pos := Nat.sub_pos_of_lt x.size_lt

@[simp] theorem weight_conjugate (x : Partition) : x.conjugate.weight = x.weight := by
  simp only [conjugate, weight]
  calc
    (x.m + x.k) * x.b + x.m * (x.a - x.b) =
        x.m * x.b + x.m * (x.a - x.b) + x.b * x.k := by ring
    _ = x.a * x.m + x.b * x.k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le x.size_lt.le, Nat.mul_comm x.m x.a]

theorem conjugate_involutive : Function.Involutive conjugate := by
  intro x
  ext <;> simp [conjugate, Nat.add_sub_of_le x.size_lt.le]

@[simp] theorem dyson_conjugate (x : Partition) : x.conjugate.dyson = -x.dyson := by
  simp only [dyson, conjugate, Nat.cast_add, Nat.cast_sub x.size_lt.le]
  ring

@[simp] theorem rankTwo_conjugate (x : Partition) : x.conjugate.rankTwo = -x.rankTwo := by
  simp only [rankTwo, conjugate, Nat.cast_add, Nat.cast_sub x.size_lt.le]
  ring

theorem conjugate_rank_parity (x : Partition) :
    x.conjugate.dyson % 2 = x.dyson % 2 ∧ x.conjugate.rankTwo % 2 = x.rankTwo % 2 := by
  rw [dyson_conjugate, rankTwo_conjugate]
  constructor <;> omega

/-- The two sorted size–multiplicity pairs after transposing their coordinates. -/
def reorder (x : Partition) (h : x.m ≠ x.k) : Partition :=
  if hkm : x.k < x.m then
    ⟨x.m, x.k, x.a, x.b, hkm, x.k_pos, x.b_pos.trans x.size_lt, x.b_pos⟩
  else
    ⟨x.k, x.m, x.b, x.a, by omega, x.m_pos, x.b_pos, x.b_pos.trans x.size_lt⟩

@[simp] theorem weight_reorder (x : Partition) (h : x.m ≠ x.k) :
    (x.reorder h).weight = x.weight := by
  simp only [reorder]
  split <;> simp only [weight] <;> ring

theorem reorder_distinct (x : Partition) (h : x.m ≠ x.k) :
    (x.reorder h).m ≠ (x.reorder h).k := by
  simp only [reorder]
  split
  · exact x.size_lt.ne'
  · exact x.size_lt.ne

theorem reorder_reorder (x : Partition) (h : x.m ≠ x.k) :
    (x.reorder h).reorder (x.reorder_distinct h) = x := by
  by_cases hkm : x.k < x.m
  · ext <;> simp [reorder, hkm, x.size_lt]
  · ext <;> simp [reorder, hkm, x.size_lt.not_gt]

def AllOdd (x : Partition) : Prop :=
  x.a % 2 = 1 ∧ x.b % 2 = 1 ∧ x.m % 2 = 1 ∧ x.k % 2 = 1

theorem allOdd_reorder (x : Partition) (h : x.m ≠ x.k) (ho : x.AllOdd) :
    (x.reorder h).AllOdd := by
  obtain ⟨ha, hb, hm, hk⟩ := ho
  simp [reorder, AllOdd]
  split <;> simp [ha, hb, hm, hk]



theorem reorder_eq_self_iff (x : Partition) (h : x.m ≠ x.k) :
    x.reorder h = x ↔ (x.m = x.a ∧ x.k = x.b) ∨ (x.m = x.b ∧ x.k = x.a) := by
  constructor
  · intro he
    have ha := congrArg Partition.a he
    have hb := congrArg Partition.b he
    by_cases hkm : x.k < x.m
    · exact Or.inl ⟨by simpa [reorder, hkm] using ha, by simpa [reorder, hkm] using hb⟩
    · exact Or.inr ⟨by simpa [reorder, hkm] using hb, by simpa [reorder, hkm] using ha⟩
  · rintro (⟨hm, hk⟩ | ⟨hm, hk⟩)
    · ext <;> simp [reorder, hm, hk, x.size_lt]
    · ext <;> simp [reorder, hm, hk, x.size_lt.not_gt]

/-- Letters record the residues of `a,m,b,k`, in the order of the paper. -/
def parityClass (x : Partition) : ℕ × ℕ × ℕ × ℕ :=
  (x.a % 2, x.m % 2, x.b % 2, x.k % 2)

theorem even_rank_classes (x : Partition) (hw : x.weight % 4 = 2) :
    (x.rankTwo % 2 = 0 ↔
      x.parityClass = (0, 1, 0, 0) ∨
      x.parityClass = (1, 0, 1, 0) ∨
      x.parityClass = (1, 0, 0, 1)) ∧
    (x.dyson % 2 = 0 ↔
      x.parityClass = (0, 0, 1, 0) ∨
      x.parityClass = (0, 1, 0, 1) ∨
      x.parityClass = (1, 0, 0, 1)) := by
  have hw' : x.weight % 2 = 0 := by omega
  have hD : x.dyson % 2 = 0 ↔ (x.a % 2 - (x.m % 2 : ℤ) - (x.k % 2 : ℤ)) % 2 = 0 := by
    unfold dyson
    omega
  have hR : x.rankTwo % 2 = 0 ↔ (x.a % 2 + (x.b % 2 : ℤ) - (x.k % 2 : ℤ)) % 2 = 0 := by
    unfold rankTwo
    omega
  have h2 (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hEE (u v : ℕ) (hu : u % 2 = 0) (hv : v % 2 = 0) : (u * v) % 4 = 0 := by
    obtain ⟨du, hdu⟩ := Nat.dvd_of_mod_eq_zero hu
    obtain ⟨dv, hdv⟩ := Nat.dvd_of_mod_eq_zero hv
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨du * dv, ?_⟩
    rw [hdu, hdv]
    ring
  have hmod : ((x.a % 2 * (x.m % 2)) % 2 + (x.b % 2 * (x.k % 2)) % 2) % 2 = 0 := by
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    exact hw'
  rw [hR, hD]
  unfold parityClass
  rcases h2 x.a with ha | ha <;> rcases h2 x.m with hm | hm <;>
    rcases h2 x.b with hb | hb <;> rcases h2 x.k with hk | hk <;>
    simp [ha, hm, hb, hk] at hmod ⊢
  all_goals
    first
    | omega
    | unfold weight at hw
      rw [Nat.add_mod, hEE _ _ ha hm, hEE _ _ hb hk] at hw
      contradiction

end Partition

def AtWeight (N : ℕ) := {x : Partition // x.weight = N}

noncomputable instance (N : ℕ) : Fintype (AtWeight N) := by
  let encode (x : AtWeight N) : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) := by
    obtain ⟨x, hw⟩ := x
    unfold Partition.weight at hw
    have ha := Nat.le_mul_of_pos_right x.a x.m_pos
    have hb := Nat.le_mul_of_pos_right x.b x.k_pos
    have hm := Nat.le_mul_of_pos_left x.m (x.b_pos.trans x.size_lt)
    have hk := Nat.le_mul_of_pos_left x.k x.b_pos
    exact (⟨x.a, by omega⟩, ⟨x.b, by omega⟩, ⟨x.m, by omega⟩, ⟨x.k, by omega⟩)
  apply Fintype.ofInjective encode
  intro x y h
  apply Subtype.ext
  exact Partition.ext
    (congrArg (fun t => t.1.val) h)
    (congrArg (fun t => t.2.1.val) h)
    (congrArg (fun t => t.2.2.1.val) h)
    (congrArg (fun t => t.2.2.2.val) h)

/-- The class reached by conjugating the size-doubling image in the parity proof. -/
def SwapDomain (N : ℕ) :=
  {x : AtWeight N // x.val.AllOdd ∧ x.val.m ≠ x.val.k ∧ (x.val.m + x.val.k) % 4 = 2}

/-- The EOOE class with the first product 2 modulo 4, excluding equal sizes after halving. -/
def DoublingTarget (N : ℕ) :=
  {x : AtWeight N // x.val.parityClass = (0, 1, 1, 0) ∧
    (x.val.a * x.val.m) % 4 = 2 ∧ x.val.a ≠ 2 * x.val.b}

private theorem mul_mod_four_eq_two_iff_of_odd {u v : ℕ} (hv : v % 2 = 1) :
    (u * v) % 4 = 2 ↔ u % 4 = 2 := by
  have hv' : v % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rw [Nat.mul_mod u v 4]
  rcases hv4 with hv4 | hv4 <;> rw [hv4] <;> omega

/-- Conjugation identifies the size-doubling target with the all-odd swap domain. -/
def doublingTargetEquivSwapDomain (N : ℕ) : DoublingTarget N ≃ SwapDomain N := by
  refine
    { toFun := fun x => ?_
      invFun := fun x => ?_
      left_inv := fun x => ?_
      right_inv := fun x => ?_ }
  · obtain ⟨⟨x, hw⟩, hp, hprod, hne⟩ := x
    have hp' : x.a % 2 = 0 ∧ x.m % 2 = 1 ∧ x.b % 2 = 1 ∧ x.k % 2 = 0 := by
      simpa only [Partition.parityClass, Prod.mk.injEq] using hp
    obtain ⟨ha, hm, hb, hk⟩ := hp'
    have hlt := x.size_lt
    change (x.a * x.m) % 4 = 2 at hprod
    change x.a ≠ 2 * x.b at hne
    have hsum := (mul_mod_four_eq_two_iff_of_odd hm).mp hprod
    refine ⟨⟨x.conjugate, x.weight_conjugate.trans hw⟩, ?_, ?_, ?_⟩
    · change (x.m + x.k) % 2 = 1 ∧ x.m % 2 = 1 ∧ x.b % 2 = 1 ∧ (x.a - x.b) % 2 = 1
      constructor
      · omega
      refine ⟨hm, hb, ?_⟩
      omega
    · change x.b ≠ x.a - x.b
      omega
    · change (x.b + (x.a - x.b)) % 4 = 2
      rwa [Nat.add_sub_of_le hlt.le]
  · obtain ⟨⟨x, hw⟩, ⟨ha, hb, hm, hk⟩, hne, hsum⟩ := x
    have hlt := x.size_lt
    change x.a % 2 = 1 at ha
    change x.b % 2 = 1 at hb
    change x.m % 2 = 1 at hm
    change x.k % 2 = 1 at hk
    change x.m ≠ x.k at hne
    change (x.m + x.k) % 4 = 2 at hsum
    refine ⟨⟨x.conjugate, x.weight_conjugate.trans hw⟩, ?_, ?_, ?_⟩
    · change ((x.m + x.k) % 2, x.b % 2, x.m % 2, (x.a - x.b) % 2) = (0, 1, 1, 0)
      simp only [Prod.mk.injEq, hm, hb, true_and]
      omega
    · exact (mul_mod_four_eq_two_iff_of_odd hb).mpr hsum
    · change x.m + x.k ≠ 2 * x.m
      omega
  · apply Subtype.ext
    apply Subtype.ext
    exact Partition.conjugate_involutive x.val.val
  · apply Subtype.ext
    apply Subtype.ext
    exact Partition.conjugate_involutive x.val.val

def NoTwoSquares (N : ℕ) : Prop := ∀ s t : ℕ, s ^ 2 + t ^ 2 ≠ N

private theorem sum_mod_four_eq_two_of_mul_add {a b m k : ℕ}
    (hm : m % 2 = 1) (hk : k % 2 = 1) (hs : (m + k) % 4 = 2)
    (hw : (a * m + b * k) % 4 = 2) : (a + b) % 4 = 2 := by
  rw [Nat.add_mod m k 4] at hs
  rw [Nat.add_mod (a * m) (b * k) 4, Nat.mul_mod a m 4, Nat.mul_mod b k 4] at hw
  rw [Nat.add_mod a b 4]
  have hm' : m % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hk' : k % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  have hm4 := Nat.mod_lt m (by decide : 0 < 4)
  have hk4 := Nat.mod_lt k (by decide : 0 < 4)
  have hcases : (m % 4 = 1 ∧ k % 4 = 1) ∨ (m % 4 = 3 ∧ k % 4 = 3) := by omega
  rcases hcases with ⟨hm1, hk1⟩ | ⟨hm3, hk3⟩
  · simp only [hm1, hk1, mul_one, Nat.mod_mod] at hw
    exact hw
  · rw [hm3, hk3] at hw
    omega

namespace SwapDomain

def reorder {N : ℕ} (hN : N % 4 = 2) (x : SwapDomain N) : SwapDomain N := by
  obtain ⟨⟨x, hw⟩, hOdd, hne, hs⟩ := x
  refine ⟨⟨x.reorder hne, (x.weight_reorder hne).trans hw⟩,
    x.allOdd_reorder hne hOdd, x.reorder_distinct hne, ?_⟩
  have hab := sum_mod_four_eq_two_of_mul_add hOdd.2.2.1 hOdd.2.2.2 hs
    (show x.weight % 4 = 2 by rw [hw]; exact hN)
  change (((x.reorder hne).m + (x.reorder hne).k) % 4 = 2)
  simp only [Partition.reorder]
  split
  · exact hab
  · simpa [Nat.add_comm] using hab

theorem reorder_involutive {N : ℕ} (hN : N % 4 = 2) :
    Function.Involutive (reorder hN) := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact x.val.val.reorder_reorder x.property.2.1

end SwapDomain

/-- A positive, unordered factor pair in its unique decreasing order. -/
abbrev FactorPair (M : ℕ) :=
  ↥(M.divisorsAntidiagonal.filter fun p : ℕ × ℕ => p.2 < p.1)

private theorem odd_factors {a b M : ℕ} (hab : a * b = M) (hM : M % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have hprod : (a % 2 * (b % 2)) % 2 = 1 := by
    rw [← Nat.mul_mod, hab, hM]
  have ha : a % 2 = 1 := by
    by_contra h
    have hz : a % 2 = 0 := by omega
    simp [hz] at hprod
  exact ⟨ha, by simpa [ha] using hprod⟩

private theorem odd_factor_sum_iff {a b M : ℕ} (hab : a * b = M) (hM : M % 2 = 1) :
    (a + b) % 4 = 2 ↔ M % 4 = 1 := by
  obtain ⟨ha, hb⟩ := odd_factors hab hM
  have ha' : a % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hb' : b % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rw [← hab, Nat.add_mod a b 4, Nat.mul_mod a b 4]
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;> simp [ha4, hb4]

theorem two_mul_card_factorPair (M : ℕ) (hM : ∀ t : ℕ, t ^ 2 ≠ M) :
    2 * Fintype.card (FactorPair M) = M.divisors.card := by
  let s := M.divisorsAntidiagonal
  let decreasing := s.filter fun p => p.2 < p.1
  let increasing := s.filter fun p => p.1 < p.2
  let swap := (Equiv.prodComm ℕ ℕ).toEmbedding
  have hswap : decreasing.map swap = increasing := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨hq, hlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hq, hlt⟩
    · intro hp
      obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_map.mpr
        ⟨p.swap, Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hp, hlt⟩,
          Prod.swap_swap p⟩
  have hcompl : (s.filter fun p : ℕ × ℕ => ¬ p.2 < p.1) = increasing := by
    ext p
    simp only [increasing, Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hne : p.1 ≠ p.2 := by
      intro he
      apply hM p.1
      simpa [← he, pow_two] using (Nat.mem_divisorsAntidiagonal.mp hp).1
    omega
  have hpart := Finset.card_filter_add_card_filter_not (s := s) (fun p => p.2 < p.1)
  rw [hcompl, ← hswap, Finset.card_map] at hpart
  have hcard : s.card = M.divisors.card := by
    dsimp [s]
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [Fintype.card_coe, ← hcard, ← hpart]
  change 2 * decreasing.card = decreasing.card + decreasing.card
  omega

namespace SwapDomain

noncomputable instance (N : ℕ) : Fintype (SwapDomain N) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

private theorem fixed_iff_crossed {N : ℕ} (hN : N % 4 = 2) (hsq : NoTwoSquares N)
    (x : SwapDomain N) :
    reorder hN x = x ↔ x.val.val.m = x.val.val.b ∧ x.val.val.k = x.val.val.a := by
  let p := x.val.val
  change _ ↔ p.m = p.b ∧ p.k = p.a
  constructor
  · intro he
    have he' : p.reorder x.property.2.1 = p :=
      congrArg (fun t : SwapDomain N => t.val.val) he
    rcases (p.reorder_eq_self_iff x.property.2.1).mp he' with ⟨hm, hk⟩ | crossed
    · exfalso
      apply hsq p.a p.b
      calc
        p.a ^ 2 + p.b ^ 2 = p.weight := by simp [Partition.weight, hm, hk, pow_two]
        _ = N := x.val.property
    · exact crossed
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    exact (p.reorder_eq_self_iff x.property.2.1).mpr (Or.inr h)

/-- A fixed point at weight `2*M` records a factor pair and forces `M % 4 = 1`. -/
def fixedPointsEquivFactorPairs {M : ℕ} (hM : M % 2 = 1) (hsq : NoTwoSquares (2 * M)) :
    Function.fixedPoints (reorder (N := 2 * M) (by omega)) ≃
      {_p : FactorPair M // M % 4 = 1} := by
  have hN : (2 * M) % 4 = 2 := by omega
  refine
    { toFun := fun x => ?_
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let t := x.val.val.val
    have ⟨hm, hk⟩ := (fixed_iff_crossed hN hsq x.val).mp x.property
    change t.m = t.b at hm
    change t.k = t.a at hk
    have hw : t.a * t.b = M := by
      have h := x.val.val.property
      change t.a * t.m + t.b * t.k = 2 * M at h
      rw [hm, hk, mul_comm t.b t.a] at h
      omega
    have hsum : (t.a + t.b) % 4 = 2 := by
      have h := x.val.property.2.2
      change (t.m + t.k) % 4 = 2 at h
      simpa [hm, hk, Nat.add_comm] using h
    exact ⟨⟨(t.a, t.b), Finset.mem_filter.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hw, by omega⟩, t.size_lt⟩⟩,
      (odd_factor_sum_iff hw hM).mp hsum⟩
  · let a := p.val.val.1
    let b := p.val.val.2
    have hmem := Finset.mem_filter.mp p.val.property
    have hba : b < a := hmem.2
    have hw : a * b = M := (Nat.mem_divisorsAntidiagonal.mp hmem.1).1
    have hb : 0 < b := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hmem.1)
    have ha : 0 < a := hb.trans hba
    obtain ⟨hao, hbo⟩ := odd_factors hw hM
    let t : Partition := ⟨a, b, b, a, hba, hb, hb, ha⟩
    have htw : t.weight = 2 * M := by
      change a * b + b * a = 2 * M
      rw [mul_comm b a, hw]
      omega
    let x : SwapDomain (2 * M) :=
      ⟨⟨t, htw⟩, ⟨hao, hbo, hbo, hao⟩, hba.ne,
        by simpa [t, Nat.add_comm] using (odd_factor_sum_iff hw hM).mpr p.property⟩
    exact ⟨x, (fixed_iff_crossed hN hsq x).mpr ⟨rfl, rfl⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have h := (fixed_iff_crossed hN hsq x.val).mp x.property
    exact Partition.ext rfl rfl h.1.symm h.2.symm
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem card_mod_two_eq_factorPairs {M : ℕ} (hM : M % 2 = 1)
    (hsq : NoTwoSquares (2 * M)) :
    Fintype.card (SwapDomain (2 * M)) % 2 =
      (if M % 4 = 1 then Fintype.card (FactorPair M) else 0) % 2 := by
  classical
  have hN : (2 * M) % 4 = 2 := by omega
  let f : Function.End (SwapDomain (2 * M)) := reorder hN
  have hf : f ^ (2 ^ 1 : ℕ) = 1 := by
    funext x
    exact reorder_involutive hN x
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  change _ % 2 = _ % 2 at h
  rw [h, Fintype.card_congr (fixedPointsEquivFactorPairs hM hsq)]
  by_cases hm : M % 4 = 1
  · rw [ite_eq_left hm, Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => hm)]
  · have : IsEmpty {_p : FactorPair M // M % 4 = 1} := ⟨fun p => hm p.property⟩
    rw [ite_eq_right hm, Fintype.card_of_isEmpty]

/-- Doubling the parity of this class gives the divisor-count contribution modulo four. -/
theorem twice_card_mod_four {M : ℕ} (hM : M % 2 = 1) (hsq : NoTwoSquares (2 * M)) :
    (2 * Fintype.card (SwapDomain (2 * M))) % 4 =
      (if M % 4 = 1 then M.divisors.card else 0) % 4 := by
  have hcount := card_mod_two_eq_factorPairs hM hsq
  have hnonsquare (t : ℕ) : t ^ 2 ≠ M := by
    intro ht
    exact hsq t t (by rw [ht]; omega)
  have hdiv := two_mul_card_factorPair M hnonsquare
  by_cases hm : M % 4 = 1
  · rw [ite_eq_left hm] at hcount ⊢
    omega
  · rw [ite_eq_right hm] at hcount ⊢
    omega

end SwapDomain

end D5.S3.Combinatorics.Partitions.DeWittKeith
