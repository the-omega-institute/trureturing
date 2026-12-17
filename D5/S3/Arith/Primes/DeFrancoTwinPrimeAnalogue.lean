/- GID: D5/S3/Arith/Primes/DeFrancoTwinPrimeAnalogue
   generality: G
   mirror-B: D5/B/S3/Arith/Primes/DeFrancoTwinPrimeAnalogue
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.NumberTheory.Bertrand]
   utility: none
   digest: Each DeFranco sieve interval contains a twin-prime analogue, and its prime indicator equals true. -/

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# DeFranco's twin-prime analogues

Mario DeFranco, *On periodic sequences arising from multiplying by powers of 3*,
[arXiv:2612.20192v1, §5.2](https://arxiv.org/html/2612.20192v1#S5.SS2).

The list of seeds retains multiplicity in the product defining `M₁`. Its finite
set `S₁` is removed from `[1,M₁]` to obtain `A₁`. Removing the positive
multiples of `S₁` from `A₁` gives `B₁`. At each later stage the multiplier
`Mᵢ₊₁ / Mᵢ` is the product of `Bᵢ`. Translating `Bᵢ` by `r Mᵢ` for
`0 ≤ r < Mᵢ₊₁ / Mᵢ` gives `Aᵢ₊₁`. Removing the positive multiples of
`Bᵢ ∖ {1}` gives `Bᵢ₊₁`.

For a positive `x ≤ Mᵢ₊₁` coprime to `Mᵢ₊₁`, the representative
`(x−1) % Mᵢ + 1` is positive, is at most `Mᵢ`, and is coprime to `Mᵢ`.
By induction it belongs to `Bᵢ`. The excluded factors all divide `Mᵢ₊₁`,
so none divides `x`. In particular `Mᵢ−1 ∈ Bᵢ`, and the product of
`Bᵢ` is at least `Mᵢ−1`.

When `Mᵢ ≥ 5`, two applications of Bertrand's postulate give
`Mᵢ < p < 2 Mᵢ < q < 4 Mᵢ ≤ Mᵢ₊₁`. Every factor used to form
`Mᵢ₊₁` is positive and at most `Mᵢ`. Thus both primes are coprime to
`Mᵢ₊₁` and belong to `Bᵢ₊₁`. Since `M₁ ∣ Mᵢ`, taking
`r = q / M₁` gives `p < 2 Mᵢ ≤ r M₁ < q`. The integer offsets
`t₁ = r M₁ − p` and `t₂ = q − r M₁` are positive. The inequality
`t₂ < M₁` implies `t₂ − t₁ < M₁`. Modulo each seed, `t₂` agrees
with `q` and `M₁ − t₁` agrees with `p`, so neither offset expression
is a positive multiple of a seed.

If `Mᵢ = 4`, it is the initial stage for the list `[2,2]`.
Here `B₁ = {1,3}` and `M₂ = 12`. The pair `(5,11)` has
`(r,t₁,t₂) = (2,3,3)`.

The witness definition follows the displayed conditions in §5.2. The
statement that seeds 2 and 3 recover ordinary twin primes fails for those
conditions, which permit the pair `(7,17)` with center 12 and offsets 5 and 5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue

/-- The two input conditions in §5.2. Each entry of the integer list is positive
and is therefore represented by a natural number. -/
def Admissible (ks : List ℕ) : Prop :=
  2 ≤ ks.length ∧ ∀ k ∈ ks, 1 < k

/-- The positive integer multiples of members of a finite set of seeds. -/
def PositiveMultiple (seeds : Finset ℕ) (x : ℤ) : Prop :=
  ∃ k ∈ seeds, ∃ c : ℤ, 1 ≤ c ∧ x = c * (k : ℤ)

private def sift (A divisors : Finset ℕ) : Finset ℕ :=
  A.filter fun x => ∀ k ∈ divisors, ¬ k ∣ x

private theorem mem_sift {A divisors : Finset ℕ} {x : ℕ} :
    x ∈ sift A divisors ↔ x ∈ A ∧ ∀ k ∈ divisors, ¬ k ∣ x :=
  Finset.mem_filter

/-- A stage stores the modulus and the two finite sets of the original sieve. -/
private structure Stage where
  modulus : ℕ
  A : Finset ℕ
  B : Finset ℕ

private def initial (ks : List ℕ) : Stage :=
  let a := Finset.Icc 1 ks.prod \ ks.toFinset
  ⟨ks.prod, a, sift a ks.toFinset⟩

private def Stage.next (s : Stage) : Stage :=
  let modulus := s.modulus * s.B.prod id
  let a := Finset.image₂ (fun b r => b + r * s.modulus) s.B
    (Finset.range (modulus / s.modulus))
  ⟨modulus, a, sift a (s.B.erase 1)⟩

private def stage (ks : List ℕ) : ℕ → Stage
  | 0 => initial ks
  | j + 1 => (stage ks j).next

/-- The paper sets M₀ to 1 and starts the sieve at i = 1. -/
def M (ks : List ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (stage ks j).modulus

/-- The candidates at a positive stage. The zero stage is unused. -/
def A (ks : List ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => (stage ks j).A

/-- The survivors at a positive stage. The zero stage is unused. -/
def B (ks : List ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => (stage ks j).B

private theorem next_mem_A {s : Stage} {x : ℕ} :
    x ∈ s.next.A ↔ ∃ b ∈ s.B, ∃ r < s.next.modulus / s.modulus,
      b + r * s.modulus = x := by
  simp only [Stage.next, Finset.mem_image₂, Finset.mem_range]

private theorem mem_B_mem_A (ks : List ℕ) (j : ℕ) {x : ℕ}
    (hx : x ∈ (stage ks j).B) : x ∈ (stage ks j).A := by
  cases j with
  | zero => exact (mem_sift.mp hx).1
  | succ j => exact (mem_sift.mp hx).1

private theorem mem_A_bounds (ks : List ℕ) (j : ℕ) {x : ℕ}
    (hx : x ∈ (stage ks j).A) : 0 < x ∧ x ≤ (stage ks j).modulus := by
  induction j generalizing x with
  | zero => exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
  | succ j ih =>
    obtain ⟨b, hb, r, hr, rfl⟩ := next_mem_A.mp hx
    obtain ⟨hb0, hbm⟩ := ih (mem_B_mem_A ks j hb)
    have hmul := Nat.mul_le_mul_right (stage ks j).modulus (Nat.succ_le_of_lt hr)
    change 0 < b + r * (stage ks j).modulus ∧
      b + r * (stage ks j).modulus ≤ (stage ks j).next.modulus
    have hdiv := Nat.div_mul_le_self (stage ks j).next.modulus (stage ks j).modulus
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
    exact ⟨by omega, by omega⟩

private theorem seed_prod_pos (ks : List ℕ) (hks : ∀ k ∈ ks, 1 < k) :
    0 < ks.prod :=
  List.prod_pos fun k hk => by have := hks k hk; omega

private theorem seed_prod_ge_four {ks : List ℕ} (hks : Admissible ks) :
    4 ≤ ks.prod := by
  rcases ks with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · have := hks.1
    simp at this
  · have := hks.1
    simp at this
  · have ha : 2 ≤ a := hks.2 a (by simp)
    have hb : 2 ≤ b := hks.2 b (by simp)
    have ht : 1 ≤ tail.prod := seed_prod_pos tail (fun k hk => hks.2 k (by simp [hk]))
    exact Nat.mul_le_mul ha (Nat.mul_le_mul hb ht)

private theorem stage_dvd_next (s : Stage) : s.modulus ∣ s.next.modulus :=
  ⟨s.B.prod id, rfl⟩

private theorem factor_dvd_next {s : Stage} {b : ℕ} (hb : b ∈ s.B) :
    b ∣ s.next.modulus := by
  change b ∣ s.modulus * s.B.prod id
  exact dvd_trans (Finset.dvd_prod_of_mem id hb) (Nat.dvd_mul_left _ _)

private theorem seed_prod_dvd_stage (ks : List ℕ) (j : ℕ) :
    ks.prod ∣ (stage ks j).modulus := by
  induction j with
  | zero => exact dvd_refl _
  | succ j ih => exact dvd_trans ih (stage_dvd_next _)

private theorem product_pos (ks : List ℕ) (j : ℕ) :
    0 < (stage ks j).B.prod id :=
  Finset.prod_pos fun _ hb => (mem_A_bounds ks j (mem_B_mem_A ks j hb)).1

private theorem stage_ge_four {ks : List ℕ} (hks : Admissible ks) (j : ℕ) :
    4 ≤ (stage ks j).modulus := by
  induction j with
  | zero => exact seed_prod_ge_four hks
  | succ j ih =>
    change 4 ≤ (stage ks j).modulus * (stage ks j).B.prod id
    have hprod : 1 ≤ (stage ks j).B.prod id := product_pos ks j
    simpa only [Nat.mul_one] using Nat.mul_le_mul ih hprod

private theorem next_ratio (s : Stage) (hs : 0 < s.modulus) :
    s.next.modulus / s.modulus = s.B.prod id := by
  exact Nat.mul_div_cancel_left _ hs

private theorem no_common_divisor {x m d : ℕ} (h : x.Coprime m)
    (hd : 1 < d) (hdm : d ∣ m) : ¬ d ∣ x := by
  intro hdx
  have h1 := Nat.dvd_gcd hdx hdm
  rw [h.gcd_eq_one] at h1
  exact (Nat.ne_of_gt hd) (Nat.dvd_one.mp h1)

private theorem positive_representative {m x : ℕ} (hm : 0 < m) (hx : 0 < x) :
    ∃ b r : ℕ, 0 < b ∧ b ≤ m ∧ b + r * m = x := by
  have hmod := Nat.mod_lt (x - 1) hm
  have hdiv := Nat.mod_add_div' (x - 1) m
  exact ⟨(x - 1) % m + 1, (x - 1) / m, by omega, by omega, by omega⟩

private theorem coprime_mem_stage {ks : List ℕ} (hks : Admissible ks) (j : ℕ)
    {x : ℕ} (hx : 0 < x) (hupper : x ≤ (stage ks j).modulus)
    (hc : x.Coprime (stage ks j).modulus) : x ∈ (stage ks j).B := by
  induction j generalizing x with
  | zero =>
    change x ∈ sift (Finset.Icc 1 ks.prod \ ks.toFinset) ks.toFinset
    have havoid : ∀ k ∈ ks.toFinset, ¬ k ∣ x := fun k hk =>
      no_common_divisor hc (hks.2 k (List.mem_toFinset.mp hk))
        (List.dvd_prod (List.mem_toFinset.mp hk))
    exact mem_sift.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hupper⟩,
        fun h => havoid x h (dvd_refl x)⟩, havoid⟩
  | succ j ih =>
    let s := stage ks j
    change x ∈ sift s.next.A (s.B.erase 1)
    have hm : 0 < s.modulus := lt_of_lt_of_le (by decide : 0 < 4) (stage_ge_four hks j)
    obtain ⟨b, r, hb0, hbm, heq⟩ := positive_representative hm hx
    have hcs : x.Coprime s.modulus := hc.coprime_dvd_right (stage_dvd_next s)
    have hcb : b.Coprime s.modulus := by
      rw [← heq] at hcs
      exact (Nat.coprime_add_mul_right_left b s.modulus r).mp hcs
    have hb := ih hb0 hbm hcb
    have hr : r < s.B.prod id := by
      by_contra! h
      have hmul := Nat.mul_le_mul_right s.modulus h
      change x ≤ s.modulus * s.B.prod id at hupper
      rw [Nat.mul_comm s.modulus] at hupper
      omega
    refine mem_sift.mpr ⟨next_mem_A.mpr ⟨b, hb, r, ?_, heq⟩, ?_⟩
    · rwa [next_ratio s hm]
    · intro d hd
      obtain ⟨hd1, hdB⟩ := Finset.mem_erase.mp hd
      have hd0 := (mem_A_bounds ks j (mem_B_mem_A ks j hdB)).1
      exact no_common_divisor hc (by omega) (factor_dvd_next hdB)

private theorem predecessor_le_product {ks : List ℕ} (hks : Admissible ks) (j : ℕ) :
    (stage ks j).modulus - 1 ≤ (stage ks j).B.prod id := by
  let m := (stage ks j).modulus
  have hm : 4 ≤ m := stage_ge_four hks j
  have hc : (m - 1).Coprime m :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ m)).mpr (Nat.coprime_one_left m)
  have hmem := coprime_mem_stage hks j (by omega : 0 < m - 1) (Nat.sub_le m 1) hc
  exact Nat.le_of_dvd (product_pos ks j) (Finset.dvd_prod_of_mem id hmem)

private theorem growth {ks : List ℕ} (hks : Admissible ks) (j : ℕ) :
    (stage ks j).modulus * ((stage ks j).modulus - 1) ≤ (stage ks (j + 1)).modulus :=
  Nat.mul_le_mul_left _ (predecessor_le_product hks j)

private theorem prime_not_dvd_of_lt {p b : ℕ} (hb : 0 < b) (hbp : b < p) :
    ¬ p ∣ b := fun h => (not_le_of_gt hbp) (Nat.le_of_dvd hb h)

private theorem prime_survives {ks : List ℕ} (hks : Admissible ks) (j : ℕ)
    {p : ℕ} (hp : p.Prime) (hmp : (stage ks j).modulus < p)
    (hpm : p ≤ (stage ks (j + 1)).modulus) :
    p ∈ (stage ks (j + 1)).B := by
  refine coprime_mem_stage hks (j + 1) hp.pos hpm (hp.coprime_iff_not_dvd.mpr ?_)
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · have hm := stage_ge_four hks j
    exact prime_not_dvd_of_lt (by omega) hmp hd
  · obtain ⟨b, hb, hdb⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have hb' := mem_A_bounds ks j (mem_B_mem_A ks j hb)
    exact prime_not_dvd_of_lt hb'.1 (hb'.2.trans_lt hmp) hdb

/-- The signed witness conditions in §5.2. -/
def Witness (ks : List ℕ) (p q : ℕ) (r t₁ t₂ : ℤ) : Prop :=
  0 < r ∧ 0 < t₁ ∧ 0 < t₂ ∧
  (p : ℤ) = r * (M ks 1 : ℤ) - t₁ ∧ (q : ℤ) = r * (M ks 1 : ℤ) + t₂ ∧
  t₂ - t₁ < (M ks 1 : ℤ) ∧ ¬ PositiveMultiple ks.toFinset t₂ ∧
  ¬ PositiveMultiple ks.toFinset ((M ks 1 : ℤ) - t₁)

/-- Both membership clauses in the definition of a twin-prime analogue. -/
def TwinPrimeAnalogue (ks : List ℕ) (i p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ∈ A ks i ∪ A ks (i + 1) ∧ q ∈ A ks (i + 1) ∧
  ∃ r t₁ t₂ : ℤ, Witness ks p q r t₁ t₂

/-- A pair in the strict interior, with both primes retained by the next sieve. -/
def InteriorAnalogue (ks : List ℕ) (i p q : ℕ) : Prop :=
  TwinPrimeAnalogue ks i p q ∧ p ∈ B ks (i + 1) ∧ q ∈ B ks (i + 1) ∧
  M ks i < p ∧ p < q ∧ q < M ks (i + 1)

private theorem interior_of_witness {ks : List ℕ} (j : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hpb : p ∈ B ks (j + 2)) (hqb : q ∈ B ks (j + 2))
    (hp₀ : M ks (j + 1) < p) (hpq : p < q) (hq₁ : q < M ks (j + 2))
    (hw : ∃ r t₁ t₂ : ℤ, Witness ks p q r t₁ t₂) : InteriorAnalogue ks (j + 1) p q :=
  ⟨⟨hp, hq, Finset.mem_union_right _ (mem_B_mem_A ks (j + 1) hpb),
    mem_B_mem_A ks (j + 1) hqb, hw⟩, hpb, hqb, hp₀, hpq, hq₁⟩

private theorem seed_near_prime {d p : ℕ} (hp : p.Prime) (hd : 1 < d) (hlt : d < p) :
    ¬ d ∣ p := by
  intro h
  rcases hp.eq_one_or_self_of_dvd d h with h | h <;> omega

private theorem witness_of_intervening_multiple {ks : List ℕ} (hks : Admissible ks)
    {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hmp : M ks 1 < p) (hpℓ : p < ℓ * M ks 1) (hℓq : ℓ * M ks 1 ≤ q) :
    ∃ r t₁ t₂ : ℤ, Witness ks p q r t₁ t₂ := by
  let m := M ks 1
  let r := q / m
  let t₁ := (r : ℤ) * (m : ℤ) - p
  let t₂ := ((q % m : ℕ) : ℤ)
  have hm4 : 4 ≤ m := seed_prod_ge_four hks
  have hm : 0 < m := by omega
  have hℓr : ℓ ≤ r := (Nat.le_div_iff_mul_le hm).mpr hℓq
  have hmul : ℓ * m ≤ r * m := Nat.mul_le_mul_right m hℓr
  have hpcr : p < r * m := hpℓ.trans_le hmul
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    simp [hz] at hpcr
  have hmq : m < q := lt_of_lt_of_le (hmp.trans hpℓ) hℓq
  have hmod : 0 < q % m :=
    Nat.pos_of_ne_zero (fun hz => seed_near_prime hq (by omega) hmq
      (Nat.dvd_of_mod_eq_zero hz))
  have hmodlt := Nat.mod_lt q hm
  have ht₁ : 0 < t₁ := by
    dsimp [t₁]
    exact sub_pos.mpr (by exact_mod_cast hpcr)
  have ht₂ : 0 < t₂ := by
    dsimp only [t₂]
    exact_mod_cast hmod
  have ht₂lt : t₂ < (m : ℤ) := by
    dsimp only [t₂]
    exact_mod_cast hmodlt
  have hqeq : (q : ℤ) = (r : ℤ) * (m : ℤ) + t₂ := by
    have h : q = r * m + q % m := by
      rw [Nat.add_comm]
      exact (Nat.mod_add_div' q m).symm
    dsimp only [t₂]
    exact_mod_cast h
  refine ⟨r, t₁, t₂, by exact_mod_cast hr, ht₁, ht₂,
    by dsimp [t₁]; ring, hqeq, by omega, ?_, ?_⟩
  · rintro ⟨k, hk, c, _, hc⟩
    have hklist := List.mem_toFinset.mp hk
    have hkm : k ∣ m := List.dvd_prod hklist
    have hkm' := Int.natCast_dvd_natCast.mpr hkm
    have hkrm : (k : ℤ) ∣ (r : ℤ) * (m : ℤ) :=
      dvd_trans hkm' (dvd_mul_left _ _)
    have hkt : (k : ℤ) ∣ t₂ := ⟨c, by simpa [mul_comm] using hc⟩
    have hkq : (k : ℤ) ∣ (q : ℤ) := by rw [hqeq]; exact Int.dvd_add hkrm hkt
    exact seed_near_prime hq (hks.2 k hklist) ((Nat.le_of_dvd hm hkm).trans_lt hmq)
      (Int.natCast_dvd_natCast.mp hkq)
  · rintro ⟨k, hk, c, _, hc⟩
    have hklist := List.mem_toFinset.mp hk
    have hkm : k ∣ m := List.dvd_prod hklist
    have hkm' := Int.natCast_dvd_natCast.mpr hkm
    have hkrm : (k : ℤ) ∣ (r : ℤ) * (m : ℤ) :=
      dvd_trans hkm' (dvd_mul_left _ _)
    have hkt : (k : ℤ) ∣ (m : ℤ) - t₁ := ⟨c, by simpa [mul_comm] using hc⟩
    have hpeq : (p : ℤ) = ((r : ℤ) * (m : ℤ) - (m : ℤ)) + ((m : ℤ) - t₁) := by
      dsimp [t₁]
      ring
    have hkp : (k : ℤ) ∣ (p : ℤ) := by
      rw [hpeq]
      exact Int.dvd_add (Int.dvd_sub hkrm hkm') hkt
    exact seed_near_prime hp (hks.2 k hklist) ((Nat.le_of_dvd hm hkm).trans_lt hmp)
      (Int.natCast_dvd_natCast.mp hkp)

private theorem seed_list_of_prod_four {ks : List ℕ} (hks : Admissible ks)
    (heq : ks.prod = 4) : ks = [2, 2] := by
  rcases ks with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · have := hks.1
    simp at this
  · have := hks.1
    simp at this
  · have ha : 2 ≤ a := hks.2 a (by simp)
    have hb : 2 ≤ b := hks.2 b (by simp)
    have ht (k : ℕ) (hk : k ∈ tail) : 1 < k := hks.2 k (by simp [hk])
    have ht₁ : 1 ≤ tail.prod := seed_prod_pos tail ht
    change a * (b * tail.prod) = 4 at heq
    have hab : 2 * b ≤ a * (b * tail.prod) := by
      simpa using Nat.mul_le_mul ha (Nat.mul_le_mul_left b ht₁)
    have hba : a * 2 ≤ a * (b * tail.prod) := by
      simpa using Nat.mul_le_mul_left a (Nat.mul_le_mul hb ht₁)
    have ha₂ : a = 2 := by omega
    have hb₂ : b = 2 := by omega
    have htprod : tail.prod = 1 := by rw [ha₂, hb₂] at heq; omega
    have hnil : tail = [] := by
      cases tail with
      | nil => rfl
      | cons c rest =>
        have hc : 2 ≤ c := ht c (by simp)
        have hrest : 1 ≤ rest.prod := seed_prod_pos rest (fun k hk => ht k (by simp [hk]))
        have hmul := Nat.mul_le_mul hc hrest
        change c * rest.prod = 1 at htprod
        omega
    simp [ha₂, hb₂, hnil]

/-- If the modulus is four, the pair (5, 11) works at the initial stage for [2, 2]. -/
private theorem modulus_four {ks : List ℕ} (hks : Admissible ks) {i : ℕ} (hi : 1 ≤ i)
    (hi4 : M ks i = 4) :
    InteriorAnalogue ks i 5 11 := by
  cases i with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      change ks.prod = 4 at hi4
      have hk := seed_list_of_prod_four hks hi4
      subst ks
      have hw : Witness [2, 2] 5 11 2 3 3 := by
        refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
          by decide +kernel, ?_, ?_⟩
        · rintro ⟨k, hk, c, _, hc⟩
          have hk₂ : k = 2 := by simpa using hk
          subst k
          change (3 : ℤ) = c * 2 at hc
          omega
        · rintro ⟨k, hk, c, _, hc⟩
          have hk₂ : k = 2 := by simpa using hk
          subst k
          change (1 : ℤ) = c * 2 at hc
          omega
      exact interior_of_witness 0 (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        (by decide +kernel) ⟨2, 3, 3, hw⟩
    | succ j =>
      change (stage ks (j + 1)).modulus = 4 at hi4
      have hm := stage_ge_four hks j
      have hmul := Nat.mul_le_mul hm (show 3 ≤ (stage ks j).modulus - 1 by omega)
      have hg := growth hks j
      omega

private theorem exists_prime_between_double (n : ℕ) (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, hnp, lt_of_le_of_ne hpn ?_⟩
  intro heq
  have hd : n ∣ p := ⟨2, by rw [heq, Nat.mul_comm]⟩
  exact seed_near_prime hp hn hnp hd

private theorem exists_interior_analogue {ks : List ℕ} (hks : Admissible ks) {i : ℕ}
    (hi : 1 ≤ i) : ∃ p q : ℕ, InteriorAnalogue ks i p q := by
  cases i with
  | zero => omega
  | succ j =>
    let m := (stage ks j).modulus
    have hm : 4 ≤ m := stage_ge_four hks j
    by_cases h4 : m = 4
    · exact ⟨5, 11, modulus_four hks (Nat.succ_pos j) h4⟩
    have hgrowth : 4 * m ≤ (stage ks (j + 1)).modulus := by
      have h := Nat.mul_le_mul_left m (show 4 ≤ m - 1 by omega)
      rw [Nat.mul_comm m 4] at h
      exact h.trans (growth hks j)
    obtain ⟨p, hp, hmp, hp2⟩ := exists_prime_between_double m (by omega)
    obtain ⟨q, hq, h2q, hq4⟩ := exists_prime_between_double (2 * m) (by omega)
    have hq' : q < (stage ks (j + 1)).modulus := by omega
    have hpq := hp2.trans h2q
    have hpb := prime_survives hks j hp hmp (hpq.trans hq').le
    have hqb := prime_survives hks j hq (hmp.trans hpq) hq'.le
    obtain ⟨a, ha⟩ := seed_prod_dvd_stage ks j
    change m = M ks 1 * a at ha
    have hcenter : (2 * a) * M ks 1 = 2 * m := by rw [ha]; ring
    have hm₁ : M ks 1 ≤ m :=
      Nat.le_of_dvd (by omega) (seed_prod_dvd_stage ks j)
    exact ⟨p, q, interior_of_witness j hp hq hpb hqb hmp hpq hq'
      (witness_of_intervening_multiple hks hp hq (hm₁.trans_lt hmp)
        (by rw [hcenter]; exact hp2) (by rw [hcenter]; exact h2q.le))⟩

/-- The Boolean indicator for a twin-prime analogue in the next sieve interval.
The paper's closed interval test is on the second prime. -/
noncomputable def primeIndicator (ks : List ℕ) (i : ℕ) : Bool := by
  classical
  exact decide (∃ p q : ℕ, TwinPrimeAnalogue ks i p q ∧
    p ∈ B ks (i + 1) ∧ q ∈ B ks (i + 1) ∧ q ∈ Finset.Icc (M ks i) (M ks (i + 1)))

/-- Every admissible seed list has a twin-prime analogue in each interval of §5.2,
with both primes strictly inside and surviving the next sieve. In particular,
the paper's Boolean prime indicator is true at every positive stage. -/
theorem exists_twin_prime_analogue {ks : List ℕ} (hks : Admissible ks) {i : ℕ}
    (hi : 1 ≤ i) :
    (∃ p q : ℕ, InteriorAnalogue ks i p q) ∧ primeIndicator ks i = true := by
  have hex := exists_interior_analogue hks hi
  refine ⟨hex, ?_⟩
  classical
  unfold primeIndicator
  obtain ⟨p, q, ht, hpb, hqb, hp, hpq, hq⟩ := hex
  exact decide_eq_true ⟨p, q, ht, hpb, hqb, Finset.mem_Icc.mpr ⟨(hp.trans hpq).le, hq.le⟩⟩

end D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue
