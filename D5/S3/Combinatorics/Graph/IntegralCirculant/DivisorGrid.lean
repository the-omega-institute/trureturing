/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The twelve Ramanujan rows give the adjacency spectrum of every eleven-bit proper-divisor mask. -/

import D5.S3.Combinatorics.Graph.IntegralCirculant.Spectrum
import D5.S3.Combinatorics.Graph.IntegralCirculant.MaskModel
import Batteries.Data.Nat.Lemmas

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral
open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity D5.S3.Arith.Robin.ForwardKernel.PrimeMomentTransfer.FiniteSieve.RamanujanSums D5.S3.Arith.RoldanCirculantEnergyP2Q3

private theorem localEntry_eq_ramanujan {p : ℕ} (hp : p.Prime) (i a : ℕ) :
    (localEntry p i a : ℂ) = ramanujanSum (p ^ a) (p ^ i) := by
  rcases a with _ | a
  · simp [localEntry, ramanujan_one]
  rw [D5.S3.Arith.RoldanCirculantEnergyP2Q3.ramanujan_prime_power_values p _ a hp]
  simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt, localEntry, Nat.succ_ne_zero,
    ite_false, Nat.add_sub_cancel]
  by_cases h₁ : a + 1 ≤ i
  · simp only [h₁, ite_true, Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_lt.le]
    ring
  · by_cases h₂ : a ≤ i
    · have he : a = i := by omega
      subst a
      simp
    · have hne : a ≠ i := by omega
      simp [h₁, h₂, hne]

theorem localEntry_top_eq_totient {p i a : ℕ} (hp : p.Prime) (ha : a ≤ i) :
    localEntry p i a = Nat.totient (p ^ a) := by
  rcases a with _ | a
  · simp [localEntry]
  simp [localEntry, ha, Nat.totient_prime_pow_succ hp, Nat.cast_sub hp.one_lt.le, mul_comm]

def gridDivisor (p q r : ℕ) (x : Index) : ℕ :=
  p ^ x.1 * q ^ x.2.1 * r ^ x.2.2

def gridWeight (p q r : ℕ) (x : Index) : ℕ :=
  (entry p q r (2, 1, 1) (2 - x.1, 1 - x.2.1, 1 - x.2.2)).toNat

def gridValue (p q r : ℕ) (D : Finset ℕ) (x : Index) : ℤ :=
  ((indices.drop 1).map fun y =>
    if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D
    then entry p q r x y else 0).sum

private theorem coprime_product {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p ^ a * q ^ b).Coprime (r ^ c) :=
  Nat.coprime_mul_iff_left.mpr
    ⟨((Nat.coprime_primes hp hr).mpr hpr).pow a c,
     ((Nat.coprime_primes hq hr).mpr hqr).pow b c⟩

private theorem sum_divisors_grid {α : Type*} [AddCommMonoid α] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : ℕ → α) :
    (∑ d ∈ (p ^ 2 * q * r).divisors, f d) =
      ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (gridDivisor p q r (i, j, k)) := by
  have h₁ : (p ^ 2 * q).Coprime r := by
    simpa using coprime_product (a := 2) (b := 1) (c := 1) hp hq hr hpr hqr
  have h₂ : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left _
  have h (h₁ : (p ^ 2 * q ^ 1).Coprime (r ^ 1)) (h₂ : (p ^ 2).Coprime (q ^ 1)) :
      (∑ d ∈ (p ^ 2 * q ^ 1 * r ^ 1).divisors, f d) =
        ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (gridDivisor p q r (i, j, k)) := by
    rw [sum_divisors_coprime h₁, sum_divisors_coprime h₂, Nat.sum_divisors_prime_pow hp]
    simp only [Nat.sum_divisors_prime_pow hq, Nat.sum_divisors_prime_pow hr, gridDivisor]
  simpa using h (by simpa using h₁) (by simpa using h₂)

private theorem grid_dvd {p q r : ℕ} {x : Index}
    (h₁ : x.1 ≤ 2) (h₂ : x.2.1 ≤ 1) (h₃ : x.2.2 ≤ 1) :
    gridDivisor p q r x ∣ p ^ 2 * q * r := by
  simpa only [pow_one, gridDivisor] using mul_dvd_mul (mul_dvd_mul
    (Nat.pow_dvd_pow p h₁) (Nat.pow_dvd_pow q h₂)) (Nat.pow_dvd_pow r h₃)

private theorem div_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (x : Index)
    (h₁ : x.1 ≤ 2) (h₂ : x.2.1 ≤ 1) (h₃ : x.2.2 ≤ 1) :
    p ^ 2 * q * r / gridDivisor p q r x =
      gridDivisor p q r (2 - x.1, 1 - x.2.1, 1 - x.2.2) := by
  symm
  apply Nat.eq_div_of_mul_eq_right (mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (pow_pos hr.pos _)).ne'
  unfold gridDivisor
  simp only
  calc
    _ = (p ^ (2 - x.1) * p ^ x.1) * (q ^ (1 - x.2.1) * q ^ x.2.1) *
      (r ^ (1 - x.2.2) * r ^ x.2.2) := by ring
    _ = _ := by rw [Nat.pow_sub_mul_pow _ h₁, Nat.pow_sub_mul_pow _ h₂,
      Nat.pow_sub_mul_pow _ h₃, pow_one, pow_one]

private theorem entry_eq_ramanujan {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x y : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1)
    (hy₁ : y.1 ≤ 2) (hy₂ : y.2.1 ≤ 1) (hy₃ : y.2.2 ≤ 1) :
    (entry p q r x y : ℂ) = ramanujanSum (gridDivisor p q r y) (gridDivisor p q r x) := by
  have h₁ : (p ^ 2 * q ^ 1).Coprime (r ^ 1) :=
    coprime_product hp hq hr hpr hqr
  have h₂ : (p ^ 2).Coprime (q ^ 1) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  unfold gridDivisor entry
  rw [ramanujan_coprime_tensor (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (pow_pos hr.pos _) h₁
    (mul_dvd_mul (Nat.pow_dvd_pow _ hy₁) (Nat.pow_dvd_pow _ hy₂)) (Nat.pow_dvd_pow _ hy₃)
    (mul_dvd_mul (Nat.pow_dvd_pow _ hx₁) (Nat.pow_dvd_pow _ hx₂)) (Nat.pow_dvd_pow _ hx₃),
    ramanujan_coprime_tensor (pow_pos hp.pos _) (pow_pos hq.pos _) h₂
      (Nat.pow_dvd_pow _ hy₁) (Nat.pow_dvd_pow _ hy₂)
      (Nat.pow_dvd_pow _ hx₁) (Nat.pow_dvd_pow _ hx₂)]
  simp only [Int.cast_mul, localEntry_eq_ramanujan hp, localEntry_eq_ramanujan hq,
    localEntry_eq_ramanujan hr]

private theorem gridWeight_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1) :
    gridWeight p q r x = Nat.totient (p ^ 2 * q * r / gridDivisor p q r x) := by
  rw [div_grid hp hq hr x hx₁ hx₂ hx₃]
  unfold gridWeight gridDivisor entry
  simp only
  rw [Nat.totient_mul (coprime_product hp hq hr hpr hqr),
    Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow _ _),
    localEntry_top_eq_totient hp (Nat.sub_le ..),
    localEntry_top_eq_totient hq (Nat.sub_le ..),
    localEntry_top_eq_totient hr (Nat.sub_le ..)]
  norm_cast

private theorem indices_sum {α : Type*} [AddCommMonoid α] (f : Index → α) :
    (indices.map f).sum = ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k) := by
  simp only [indices, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.map_append, List.sum_append, List.sum_cons, List.sum_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ac_rfl

private theorem coord_bounds {x : Index} (hx : x ∈ indices) :
    x.1 ≤ 2 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1 := by
  simp only [indices, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hx
  obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := hx
  change i ≤ 2 ∧ j ≤ 1 ∧ k ≤ 1
  omega

private theorem ramanujanValue_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) (x : Index)
    (hx₁ : x.1 ≤ 2) (hx₂ : x.2.1 ≤ 1) (hx₃ : x.2.2 ≤ 1) :
    ramanujanValue (p ^ 2 * q * r) D (gridDivisor p q r x) = gridValue p q r D x := by
  let n := p ^ 2 * q * r
  have hn : 0 < n := mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  have hD' : D ⊆ n.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp (hD hd)).1, hn.ne'⟩
  have hnD : n ∉ D := fun h => (Nat.mem_properDivisors.mp (hD h)).2.false
  rw [ramanujanValue_eq_sum _ _ hD']
  let f : Index → ℂ := fun y =>
    if gridDivisor p q r y ∈ D then
      ramanujanSum (n / gridDivisor p q r y) (gridDivisor p q r x) else 0
  rw [sum_divisors_grid hp hq hr hpq hpr hqr (fun d =>
    if d ∈ D then ramanujanSum (n / d) (gridDivisor p q r x) else 0)]
  change (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)).re = _
  have hreflect :
      (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)) =
      ∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (2 - i, 1 - j, 1 - k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
    ac_rfl
  rw [hreflect, ← indices_sum (fun y => f (2 - y.1, 1 - y.2.1, 1 - y.2.2))]
  have hterm (y : Index) (hy : y ∈ indices) :
      f (2 - y.1, 1 - y.2.1, 1 - y.2.2) =
        ((if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D
          then entry p q r x y else 0 : ℤ) : ℂ) := by
    obtain ⟨hy₁, hy₂, hy₃⟩ := coord_bounds hy
    unfold f
    split_ifs with h
    · rw [div_grid hp hq hr _ (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..)]
      simp only [Nat.sub_sub_self hy₁, Nat.sub_sub_self hy₂, Nat.sub_sub_self hy₃]
      exact (entry_eq_ramanujan hp hq hr hpq hpr hqr x y hx₁ hx₂ hx₃ hy₁ hy₂ hy₃).symm
    · simp
  rw [List.map_congr_left hterm]
  let g : Index → ℤ := fun y =>
    if gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D then entry p q r x y else 0
  change ((indices.map (Int.cast (R := ℂ) ∘ g)).sum).re = _
  rw [← List.map_map, ← Int.cast_list_sum, Complex.intCast_re]
  unfold gridValue
  have hzero : gridDivisor p q r (2, 1, 1) ∉ D := by
    simpa [n, gridDivisor] using hnD
  have hz : g (0, 0, 0) = 0 := ite_eq_right hzero
  change (↑(g (0, 0, 0) + ((indices.drop 1).map g).sum) : ℝ) =
    ↑(((indices.drop 1).map g).sum)
  rw [hz, zero_add]

/-- All proper divisor sets are evaluated by the same 12-row tensor used by the
finite checker. The columns are indexed by the modulus of the Ramanujan sum. -/
private theorem ordinarySpectrum_prime_grid {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) :
    ordinarySpectrum (p ^ 2 * q * r) D =
      (indices.map fun x => gridWeight p q r x •
        ({(gridValue p q r D x : ℝ)} : Multiset ℝ)).sum := by
  have hn : 0 < p ^ 2 * q * r := mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  let : NeZero (p ^ 2 * q * r) := ⟨hn.ne'⟩
  have hD' : D ⊆ (p ^ 2 * q * r).divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_properDivisors.mp (hD hd)).1, hn.ne'⟩
  rw [ordinarySpectrum_divisors _ D hD', sum_divisors_grid hp hq hr hpq hpr hqr]
  let f : Index → Multiset ℝ := fun x =>
    (p ^ 2 * q * r / gridDivisor p q r x).totient •
      {ramanujanValue (p ^ 2 * q * r) D (gridDivisor p q r x)}
  change (∑ i ∈ range 3, ∑ j ∈ range 2, ∑ k ∈ range 2, f (i, j, k)) = _
  rw [← indices_sum f]
  unfold f
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨hx₁, hx₂, hx₃⟩ := coord_bounds hx
  rw [gridWeight_eq hp hq hr hpq hpr hqr x hx₁ hx₂ hx₃,
    ramanujanValue_grid hp hq hr hpq hpr hqr D hD x hx₁ hx₂ hx₃]

end SoSpectral

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral

private def maskColumns (p q r : ℕ) : List ℕ :=
  (indices.drop 1).map fun y => gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2)

private theorem columns_length (p q r : ℕ) : (maskColumns p q r).length = 11 := rfl

def divisorMask (p q r : ℕ) (D : Finset ℕ) : ℕ :=
  Nat.ofBits (fun i : Fin 11 => decide ((maskColumns p q r)[i.val]'(by
    rw [columns_length]; exact i.isLt) ∈ D))

private theorem divisorMask_lt (p q r : ℕ) (D : Finset ℕ) : divisorMask p q r D < 2048 :=
  Nat.ofBits_lt_two_pow _

private theorem mask_at {p q r : ℕ} (D : Finset ℕ) {y : Index} {i : ℕ}
    (h : (y, i) ∈ (indices.drop 1).zipIdx) :
    (divisorMask p q r D).testBit i =
      decide (gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) ∈ D) := by
  have hi : i < (indices.drop 1).length := by simpa using List.snd_lt_of_mem_zipIdx h
  have hy : y = (indices.drop 1)[i] := by simpa using List.fst_eq_of_mem_zipIdx h
  subst y
  unfold divisorMask
  rw [Nat.testBit_ofBits_lt _ _ (show i < 11 from hi)]
  simp only [maskColumns, List.getElem_map]

private theorem column_complete {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : d ∈ (p ^ 2 * q * r).properDivisors) :
    ∃ y ∈ indices.drop 1, gridDivisor p q r (2 - y.1, 1 - y.2.1, 1 - y.2.2) = d := by
  have hdv : d ∈ (p ^ 2 * q ^ 1 * r ^ 1).divisors := by
    simp only [pow_one]
    exact Nat.mem_divisors.mpr
      ⟨(Nat.mem_properDivisors.mp hd).1, (mul_pos (mul_pos (pow_pos hp.pos _) hq.pos) hr.pos).ne'⟩
  rw [Nat.divisors_mul, Nat.divisors_mul] at hdv
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hdv
  obtain ⟨c, hc, e, he, rfl⟩ := Finset.mem_mul.mp ha
  obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hp 2).mp hc
  obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hq 1).mp he
  obtain ⟨k, hk, rfl⟩ := (Nat.mem_divisors_prime_pow hr 1).mp hb
  refine ⟨(2-i, 1-j, 1-k), ?_, ?_⟩
  · have hn := (Nat.mem_properDivisors.mp hd).2
    have hntop : ¬(i = 2 ∧ j = 1 ∧ k = 1) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp only [pow_one, lt_self_iff_false] at hn
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      first | exact (hntop ⟨rfl, rfl, rfl⟩).elim | decide
  · simp only [gridDivisor, Nat.sub_sub_self hi, Nat.sub_sub_self hj, Nat.sub_sub_self hk]

private theorem divisorMask_injective {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {D E : Finset ℕ} (hD : D ⊆ (p ^ 2 * q * r).properDivisors)
    (hE : E ⊆ (p ^ 2 * q * r).properDivisors)
    (h : divisorMask p q r D = divisorMask p q r E) : D = E := by
  ext d
  by_cases hd : d ∈ (p ^ 2 * q * r).properDivisors
  · obtain ⟨y, hy, rfl⟩ := column_complete hp hq hr hd
    have hy' : y ∈ ((indices.drop 1).zipIdx).map Prod.fst := by
      rwa [List.zipIdx_map_fst]
    obtain ⟨⟨z, i⟩, hzi, rfl⟩ := List.mem_map.mp hy'
    exact decide_eq_decide.mp ((mask_at D hzi).symm.trans
      ((congrArg (fun m : ℕ => m.testBit i) h).trans (mask_at E hzi)))
  · exact ⟨fun h => (hd (hD h)).elim, fun h => (hd (hE h)).elim⟩

private theorem gridValue_mask (p q r : ℕ) (D : Finset ℕ) (x : Index) :
    gridValue p q r D x =
      (((indices.drop 1).zipIdx.map fun (y, i) =>
        if (divisorMask p q r D).testBit i then entry p q r x y else 0)).sum := by
  unfold gridValue
  conv_lhs => rw [← List.zipIdx_map_fst 0 (indices.drop 1), List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨y, i⟩ h
  simp only [Function.comp_def, mask_at D h, decide_eq_true_eq]

private def castMultiset : Multiset ℤ →+ Multiset ℝ where
  toFun := Multiset.map (Int.cast (R := ℝ))
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

private theorem expand_as_sum (values : List (Int × Nat)) :
    (↑(expand values) : Multiset ℤ) =
      (values.map fun (z, count) => count • ({z} : Multiset ℤ)).sum := by
  induction values with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨z, count⟩
    change Multiset.replicate count z + (↑(expand tail) : Multiset ℤ) =
      count • {z} + (tail.map fun (a, w) => w • ({a} : Multiset ℤ)).sum
    rw [ih, Multiset.nsmul_singleton]

private theorem ordinarySpectrum_mask {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (D : Finset ℕ)
    (hD : D ⊆ (p ^ 2 * q * r).properDivisors) :
    ordinarySpectrum (p ^ 2 * q * r) D =
      (↑(expand (rows p q r (divisorMask p q r D))) : Multiset ℤ).map
        (Int.cast (R := ℝ)) := by
  rw [ordinarySpectrum_prime_grid hp hq hr hpq hpr hqr D hD, expand_as_sum]
  change _ = castMultiset _
  rw [map_list_sum, List.map_map]
  unfold rows
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def, castMultiset, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.nsmul_singleton, Multiset.map_replicate, gridWeight, gridValue_mask]

/-- One exact mask checker discharges all proper divisor sets in an order. -/
theorem spectrum_injective_of_mask_injective {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hinj : ∀ {a b : ℕ}, a < 2048 → b < 2048 →
      (↑(expand (rows p q r a)) : Multiset ℤ) = ↑(expand (rows p q r b)) → a = b)
    {D E : Finset ℕ} (hD : D ⊆ (p ^ 2 * q * r).properDivisors)
    (hE : E ⊆ (p ^ 2 * q * r).properDivisors)
    (hs : ordinarySpectrum (p ^ 2 * q * r) D = ordinarySpectrum (p ^ 2 * q * r) E) :
    D = E := by
  rw [ordinarySpectrum_mask hp hq hr hpq hpr hqr _ hD,
    ordinarySpectrum_mask hp hq hr hpq hpr hqr _ hE] at hs
  exact divisorMask_injective hp hq hr hD hE (hinj (divisorMask_lt ..) (divisorMask_lt ..)
    (Multiset.map_injective Int.cast_injective hs))

end SoSpectral
