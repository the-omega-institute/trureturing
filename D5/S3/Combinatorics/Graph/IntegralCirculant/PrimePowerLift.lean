/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/IntegralCirculant/SoFortyFive.spectrumInjective_45_mul_prime; premises=D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base45,D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base75,D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base15
   digest: The large-prime layer and signed digit intervals recover the spectrum of every base slice. -/

import D5.S3.Combinatorics.Graph.IntegralCirculant.Spectrum
import D5.S3.Combinatorics.Graph.IntegralCirculant.DivisorGrid
import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup

namespace SoSpectral

/-- Every atom of a top layer has count below the common divisor of
the lower-layer multiplicities. Equality of total spectra then identifies
the top layers, even when top and lower atoms occur at the same value. -/
private theorem top_layer_eq {α : Type*} [DecidableEq α]
    {A A' B B' : Multiset α} {base : ℕ}
    (hA : A.card < base) (hA' : A'.card < base)
    (h : A + base • B = A' + base • B') : A = A' := by
  apply Multiset.ext'
  intro z
  have hcount := congrArg (Multiset.count z) h
  simp only [Multiset.count_add, Multiset.count_nsmul] at hcount
  have hmod := congrArg (fun n : ℕ => n % base) hcount
  simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ((Multiset.count_le_card z A).trans_lt hA),
    Nat.mod_eq_of_lt ((Multiset.count_le_card z A').trans_lt hA')] using hmod

/-- Integer representatives in a common interval shorter than the modulus
are uniquely specified by the residue, including negative representatives. -/
private theorem eq_of_emod_eq_of_mem_interval {lo hi base x y : ℤ}
    (hbase : 0 < base) (hwidth : hi - lo < base)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) (hylo : lo ≤ y) (hyhi : y ≤ hi)
    (h : x % base = y % base) : x = y := by
  have hdiv : base ∣ y - x := Int.modEq_iff_dvd.mp h
  by_contra hne
  rcases hdiv with ⟨k, hk⟩
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · have hk' : k ≤ -1 := by omega
    have hb := Int.mul_le_mul_of_nonneg_left hk' (le_of_lt hbase)
    simp only [mul_neg, mul_one] at hb
    omega
  · simp [hzero] at hk
    omega
  · have hk' : 1 ≤ k := by omega
    have hb := Int.mul_le_mul_of_nonneg_left hk' (le_of_lt hbase)
    simp only [mul_one] at hb
    omega

/-- The three top-row coefficients for an appended squared prime. -/
def encode (prime : ℤ) (digits : ℤ × ℤ × ℤ) : ℤ :=
  digits.1 + (prime - 1) * (digits.2.1 + prime * digits.2.2)

def inBox (lo hi : ℤ × ℤ × ℤ) (digits : ℤ × ℤ × ℤ) : Prop :=
  lo.1 ≤ digits.1 ∧ digits.1 ≤ hi.1 ∧
  lo.2.1 ≤ digits.2.1 ∧ digits.2.1 ≤ hi.2.1 ∧
  lo.2.2 ≤ digits.2.2 ∧ digits.2.2 ≤ hi.2.2

/-- In the signed intervals set by the degree digits, decoding is unique. -/
private theorem decode_unique {prime : ℤ} {lo hi x y : ℤ × ℤ × ℤ}
    (hprime : 1 < prime) (hwidth₀ : hi.1 - lo.1 < prime - 1)
    (hwidth₁ : hi.2.1 - lo.2.1 < prime)
    (hx : inBox lo hi x) (hy : inBox lo hi y)
    (heq : encode prime x = encode prime y) : x = y := by
  rcases hx with ⟨hx₀lo, hx₀hi, hx₁lo, hx₁hi, _, _⟩
  rcases hy with ⟨hy₀lo, hy₀hi, hy₁lo, hy₁hi, _, _⟩
  have h₀ : x.1 = y.1 := by
    apply eq_of_emod_eq_of_mem_interval (by omega) hwidth₀ hx₀lo hx₀hi hy₀lo hy₀hi
    have d := congrArg (fun z : ℤ => z % (prime - 1)) heq
    simpa [encode, Int.add_emod, Int.mul_emod] using d
  have hnext : x.2.1 + prime * x.2.2 = y.2.1 + prime * y.2.2 := by
    unfold encode at heq
    rw [h₀] at heq
    apply mul_left_cancel₀ (show prime - 1 ≠ 0 by omega)
    omega
  have h₁ : x.2.1 = y.2.1 := by
    apply eq_of_emod_eq_of_mem_interval (by omega) hwidth₁ hx₁lo hx₁hi hy₁lo hy₁hi
    have d := congrArg (fun z : ℤ => z % prime) hnext
    simpa [Int.add_emod, Int.mul_emod] using d
  have h₂ : x.2.2 = y.2.2 := by
    rw [h₁] at hnext
    apply mul_left_cancel₀ (show prime ≠ 0 by omega)
    omega
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

/-- A common bounded support allows recovery of the joint digit multiset. -/
private theorem digit_multiset_eq {prime : ℤ} {lo hi : ℤ × ℤ × ℤ}
    (hprime : 1 < prime) (hwidth₀ : hi.1 - lo.1 < prime - 1)
    (hwidth₁ : hi.2.1 - lo.2.1 < prime)
    {U V : Multiset (ℤ × ℤ × ℤ)} {B B' : Multiset ℤ}
    (hU : ∀ z ∈ U, inBox lo hi z) (hV : ∀ z ∈ V, inBox lo hi z)
    (hUcard : U.card < (prime - 1).toNat) (hVcard : V.card < (prime - 1).toNat)
    (h : U.map (encode prime) + (prime - 1).toNat • B =
      V.map (encode prime) + (prime - 1).toNat • B') : U = V := by
  let f := encode prime
  have hmap : U.map f = V.map f :=
    top_layer_eq (by simpa using hUcard) (by simpa using hVcard) h
  have injU : Set.InjOn f {z | z ∈ U} := fun _ hx _ hy hex =>
    decode_unique hprime hwidth₀ hwidth₁ (hU _ hx) (hU _ hy) hex
  have injV : Set.InjOn f {z | z ∈ V} := fun _ hx _ hy hex =>
    decode_unique hprime hwidth₀ hwidth₁ (hV _ hx) (hV _ hy) hex
  apply Multiset.ext'
  intro z
  by_cases hu : z ∈ U
  · have hz : f z ∈ V.map f := hmap ▸ Multiset.mem_map_of_mem f hu
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hz
    have hyz := decode_unique hprime hwidth₀ hwidth₁ (hV y hy) (hU z hu) he
    subst y
    rw [← Multiset.count_map_eq_count f U injU z hu, hmap,
      Multiset.count_map_eq_count f V injV z hy]
  · have hv : z ∉ V := by
      intro hv
      have hz : f z ∈ U.map f := hmap.symm ▸ Multiset.mem_map_of_mem f hv
      obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hz
      have hyz := decode_unique hprime hwidth₀ hwidth₁ (hU y hy) (hV z hv) he
      exact hu (hyz ▸ hy)
    exact (Multiset.count_eq_zero.mpr hu).trans (Multiset.count_eq_zero.mpr hv).symm


end SoSpectral

open Finset
open scoped BigOperators Pointwise
namespace SoSpectral

private def powerSlice (m t e : ℕ) (D : Finset ℕ) (c : ℕ) : Finset ℕ :=
  if c ≤ e then divisorSlice m D (t ^ (e - c)) else ∅

private theorem slice_subset (m t e : ℕ) (D : Finset ℕ) (c : ℕ) :
    powerSlice m t e D c ⊆ m.divisors := by
  unfold powerSlice
  split_ifs <;> simp [divisorSlice]

private def component (m t e : ℕ) (D : Finset ℕ) (i c : ℕ) : ℤ :=
  intValue m (powerSlice m t e D c) i

private def digitsAt (m t e : ℕ) (D : Finset ℕ) (i : ℕ) : ℤ × ℤ × ℤ :=
  (component m t e D i 0, component m t e D i 1, component m t e D i 2)

private def decodeLayer (m t e : ℕ) (D : Finset ℕ) : Multiset (ℤ × ℤ × ℤ) :=
  ∑ i ∈ m.divisors, (m / i).totient • {digitsAt m t e D i}

private theorem decodeLayer_card (m t e : ℕ) (D : Finset ℕ) :
    (decodeLayer m t e D).card = m := by
  rw [decodeLayer, card_weighted, Nat.sum_div_divisors, Nat.sum_totient]

private theorem top_value {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2) (D : Finset ℕ)
    (hD : D ⊆ (m * t ^ e).divisors) {i : ℕ} (hi : i ∣ m) :
    intValue (m * t ^ e) D (i * t ^ e) = encode t (digitsAt m t e D i) := by
  rw [intValue_tensor hm (pow_pos ht.pos _) hmt D hD hi (dvd_refl _), Nat.sum_divisors_prime_pow ht]
  have hterm {j : ℕ} (hj : j < e + 1) :
      intRam (t ^ e / t ^ j) (t ^ e) * intValue m (divisorSlice m D (t ^ j)) i =
        localEntry t e (e - j) * component m t e D i (e - j) := by
    have hj' : j ≤ e := by omega
    rw [Nat.pow_div hj' ht.pos,
      intRam_at_multiple (pow_pos ht.pos _) (Nat.pow_dvd_pow _ (Nat.sub_le ..)),
      localEntry_top_eq_totient ht (Nat.sub_le ..)]
    simp [component, powerSlice, Nat.sub_sub_self hj']
  rw [sum_congr rfl (fun j hj => hterm (mem_range.mp hj))]
  rcases he with rfl | rfl
  · simp only [encode, digitsAt, sum_range_succ, sum_range_zero, Nat.reduceSub,
      zero_add, localEntry]
    have hzero : component m t 1 D i 2 = 0 := by simp [component, powerSlice, intValue]
    rw [hzero]
    norm_num
    ring
  · simp only [encode, digitsAt, sum_range_succ, sum_range_zero, Nat.reduceSub,
      zero_add, localEntry]
    norm_num
    ring

private theorem top_layer {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2)
    (D : Finset ℕ) (hD : D ⊆ (m * t ^ e).divisors) :
    tensorLayer m (t ^ e) D (t ^ e) = (decodeLayer m t e D).map (encode t) := by
  rw [decodeLayer, map_weighted, tensorLayer]
  apply sum_congr rfl
  intro i hi
  rw [top_value hm ht hmt he D hD (Nat.dvd_of_mem_divisors hi)]

private theorem spectrum_decompose {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2)
    (D : Finset ℕ) (hD : D ⊆ (m * t ^ e).divisors) :
    ∃ B : Multiset ℤ, intSpectrum (m * t ^ e) D =
      (decodeLayer m t e D).map (encode t) + (t - 1) • B := by
  rw [intSpectrum_layers hmt, Nat.sum_divisors_prime_pow ht, sum_range_succ,
    Nat.div_self (pow_pos ht.pos _), Nat.totient_one, one_nsmul, top_layer hm ht hmt he D hD]
  refine ⟨∑ j ∈ range e, t ^ (e - j - 1) • tensorLayer m (t ^ e) D (t ^ j), ?_⟩
  rw [add_comm, smul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j < e := mem_range.mp hj
  have hsub : e - j = (e - j - 1) + 1 := by omega
  rw [Nat.pow_div (by omega) ht.pos, hsub, Nat.totient_prime_pow_succ ht, Nat.add_sub_cancel]
  rw [← mul_nsmul, Nat.mul_comm]

private theorem component_bounds {m t e : ℕ} (hm : 0 < m)
    (D : Finset ℕ) (i c : ℕ) :
    component m t e D m c - m ≤ component m t e D i c ∧
      component m t e D i c ≤ component m t e D m c := by
  unfold component
  rw [intValue_top hm _ (slice_subset m t e D c)]
  exact intValue_bounds hm _ (slice_subset m t e D c) i

private theorem degree_component_bounds {m t e : ℕ} (hm : 0 < m)
    (D : Finset ℕ) (c : ℕ) :
    0 ≤ component m t e D m c ∧ component m t e D m c ≤ m := by
  unfold component
  rw [intValue_top hm _ (slice_subset m t e D c)]
  exact rowDegree_nonneg_le _ (slice_subset m t e D c)

private theorem degree_digits_eq {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2)
    (hbig : m < t - 1) {D E : Finset ℕ}
    (hD : D ⊆ (m * t ^ e).divisors) (hE : E ⊆ (m * t ^ e).divisors)
    (hs : intSpectrum (m * t ^ e) D = intSpectrum (m * t ^ e) E) :
    digitsAt m t e D m = digitsAt m t e E m := by
  have hpos := mul_pos hm (pow_pos ht.pos e)
  have hh := degree_eq_of_intSpectrum_eq hpos hD hE hs
  rw [← intValue_top hpos D hD, ← intValue_top hpos E hE,
    top_value hm ht hmt he D hD (dvd_refl _), top_value hm ht hmt he E hE (dvd_refl _)] at hh
  have hp : (1 : ℤ) < t := by exact_mod_cast ht.one_lt
  have hb : (m : ℤ) < (t : ℤ) - 1 := by omega
  have hbox (S : Finset ℕ) : inBox (0, 0, 0) (m, m, m) (digitsAt m t e S m) := by
    exact ⟨(degree_component_bounds hm S 0).1, (degree_component_bounds hm S 0).2,
      (degree_component_bounds hm S 1).1, (degree_component_bounds hm S 1).2,
      (degree_component_bounds hm S 2).1, (degree_component_bounds hm S 2).2⟩
  exact decode_unique hp (show (m : ℤ) - 0 < (t : ℤ) - 1 by omega)
    (show (m : ℤ) - 0 < t by omega) (hbox D) (hbox E) hh

private theorem layer_eq {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2)
    (hbig : m < t - 1) {D E : Finset ℕ}
    (hD : D ⊆ (m * t ^ e).divisors) (hE : E ⊆ (m * t ^ e).divisors)
    (hs : intSpectrum (m * t ^ e) D = intSpectrum (m * t ^ e) E) :
    decodeLayer m t e D = decodeLayer m t e E := by
  have hh := degree_digits_eq hm ht hmt he hbig hD hE hs
  obtain ⟨BD, hBD⟩ := spectrum_decompose hm ht hmt he D hD
  obtain ⟨BE, hBE⟩ := spectrum_decompose hm ht hmt he E hE
  rw [hBD, hBE] at hs
  let hi := digitsAt m t e D m
  let lo : ℤ × ℤ × ℤ := (hi.1 - m, hi.2.1 - m, hi.2.2 - m)
  have hpoint (S : Finset ℕ) (hS : digitsAt m t e S m = hi)
      (z : ℤ × ℤ × ℤ) (hz : z ∈ decodeLayer m t e S) : inBox lo hi z := by
    obtain ⟨i, _, hz'⟩ := Multiset.mem_sum.mp hz
    have hz'' := Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hz')
    subst z
    have hi₀ := component_bounds (t := t) (e := e) hm S i 0
    have hi₁ := component_bounds (t := t) (e := e) hm S i 1
    have hi₂ := component_bounds (t := t) (e := e) hm S i 2
    have hS₀ : component m t e S m 0 = hi.1 := congrArg Prod.fst hS
    have hS₁ : component m t e S m 1 = hi.2.1 := congrArg (fun x => x.2.1) hS
    have hS₂ : component m t e S m 2 = hi.2.2 := congrArg (fun x => x.2.2) hS
    rw [hS₀] at hi₀
    rw [hS₁] at hi₁
    rw [hS₂] at hi₂
    exact ⟨hi₀.1, hi₀.2, hi₁.1, hi₁.2, hi₂.1, hi₂.2⟩
  have hp : (1 : ℤ) < t := by exact_mod_cast ht.one_lt
  have hb : (m : ℤ) < (t : ℤ) - 1 := by omega
  have htn : ((t : ℤ) - 1).toNat = t - 1 := by omega
  have w₀ : hi.1 - lo.1 < (t : ℤ) - 1 := by dsimp [lo]; omega
  have w₁ : hi.2.1 - lo.2.1 < (t : ℤ) := by dsimp [lo]; omega
  have hc (S : Finset ℕ) : (decodeLayer m t e S).card < ((t : ℤ) - 1).toNat := by
    rw [decodeLayer_card, htn]
    exact hbig
  exact digit_multiset_eq hp w₀ w₁ (hpoint D rfl) (hpoint E hh.symm)
    (hc D) (hc E) (by simpa only [htn] using hs)

private theorem slice_spectra_eq {m t e : ℕ} {D E : Finset ℕ}
    (h : decodeLayer m t e D = decodeLayer m t e E) {c : ℕ} (hc : c ≤ 2) :
    intSpectrum m (powerSlice m t e D c) = intSpectrum m (powerSlice m t e E c) := by
  have h₀ := congrArg (Multiset.map Prod.fst) h
  have h₁ := congrArg (Multiset.map (fun x => x.2.1)) h
  have h₂ := congrArg (Multiset.map (fun x => x.2.2)) h
  interval_cases c
  · simpa only [decodeLayer, map_weighted, digitsAt, intSpectrum, component] using h₀
  · simpa only [decodeLayer, map_weighted, digitsAt, intSpectrum, component] using h₁
  · simpa only [decodeLayer, map_weighted, digitsAt, intSpectrum, component] using h₂

/-- A prime or squared prime can be appended under the degree and multiplicity gap.
The base hypothesis includes the possibility of a uniform loop in a slice. -/
theorem spectrumInjective_large_prime {m t e : ℕ} (hm : 0 < m) (ht : t.Prime)
    (hmt : m.Coprime (t ^ e)) (he : e = 1 ∨ e = 2)
    (hbig : m < t - 1)
    (hbase : ∀ ⦃D E : Finset ℕ⦄, D ⊆ m.divisors → E ⊆ m.divisors →
      intSpectrum m D = intSpectrum m E → D = E) :
    spectrumInjective (m * t ^ e) := by
  intro D E hDp hEp hsp
  have hpos := mul_pos hm (pow_pos ht.pos e)
  have hD := hDp.trans (proper_subset_divisors hpos)
  have hE := hEp.trans (proper_subset_divisors hpos)
  rw [ordinarySpectrum_eq_intSpectrum hpos D hD, ordinarySpectrum_eq_intSpectrum hpos E hE] at hsp
  have hs := Multiset.map_injective Int.cast_injective hsp
  have hl := layer_eq hm ht hmt he hbig hD hE hs
  have hslice (c : ℕ) (hc : c ≤ 2) :
      powerSlice m t e D c = powerSlice m t e E c :=
    hbase (slice_subset m t e D c) (slice_subset m t e E c) (slice_spectra_eq hl hc)
  ext d
  by_cases hd : d ∈ (m * t ^ e).divisors
  · rw [Nat.divisors_mul] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow ht _).mp hb
    have he' : e ≤ 2 := by omega
    have hh := hslice (e - j) ((Nat.sub_le ..).trans he')
    simp only [powerSlice, Nat.sub_le, ite_true, Nat.sub_sub_self hj] at hh
    have heq := congrArg (fun s : Finset ℕ => a ∈ s) hh
    simpa only [divisorSlice, mem_filter, ha, true_and] using Iff.of_eq heq
  · exact ⟨fun h => (hd (hD h)).elim, fun h => (hd (hE h)).elim⟩

end SoSpectral

open Finset
open scoped BigOperators
namespace SoSpectral

private def subsets : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | a :: as => subsets as ++ (subsets as).map (insert a)

private theorem mem_subsets {D : Finset ℕ} {ls : List ℕ} (h : D ⊆ ls.toFinset) :
    D ∈ subsets ls := by
  induction ls generalizing D with
  | nil =>
    have he : D = ∅ := Finset.subset_empty.mp h
    simp [he, subsets]
  | cons a ls ih =>
    rw [subsets, List.mem_append]
    by_cases ha : a ∈ D
    · right
      refine List.mem_map.mpr ⟨D.erase a, ih ?_, insert_erase ha⟩
      intro x hx
      have hne := (mem_erase.mp hx).1
      have hh := h (mem_erase.mp hx).2
      simpa only [List.toFinset_cons, mem_insert, hne, false_or] using hh
    · left
      apply ih
      intro x hx
      have hne : x ≠ a := fun he => ha (he ▸ hx)
      simpa only [List.toFinset_cons, mem_insert, hne, false_or] using h hx

private def intMoment (l : Multiset ℤ) (k : ℕ) : ℤ :=
  (l.map (· ^ k)).sum

private theorem intMoment_weighted {α : Type*} (s : Finset α) (w : α → ℕ) (v : α → ℤ)
    (k : ℕ) :
    intMoment (∑ i ∈ s, w i • ({v i} : Multiset ℤ)) k = ∑ i ∈ s, (w i : ℤ) * v i ^ k := by
  unfold intMoment
  rw [map_weighted]
  change Multiset.sumAddMonoidHom _ = _
  rw [map_sum]
  simp only [map_nsmul, Multiset.coe_sumAddMonoidHom, Multiset.sum_singleton, nsmul_eq_mul]

private def baseKey (m : ℕ) (ls : List ℕ) (D : Finset ℕ) : List ℤ :=
  [1, 2, 3, 4, 5].map fun k =>
    (ls.map fun g => (Nat.totient (m / g) : ℤ) * (intValue m D g) ^ k).sum

private theorem baseKey_eq (m : ℕ) (ls : List ℕ) (hls : ls.Nodup) (h : ls.toFinset = m.divisors)
    (D : Finset ℕ) :
    baseKey m ls D = [1, 2, 3, 4, 5].map (intMoment (intSpectrum m D)) := by
  unfold baseKey
  apply List.map_congr_left
  intro k _
  rw [intSpectrum, intMoment_weighted, ← h]
  exact (List.sum_toFinset _ hls).symm

private theorem base_of_key {m : ℕ} (ls : List ℕ) (hn : ls.Nodup) (hls : ls.toFinset = m.divisors)
    (hkey : ((subsets ls).map (baseKey m ls)).Nodup)
    {D E : Finset ℕ} (hD : D ⊆ m.divisors) (hE : E ⊆ m.divisors)
    (h : intSpectrum m D = intSpectrum m E) : D = E := by
  apply List.inj_on_of_nodup_map hkey (mem_subsets (hls.symm ▸ hD)) (mem_subsets (hls.symm ▸ hE))
  rw [baseKey_eq _ _ hn hls, baseKey_eq _ _ hn hls, h]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- These three internal premises include divisors equal to the order, so they
-- apply directly to the possibly looped slices of the extension theorem.
theorem base15 {D E : Finset ℕ} (hD : D ⊆ (15 : ℕ).divisors) (hE : E ⊆ (15 : ℕ).divisors) :
    intSpectrum 15 D = intSpectrum 15 E → D = E := by
  exact base_of_key [1, 3, 5, 15] (by decide) (by decide) (by decide +kernel) hD hE

theorem base45 {D E : Finset ℕ} (hD : D ⊆ (45 : ℕ).divisors) (hE : E ⊆ (45 : ℕ).divisors) :
    intSpectrum 45 D = intSpectrum 45 E → D = E := by
  exact base_of_key [1, 3, 5, 9, 15, 45] (by decide) (by decide) (by decide +kernel) hD hE

theorem base75 {D E : Finset ℕ} (hD : D ⊆ (75 : ℕ).divisors) (hE : E ⊆ (75 : ℕ).divisors) :
    intSpectrum 75 D = intSpectrum 75 E → D = E := by
  exact base_of_key [1, 3, 5, 15, 25, 75] (by decide) (by decide) (by decide +kernel) hD hE

end SoSpectral
