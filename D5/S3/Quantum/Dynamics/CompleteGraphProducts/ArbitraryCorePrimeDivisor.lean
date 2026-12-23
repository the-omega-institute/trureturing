/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor
   mirror-E: none(waiver:all-orders-and-all-times-proof)
   anchors: []
   utility: none
   digest: Reciprocal coprimality gives a return floor after a prime-divisible extension. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor

/-! A prime-divisible extension preserves the reciprocal polynomial criterion
for a finite core of complete graphs. -/

set_option autoImplicit false
open Polynomial
open scoped Classical

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor

open D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor

/-- A prefix of shifted orders divisible by the same prime preserves the core's
reciprocal coprimality. The core can be empty. -/
private theorem coprime_divisible_prefix {p : ℕ} [Fact p.Prime] (core bs : List ℕ)
    (hcore : ∀ a ∈ core, 2 ≤ a) (hprefix : ∀ b ∈ bs, 2 ≤ b)
    (hdiv : ∀ b ∈ bs, p ∣ b)
    (hcop : IsCoprime ((listNumerator core).map (Int.castRingHom (ZMod p)))
      ((listNumerator core).reverse.map (Int.castRingHom (ZMod p)))) :
    IsCoprime ((listNumerator (bs ++ core)).map (Int.castRingHom (ZMod p)))
      ((listNumerator (bs ++ core)).reverse.map (Int.castRingHom (ZMod p))) := by
  induction bs with
  | nil => exact hcop
  | cons b tail ih =>
    have hb := hprefix b (List.mem_cons_self ..)
    have htail : ∀ c ∈ tail, 2 ≤ c :=
      fun c hc => hprefix c (List.mem_cons_of_mem _ hc)
    have hdivTail : ∀ c ∈ tail, p ∣ c :=
      fun c hc => hdiv c (List.mem_cons_of_mem _ hc)
    obtain ⟨hmap, hrev⟩ := listNumerator_reduction_cons (p := p) hb
      (List.forall_mem_append.mpr ⟨htail, hcore⟩) (hdiv b (List.mem_cons_self ..))
    change IsCoprime ((listNumerator (b :: (tail ++ core))).map (Int.castRingHom (ZMod p)))
      ((listNumerator (b :: (tail ++ core))).reverse.map (Int.castRingHom (ZMod p)))
    rw [hmap, hrev]
    exact (ih htail hdivTail).map (expand (ZMod p) b).toRingHom

/-- The one positive bound applies to every ordering, every vertex, and every
real time. A graph ordering is represented by `rest ++ [a]`, so the bound is
vacuous when the combined list is empty. -/
theorem productGraph_floor_of_coprime_core {p : ℕ} [Fact p.Prime] (core bs : List ℕ)
    (hcore : ∀ a ∈ core, 2 ≤ a) (hprefix : ∀ b ∈ bs, 2 ≤ b)
    (hdiv : ∀ b ∈ bs, p ∣ b)
    (hcop : IsCoprime ((listNumerator core).map (Int.castRingHom (ZMod p)))
      ((listNumerator core).reverse.map (Int.castRingHom (ZMod p)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (rest : List ℕ), (rest ++ [a]).Perm (core ++ bs) →
      ∀ (u : productVertex a rest) (t : ℝ), C ≤ ‖amplitude (productGraph a rest) u t‖ := by
  obtain hnil | ⟨rest₀, a₀, hrep⟩ := List.eq_nil_or_concat' (core ++ bs)
  · refine ⟨1, zero_lt_one, fun a rest hperm => ?_⟩
    have hlength := hperm.length_eq
    simp [hnil] at hlength
  have hcombined : ∀ b ∈ bs ++ core, 2 ≤ b :=
    List.forall_mem_append.mpr ⟨hprefix, hcore⟩
  have hperm₀ : (rest₀ ++ [a₀]).Perm (bs ++ core) := hrep ▸ List.perm_append_comm
  have hnonzero (t : ℝ) : listSpectrum (rest₀ ++ [a₀]) t ≠ 0 := by
    rw [listSpectrum_perm hperm₀]
    intro ht
    have heval := listNumerator_eval_eq_shift (bs ++ core) hcombined t
    rw [ht, mul_zero] at heval
    exact no_unit_root_of_coprime_reduction (Int.castRingHom (ZMod p))
      (listNumerator_monic_degree _ hcombined).1
      (coprime_divisible_prefix core bs hcore hprefix hdiv hcop)
      (z := phase t 1) (phase_norm t 1) heval
  obtain ⟨C, hC, hfloor⟩ := positive_floor_of_periodic_nonzero (listSpectrum (rest₀ ++ [a₀]))
    (by positivity) (listSpectrum_continuous _) (listSpectrum_periodic _) hnonzero
  refine ⟨C, hC, fun a rest hperm u t => ?_⟩
  rw [productGraph_amplitude_eq_listSpectrum, listSpectrum_perm hperm, hrep]
  exact hfloor t

/-- The published integral numerator and its reciprocal for two triangles. -/
private theorem two_triangles_pair :
    listNumerator [2, 2] = X ^ 2 * (X ^ 3 + C (2 : ℤ)) ^ 2 ∧
    (listNumerator [2, 2]).reverse = (1 + C (2 : ℤ) * X ^ 3) ^ 2 := by
  obtain ⟨hP, hR⟩ := listNumerator_singleton (a := 2) (by decide)
  have hPair : listNumerator [2, 2] = X ^ 2 * (X ^ 3 + C (2 : ℤ)) ^ 2 := by
    rw [listNumerator, hR, hP]
    norm_num [map_mul, map_pow, map_add, map_ofNat, expand_X, expand_C]
    ring
  refine ⟨hPair, ?_⟩
  rw [hPair, reverse_X_pow_mul, pow_two, reverse_mul_of_domain, reverse_add_C,
    natDegree_X_pow, reverse_X_pow_int, ← pow_two]

private theorem two_triangles_coprime {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    IsCoprime ((listNumerator [2, 2]).map (Int.castRingHom (ZMod p)))
      ((listNumerator [2, 2]).reverse.map (Int.castRingHom (ZMod p))) := by
  rw [two_triangles_pair.2, two_triangles_pair.1]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom, Int.cast_ofNat]
  let c : ZMod p := 2
  let T : (ZMod p)[X] := X ^ 3
  let R : (ZMod p)[X] := 1 + C c * T
  change IsCoprime (X ^ 2 * (T + C c) ^ 2) (R ^ 2)
  have hx : IsCoprime X R := by
    refine ⟨-C c * X ^ 2, 1, ?_⟩
    dsimp [R, T]
    ring
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with hp1 | heq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hp3 heq
  have hres : 1 - c ^ 2 ≠ 0 := by
    have h : 1 - c ^ 2 = -(3 : ZMod p) := by dsimp [c]; ring
    rw [h]
    exact neg_ne_zero.mpr hthree
  have hfactor : IsCoprime (T + C c) R := by
    let v : ZMod p := (1 - c ^ 2)⁻¹
    have hv : v * (1 - c ^ 2) = 1 := inv_mul_cancel₀ hres
    refine ⟨-C v * C c, C v, ?_⟩
    calc
      _ = C v * C (1 - c ^ 2) := by
        simp only [R, map_sub, map_one, map_pow]
        ring
      _ = 1 := by rw [← C_mul, hv, C_1]
  exact ((hx.pow_left (m := 2)).mul_left (hfactor.pow_left (m := 2))).pow_right

/-- Two triangles and any list of factors with shifted orders divisible by one
prime other than three have a common return floor across all orderings. -/
theorem two_triangles_prime_extension_floor {p : ℕ} [Fact p.Prime] (bs : List ℕ)
    (hprefix : ∀ b ∈ bs, 2 ≤ b) (hdiv : ∀ b ∈ bs, p ∣ b) (hp3 : p ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (rest : List ℕ), (rest ++ [a]).Perm ([2, 2] ++ bs) →
      ∀ (u : productVertex a rest) (t : ℝ), C ≤ ‖amplitude (productGraph a rest) u t‖ :=
  productGraph_floor_of_coprime_core [2, 2] bs (by simp) hprefix hdiv
    (two_triangles_coprime hp3)

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.ArbitraryCorePrimeDivisor
