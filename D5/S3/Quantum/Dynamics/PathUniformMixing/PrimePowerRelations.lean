/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Cyclotomic.Roots]
   utility: none
   digest: Prime-power cyclotomic coefficient periodicity and folded integer relations. -/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Integer relations among symmetric primitive-root pairs at odd prime-power moduli. -/

open Polynomial
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations

private theorem coeff_geom_mul {p h : ℕ} (hh : 0 < h) (Q : ℚ[X])
    (hQ : Q.natDegree < h) {j : ℕ} (hj : j < p * h) :
    ((∑ k ∈ Finset.range p, (X ^ h) ^ k) * Q).coeff j = Q.coeff (j % h) := by
  have hdiv : j / h < p := (Nat.div_lt_iff_lt_mul hh).2 hj
  have hrem : j % h < h := Nat.mod_lt _ hh
  have hj_eq : h * (j / h) + j % h = j := Nat.div_add_mod j h
  rw [Finset.sum_mul, finsetSum_coeff]
  simp_rw [← pow_mul]
  rw [Finset.sum_eq_single_of_mem (j / h) (Finset.mem_range.mpr hdiv)]
  · simpa only [Nat.mod_add_div] using coeff_X_pow_mul Q (h * (j / h)) (j % h)
  · intro k _ hk
    rw [coeff_X_pow_mul']
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hshift : h * k + h ≤ h * (j / h) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left h (Nat.succ_le_of_lt hlt)
      rw [ite_eq_left (by omega : h * k ≤ j)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have hshift : h * (j / h) + h ≤ h * k := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left h (Nat.succ_le_of_lt hgt)
      rw [ite_eq_right (by omega : ¬ h * k ≤ j)]

/-- A rational polynomial of degree below a prime power that vanishes at a primitive
root has coefficients periodic modulo the preceding prime power. -/
public theorem coeff_eq_coeff_mod_of_aeval_eq_zero {K : Type*} [Field K] [CharZero K]
    {p e : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (e + 1)))
    {P : ℚ[X]} (hP : P.degree < (p ^ (e + 1) : ℕ)) (hz : aeval ζ P = 0)
    {j : ℕ} (hj : j < p ^ (e + 1)) :
    P.coeff j = P.coeff (j % p ^ e) := by
  have hd : cyclotomic (p ^ (e + 1)) ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hζ (pow_pos hp.pos _)]
    exact minpoly.dvd ℚ ζ hz
  obtain ⟨Q, rfl⟩ := hd
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQ : Q.natDegree < p ^ e := by
    rw [degree_eq_natDegree (mul_ne_zero (cyclotomic_ne_zero _ _) hQ0),
      natDegree_mul (cyclotomic_ne_zero _ _) hQ0, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hp e] at hP
    norm_cast at hP
    have hsplit : p ^ e * (p - 1) + p ^ e = p ^ (e + 1) := by
      calc
        _ = p ^ e * ((p - 1) + 1) := (Nat.mul_succ _ _).symm
        _ = _ := by rw [Nat.sub_add_cancel hp.one_le, pow_succ]
    omega
  have hh : 0 < p ^ e := pow_pos hp.pos _
  have hq : p ^ (e + 1) = p * p ^ e := by rw [pow_succ']
  have hrem := Nat.mod_lt j hh
  have hremq := hrem.trans_le (Nat.le_mul_of_pos_left (p ^ e) hp.pos)
  rw [cyclotomic_prime_pow_eq_geom_sum hp,
    coeff_geom_mul hh Q hQ (hq ▸ hj), coeff_geom_mul hh Q hQ hremq,
    Nat.mod_mod]

/-- A polynomial with coefficients periodic modulo `h` below `p * h` vanishes
when the `h`-th power of the evaluation point is a nontrivial `p`-th root of unity. -/
public theorem aeval_eq_zero_of_coeff_eq_coeff_mod {K : Type*} [Field K] [CharZero K]
    {p h : ℕ} {ζ : K} (hζ : ζ ^ (h * p) = 1) (hne : ζ ^ h ≠ 1)
    {P : ℚ[X]} (hP : P.degree < (p * h : ℕ))
    (hcoeff : ∀ j < p * h, P.coeff j = P.coeff (j % h)) :
    aeval ζ P = 0 := by
  have hh : 0 < h := Nat.pos_of_ne_zero (fun hz => hne (by simp [hz]))
  let Q : ℚ[X] := ∑ r ∈ Finset.range h, monomial r (P.coeff r)
  have hQcoeff (r : ℕ) : Q.coeff r = if r < h then P.coeff r else 0 := by
    simp [Q, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hQ : Q.natDegree < h := by
    by_cases hzero : Q = 0
    · simpa [hzero] using hh
    · rw [natDegree_lt_iff_degree_lt hzero, degree_lt_iff_coeff_zero]
      intro j hj
      rw [hQcoeff, ite_eq_right (Nat.not_lt.mpr hj)]
  have hfactor : P = (∑ k ∈ Finset.range p, (X ^ h) ^ k) * Q := by
    ext j
    by_cases hj : j < p * h
    · rw [hcoeff j hj, coeff_geom_mul hh Q hQ hj, hQcoeff, ite_eq_left (Nat.mod_lt _ hh)]
    · rw [(degree_lt_iff_coeff_zero _ _).mp hP j (Nat.not_lt.mp hj),
        Finset.sum_mul, finsetSum_coeff]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hshift : h * k + h ≤ j := by
        rw [← Nat.mul_succ]
        exact (Nat.mul_le_mul_left h (Finset.mem_range.mp hk)).trans (by
          simpa only [Nat.mul_comm h p] using Nat.not_lt.mp hj)
      rw [← pow_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum : (∑ k ∈ Finset.range p, (ζ ^ h) ^ k) = 0 := by
    have hgeom := geom_sum_mul (ζ ^ h) p
    rw [← pow_mul, hζ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  rw [hfactor, map_mul, map_sum]
  simp only [map_pow, aeval_X, hsum, zero_mul]

/-- The indices of the even-index path eigenvalues, numbered from 1 through `q / 2`. -/
public abbrev PathIndex (q : ℕ) := ↥(Finset.Icc 1 (q / 2))

/-- The representative in the lower half of the pair of residues `j` and `-j` modulo `h`. -/
@[expose] public def foldedResidue (h j : ℕ) : ℕ :=
  min (j % h) (h - j % h)

private theorem index_bounds {q : ℕ} (i : PathIndex q) : 1 ≤ i.val ∧ i.val ≤ q / 2 :=
  Finset.mem_Icc.mp i.property

@[expose] public noncomputable def symmetricPoly {q : ℕ} (c : PathIndex q → ℤ) : ℚ[X] :=
  ∑ i, (monomial i.val (c i : ℚ) + monomial (q - i.val) (c i : ℚ))

public theorem aeval_symmetricPoly {q : ℕ} {K : Type*} [Field K] [CharZero K]
    (ζ : K) (c : PathIndex q → ℤ) :
    aeval ζ (symmetricPoly c) = ∑ i, (c i : K) * (ζ ^ i.val + ζ ^ (q - i.val)) := by
  simp [symmetricPoly, aeval_monomial, mul_add]

private theorem coeff_symmetricPoly_zero_or_ge {q j : ℕ} (c : PathIndex q → ℤ)
    (hj : j = 0 ∨ q ≤ j) : (symmetricPoly c).coeff j = 0 := by
  rw [symmetricPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hi := index_bounds i
  have hleft : i.val ≠ j := by omega
  have hright : q - i.val ≠ j := by omega
  simp [coeff_monomial, hleft, hright]

private theorem coeff_symmetricPoly_low {q : ℕ} (hq : Odd q) (c : PathIndex q → ℤ)
    (i : PathIndex q) : (symmetricPoly c).coeff i.val = (c i : ℚ) := by
  obtain ⟨u, hu⟩ := hq
  have hi := index_bounds i
  rw [symmetricPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · have hright : q - i.val ≠ i.val := by omega
    simp [coeff_monomial, hright]
  · intro k _ hk
    have hleft : k.val ≠ i.val := fun heq => hk (Subtype.ext heq)
    have hright : q - k.val ≠ i.val := by
      have hk := index_bounds k
      omega
    simp [coeff_monomial, hleft, hright]
  · simp

private theorem coeff_symmetricPoly_reflect {q j : ℕ} (hj : j ≤ q) (c : PathIndex q → ℤ) :
    (symmetricPoly c).coeff (q - j) = (symmetricPoly c).coeff j := by
  simp only [symmetricPoly, finsetSum_coeff, coeff_add, coeff_monomial]
  apply Finset.sum_congr rfl
  intro i _
  have hi := index_bounds i
  have hleft : (i.val = q - j) ↔ q - i.val = j := by omega
  have hright : (q - i.val = q - j) ↔ i.val = j := by omega
  simp only [hleft, hright, add_comm]

private theorem mod_reflect {h p j : ℕ} (hh : 0 < h) (hj : j ≤ p * h) :
    (p * h - j) % h = if j % h = 0 then 0 else h - j % h := by
  have hsum : ((p * h - j) % h + j % h) % h = 0 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hj, Nat.mul_mod_left]
  have hjmod := Nat.mod_lt j hh
  have href := Nat.mod_lt (p * h - j) hh
  by_cases hs : (p * h - j) % h + j % h < h
  · rw [Nat.mod_eq_of_lt hs] at hsum
    rw [ite_eq_left (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hs), Nat.mod_eq_of_lt (by omega)] at hsum
    rw [ite_eq_right (by omega)]
    omega

private theorem foldedResidue_reflect {h p j : ℕ} (hh : 0 < h) (hj : j ≤ p * h) :
    foldedResidue h (p * h - j) = foldedResidue h j := by
  unfold foldedResidue
  rw [mod_reflect hh hj]
  have hjmod := Nat.mod_lt j hh
  by_cases hjzero : j % h = 0
  · simp [hjzero]
  · rw [ite_eq_right hjzero, Nat.sub_sub_self hjmod.le, min_comm]

/-- The integer relations among the symmetric primitive-root pairs are exactly the
vectors constant on each nonzero folded residue class, with zero on the multiples of
the preceding prime power. Each class can be assigned its own integer coefficient. -/
public theorem sum_root_pairs_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ (e + 1))) :
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ c : PathIndex q → ℤ,
      (∑ i, (c i : K) * (ζ ^ i.val + ζ ^ (q - i.val))) = 0 ↔
        ∃ w : ℕ → ℤ, w 0 = 0 ∧ ∀ i, c i = w (foldedResidue h i.val) := by
  intro q h c
  have hq : q = p * h := by dsimp [q, h]; rw [pow_succ']
  have hqodd : Odd q := hpodd.pow
  have hh : 0 < h := pow_pos hp.pos _
  have hhhalf : h ≤ q / 2 := by
    have := Nat.mul_le_mul_right h hp.two_le
    omega
  have hqpos : 0 < q := pow_pos hp.pos _
  have hdegree : (symmetricPoly c).degree < (q : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    exact coeff_symmetricPoly_zero_or_ge c (Or.inr hj)
  rw [← aeval_symmetricPoly]
  constructor
  · intro hzero
    have hperiod (j : ℕ) (hj : j < q) :
        (symmetricPoly c).coeff j = (symmetricPoly c).coeff (j % h) :=
      coeff_eq_coeff_mod_of_aeval_eq_zero hp hζ hdegree hzero hj
    have hfold (i : PathIndex q) :
        (symmetricPoly c).coeff i.val = (symmetricPoly c).coeff (foldedResidue h i.val) := by
      have hi := index_bounds i
      have hr := Nat.mod_lt i.val hh
      rw [hperiod i.val (by omega), foldedResidue]
      by_cases hlow : i.val % h ≤ h - i.val % h
      · rw [min_eq_left hlow]
      · rw [min_eq_right (by omega)]
        have hpos : 0 < i.val % h := by omega
        have href : (q - i.val % h) % h = h - i.val % h := by
          rw [congrArg (fun n => (n - i.val % h) % h) hq, mod_reflect hh (by omega),
            Nat.mod_eq_of_lt hr, ite_eq_right hpos.ne']
        rw [← href, ← hperiod (q - i.val % h) (by omega),
          coeff_symmetricPoly_reflect (by omega)]
    let w (r : ℕ) : ℤ := if hr : r ∈ Finset.Icc 1 (q / 2) then c ⟨r, hr⟩ else 0
    refine ⟨w, by simp [w], fun i => ?_⟩
    have hrlt : foldedResidue h i.val < h :=
      (min_le_left _ _).trans_lt (Nat.mod_lt _ hh)
    have hcoeff := (coeff_symmetricPoly_low hqodd c i).symm.trans (hfold i)
    by_cases hrzero : foldedResidue h i.val = 0
    · rw [hrzero, coeff_symmetricPoly_zero_or_ge c (Or.inl rfl)] at hcoeff
      have hi0 : c i = 0 := by exact_mod_cast hcoeff
      simpa [hrzero, w] using hi0
    · have hr : foldedResidue h i.val ∈ Finset.Icc 1 (q / 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [coeff_symmetricPoly_low hqodd c ⟨_, hr⟩] at hcoeff
      simp only [w, dif_pos hr]
      exact_mod_cast hcoeff
  · rintro ⟨w, hwzero, hw⟩
    have hcoeff (j : ℕ) (hj : j < q) :
        (symmetricPoly c).coeff j = (w (foldedResidue h j) : ℚ) := by
      by_cases hzero : j = 0
      · subst j
        rw [coeff_symmetricPoly_zero_or_ge c (Or.inl rfl)]
        simp [foldedResidue, hwzero]
      by_cases hlow : j ≤ q / 2
      · let i : PathIndex q := ⟨j, Finset.mem_Icc.mpr ⟨by omega, hlow⟩⟩
        rw [coeff_symmetricPoly_low hqodd c i, hw i]
      · let i : PathIndex q := ⟨q - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have href : foldedResidue h (q - j) = foldedResidue h j := by
          rw [hq]
          exact foldedResidue_reflect hh (by omega)
        rw [← coeff_symmetricPoly_reflect hj.le, coeff_symmetricPoly_low hqodd c i, hw i]
        exact congrArg (fun r => (w r : ℚ)) href
    have hroot : ζ ^ (h * p) = 1 := by
      simpa only [h, ← pow_succ] using hζ.pow_eq_one
    have hnontrivial : ζ ^ h ≠ 1 := by
      intro hpow
      have hle := Nat.le_of_dvd hh ((hζ.pow_eq_one_iff_dvd h).mp hpow)
      have hlt : h < q := by
        rw [hq]
        have := Nat.mul_le_mul_right h hp.two_le
        omega
      exact (not_lt_of_ge hle) hlt
    apply aeval_eq_zero_of_coeff_eq_coeff_mod hroot hnontrivial (hq ▸ hdegree)
    intro j hj
    rw [← hq] at hj
    change (symmetricPoly c).coeff j = (symmetricPoly c).coeff (j % h)
    rw [hcoeff j hj, hcoeff (j % h) ((Nat.mod_lt _ hh).trans (by omega))]
    simp only [foldedResidue, Nat.mod_mod]

/-- The real frequencies of the even-index eigenvalues of the path on `q - 1` vertices. -/
@[expose] public noncomputable def frequency (q : ℕ) (i : PathIndex q) : ℝ :=
  2 * Real.cos (2 * Real.pi * i.val / q)

public theorem root_pair_eq_frequency {q : ℕ} (hq : q ≠ 0) (i : PathIndex q) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
    ζ ^ i.val + ζ ^ (q - i.val) = (frequency q i : ℂ) := by
  intro ζ
  have hi := index_bounds i
  have hqi : i.val ≤ q := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let θ := 2 * Real.pi * (i.val : ℝ) / q
  have hpos : ζ ^ i.val = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast [θ]
    congr 1
    ring
  have hneg : ζ ^ (q - i.val) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    have hexp : ((q - i.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / q) =
        2 * Real.pi * Complex.I + (-(θ : ℂ) * Complex.I) := by
      push_cast [Nat.cast_sub hqi, θ]
      field_simp
      ring
    change Complex.exp _ = _
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hpos, hneg, ← Complex.two_cos]
  simp [frequency, θ, Complex.ofReal_cos]

/-- The block indicators generate the full integer relation lattice of the real path
frequencies. The block indexed by `r` consists of the indices congruent to `r` or
`-r` modulo `h`, where `1 ≤ r ≤ h / 2`. Multiples of `h` lie in none of these blocks. -/
public theorem sum_frequencies_eq_zero_iff {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ c : PathIndex q → ℤ,
      (∑ i, (c i : ℝ) * frequency q i) = 0 ↔
        ∃ w : ℕ → ℤ, ∀ i, c i =
          ∑ r ∈ Finset.Icc 1 (h / 2), if r = foldedResidue h i.val then w r else 0 := by
  intro q h c
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hh : 0 < h := pow_pos hp.pos _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ (p ^ (e + 1)) := Complex.isPrimitiveRoot_exp q hq
  have hcast :
      (∑ i, (c i : ℂ) * (ζ ^ i.val + ζ ^ (q - i.val))) =
        ((∑ i, (c i : ℝ) * frequency q i : ℝ) : ℂ) := by
    simp only [root_pair_eq_frequency hq, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast, ζ]
  have hrelations := sum_root_pairs_eq_zero_iff hp hpodd hζ c
  rw [hcast, Complex.ofReal_eq_zero] at hrelations
  rw [hrelations]
  have hsum (w : ℕ → ℤ) (i : PathIndex q) :
      (∑ r ∈ Finset.Icc 1 (h / 2), if r = foldedResidue h i.val then w r else 0) =
        if foldedResidue h i.val = 0 then 0 else w (foldedResidue h i.val) := by
    have hbound : foldedResidue h i.val ≤ h / 2 := by
      have hmod := Nat.mod_lt i.val hh
      have hl := min_le_left (i.val % h) (h - i.val % h)
      have hr := min_le_right (i.val % h) (h - i.val % h)
      unfold foldedResidue
      omega
    simp only [Finset.sum_ite_eq', Finset.mem_Icc, hbound, and_true]
    by_cases hzero : foldedResidue h i.val = 0
    · simp [hzero]
    · simp [hzero, show 1 ≤ foldedResidue h i.val by omega]
  constructor
  · rintro ⟨w, hw0, hw⟩
    refine ⟨w, fun i => ?_⟩
    rw [hw i, hsum]
    split_ifs with hi
    · rw [hi, hw0]
    · rfl
  · rintro ⟨w, hw⟩
    exact ⟨fun r => if r = 0 then 0 else w r, by simp, fun i => (hw i).trans (hsum w i)⟩

/-- Each folded residue strictly between zero and the midpoint has `p` path indices. -/
public theorem card_folded_block {p h r : ℕ} (hr : 1 ≤ r) (hrlt : 2 * r < h) :
    (Finset.univ.filter (fun i : PathIndex (p * h) => foldedResidue h i.val = r)).card = p := by
  by_cases hp : p = 0
  · subst p
    have : IsEmpty (PathIndex (0 * h)) := ⟨fun i => by
      have hi := index_bounds i
      have hq : 0 * h / 2 = 0 := by simp
      omega⟩
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  let q := p * h
  change (Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r)).card = p
  have hh : 0 < h := by omega
  have hq : q = p * h := rfl
  have hqpos : 0 < q := Nat.mul_pos (Nat.pos_of_ne_zero hp) hh
  let x (k : Fin p) := r + h * k.val
  have hx (k : Fin p) : 0 < x k ∧ x k < q := by
    have hmul : h * k.val + h ≤ q := by
      rw [← Nat.mul_succ, hq, Nat.mul_comm p h]
      exact Nat.mul_le_mul_left h k.isLt
    dsimp [x]
    omega
  have hxmod (k : Fin p) : x k % h = r := by
    simp only [x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r < h by omega)]
  let f (k : Fin p) : PathIndex q :=
    ⟨min (x k) (q - x k), Finset.mem_Icc.mpr (by
      have hk := hx k
      omega)⟩
  have hfmod (k : Fin p) : foldedResidue h (f k).val = r := by
    change foldedResidue h (min (x k) (q - x k)) = r
    have hbase : foldedResidue h (x k) = r := by
      unfold foldedResidue
      rw [hxmod, min_eq_left (by omega)]
    by_cases hk : x k ≤ q - x k
    · rwa [min_eq_left hk]
    · rw [min_eq_right (by omega)]
      have href : foldedResidue h (q - x k) = foldedResidue h (x k) :=
        hq.symm ▸ foldedResidue_reflect hh (by have := (hx k).2; omega)
      exact href.trans hbase
  have hcard :
      (Finset.univ : Finset (Fin p)).card =
        (Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r)).card := by
    apply Finset.card_bij (fun k _ => f k)
    · intro k _
      simp [hfmod k]
    · intro k _ l _ heq
      have heqval := congrArg Subtype.val heq
      change min (x k) (q - x k) = min (x l) (q - x l) at heqval
      have hk := hx k
      have hl := hx l
      have hkl : x k = x l ∨ x k = q - x l := by omega
      rcases hkl with he | he
      · apply Fin.ext
        have hm : h * k.val = h * l.val := by simpa only [x, Nat.add_left_cancel_iff] using he
        exact Nat.eq_of_mul_eq_mul_left hh hm
      · have hr' : x k % h = h - r := by
          rw [he, hq, mod_reflect hh (by omega), hxmod, ite_eq_right (by omega)]
        rw [hxmod] at hr'
        omega
    · intro i hi
      have hclass : foldedResidue h i.val = r := (Finset.mem_filter.mp hi).2
      have hib := index_bounds i
      have himod := Nat.mod_lt i.val hh
      unfold foldedResidue at hclass
      have hres : i.val % h = r ∨ i.val % h = h - r := by omega
      have hpre (j : ℕ) (hj : j < q) (hmod : j % h = r) : ∃ k : Fin p, x k = j := by
        have hdiv : j / h < p := (Nat.div_lt_iff_lt_mul hh).2 (hq ▸ hj)
        refine ⟨⟨j / h, hdiv⟩, ?_⟩
        change r + h * (j / h) = j
        rw [← hmod, Nat.mod_add_div]
      rcases hres with hi₁ | hi₂
      · obtain ⟨k, hk⟩ := hpre i.val (by omega) hi₁
        refine ⟨k, Finset.mem_univ _, Subtype.ext ?_⟩
        change min (x k) (q - x k) = i.val
        rw [hk, min_eq_left (by omega)]
      · have hmod : (q - i.val) % h = r := by
          calc
            (q - i.val) % h = (p * h - i.val) % h := congrArg (fun n => (n - i.val) % h) hq
            _ = r := by
              rw [mod_reflect hh (by omega), hi₂, ite_eq_right (by omega),
                Nat.sub_sub_self (by omega)]
        obtain ⟨k, hk⟩ := hpre (q - i.val) (by omega) hmod
        refine ⟨k, Finset.mem_univ _, Subtype.ext ?_⟩
        change min (x k) (q - x k) = i.val
        rw [hk, Nat.sub_sub_self (by omega), min_eq_right (by omega)]
  simpa using hcard.symm

end D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
