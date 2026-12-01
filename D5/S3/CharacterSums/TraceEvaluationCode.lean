/- GID: D5/S3/CharacterSums/TraceEvaluationCode
   generality: G
   mirror-B: D5/B/S3/CharacterSums/TraceEvaluationCode
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Frobenius support, dimension, fibers and dual of the trace evaluation code. -/

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! Trace evaluation of degree-bounded polynomials over an extension of finite fields.
Frobenius exponent orbits describe the image and its reflected dual. -/

open scoped BigOperators Polynomial

namespace D5.S3.CharacterSums.TraceEvaluationCode

section Moments

variable {F : Type*} [Field F] [Fintype F]

/-- The last interpolation label. Label zero is reserved for the constant term. -/
abbrev last (F : Type*) [Fintype F] : ℕ := Fintype.card F - 1

noncomputable def interpolate (u : F → F) : F[X] :=
  by
  classical
  exact Lagrange.interpolate Finset.univ id u

@[simp] private theorem eval_interpolate (u : F → F) (x : F) :
    (interpolate u).eval x = u x := by
  classical
  exact Lagrange.eval_interpolate_at_node u (fun _ _ _ _ h => h) (Finset.mem_univ x)

private theorem interpolate_natDegree_lt (u : F → F) :
    (interpolate u).natDegree < Fintype.card F := by
  classical
  by_cases h : interpolate u = 0
  · simpa [h] using (Fintype.card_pos : 0 < Fintype.card F)
  apply (Polynomial.natDegree_lt_iff_degree_lt h).mpr
  simpa [interpolate] using
    Lagrange.degree_interpolate_lt u (s := Finset.univ) (v := id) (fun _ _ _ _ h => h)

private theorem interpolate_eq_of_eval (P : F[X]) (hP : P.natDegree < Fintype.card F)
    (u : F → F) (hu : ∀ x, P.eval x = u x) : interpolate u = P := by
  classical
  symm
  unfold interpolate
  apply Lagrange.eq_interpolate_of_eval_eq u (fun _ _ _ _ h => h)
  · rw [Finset.card_univ]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
  · exact fun x _ => hu x

/-- The positive power sum includes zero without altering the sum over units. -/
private theorem sum_pow_pos (n : ℕ) (hn : 0 < n) :
    (∑ x : F, x ^ n) = if last F ∣ n then -1 else 0 := by
  classical
  let val : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  have hval : Finset.univ.map val = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, val, IsUnit] using (isUnit_iff_ne_zero (a := x))
  calc
    (∑ x : F, x ^ n) = ∑ x ∈ Finset.univ \ {0}, x ^ n := by
      rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr (Finset.mem_univ (0 : F))),
        Finset.sum_singleton, zero_pow hn.ne', add_zero]
    _ = ∑ x : Fˣ, (x ^ n : F) := by rw [← hval, Finset.sum_map]; rfl
    _ = _ := FiniteField.sum_pow_units F n

private noncomputable def moment (u : F → F) (e : ℕ) : F := ∑ x : F, u x * x ^ e

private theorem moment_eq_sum (u : F → F) (e : ℕ) :
    moment u e = ∑ j ∈ Finset.range (Fintype.card F),
      (interpolate u).coeff j * (∑ x : F, x ^ (j + e)) := by
  have hu (x : F) : u x = ∑ j ∈ Finset.range (Fintype.card F),
      (interpolate u).coeff j * x ^ j := by
    calc
      u x = (interpolate u).eval x := (eval_interpolate u x).symm
      _ = _ := by
        conv_lhs => rw [(interpolate u).as_sum_range' _ (interpolate_natDegree_lt u)]
        simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  unfold moment
  simp_rw [hu, Finset.sum_mul, mul_assoc, ← pow_add]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

private theorem sum_pow_reflection (j e : ℕ) (hj : j ≤ last F) (he : e < last F) :
    (∑ x : F, x ^ (j + e)) = if j = last F - e then -1 else 0 := by
  by_cases h : j + e = 0
  · have hne : j ≠ last F - e := by omega
    simp [h, hne]
  rw [sum_pow_pos _ (Nat.pos_of_ne_zero h)]
  have hiff : last F ∣ j + e ↔ j = last F - e := by
    constructor
    · rintro ⟨k, hk⟩
      have hk1 : k = 1 := by
        by_contra hne
        have hk0 : k ≠ 0 := by intro h0; apply h; simpa [h0] using hk
        have hk2 : 2 ≤ k := by omega
        have hle := Nat.mul_le_mul_left (last F) hk2
        omega
      simp [hk1] at hk
      omega
    · intro hje
      have : j + e = last F := by omega
      simp [this]
  simp [hiff]

/-- Interior moments read the reflected coefficient, and the zeroth moment reads only the
coefficient at the last label. -/
private theorem moment_lt_last (u : F → F) (e : ℕ) (he : e < last F) :
    moment u e = -(interpolate u).coeff (last F - e) := by
  rw [moment_eq_sum, Finset.sum_eq_single (last F - e)]
  · rw [sum_pow_reflection _ _ (Nat.sub_le ..) he, ite_eq_left rfl, mul_neg_one]
  · intro j hj hne
    have : j ≤ last F := by
      have := Finset.mem_range.mp hj
      unfold last
      omega
    rw [sum_pow_reflection _ _ this he, ite_eq_right hne, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by
      have := Nat.sub_le (last F) e
      have hc : 0 < Fintype.card F := Fintype.card_pos
      unfold last at *
      omega))).elim

private theorem moment_zero (u : F → F) :
    moment u 0 = -(interpolate u).coeff (last F) :=
  moment_lt_last u 0 (by have := Fintype.one_lt_card (α := F); unfold last; omega)

omit [Field F] in
private theorem of_dvd_add_last (j : ℕ) (hj : j ≤ last F) :
    last F ∣ j + last F ↔ j = 0 ∨ j = last F := by
  constructor
  · intro hd
    have hd := (Nat.dvd_sub hd (dvd_refl (last F)))
    by_cases hz : j = 0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm hj (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (by simpa using hd)))
  · rintro (rfl | rfl) <;> simp

/-- The moment at the last label reads the sum of the constant and last coefficients. -/
private theorem moment_last (u : F → F) :
    moment u (last F) = -((interpolate u).coeff 0 + (interpolate u).coeff (last F)) := by
  classical
  have hn : 0 < last F := by have := Fintype.one_lt_card (α := F); unfold last; omega
  have hN : last F ∈ Finset.range (Fintype.card F) := Finset.mem_range.mpr (by
    have hc : 0 < Fintype.card F := Fintype.card_pos
    unfold last
    omega)
  have h0 : 0 ∈ (Finset.range (Fintype.card F)).erase (last F) :=
    Finset.mem_erase.mpr ⟨hn.ne, Finset.mem_range.mpr Fintype.card_pos⟩
  rw [moment_eq_sum, ← Finset.sum_erase_add _ _ hN, ← Finset.sum_erase_add _ _ h0]
  have hrest : (∑ j ∈ ((Finset.range (Fintype.card F)).erase (last F)).erase 0,
      (interpolate u).coeff j * ∑ x : F, x ^ (j + last F)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hj0, hjN, hjq⟩ := Finset.mem_erase.mp hj |>.imp_right Finset.mem_erase.mp
    have hjle : j ≤ last F := by
      have := Finset.mem_range.mp hjq
      unfold last
      omega
    rw [sum_pow_pos _ (by omega)]
    simp [of_dvd_add_last j hjle, hj0, hjN]
  rw [hrest, zero_add, sum_pow_pos _ (by omega), sum_pow_pos _ (by omega)]
  simp [dvd_add, add_comm]

section TracePairing

variable {K : Type*} [Field K] [Algebra K F]
  [FiniteDimensional K F] [Algebra.IsSeparable K F]

/-- Orthogonality to all trace monomials of a fixed degree is exactly one moment constraint. -/
private theorem trace_pairing_iff_moment (u : F → K) (e : ℕ) :
    (∀ a : F, (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) = 0) ↔
      moment (algebraMap K F ∘ u) e = 0 := by
  have h (a : F) : (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) =
      Algebra.trace K F (moment (algebraMap K F ∘ u) e * a) := by
    rw [moment, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    change u x * Algebra.trace K F (a * x ^ e) =
      Algebra.trace K F ((algebraMap K F (u x) * x ^ e) * a)
    rw [mul_right_comm, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
  simp_rw [h]
  refine ⟨fun hz => ?_, fun hz a => by simp [hz]⟩
  apply (traceForm_nondegenerate K F).1 _ _
  simpa only [Algebra.traceForm_apply] using hz

/-- For degree bounds below the last label, the reflected coefficients are exactly the
constraints for orthogonality to the trace image. -/
private theorem trace_dual_lt_last (u : F → K) (r : ℕ) (hr : r < last F) :
    (∀ e ≤ r, ∀ a : F, (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) = 0) ↔
      ∀ e ≤ r, (interpolate (algebraMap K F ∘ u)).coeff (last F - e) = 0 := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  rw [trace_pairing_iff_moment, moment_lt_last _ _ (he.trans_lt hr), neg_eq_zero]

/-- At the last label, the additional constraint kills the constant coefficient as well. -/
private theorem trace_dual_last (u : F → K) :
    (∀ e ≤ last F, ∀ a : F, (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) = 0) ↔
      u = 0 := by
  constructor
  · intro h
    have hz (e) (he : e ≤ last F) :=
      (trace_pairing_iff_moment u e).mp (h e he)
    have htop : (interpolate (algebraMap K F ∘ u)).coeff (last F) = 0 := by
      simpa [moment_zero] using hz 0 (Nat.zero_le _)
    have hconst : (interpolate (algebraMap K F ∘ u)).coeff 0 = 0 := by
      simpa [moment_last, htop] using hz (last F) le_rfl
    have hinterp : interpolate (algebraMap K F ∘ u) = 0 := by
      ext j
      rw [Polynomial.coeff_zero]
      by_cases hj : j ≤ last F
      · by_cases hj0 : j = 0
        · simpa [hj0] using hconst
        have he : last F - j < last F := by omega
        have hh := hz (last F - j) he.le
        have hrefl : last F - (last F - j) = j := by omega
        rwa [moment_lt_last _ _ he, hrefl, neg_eq_zero] at hh
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have := interpolate_natDegree_lt (algebraMap K F ∘ u)
        unfold last at hj
        omega
    funext x
    apply (algebraMap K F).injective
    have hh := eval_interpolate (algebraMap K F ∘ u) x
    simpa [hinterp] using hh.symm
  · rintro rfl
    simp

end TracePairing

end Moments

section Orbits

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

/-- Reduce positive exponents into `1,…,N`, preserving their value at zero as well. -/
def reduceLabel (N n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % N + 1

private theorem reduceLabel_le {N : ℕ} (hN : 0 < N) (n : ℕ) : reduceLabel N n ≤ N := by
  unfold reduceLabel
  split
  · omega
  · have := Nat.mod_lt (n - 1) hN
    omega

private theorem reduceLabel_eq_self {N n : ℕ} (hn : n ≤ N) : reduceLabel N n = n := by
  rcases n with _ | n
  · rfl
  · have h : n < N := by omega
    simp [reduceLabel, Nat.mod_eq_of_lt h]

private theorem pow_reduceLabel (x : F) (n : ℕ) :
    x ^ reduceLabel (last F) n = x ^ n := by
  rcases n with _ | n
  · rfl
  by_cases hx : x = 0
  · subst x
    simp [reduceLabel]
  have hdecomp : n + 1 = (n % last F + 1) + last F * (n / last F) := by
    have := Nat.mod_add_div n (last F)
    omega
  conv_rhs => rw [hdecomp, pow_add, pow_mul,
    FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]
  simp [reduceLabel]

private theorem last_pos : 0 < last F := by
  have := Fintype.one_lt_card (α := F)
  unfold last
  omega

local notation "k" => Fintype.card K
local notation "m" => Module.finrank K F

private noncomputable def frob (i : ℕ) : F →ₐ[K] F :=
  FiniteField.frobeniusAlgHom K F ^ i

omit [Fintype F] in
private theorem frob_apply (i : ℕ) (x : F) : frob (K := K) i x = x ^ (k ^ i) := by
  rw [frob, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

variable (K F) in
/-- The labels in all Frobenius orbits that meet `0,…,r`. -/
noncomputable def orbitLabels (r : ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)) ×ˢ (Finset.range m)).image
    fun ei => reduceLabel (last F) (ei.1 * k ^ ei.2)

private theorem mem_orbitLabels {r j : ℕ} :
    j ∈ orbitLabels K F r ↔ ∃ e ≤ r, ∃ i < m, reduceLabel (last F) (e * k ^ i) = j := by
  simp only [orbitLabels, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨e, i, ⟨he, hi⟩, rfl⟩
    exact ⟨e, he, i, hi, rfl⟩
  · rintro ⟨e, he, i, hi, rfl⟩
    exact ⟨e, i, ⟨he, hi⟩, rfl⟩

private theorem orbitLabels_le_last {r j : ℕ} (hj : j ∈ orbitLabels K F r) : j ≤ last F := by
  obtain ⟨e, _, i, _, rfl⟩ := (mem_orbitLabels (K := K) (F := F)).mp hj
  exact reduceLabel_le last_pos _

private theorem mem_orbitLabels_of_le {r e : ℕ} (he : e ≤ r) (hN : e ≤ last F) :
    e ∈ orbitLabels K F r := by
  refine (mem_orbitLabels (K := K) (F := F)).mpr ⟨e, he, 0, Module.finrank_pos, ?_⟩
  simpa using reduceLabel_eq_self hN

/-- At the last cutoff all interpolation labels occur. -/
theorem orbitLabels_last_card :
    (orbitLabels K F (last F)).card = Fintype.card F := by
  have h : orbitLabels K F (last F) = Finset.range (Fintype.card F) := by
    ext j
    have hq : 0 < Fintype.card F := Fintype.card_pos
    rw [Finset.mem_range]
    constructor
    · intro hj
      have h := orbitLabels_le_last hj
      unfold last at h
      omega
    · intro hj
      have h : j ≤ last F := by unfold last; omega
      exact mem_orbitLabels_of_le h h
  rw [h, Finset.card_range]

/-- Frobenius moves a moment along the orbit of its exponent. -/
private theorem moment_reduceLabel_frobenius (u : F → K) (e i : ℕ) :
    moment (algebraMap K F ∘ u) (reduceLabel (last F) (e * k ^ i)) =
      (moment (algebraMap K F ∘ u) e) ^ (k ^ i) := by
  rw [← frob_apply (K := K)]
  simp only [moment, map_sum, map_mul, Function.comp_apply, AlgHom.commutes, map_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_reduceLabel, frob_apply, ← pow_mul, Nat.mul_comm e]

private theorem reduceLabel_last_mul (i : ℕ) :
    reduceLabel (last F) (last F * (i + 1)) = last F := by
  have hN : 0 < last F := last_pos
  have hpos := Nat.mul_pos hN (Nat.succ_pos i)
  have h : last F * (i + 1) - 1 = (last F - 1) + last F * i := by
    rw [Nat.mul_succ]
    omega
  simp [reduceLabel, hpos.ne', h, Nat.add_mod, Nat.mod_eq_of_lt (show last F - 1 < last F by omega),
    show last F - 1 + 1 = last F by omega]

/-- An exponent strictly below the last label cannot reach it under Frobenius. -/
private theorem reduceLabel_frobenius_lt_last (e i : ℕ) (he : e < last F) :
    reduceLabel (last F) (e * k ^ i) < last F := by
  refine lt_of_le_of_ne (reduceLabel_le last_pos _) ?_
  intro heq
  have hv (x : F) : x ^ (e * k ^ i) = x ^ (last F) := by
    rw [← pow_reduceLabel, heq]
  have hk := Fintype.card_pos (α := K)
  have hpow : 0 < k ^ i := pow_pos hk _
  have hlast := reduceLabel_last_mul (F := F) ((k ^ i) - 1)
  rw [show k ^ i - 1 + 1 = k ^ i by omega] at hlast
  have h (x : F) : frob (K := K) i (x ^ e) = frob (K := K) i (x ^ (last F)) := by
    have hpoweq := pow_reduceLabel x (last F * k ^ i)
    rw [hlast] at hpoweq
    rw [frob_apply, frob_apply, ← pow_mul, ← pow_mul, hv]
    exact hpoweq
  have heval (x : F) := (frob (K := K) (F := F) i).injective (h x)
  have hsum := congrArg (fun f : F → F => ∑ x : F, f x) (funext heval)
  change (∑ x : F, x ^ e) = ∑ x : F, x ^ (last F) at hsum
  rw [FiniteField.sum_pow_lt_card_sub_one F e he, sum_pow_pos _ last_pos,
    ite_eq_left (dvd_refl _)] at hsum
  exact neg_ne_zero.mpr one_ne_zero hsum.symm

/-- For a proper cutoff, take the reflection of every supported label. The reflected
zero label is the last label. None of these constraints targets the constant coefficient. -/
private theorem trace_dual_reflected_orbits [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (u : F → K) (r : ℕ) (hr : r < last F) :
    (∀ e ≤ r, ∀ a : F, (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) = 0) ↔
      ∀ j ∈ orbitLabels K F r, (interpolate (algebraMap K F ∘ u)).coeff (last F - j) = 0 := by
  constructor
  · intro h j hj
    obtain ⟨e, he, i, _, rfl⟩ := (mem_orbitLabels (K := K) (F := F)).mp hj
    have hm := (trace_pairing_iff_moment u e).mp (h e he)
    have hz : moment (algebraMap K F ∘ u) (reduceLabel (last F) (e * k ^ i)) = 0 := by
      rw [moment_reduceLabel_frobenius, hm, zero_pow (pow_pos Fintype.card_pos _).ne']
    rwa [moment_lt_last _ _ (reduceLabel_frobenius_lt_last (K := K) e i (he.trans_lt hr)),
      neg_eq_zero] at hz
  · intro h
    apply (trace_dual_lt_last u r hr).mpr
    exact fun e he => h e (mem_orbitLabels_of_le he (he.trans hr.le))

end Orbits

section Image

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

local notation "k" => Fintype.card K
local notation "m" => Module.finrank K F

variable (K F) in
/-- Evaluate a polynomial of degree at most `r`, then take the coordinatewise field trace. -/
noncomputable def traceEval (r : ℕ) : Polynomial.degreeLT F (r + 1) →ₗ[K] (F → K) where
  toFun P x := Algebra.trace K F (P.val.eval x)
  map_add' P Q := funext fun x => by simp
  map_smul' c P := funext fun x => by
    change Algebra.trace K F ((c • P.val).eval x) = c • Algebra.trace K F (P.val.eval x)
    simp [Polynomial.eval_smul]

noncomputable abbrev traceCode (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] (r : ℕ) := LinearMap.range (traceEval K F r)

variable (K F) in
private noncomputable def orbitSpan (r : ℕ) : Submodule F (F → F) :=
  Submodule.span F (Set.range (fun j : orbitLabels K F r => (fun x : F => x ^ j.val)))

private theorem mem_orbitSpan_monomial {r j : ℕ} (hj : j ∈ orbitLabels K F r) :
    (fun x : F => x ^ j) ∈ orbitSpan K F r :=
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

private theorem trace_monomial_expansion (e : ℕ) (a : F) :
    (fun x : F => algebraMap K F (Algebra.trace K F (a * x ^ e))) =
      ∑ i : Fin m, (a ^ (k ^ (i : ℕ))) •
        (fun x : F => x ^ reduceLabel (last F) (e * k ^ (i : ℕ))) := by
  funext x
  rw [FiniteField.algebraMap_trace_eq_sum_pow, ← Fin.sum_univ_eq_sum_range,
    Nat.card_eq_fintype_card]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pow_reduceLabel, mul_pow, pow_mul]

private theorem trace_monomial_mem_orbitSpan {r e : ℕ} (he : e ≤ r) (a : F) :
    (fun x : F => algebraMap K F (Algebra.trace K F (a * x ^ e))) ∈ orbitSpan K F r := by
  rw [trace_monomial_expansion]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (mem_orbitSpan_monomial
    ((mem_orbitLabels (K := K) (F := F)).mpr ⟨e, he, i, i.isLt, rfl⟩))

omit [Fintype F] in
private theorem polynomial_monomial_mem_degreeLT {r e : ℕ} (he : e ≤ r) (a : F) :
    Polynomial.monomial e a ∈ Polynomial.degreeLT F (r + 1) := by
  rw [Polynomial.mem_degreeLT]
  exact (Polynomial.degree_monomial_le e a).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le he))

private theorem trace_monomial_mem_code {r e : ℕ} (he : e ≤ r) (a : F) :
    (fun x : F => Algebra.trace K F (a * x ^ e)) ∈ traceCode K F r := by
  refine ⟨⟨Polynomial.monomial e a, polynomial_monomial_mem_degreeLT he a⟩, ?_⟩
  funext x
  simp [traceEval, Polynomial.eval_monomial]

omit [Fintype F] in
private theorem natDegree_lt_of_mem_degreeLT {r : ℕ} (P : Polynomial.degreeLT F (r + 1)) :
    P.val.natDegree < r + 1 := by
  by_cases h : P.val = 0
  · simp [h]
  exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr (Polynomial.mem_degreeLT.mp P.prop)

omit [Fintype K] [Fintype F] in
private theorem traceEval_sum (r : ℕ) (P : Polynomial.degreeLT F (r + 1)) (x : F) :
    traceEval K F r P x = ∑ e ∈ Finset.range (r + 1),
      Algebra.trace K F (P.val.coeff e * x ^ e) := by
  have h := P.val.as_sum_range' _ (natDegree_lt_of_mem_degreeLT P)
  change Algebra.trace K F (P.val.eval x) = _
  conv_lhs => rw [h]
  simp [Polynomial.eval_finsetSum, map_sum, Polynomial.eval_monomial]

private theorem embed_trace_mem_orbitSpan {r : ℕ} (P : Polynomial.degreeLT F (r + 1)) :
    (algebraMap K F ∘ traceEval K F r P) ∈ orbitSpan K F r := by
  have h : (algebraMap K F ∘ traceEval K F r P) =
      ∑ e ∈ Finset.range (r + 1),
        (fun x : F => algebraMap K F (Algebra.trace K F (P.val.coeff e * x ^ e))) := by
    funext x
    simp [traceEval_sum, map_sum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun e he =>
    trace_monomial_mem_orbitSpan (Nat.lt_succ_iff.mp (Finset.mem_range.mp he)) _

omit [Fintype F] in
private theorem frob_linearIndependent [Finite F] :
    LinearIndependent F (fun i : Fin m => (frob (K := K) (F := F) i.val).toLinearMap) :=
  (linearIndependent_algHom_toLinearMap K F F).comp _
    (FiniteField.bijective_frobeniusAlgHom_pow K F).injective

/-- Over the extension field, the span of the embedded trace code has precisely the
monomial basis indexed by the supported orbits. -/
private theorem span_traceCode_eq_orbitSpan (r : ℕ) :
    Submodule.span F (Set.range (fun u : traceCode K F r => algebraMap K F ∘ u.val)) =
      orbitSpan K F r := by
  classical
  let W := Submodule.span F (Set.range (fun u : traceCode K F r => algebraMap K F ∘ u.val))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, ⟨P, rfl⟩⟩, rfl⟩
    exact embed_trace_mem_orbitSpan P
  change orbitSpan K F r ≤ W
  apply Submodule.span_le.mpr
  rintro v ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨e, he, i, hi, rfl⟩ := (mem_orbitLabels (K := K) (F := F)).mp hj
  by_contra hnot
  obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let v (l : Fin m) : F → F := fun x => x ^ reduceLabel (last F) (e * k ^ l.val)
  have heq : (∑ l : Fin m, φ (v l) • (frob (K := K) (F := F) l.val).toLinearMap) = 0 := by
    ext a
    have hmem : (fun x : F => algebraMap K F (Algebra.trace K F (a * x ^ e))) ∈ W :=
      Submodule.subset_span ⟨⟨_, trace_monomial_mem_code he a⟩, rfl⟩
    have hzero : φ (fun x : F => algebraMap K F (Algebra.trace K F (a * x ^ e))) = 0 := by
      have hmap := Submodule.mem_map_of_mem (f := φ) hmem
      rwa [hφW, Submodule.mem_bot] at hmap
    rw [trace_monomial_expansion, map_sum] at hzero
    simpa [v, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      frob_apply, mul_comm] using hzero
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (frob_linearIndependent (K := K) (F := F))) (fun l => φ (v l)) heq ⟨i, hi⟩
  exact hφ hcoeff

end Image

section Dimension

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

local notation "k" => Fintype.card K
local notation "m" => Module.finrank K F

private theorem interpolate_monomial_sum {r : ℕ} (c : orbitLabels K F r → F) :
    interpolate (∑ j : orbitLabels K F r, c j • (fun x : F => x ^ j.val)) =
      ∑ j : orbitLabels K F r, Polynomial.monomial j.val (c j) := by
  apply interpolate_eq_of_eval
  · have h := Polynomial.natDegree_sum_le_of_forall_le Finset.univ
      (fun j : orbitLabels K F r => Polynomial.monomial j.val (c j))
      (fun j _ => (Polynomial.natDegree_monomial_le (c j)).trans (orbitLabels_le_last j.prop))
    have hc : 0 < Fintype.card F := Fintype.card_pos
    unfold last at h
    omega
  · intro x
    simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]

private theorem orbitMonomials_linearIndependent (r : ℕ) :
    LinearIndependent F (fun j : orbitLabels K F r => (fun x : F => x ^ j.val)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := interpolate_monomial_sum c
  rw [hc, show interpolate (0 : F → F) = 0 by
    apply interpolate_eq_of_eval
    · simpa using (Fintype.card_pos : 0 < Fintype.card F)
    · simp] at h
  have hcoeff := congrArg (fun P : F[X] => P.coeff j.val) h.symm
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro i _ hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    simp [Polynomial.coeff_monomial, hne]
  · simp

private theorem span_embed_finBasis (r : ℕ) :
    Submodule.span F (Set.range (fun i : Fin (Module.finrank K (traceCode K F r)) =>
      algebraMap K F ∘ (Module.finBasis K (traceCode K F r) i).val)) =
    Submodule.span F (Set.range (fun u : traceCode K F r => algebraMap K F ∘ u.val)) := by
  classical
  let b := Module.finBasis K (traceCode K F r)
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun F).mpr
  refine ⟨fun i => algebraMap K F (b.repr u i), ?_⟩
  funext x
  let g : traceCode K F r →ₗ[K] K := (LinearMap.proj x).comp (traceCode K F r).subtype
  have h := congrArg g (b.sum_repr u)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  have hmap := congrArg (algebraMap K F) h
  rw [map_sum] at hmap
  simpa only [map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, g, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype, b]
    using hmap

/-- The trace dimension is the number of supported exponent labels. -/
theorem finrank_traceCode (r : ℕ) :
    Module.finrank K (traceCode K F r) = (orbitLabels K F r).card := by
  let b := Module.finBasis K (traceCode K F r)
  have hb : LinearIndependent F (fun i => algebraMap K F ∘ (b i).val) :=
    linearIndependent_algebraMap_comp_iff.mpr
      (b.linearIndependent.map' (traceCode K F r).subtype (by simp))
  have h := finrank_span_eq_card hb
  rw [span_embed_finBasis, span_traceCode_eq_orbitSpan, orbitSpan,
    finrank_span_eq_card (orbitMonomials_linearIndependent r), Fintype.card_coe,
    Fintype.card_fin] at h
  exact h.symm

private theorem mem_orbitSpan_iff (u : F → F) (r : ℕ) :
    u ∈ orbitSpan K F r ↔ ∀ j ∉ orbitLabels K F r, (interpolate u).coeff j = 0 := by
  classical
  constructor
  · intro hu j hj
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
    rw [← hc, interpolate_monomial_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ j := fun h => hj (h ▸ i.prop)
    simp [Polynomial.coeff_monomial, hne]
  · intro hu
    apply (Submodule.mem_span_range_iff_exists_fun F).mpr
    refine ⟨fun i => (interpolate u).coeff i.val, ?_⟩
    funext x
    rw [Finset.sum_apply, ← eval_interpolate u x]
    conv_rhs => rw [(interpolate u).as_sum_range' _ (interpolate_natDegree_lt u)]
    simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [Finset.sum_coe_sort (orbitLabels K F r) (fun j => (interpolate u).coeff j * x ^ j)]
    apply Finset.sum_subset
    · intro j hj
      have := orbitLabels_le_last hj
      have hc : 0 < Fintype.card F := Fintype.card_pos
      unfold last at this
      exact Finset.mem_range.mpr (by omega)
    · intro j _ hj
      simp [hu j hj]

/-- An evaluation word over the base field lifts precisely when its interpolant is supported
on the selected labels. Descent uses a scalar of trace one. -/
theorem mem_traceCode_iff_orbit_support [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (u : F → K) (r : ℕ) :
    u ∈ traceCode K F r ↔
      ∀ j ∉ orbitLabels K F r, (interpolate (algebraMap K F ∘ u)).coeff j = 0 := by
  classical
  rw [← mem_orbitSpan_iff]
  constructor
  · intro hu
    rw [← span_traceCode_eq_orbitSpan]
    exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
  · intro hu
    rw [← span_traceCode_eq_orbitSpan] at hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
    have htr : ∃ a : F, Algebra.trace K F a = 1 := by
      suffices hsurj : Function.Surjective (Algebra.trace K F) from hsurj 1
      apply LinearMap.surjective_of_ne_zero
      intro hz
      have h := (traceForm_nondegenerate K F).1 (1 : F) (fun x => by
        simp [Algebra.traceForm_apply, hz])
      exact one_ne_zero h
    obtain ⟨a, ha⟩ := htr
    have hsum : (∑ v : traceCode K F r, Algebra.trace K F (a * c v) • v.val) = u := by
      funext x
      have h := congrArg (fun w : F → F => Algebra.trace K F (a * w x)) hc
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h ⊢
      rw [Finset.mul_sum, map_sum, mul_comm a, ← Algebra.smul_def, map_smul, ha, smul_eq_mul,
        mul_one] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro v _
      rw [← mul_assoc, mul_comm (a * c v) _, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [← hsum]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ v.prop

/-- Every nonempty fiber of the degree-cutoff trace map has the same cardinality. -/
theorem card_traceEval_fiber (r : ℕ) (u : F → K) (hu : u ∈ traceCode K F r) :
    Nat.card {P : Polynomial.degreeLT F (r + 1) // traceEval K F r P = u} =
      k ^ (m * (r + 1) - (orbitLabels K F r).card) := by
  obtain ⟨P, rfl⟩ := hu
  let ev := traceEval K F r
  let e : {Q : Polynomial.degreeLT F (r + 1) // ev Q = ev P} ≃ LinearMap.ker ev :=
    { toFun := fun Q => ⟨Q.val - P, by simp [LinearMap.mem_ker, Q.prop]⟩
      invFun := fun Q => ⟨Q.val + P, by simp [LinearMap.mem_ker.mp Q.prop]⟩
      left_inv := fun Q => Subtype.ext (sub_add_cancel Q.val P)
      right_inv := fun Q => Subtype.ext (add_sub_cancel_right Q.val P) }
  have hdom : Module.finrank K (Polynomial.degreeLT F (r + 1)) = m * (r + 1) := by
    rw [← Module.finrank_mul_finrank K F,
      Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F _), Fintype.card_fin]
  let : Module.Finite K (Polynomial.degreeLT F (r + 1)) :=
    Module.Finite.trans F _
  have hdim := ev.finrank_range_add_finrank_ker
  change Module.finrank K (traceCode K F r) + Module.finrank K (LinearMap.ker ev) =
    Module.finrank K (Polynomial.degreeLT F (r + 1)) at hdim
  rw [finrank_traceCode, hdom] at hdim
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    show Module.finrank K (LinearMap.ker ev) = m * (r + 1) - (orbitLabels K F r).card by omega]

end Dimension

section Dual

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

/-- The dual of the degree-cutoff trace code for the coordinatewise dot product. -/
def IsTraceDual (r : ℕ) (u : F → K) : Prop :=
  ∀ v ∈ traceCode K F r, (∑ x : F, u x * v x) = 0

private theorem isTraceDual_iff_monomials (r : ℕ) (u : F → K) :
    IsTraceDual r u ↔
      ∀ e ≤ r, ∀ a : F, (∑ x : F, u x * Algebra.trace K F (a * x ^ e)) = 0 := by
  constructor
  · intro h e he a
    exact h _ (trace_monomial_mem_code he a)
  · intro h v hv
    obtain ⟨P, rfl⟩ := hv
    simp_rw [traceEval_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e he => h e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he)) _

/-- The reflected support test for the actual trace code at every proper degree cutoff. -/
private theorem isTraceDual_iff_reflected_orbits (r : ℕ) (hr : r < last F) (u : F → K) :
    IsTraceDual r u ↔
      ∀ j ∈ orbitLabels K F r, (interpolate (algebraMap K F ∘ u)).coeff (last F - j) = 0 := by
  rw [isTraceDual_iff_monomials, trace_dual_reflected_orbits u r hr]

/-- The last coefficient vanishes at every proper cutoff. At an interior label, the
constraint is exactly membership of its reflection in the supported orbits. -/
private theorem isTraceDual_iff_interior (r : ℕ) (hr : r < last F) (u : F → K) :
    IsTraceDual r u ↔ (interpolate (algebraMap K F ∘ u)).coeff (last F) = 0 ∧
      ∀ j, 0 < j → j < last F → last F - j ∈ orbitLabels K F r →
        (interpolate (algebraMap K F ∘ u)).coeff j = 0 := by
  rw [isTraceDual_iff_reflected_orbits r hr]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (mem_orbitLabels_of_le (Nat.zero_le r) (Nat.zero_le _)), ?_⟩
    intro j hj hjN hmem
    have hrefl : last F - (last F - j) = j := by omega
    simpa only [hrefl] using h (last F - j) hmem
  · rintro ⟨hlast, hinterior⟩ j hj
    by_cases hj0 : j = 0
    · simpa [hj0] using hlast
    obtain ⟨e, he, i, _, rfl⟩ := (mem_orbitLabels (K := K) (F := F)).mp hj
    have hjlt := reduceLabel_frobenius_lt_last (K := K) (F := F) e i (he.trans_lt hr)
    have hrefl : last F - (last F - reduceLabel (last F) (e * Fintype.card K ^ i)) =
        reduceLabel (last F) (e * Fintype.card K ^ i) := by omega
    exact hinterior _ (by omega) (by omega) (by simpa only [hrefl] using hj)

variable (K F) in
/-- The constant orbit and the interior labels whose reflections miss the trace support. -/
noncomputable def dualOrbitLabels (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (last F)).filter fun j => j = 0 ∨ last F - j ∉ orbitLabels K F r

/-- The coefficient support of the dual at a proper cutoff is exactly the allowed support
defined by the reflected orbits. -/
theorem isTraceDual_iff_orbit_support (r : ℕ) (hr : r < last F) (u : F → K) :
    IsTraceDual r u ↔
      ∀ j ∉ dualOrbitLabels K F r, (interpolate (algebraMap K F ∘ u)).coeff j = 0 := by
  classical
  rw [isTraceDual_iff_interior r hr]
  simp only [dualOrbitLabels, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨htop, hint⟩ j hj
    rcases lt_trichotomy j (last F) with hlt | heq | hgt
    · have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj ⟨hlt, Or.inl h⟩)
      have hmem : last F - j ∈ orbitLabels K F r := by
        by_contra hn
        exact hj ⟨hlt, Or.inr hn⟩
      exact hint j hj0 hlt hmem
    · simpa only [heq] using htop
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := interpolate_natDegree_lt (algebraMap K F ∘ u)
      unfold last at hgt
      omega
  · intro h
    refine ⟨h (last F) (by simp), ?_⟩
    intro j hj hjN hmem
    exact h j (by simp [hj.ne', hmem])

/-- At the last cutoff the trace code has zero dual. -/
theorem isTraceDual_last (u : F → K) : IsTraceDual (last F) u ↔ u = 0 :=
  (isTraceDual_iff_monomials (last F) u).trans (trace_dual_last u)

end Dual

end D5.S3.CharacterSums.TraceEvaluationCode
