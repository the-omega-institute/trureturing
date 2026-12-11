/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: none
   digest: Ordered generator tuples detect prime-power divisibility of a normal Cayley spectrum. -/

import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Init
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! Prime-power spectral divisibility for finite integral normal Cayley graphs,
as asked by Meagher, Monterde and Nguyen in *Sedentariness in Cayley graphs*,
arXiv:2611.00567v1, §9. -/

set_option autoImplicit false

open Matrix Polynomial
open scoped Matrix
namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerSpectrum

variable {n K : Type*} [Fintype n] [DecidableEq n]
variable [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
private theorem twisted_trace_integral (A T : Matrix n n K) (m t : ℕ)
    (hm : 0 < m) (ht : 0 < t) (hcomm : Commute A T) (hT : T ^ t = 1)
    (hA : ∀ a ∈ spectrum K A, ∃ z : ℤ, a = (z : K)) :
    IsIntegral ℤ (trace (A ^ m * T)) := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro μ hμ
  have hμ' : μ ∈ spectrum K (A ^ m * T) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ)
  have hp := spectrum.pow_mem_pow (A ^ m * T) t hμ'
  rw [(hcomm.pow_left m).mul_pow, hT, mul_one, ← pow_mul,
    spectrum.map_pow_of_pos A (Nat.mul_pos hm ht)] at hp
  obtain ⟨a, ha, heq⟩ := hp
  obtain ⟨z, hz⟩ := hA a ha
  apply IsIntegral.of_pow ht
  rw [← heq, hz]
  exact (isIntegral_intCast z).pow (m * t)

omit [CharZero K] [IsAlgClosed K] in
private theorem integral_spectrum_integer_matrix (C : Matrix n n ℤ)
    {a : K} (ha : a ∈ spectrum K (C.map (Int.castRingHom K))) :
    IsIntegral ℤ a := by
  have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
  rw [Matrix.charpoly_map] at h
  exact ⟨C.charpoly, C.charpoly_monic, by
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h⟩

omit [IsAlgClosed K] in
private theorem integer_of_rational_integral {q : ℚ} (hq : IsIntegral ℤ (q : K)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hq)

section Cayley
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (S : Set G) [DecidablePred (· ∈ S)]
variable (h1 : (1 : G) ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
variable (hn : ∀ g s : G, s ∈ S → g * s * g⁻¹ ∈ S)

abbrev adj (R : Type*) [Zero R] [One R] :=
  (SimpleGraph.mulCayley S).adjMatrix R

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ S)] in
include h1 hi in
private theorem adj_apply_iff (x y : G) :
    (SimpleGraph.mulCayley S).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, hs | hs⟩
    · exact hs
    · simpa using hi _ hs
  · intro hs
    refine ⟨?_, Or.inl hs⟩
    rintro rfl
    exact h1 (by simpa using hs)

omit [Fintype G] in
private theorem adj_left_invariant (R : Type*) [Zero R] [One R] (x y a : G) :
    adj S R (a * x) (a * y) = adj S R x y := by
  simp only [adj, SimpleGraph.adjMatrix_apply,
    SimpleGraph.mulCayley_adj_mul_iff_right]

omit [Fintype G] in
include h1 hi hn in
private theorem adj_right_invariant (R : Type*) [Zero R] [One R] (x y a : G) :
    adj S R (x * a) (y * a) = adj S R x y := by
  simp only [adj, SimpleGraph.adjMatrix_apply, adj_apply_iff S h1 hi]
  have h : (x * a)⁻¹ * (y * a) = a⁻¹ * (x⁻¹ * y) * a := by
    simp [mul_assoc]
  rw [h]
  have hiff : a⁻¹ * (x⁻¹ * y) * a ∈ S ↔ x⁻¹ * y ∈ S := by
    constructor
    · intro hs
      simpa [mul_assoc] using hn a _ hs
    · intro hs
      simpa using hn a⁻¹ _ hs
  simp only [hiff]

private theorem pow_left_invariant (R : Type*) [Semiring R] (m : ℕ) (x y a : G) :
    (adj S R ^ m) (a * x) (a * y) = (adj S R ^ m) x y := by
  induction m generalizing x y with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ ?_
    intro j
    change (adj S R ^ m) (a * x) j * adj S R j (a * y) =
      (adj S R ^ m) x (a⁻¹ * j) * adj S R (a⁻¹ * j) y
    have hj : a * (a⁻¹ * j) = j := by simp
    conv_lhs => rw [← hj]
    rw [ih, adj_left_invariant]

private def translation (R : Type*) [Zero R] [One R] (g : G) : Matrix G G R :=
  (Equiv.mulRight g⁻¹).permMatrix R

include h1 hi hn in
private theorem commute_translation (R : Type*) [Semiring R] (g : G) :
    Commute (adj S R) (translation R g) := by
  change adj S R * translation R g = translation R g * adj S R
  unfold translation Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext x y
  simp only [Matrix.submatrix_apply, id_eq, Equiv.mulRight_symm, inv_inv, Equiv.coe_mulRight]
  simpa [mul_assoc] using adj_right_invariant S h1 hi hn R (x * g⁻¹) y g

private theorem translation_finite_order (R : Type*) [Semiring R] (g : G) :
    ∃ t : ℕ, 0 < t ∧ translation R g ^ t = 1 := by
  let σ : Equiv.Perm G := Equiv.mulRight g⁻¹
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have hp (k : ℕ) : (σ.permMatrix R) ^ k = (σ ^ k).permMatrix R := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ', Matrix.permMatrix_mul]
  change (σ.permMatrix R) ^ orderOf σ = 1
  rw [hp, pow_orderOf_eq_one, Matrix.permMatrix_one]

private theorem trace_twist (R : Type*) [Semiring R] (m : ℕ) (g : G) :
    trace (adj S R ^ m * translation R g) =
      (Fintype.card G : R) * (adj S R ^ m) 1 g := by
  unfold translation Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, id_eq,
    Equiv.mulRight_symm, inv_inv, Equiv.coe_mulRight]
  have h (x : G) : (adj S R ^ m) x (x * g) = (adj S R ^ m) 1 g := by
    simpa using pow_left_invariant S R m 1 g x
  simp [h, nsmul_eq_mul]

/-- Cardinality of length-m walks from the identity to g in the actual Cayley graph. -/
private def endpointCount (m : ℕ) (g : G) : ℕ :=
  Fintype.card ↑{w : (SimpleGraph.mulCayley S).Walk 1 g | w.length = m}

private theorem pow_eq_count (R : Type*) [Semiring R] (m : ℕ) (x y : G) :
    (adj S R ^ m) x y = (endpointCount S m (x⁻¹ * y) : R) := by
  rw [← pow_left_invariant S R m x y x⁻¹]
  simpa only [endpointCount, inv_mul_cancel] using
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk (G := SimpleGraph.mulCayley S)
      (α := R) m 1 (x⁻¹ * y)

/-- Every eigenvalue in the algebraically closed scalar field is an integer cast. -/
def IntegralSpectrum (A : Matrix n n K) : Prop :=
  ∀ a ∈ spectrum K A, ∃ z : ℤ, a = (z : K)

/-- Every eigenvalue is the cast of an integer divisible by p ^ r. -/
def SpectrumDivisible (A : Matrix n n K) (p r : ℕ) : Prop :=
  ∀ a ∈ spectrum K A, ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : K)

omit [CharZero K] in
private theorem spectrum_smul_member [Nonempty n] (A : Matrix n n K) (q : K) {a : K}
    (ha : a ∈ spectrum K (q • A)) :
    ∃ b ∈ spectrum K A, q * b = a := by
  rw [spectrum.smul_eq_smul q A
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A)] at ha
  exact ha

omit [CharZero K] in
private theorem smul_member_spectrum [Nonempty n] (A : Matrix n n K) (q : K) {a : K}
    (ha : a ∈ spectrum K A) :
    q * a ∈ spectrum K (q • A) := by
  rw [spectrum.smul_eq_smul q A
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A)]
  exact ⟨a, ha, rfl⟩

omit [IsAlgClosed K] in
private theorem rational_divisibility {x y : ℤ} (hy : y ≠ 0)
    (h : IsIntegral ℤ ((x : K) / (y : K))) : y ∣ x := by
  have h' : IsIntegral ℤ (((x : ℚ) / (y : ℚ) : ℚ) : K) := by
    simpa using h
  obtain ⟨z, hz⟩ := integer_of_rational_integral h'
  refine ⟨z, ?_⟩
  have hz' := (eq_div_iff (by exact_mod_cast hy : (y : ℚ) ≠ 0)).mp hz
  exact_mod_cast (show (x : ℚ) = (y : ℚ) * (z : ℚ) by rw [mul_comm, hz'])

private theorem cancel_card_padic {p N c k : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    (h : p ^ k ∣ N * c) : p ^ (k - padicValNat p N) ∣ c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [padicValNat_dvd_iff_le (mul_ne_zero hN hc), padicValNat.mul hN hc] at h
    rw [padicValNat_dvd_iff_le hc]
    omega

include h1 hi hn in
private theorem forward_counts (p r m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hspec : SpectrumDivisible (adj S K) p r) :
    ∀ g : G, p ^ (r * m - padicValNat p (Fintype.card G)) ∣ endpointCount S m g := by
  intro g
  let q : K := ((p : K) ^ r)⁻¹
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hq : (p : K) ^ r ≠ 0 := pow_ne_zero _ hp
  have hNorm : IntegralSpectrum (q • adj S K) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := spectrum_smul_member (adj S K) q ha
    obtain ⟨z, ⟨w, hw⟩, hz⟩ := hspec b hb
    refine ⟨w, ?_⟩
    rw [← hab, hz, hw]
    simp [q, hq]
  obtain ⟨t, ht, hT⟩ := translation_finite_order K g
  have hc : Commute (q • adj S K) (translation K g) := by
    change (q • adj S K) * translation K g = translation K g * (q • adj S K)
    rw [Matrix.smul_mul, Matrix.mul_smul, (commute_translation S h1 hi hn K g).eq]
  have h := twisted_trace_integral (q • adj S K) (translation K g) m t hm ht hc hT hNorm
  rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul, trace_twist, pow_eq_count] at h
  have h' : IsIntegral ℤ
      (((Fintype.card G * endpointCount S m g : ℕ) : K) / ((p : K) ^ (r * m))) := by
    simpa [q, ← pow_mul, Nat.cast_mul, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hdiv : (p : ℤ) ^ (r * m) ∣ (Fintype.card G * endpointCount S m g : ℕ) := by
    apply rational_divisibility (K := K) (y := (p : ℤ) ^ (r * m))
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    · simpa using h'
  have hd : p ^ (r * m) ∣ Fintype.card G * endpointCount S m g := by
    exact_mod_cast hdiv
  exact cancel_card_padic Fintype.card_ne_zero hd

private theorem power_divisibility_converse {p r v : ℕ} [Fact p.Prime] (z : ℤ)
    (h : (p : ℤ) ^ (r * (v + 1) - v) ∣ z ^ (v + 1)) :
    (p : ℤ) ^ r ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hp := (padicValInt_dvd_iff (r * (v + 1) - v) (z ^ (v + 1))).mp h
    have hval := hp.resolve_left (pow_ne_zero _ hz)
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow] at hval
    apply (padicValInt_dvd_iff r z).mpr
    right
    rw [padicValInt]
    by_contra! hlt
    have hm := Nat.mul_le_mul_left (v + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ, Nat.mul_comm (v + 1) r] at hm
    omega

private theorem converse_counts (p r : ℕ) [Fact p.Prime]
    (hspec : IntegralSpectrum (adj S K))
    (hcount : ∀ g : G,
      p ^ (r * (padicValNat p (Fintype.card G) + 1) - padicValNat p (Fintype.card G)) ∣
        endpointCount S (padicValNat p (Fintype.card G) + 1) g) :
    SpectrumDivisible (adj S K) p r := by
  let v := padicValNat p (Fintype.card G)
  let m := v + 1
  let k := r * m - v
  let d : ℤ := (p : ℤ) ^ k
  have hd : d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdk : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hEntries (x y : G) : d ∣ (endpointCount S m (x⁻¹ * y) : ℤ) := by
    dsimp [d, k, m, v]
    exact_mod_cast (hcount (x⁻¹ * y))
  classical
  let C : Matrix G G ℤ := fun x y => Classical.choose (hEntries x y)
  have hC : C.map (Int.castRingHom K) = (d : K)⁻¹ • adj S K ^ m := by
    ext x y
    have hxy := Classical.choose_spec (hEntries x y)
    change (C x y : K) = (d : K)⁻¹ * (adj S K ^ m) x y
    rw [pow_eq_count, ← div_eq_inv_mul, eq_div_iff hdk]
    have hc : (endpointCount S m (x⁻¹ * y) : K) = (d : K) * (C x y : K) := by
      exact_mod_cast hxy
    rw [hc, mul_comm]
  intro a ha
  obtain ⟨z, hz⟩ := hspec a ha
  refine ⟨z, ?_, hz⟩
  have hpow := spectrum.pow_mem_pow (adj S K) m ha
  have hscaled := smul_member_spectrum (adj S K ^ m) (d : K)⁻¹ hpow
  rw [← hC] at hscaled
  have hint := integral_spectrum_integer_matrix C hscaled
  rw [hz, ← Int.cast_pow, ← div_eq_inv_mul] at hint
  have hg := rational_divisibility hd hint
  exact power_divisibility_converse z hg

private theorem val_prod_lower (p r : ℕ) [Fact p.Prime] (s : Multiset ℤ)
    (hnz : s.prod ≠ 0) (h : ∀ z ∈ s, r ≤ padicValInt p z) :
    r * s.card ≤ padicValInt p s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons, ne_eq, mul_eq_zero, not_or] at hnz
    have htail := ih hnz.2 (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, padicValInt.mul hnz.1 hnz.2, Multiset.card_cons, Nat.mul_succ]
    omega

private theorem val_prod_eq_iff (p r : ℕ) [Fact p.Prime] (s : Multiset ℤ)
    (hnz : s.prod ≠ 0) (h : ∀ z ∈ s, r ≤ padicValInt p z) :
    padicValInt p s.prod = r * s.card ↔ ∀ z ∈ s, padicValInt p z = r := by
  induction s using Multiset.induction_on with
  | empty => simp [padicValInt.one]
  | cons a s ih =>
    simp only [Multiset.prod_cons, ne_eq, mul_eq_zero, not_or] at hnz
    have htail : ∀ z ∈ s, r ≤ padicValInt p z :=
      fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have hlower := val_prod_lower p r s hnz.2 htail
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, padicValInt.mul hnz.1 hnz.2, Multiset.card_cons, Nat.mul_succ]
    constructor
    · intro heq z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · omega
      · have heq' : padicValInt p s.prod = r * s.card := by omega
        exact (ih hnz.2 htail).mp heq' z hz
    · intro heq
      have hea := heq a (Multiset.mem_cons_self _ _)
      have hes := (ih hnz.2 htail).mpr (fun z hz => heq z (Multiset.mem_cons_of_mem hz))
      omega

omit [CharZero K] [IsAlgClosed K] [Fintype G] in
private theorem adj_cast :
    (adj S ℤ).map (Int.castRingHom K) = adj S K := by
  ext x y
  simp only [adj, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split <;> simp

private theorem integer_roots (A : Matrix n n K) (hspec : IntegralSpectrum A) :
    ∃ s : Multiset ℤ, s.map (fun z : ℤ => (z : K)) = A.charpoly.roots ∧
      s.card = Fintype.card n ∧ (s.prod : K) = A.det ∧
      (∀ z : ℤ, z ∈ s ↔ (z : K) ∈ spectrum K A) := by
  classical
  let f (a : K) : ℤ := if h : a ∈ spectrum K A then Classical.choose (hspec a h) else 0
  have hf (a : K) (ha : a ∈ spectrum K A) : (f a : K) = a := by
    simpa [f, ha] using (Classical.choose_spec (hspec a ha)).symm
  have hroot (a : K) : a ∈ A.charpoly.roots ↔ a ∈ spectrum K A :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).trans
      Matrix.mem_spectrum_iff_isRoot_charpoly.symm
  let s := A.charpoly.roots.map f
  have hmap : s.map (fun z : ℤ => (z : K)) = A.charpoly.roots := by
    dsimp [s]
    rw [Multiset.map_map]
    calc
      _ = A.charpoly.roots.map id :=
        Multiset.map_congr rfl (fun a ha => hf a ((hroot a).mp ha))
      _ = _ := Multiset.map_id _
  refine ⟨s, hmap, ?_, ?_, ?_⟩
  · dsimp [s]
    rw [Multiset.card_map, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  · rw [Int.cast_multiset_prod, hmap, ← Matrix.det_eq_prod_roots_charpoly]
  · intro z
    rw [← hroot, ← hmap]
    constructor
    · intro hz
      exact Multiset.mem_map_of_mem _ hz
    · intro hz
      obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp hz
      exact (Int.cast_injective he) ▸ hw

/-- All eigenvalues are nonzero integer casts with the stated common valuation. -/
def FiniteEqualValuation (A : Matrix n n K) (p r : ℕ) : Prop :=
  ∀ a ∈ spectrum K A, ∃ z : ℤ, a = (z : K) ∧ z ≠ 0 ∧ padicValInt p z = r

private theorem determinant_valuation_iff (p r : ℕ) [Fact p.Prime]
    (hspec : IntegralSpectrum (adj S K)) :
    FiniteEqualValuation (adj S K) p r ↔
      SpectrumDivisible (adj S K) p r ∧
        (adj S ℤ).det ≠ 0 ∧ padicValInt p (adj S ℤ).det = r * Fintype.card G := by
  obtain ⟨s, _, hcard, hprod, hmem⟩ := integer_roots (adj S K) hspec
  have hdet : s.prod = (adj S ℤ).det := by
    apply Int.cast_injective (α := K)
    rw [hprod, ← adj_cast (S := S) (K := K)]
    exact ((Int.castRingHom K).map_det (adj S ℤ)).symm
  constructor
  · intro h
    have hval (z : ℤ) (hz : z ∈ s) : z ≠ 0 ∧ padicValInt p z = r := by
      obtain ⟨w, hw, hnz, hv⟩ := h (z : K) ((hmem z).mp hz)
      have he : z = w := Int.cast_injective hw
      simpa [he] using And.intro hnz hv
    have hnz : s.prod ≠ 0 :=
      Multiset.prod_ne_zero (fun hz => (hval 0 hz).1 rfl)
    refine ⟨?_, hdet ▸ hnz, ?_⟩
    · intro a ha
      obtain ⟨z, hz, hnz', hv⟩ := h a ha
      exact ⟨z, (padicValInt_dvd_iff r z).mpr (Or.inr (by omega)), hz⟩
    · rw [← hdet, ← hcard]
      exact (val_prod_eq_iff p r s hnz (fun z hz => le_of_eq (hval z hz).2.symm)).mpr
        (fun z hz => (hval z hz).2)
  · rintro ⟨hdiv, hdetnz, hdetval⟩ a ha
    have hnz : s.prod ≠ 0 := hdet.symm ▸ hdetnz
    have hnonzero (z : ℤ) (hz : z ∈ s) : z ≠ 0 := by
      rintro rfl
      exact hnz (Multiset.prod_eq_zero_iff.mpr hz)
    have hlow (z : ℤ) (hz : z ∈ s) : r ≤ padicValInt p z := by
      obtain ⟨w, hw, he⟩ := hdiv (z : K) ((hmem z).mp hz)
      have he' : z = w := Int.cast_injective he
      subst w
      exact ((padicValInt_dvd_iff r z).mp hw).resolve_left (hnonzero z hz)
    have hval : ∀ z ∈ s, padicValInt p z = r := by
      apply (val_prod_eq_iff p r s hnz hlow).mp
      rw [hdet, hcard]
      exact hdetval
    obtain ⟨z, hz⟩ := hspec a ha
    have hzs : z ∈ s := (hmem z).mpr (hz ▸ ha)
    exact ⟨z, hz, hnonzero z hzs, hval z hzs⟩

end Cayley

section OrderedTuples
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (S : Set G) [DecidablePred (· ∈ S)]
variable (h1 : (1 : G) ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
variable (hn : ∀ g s : G, s ∈ S → g * s * g⁻¹ ∈ S)

def wordProduct {m : ℕ} (f : Fin m → S) : G :=
  (List.ofFn fun i => (f i : G)).prod

abbrev EndpointTuples (m : ℕ) (g : G) :=
  {f : Fin m → S // wordProduct S f = g}

/-- Number of ordered m-tuples of generators whose product, in list order, is g. -/
def tupleCount (m : ℕ) (g : G) : ℕ :=
  Fintype.card (EndpointTuples S m g)

omit [Fintype G] [DecidableEq G] [DecidablePred (· ∈ S)] in
private theorem wordProduct_succ {m : ℕ} (f : Fin (m + 1) → S) :
    wordProduct S f = (f 0 : G) * wordProduct S (Fin.tail f) := by
  unfold wordProduct
  rw [List.ofFn_succ, List.prod_cons]
  rfl

private def tupleSuccEquiv (m : ℕ) (g : G) :
    EndpointTuples S (m + 1) g ≃ Σ s : S, EndpointTuples S m ((s : G)⁻¹ * g) where
  toFun f := ⟨f.val 0, ⟨Fin.tail f.val, by
    have h := f.property
    rw [wordProduct_succ] at h
    exact (eq_inv_mul_iff_mul_eq).mpr h⟩⟩
  invFun s := ⟨Fin.cons s.1 s.2.val, by
    rw [wordProduct_succ, Fin.cons_zero, Fin.tail_cons, s.2.property]
    simp⟩
  left_inv f := by
    apply Subtype.ext
    exact Fin.cons_self_tail _
  right_inv := by
    rintro ⟨s, f⟩
    rfl

private theorem tupleCount_succ (m : ℕ) (g : G) :
    tupleCount S (m + 1) g = ∑ s : S, tupleCount S m ((s : G)⁻¹ * g) := by
  unfold tupleCount
  rw [Fintype.card_congr (tupleSuccEquiv S m g), Fintype.card_sigma]

private theorem tupleCount_zero (g : G) :
    tupleCount S 0 g = if g = 1 then 1 else 0 := by
  have hprod (f : Fin 0 → S) : wordProduct S f = 1 := by simp [wordProduct]
  by_cases hg : g = 1
  · subst g
    let e : EndpointTuples S 0 1 ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Fin.elim0, hprod _⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          exact Fin.elim0 i
        right_inv := fun _ => rfl }
    simp [tupleCount, Fintype.card_congr e]
  · have : IsEmpty (EndpointTuples S 0 g) :=
      ⟨fun f => hg (f.property.symm.trans (hprod f.val))⟩
    simp [tupleCount, hg]

include h1 hi in
private theorem tuple_eq_endpoint (m : ℕ) (g : G) :
    tupleCount S m g = endpointCount S m g := by
  induction m generalizing g with
  | zero =>
    rw [tupleCount_zero]
    have h := pow_eq_count S ℕ 0 1 g
    simp only [pow_zero, inv_one, one_mul, Nat.cast_id] at h
    rw [← h, Matrix.one_apply]
    simp [eq_comm]
  | succ m ih =>
    rw [tupleCount_succ]
    have h := pow_eq_count S ℕ (m + 1) 1 g
    simp only [inv_one, one_mul, Nat.cast_id] at h
    rw [← h, pow_succ', Matrix.mul_apply]
    simp_rw [pow_eq_count, ← ih, Nat.cast_id]
    simp only [adj, SimpleGraph.adjMatrix_apply, adj_apply_iff S h1 hi, inv_one,
      one_mul, ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

include h1 hi hn in
/-- With `v = v_p(|G|)`, prime-power spectral divisibility is detected by the
ordered generator tuples of length `v + 1` at each endpoint. -/
theorem complex_cayley_iff (p r : ℕ) [Fact p.Prime] (_hr : 1 ≤ r)
    (hspec : IntegralSpectrum (adj S ℂ)) :
    SpectrumDivisible (adj S ℂ) p r ↔
      ∀ g : G, p ^ (r * (padicValNat p (Fintype.card G) + 1) - padicValNat p (Fintype.card G)) ∣
        tupleCount S (padicValNat p (Fintype.card G) + 1) g := by
  simp only [tuple_eq_endpoint S h1 hi]
  exact ⟨forward_counts S h1 hi hn p r _ (Nat.succ_pos _),
    converse_counts S p r hspec⟩

include h1 hi hn in
/-- Exact common finite valuation additionally requires a nonzero integer
adjacency determinant of valuation `r * |G|`. -/
theorem complex_cayley_equal_valuation_iff (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (hspec : IntegralSpectrum (adj S ℂ)) :
    FiniteEqualValuation (adj S ℂ) p r ↔
      (∀ g : G, p ^ (r * (padicValNat p (Fintype.card G) + 1) - padicValNat p (Fintype.card G)) ∣
          tupleCount S (padicValNat p (Fintype.card G) + 1) g) ∧
      (adj S ℤ).det ≠ 0 ∧ padicValInt p (adj S ℤ).det = r * Fintype.card G := by
  rw [determinant_valuation_iff S p r hspec, complex_cayley_iff S h1 hi hn p r hr hspec]

end OrderedTuples

end D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerSpectrum
