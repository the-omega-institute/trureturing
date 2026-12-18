/- GID: D5/S3/ArithSums/KalininGaussianHigherPowerRefutation
   generality: I
   mirror-B: D5/B/S3/ArithSums/KalininGaussianHigherPowerRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [lit/kalinin2025wolstenholme, lit/jiangsun2025padic, mathlib/module/Mathlib.NumberTheory.Zsqrtd.GaussianInt]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.claim; result=D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result; claim=D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.claim
   digest: Kalinin's Gaussian higher-power congruence fails at p = 29 and k = 25. -/

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace D5.S3.ArithSums.KalininGaussianHigherPowerRefutation

open QuadraticAlgebra

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private abbrev Coordinates (M : ℕ) := QuadraticAlgebra (ZMod M) (-1) 0

private def modulusIdeal (M : ℕ) : Ideal GaussianInt := Ideal.span {(M : GaussianInt)}

private abbrev GaussianMod (M : ℕ) := GaussianInt ⧸ modulusIdeal M

private def reduce (M : ℕ) : GaussianInt →+* Coordinates M where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

private theorem reduce_surjective (M : ℕ) [NeZero M] : Function.Surjective (reduce M) := by
  intro z
  refine ⟨⟨z.re.val, z.im.val⟩, ?_⟩
  ext <;> simp [reduce]

private theorem reduce_kernel (M : ℕ) : modulusIdeal M = RingHom.ker (reduce M) := by
  ext z
  rw [modulusIdeal, Ideal.mem_span_singleton, RingHom.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_natCast]
    have h : (M : Coordinates M) = 0 := by ext <;> simp
    rw [h, zero_mul]
  · intro hz
    have hr : (z.re : ZMod M) = 0 := congrArg QuadraticAlgebra.re hz
    have hi : (z.im : ZMod M) = 0 := congrArg QuadraticAlgebra.im hz
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re M).1 hr
    obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im M).1 hi
    refine ⟨⟨r, i⟩, ?_⟩
    ext
    · simpa using hr
    · simpa using hi

private noncomputable def coordinateEquiv (M : ℕ) [NeZero M] : GaussianMod M ≃+* Coordinates M :=
  (Ideal.quotEquivOfEq (reduce_kernel M)).trans
    (RingHom.quotientKerEquivOfSurjective (reduce_surjective M))

@[simp] private theorem coordinateEquiv_mk (M : ℕ) [NeZero M] (z : GaussianInt) :
    coordinateEquiv M (Ideal.Quotient.mk (modulusIdeal M) z) = reduce M z := by
  rw [coordinateEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

private def term (M n m : ℕ) : Coordinates M := ⟨n, m⟩

private def normInverse (M n m : ℕ) : Coordinates M :=
  let invNorm := ((n ^ 2 + m ^ 2 : ℕ) : ZMod M)⁻¹
  ⟨(n : ZMod M) * invNorm, -(m : ZMod M) * invNorm⟩

private theorem normInverse_mul (p e n m : ℕ) (h : Nat.Coprime p (n ^ 2 + m ^ 2)) :
    term (p ^ e) n m * normInverse (p ^ e) n m = 1 := by
  let R := ZMod (p ^ e)
  have hi : ((n ^ 2 + m ^ 2 : ℕ) : R) * ((n ^ 2 + m ^ 2 : ℕ) : R)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (h.symm.pow_right e)
  have hre : (term (p ^ e) n m * normInverse (p ^ e) n m).re =
      ((n ^ 2 + m ^ 2 : ℕ) : R) * ((n ^ 2 + m ^ 2 : ℕ) : R)⁻¹ := by
    simp only [re_mul, term, normInverse, Nat.cast_add, Nat.cast_pow]
    ring
  ext
  · exact hre.trans hi
  · simp only [im_mul, term, normInverse, im_one]
    ring

private noncomputable def reciprocal (M n m : ℕ) [NeZero M] : GaussianMod M :=
  (coordinateEquiv M).symm (normInverse M n m)

private theorem reciprocal_spec (p e n m : ℕ) [NeZero (p ^ e)]
    (h : Nat.Coprime p (n ^ 2 + m ^ 2)) :
    Ideal.Quotient.mk (modulusIdeal (p ^ e)) (⟨n, m⟩ : GaussianInt) *
      reciprocal (p ^ e) n m = 1 := by
  apply (coordinateEquiv (p ^ e)).injective
  rw [map_mul, map_one, reciprocal, RingEquiv.apply_symm_apply, coordinateEquiv_mk]
  simpa [reduce, term] using normInverse_mul p e n m h

private abbrev exponent (k : ℕ) : ℕ := 4 - (k - 1) % 4

private theorem exponent_cases (k : ℕ) (hk : 1 ≤ k) :
    exponent k = if k % 4 = 1 then 4 else if k % 4 = 2 then 3
      else if k % 4 = 3 then 2 else 1 := by
  unfold exponent
  split <;> (try split) <;> (try split) <;> omega

private def admitted (p n m : ℕ) : Prop := Nat.Coprime p (n ^ 2 + m ^ 2)

private instance (p n m : ℕ) : Decidable (admitted p n m) := by
  unfold admitted
  infer_instance

private def rowIndices (p : ℕ) : List ℕ := (List.range (p - 1)).map (· + 1)

private theorem mem_rowIndices (p n : ℕ) : n ∈ rowIndices p ↔ 1 ≤ n ∧ n < p := by
  simp only [rowIndices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hn, hp⟩
    exact ⟨n - 1, by omega, by omega⟩

private def rowSum {A : Type} [AddMonoid A] (p : ℕ) (f : ℕ → A) : A :=
  ((rowIndices p).map f).sum

private def gridSum {A : Type} [AddMonoid A] (p : ℕ) (f : ℕ → ℕ → A) : A :=
  rowSum p fun n => rowSum p fun m => if admitted p n m then f n m else 0

private theorem map_gridSum {A B : Type} [NonAssocSemiring A] [NonAssocSemiring B]
    (g : A →+* B) (p : ℕ) (f : ℕ → ℕ → A) :
    g (gridSum p f) = gridSum p (fun n m => g (f n m)) := by
  simp [gridSum, rowSum, map_list_sum, List.map_map, Function.comp_def, apply_ite]

private theorem gridSum_congr {A : Type} [AddMonoid A] (p : ℕ) (f g : ℕ → ℕ → A)
    (h : ∀ n ∈ rowIndices p, ∀ m ∈ rowIndices p, admitted p n m → f n m = g n m) :
    gridSum p f = gridSum p g := by
  unfold gridSum rowSum
  refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  by_cases ha : admitted p n m
  · simp only [ite_eq_left ha, h n hn m hm ha]
  · simp [ha]

private noncomputable def gaussianSum (p k : ℕ) [NeZero (p ^ exponent k)] :
    GaussianMod (p ^ exponent k) :=
  gridSum p fun n m => reciprocal (p ^ exponent k) n m ^ k

/-- The displayed assertion (5) of Kalinin, arXiv:2504.07978v1. -/
def claim : Prop :=
  ∀ k p : ℕ, 1 ≤ k → ∀ hp : Nat.Prime p, 17 < p →
    @gaussianSum p k ⟨pow_ne_zero _ hp.ne_zero⟩ = 0

private def evaluation {M : ℕ} (r : ZMod M) (hr : r * r = -1) :
    Coordinates M →+* ZMod M :=
  (QuadraticAlgebra.lift ⟨r, by simpa using hr⟩).toRingHom

private theorem evaluation_normInverse {M : ℕ} (r : ZMod M) (hr : r * r = -1) (n m : ℕ) :
    evaluation r hr (normInverse M n m) =
      ((n : ZMod M) - (m : ZMod M) * r) * ((n ^ 2 + m ^ 2 : ℕ) : ZMod M)⁻¹ := by
  change (normInverse M n m).re * 1 + (normInverse M n m).im * r = _
  dsimp only [normInverse]
  ring

private abbrev R := ZMod 707281

private theorem intCast_reduce (a : ℤ) : ((a % 707281 : ℤ) : R) = (a : R) :=
  ZMod.intCast_mod a 707281

private theorem root_sq : (34522 : R) * 34522 = -1 := by decide +kernel

private def projectedSum (r : R) : R :=
  gridSum 29 fun n m =>
    ((((n : R) - (m : R) * r) * ((n ^ 2 + m ^ 2 : ℕ) : R)⁻¹) ^ 25)

private theorem eval_gaussianSum (r : R) (hr : r * r = -1) :
    evaluation r hr (coordinateEquiv 707281 (gaussianSum 29 25)) = projectedSum r := by
  change ((evaluation r hr).comp (coordinateEquiv 707281).toRingHom)
    (gridSum 29 fun n m => reciprocal 707281 n m ^ 25) = _
  rw [map_gridSum]
  simp [projectedSum, RingHom.comp_apply, reciprocal, evaluation_normInverse]

-- The coefficient of the first input in a bounded extended Euclidean computation.
-- For an admitted pair, inverse_certificate checks the coefficient's defining congruence.
private def euclidCoeff : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, u, _ => u
  | fuel + 1, a, b, u, v =>
    if b = 0 then u else euclidCoeff fuel b (a % b) v (u - (a / b) * v)

private def inverseCandidate (N : ℕ) : ℤ := euclidCoeff 20 N 707281 1 0 % 707281

private def inverseCheck (n m : ℕ) : Bool :=
  let N := n ^ 2 + m ^ 2
  if admitted 29 n m then decide (((N : ℤ) * inverseCandidate N) % 707281 = 1)
  else true

private theorem inverse_certificate (n : ℕ) (hn : n ∈ rowIndices 29) :
    (rowIndices 29).all (inverseCheck n) = true := by
  obtain ⟨hl, hu⟩ := (mem_rowIndices 29 n).mp hn
  interval_cases n <;> decide +kernel

private theorem inverseCandidate_correct (n m : ℕ)
    (hn : n ∈ rowIndices 29) (hm : m ∈ rowIndices 29) (ha : admitted 29 n m) :
    (((n ^ 2 + m ^ 2 : ℕ) : R)⁻¹) = (inverseCandidate (n ^ 2 + m ^ 2) : R) := by
  have hc := List.all_eq_true.mp (inverse_certificate n hn) m hm
  simp only [inverseCheck, ite_eq_left ha, decide_eq_true_eq] at hc
  apply ZMod.inv_eq_of_mul_eq_one
  have hc' := congrArg (fun z : ℤ => (z : R)) hc
  simpa only [intCast_reduce, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hc'

private def integerTerm (r : ℤ) (n m : ℕ) : ℤ :=
  (((n : ℤ) - (m : ℤ) * r) * inverseCandidate (n ^ 2 + m ^ 2) % 707281) ^ 25 % 707281

private def integerSum (r : ℤ) : ℤ := gridSum 29 (integerTerm r) % 707281

private theorem projected_eq_integer (r : ℤ) : projectedSum (r : R) = (integerSum r : R) := by
  rw [integerSum, intCast_reduce]
  change projectedSum (r : R) = (Int.castRingHom R) (gridSum 29 (integerTerm r))
  rw [map_gridSum]
  unfold projectedSum
  apply gridSum_congr
  intro n hn m hm ha
  change _ = (integerTerm r n m : R)
  simp only [integerTerm, intCast_reduce, Int.cast_pow, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast, inverseCandidate_correct n m hn hm ha]

private def integerRow (r : ℤ) (n : ℕ) : ℤ :=
  rowSum 29 fun m => if admitted 29 n m then integerTerm r n m else 0

private def countRow (n : ℕ) : ℕ :=
  rowSum 29 fun m => if admitted 29 n m then 1 else 0

private def positiveRows : List ℤ :=
  [9127277, 8769528, 10100950, 10168854, 8616718, 9767982, 10097961,
    10644946, 9096452, 7906463, 9065978, 7066451, 9414913, 10551575,
    8295873, 8288833, 9092494, 7783602, 9114072, 10724903, 9589688,
    8936972, 9294327, 7304137, 8101494, 9657765, 9508882, 8629626]

private def negativeRows : List ℤ :=
  [9419336, 9486147, 8935730, 11076641, 9657789, 7919406, 7469430,
    10124918, 7925229, 11395424, 9863565, 8793633, 10539852, 9497860,
    8692042, 8690512, 8947610, 10340561, 8652856, 10356835, 8919121,
    9277171, 8680339, 10235776, 7775534, 8939116, 9718378, 10119269]

private theorem row_certificate (n : ℕ) (hn : n ∈ rowIndices 29) :
    integerRow 34522 n = positiveRows[n - 1]?.getD 0 ∧
    integerRow (-34522) n = negativeRows[n - 1]?.getD 0 ∧ countRow n = 26 := by
  obtain ⟨hl, hu⟩ := (mem_rowIndices 29 n).mp hn
  interval_cases n <;> decide +kernel

private theorem integer_residue : integerSum 34522 = 97556 := by
  have hr : (rowIndices 29).map (integerRow 34522) =
      (rowIndices 29).map (fun n => positiveRows[n - 1]?.getD 0) :=
    List.map_congr_left (fun n hn => (row_certificate n hn).1)
  change ((rowIndices 29).map (integerRow 34522)).sum % 707281 = _
  rw [hr]
  decide +kernel

private theorem integer_residue_negative : integerSum (-34522) = 463391 := by
  have hr : (rowIndices 29).map (integerRow (-34522)) =
      (rowIndices 29).map (fun n => negativeRows[n - 1]?.getD 0) :=
    List.map_congr_left (fun n hn => (row_certificate n hn).2.1)
  change ((rowIndices 29).map (integerRow (-34522))).sum % 707281 = _
  rw [hr]
  decide +kernel

private theorem admitted_count : gridSum (A := ℕ) 29 (fun _ _ => 1) = 728 := by
  have hr : (rowIndices 29).map countRow = (rowIndices 29).map (fun _ => 26) :=
    List.map_congr_left (fun n hn => (row_certificate n hn).2.2)
  change ((rowIndices 29).map countRow).sum = _
  rw [hr]
  decide +kernel

private theorem projected_residue : projectedSum 34522 = 97556 := by
  rw [← Int.cast_ofNat (R := R) 34522, projected_eq_integer, integer_residue]
  rfl

private theorem root_negative_sq : (-(34522 : R)) * (-34522) = -1 := by
  simpa only [neg_mul_neg] using root_sq

private theorem projected_residue_negative : projectedSum (-(34522 : R)) = 463391 := by
  have h := projected_eq_integer (-34522)
  rw [integer_residue_negative] at h
  simpa only [Int.cast_neg, Int.cast_ofNat] using h

private theorem evaluation_apply {M : ℕ} (r : ZMod M) (hr : r * r = -1) (z : Coordinates M) :
    evaluation r hr z = z.re + z.im * r := by
  change z.re * 1 + z.im * r = _
  rw [mul_one]

private theorem coordinates_residue :
    coordinateEquiv 707281 (gaussianSum 29 25) = ⟨634114, 73167⟩ := by
  let z : Coordinates 707281 := coordinateEquiv 707281 (gaussianSum 29 25)
  have hp : z.re + z.im * 34522 = 97556 := by
    simpa only [evaluation_apply] using (eval_gaussianSum 34522 root_sq).trans projected_residue
  have hn : z.re + z.im * (-34522) = 463391 := by
    simpa only [evaluation_apply] using
      (eval_gaussianSum (-34522) root_negative_sq).trans projected_residue_negative
  change z = _
  ext
  · change z.re = (634114 : R)
    have h : (353641 : R) * (97556 + 463391) = 634114 := by decide +kernel
    rw [← h, ← hp, ← hn]
    calc
      z.re = ((353641 : R) * 2) * z.re := by
        rw [show (353641 : R) * 2 = 1 by decide +kernel, one_mul]
      _ = _ := by ring
  · change z.im = (73167 : R)
    have h : (690020 : R) * (97556 - 463391) = 73167 := by decide +kernel
    rw [← h, ← hp, ← hn]
    calc
      z.im = ((690020 : R) * (2 * 34522)) * z.im := by
        rw [show (690020 : R) * (2 * 34522) = 1 by decide +kernel, one_mul]
      _ = _ := by ring

/-- The sum at p = 29 and k = 25 has nonzero image modulo 29^4. -/
theorem result : ¬ claim := by
  intro h
  have hz := h 25 29 (by decide) (by norm_num) (by decide)
  have he := eval_gaussianSum 34522 root_sq
  rw [hz, map_zero, map_zero, projected_residue] at he
  exact (by decide : (0 : R) ≠ 97556) he

end D5.S3.ArithSums.KalininGaussianHigherPowerRefutation
