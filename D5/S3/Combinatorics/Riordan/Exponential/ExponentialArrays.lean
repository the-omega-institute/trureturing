/- GID: D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Riordan/Exponential/ExponentialArrays
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The raw exponential multiple Riordan group and the coordinate isomorphism. -/

import D5.S3.Combinatorics.Riordan.Exponential.Coordinates
import D5.S3.Combinatorics.Riordan.Exponential.WeightedColumns
import Mathlib.RingTheory.PowerSeries.Expand

open scoped BigOperators

namespace RiordanInterleave

abbrev Raw (R : Type*) := ℕ → ℕ → R
def Periodic {R : Type*} [Zero R] (ℓ : ℕ) (D : Raw R) : Prop :=
  ∀ ⦃n k⦄, n % ℓ ≠ k % ℓ → D n k = 0

variable {ℓ : ℕ} [NeZero ℓ]

def index (r : Fin ℓ) (n : ℕ) : ℕ := ℓ * n + r.val

def residue (n : ℕ) : Fin ℓ := ⟨n % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))⟩

@[simp] private theorem index_div (r : Fin ℓ) (n : ℕ) : index r n / ℓ = n := by
  rw [index, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne ℓ)),
    Nat.div_eq_of_lt r.isLt, Nat.zero_add]

omit [NeZero ℓ] in
@[simp] private theorem index_mod (r : Fin ℓ) (n : ℕ) : index r n % ℓ = r.val := by
  rw [index, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

@[simp] private theorem residue_index (r : Fin ℓ) (n : ℕ) : residue (index r n) = r :=
  Fin.ext (index_mod r n)

@[simp] theorem index_residue (n : ℕ) : index (residue (ℓ := ℓ) n) (n / ℓ) = n := by
  simpa [index, residue, Nat.add_comm] using Nat.mod_add_div n ℓ

private theorem index_le_index (r : Fin ℓ) {i j : ℕ} :
    index r i ≤ index r j ↔ i ≤ j := by
  constructor
  · intro h
    simpa using (Nat.div_le_div_right (c := ℓ) h)
  · intro h
    exact Nat.add_le_add_right (Nat.mul_le_mul_left ℓ h) _

variable {R : Type*}

/-- The residue block of an array. -/
def compress (D : Raw R) (r : Fin ℓ) : Raw R := fun n k => D (index r n) (index r k)

/-- Assemble raw entries by quotient and residue of their indices. -/
private def interleave [Zero R] (B : Fin ℓ → Raw R) : Raw R := fun n k =>
  if residue (ℓ := ℓ) n = residue k then B (residue n) (n / ℓ) (k / ℓ) else 0

@[simp] private theorem compress_interleave [Zero R] (B : Fin ℓ → Raw R) (r : Fin ℓ) :
    compress (interleave B) r = B r := by
  funext n k
  simp [compress, interleave]

private theorem interleave_periodic [Zero R] (B : Fin ℓ → Raw R) : Periodic ℓ (interleave B) := by
  intro n k h
  exact ite_eq_right (fun he => h (congrArg Fin.val he))

private theorem interleave_compress [Zero R] (D : Raw R) (hD : Periodic ℓ D) :
    interleave (compress (ℓ := ℓ) D) = D := by
  funext n k
  by_cases h : residue (ℓ := ℓ) n = residue k
  · rw [interleave, ite_eq_left h, compress, index_residue, h, index_residue]
  · rw [interleave, ite_eq_right h, hD (fun he => h (Fin.ext he))]
/-- Ordinary matrix multiplication, with the finite sum cut off at the row index. -/
def rawMul [Semiring R] (D E : Raw R) : Raw R := fun n k =>
  ∑ j ∈ Finset.range (n + 1), D n j * E j k
omit [NeZero ℓ] in
private theorem rawMul_periodic [Semiring R] {D E : Raw R}
    (hD : Periodic ℓ D) (hE : Periodic ℓ E) : Periodic ℓ (rawMul D E) := by
  intro n k h
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : n % ℓ = j % ℓ
  · rw [hE (fun hjk => h (hj.trans hjk)), mul_zero]
  · rw [hD hj, zero_mul]

/-- Compressing the ordinary finite matrix product multiplies the corresponding blocks. -/
private theorem compress_rawMul [Semiring R] (D E : Raw R) (hD : Periodic ℓ D) (r : Fin ℓ) :
    compress (rawMul D E) r = rawMul (compress D r) (compress E r) := by
  funext n k
  let s := (Finset.range (index r n + 1)).filter (fun j => j % ℓ = r.val)
  change (∑ j ∈ Finset.range (index r n + 1), D (index r n) j * E j (index r k)) = _
  calc
    _ = ∑ j ∈ s, D (index r n) j * E j (index r k) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjs
      have hmod : j % ℓ ≠ r.val := fun h => hjs (Finset.mem_filter.mpr ⟨hj, h⟩)
      rw [hD (by simpa using Ne.symm hmod), zero_mul]
    _ = _ := by
      symm
      unfold rawMul
      refine Finset.sum_bij (fun j _ => index r j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((index_le_index r).mpr hjn)), index_mod r j⟩
      · intro i _ j _ hij
        simpa using congrArg (fun a : ℕ => a / ℓ) hij
      · intro j hj
        obtain ⟨hjrange, hjmod⟩ := Finset.mem_filter.mp hj
        have he : residue (ℓ := ℓ) j = r := Fin.ext hjmod
        refine ⟨j / ℓ, Finset.mem_range.mpr ?_, ?_⟩
        · have hle := Nat.div_le_div_right (c := ℓ)
            (Nat.le_of_lt_succ (Finset.mem_range.mp hjrange))
          simpa using Nat.lt_succ_of_le hle
        · simpa only [he] using index_residue (ℓ := ℓ) j
      · intro j _
        rfl

private theorem interleave_rawMul [Semiring R] (B C : Fin ℓ → Raw R) :
    rawMul (interleave B) (interleave C) =
      interleave (fun r => rawMul (B r) (C r)) := by
  rw [← interleave_compress _ (rawMul_periodic (interleave_periodic B) (interleave_periodic C))]
  congr 1
  funext r
  rw [compress_rawMul _ _ (interleave_periodic B), compress_interleave, compress_interleave]


section Exponential

open PowerSeries

/-- The paper’s weight in residue block `r`. -/
def weight (r : Fin ℓ) (n : ℕ) : ℂ := (index r n).factorial

omit [NeZero ℓ] in
theorem weight_ne_zero (r : Fin ℓ) (n : ℕ) : weight r n ≠ 0 := by
  unfold weight
  exact_mod_cast (Nat.factorial_ne_zero (index r n))

/-- The raw array obtained from the weighted residue blocks of shared-substitution coordinates. -/
noncomputable def encode (x : RiordanAverage.Coordinates ℓ) : Raw ℂ :=
  interleave fun r => RiordanWeighted.entry (weight r) (x.multiplier r) x.substitution

@[simp] theorem compress_encode (x : RiordanAverage.Coordinates ℓ) (r : Fin ℓ) :
    compress (encode x) r = RiordanWeighted.entry (weight r) (x.multiplier r) x.substitution :=
  compress_interleave _ _

theorem encode_periodic (x : RiordanAverage.Coordinates ℓ) : Periodic ℓ (encode x) :=
  interleave_periodic _
private theorem encode_mul (x y : RiordanAverage.Coordinates ℓ) :
    encode (x * y) = rawMul (encode x) (encode y) := by
  unfold encode
  rw [interleave_rawMul]
  congr 1
  funext r n k
  exact RiordanWeighted.entry_mul_range (weight r) (weight_ne_zero r)
    (x.multiplier r) x.substitution (y.multiplier r) y.substitution x.substitution_zero n k
/-- Undo the factorial rescaling in a column of a compression. -/
private noncomputable def column (D : Raw ℂ) (r : Fin ℓ) (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => compress D r n k / (weight r n / weight r k)

@[simp] private theorem column_encode (x : RiordanAverage.Coordinates ℓ) (r : Fin ℓ) (k : ℕ) :
    column (encode x) r k = x.multiplier r * x.substitution ^ k := by
  apply PowerSeries.ext
  intro n
  rw [column, coeff_mk, compress_encode, RiordanWeighted.entry, mul_comm,
    mul_div_cancel_right₀ _ (div_ne_zero (weight_ne_zero r n) (weight_ne_zero r k))]

/-- The zeroth column recovers each multiplier. Column one in residue zero recovers
the common substitution after dividing by that block’s multiplier. -/
private noncomputable def recoverSubstitution (D : Raw ℂ) : PowerSeries ℂ :=
  (column D (0 : Fin ℓ) 0)⁻¹ * column D (0 : Fin ℓ) 1

@[simp] private theorem recoverSubstitution_encode (x : RiordanAverage.Coordinates ℓ) :
    recoverSubstitution (ℓ := ℓ) (encode x) = x.substitution := by
  simp only [recoverSubstitution, column_encode, pow_zero, mul_one, pow_one]
  rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (x.multiplier_unit 0), one_mul]

private theorem encode_injective : Function.Injective (encode (ℓ := ℓ)) := by
  intro x y h
  apply RiordanAverage.Coordinates.ext
  · simpa only [recoverSubstitution_encode] using congrArg (recoverSubstitution (ℓ := ℓ)) h
  · funext r
    simpa only [column_encode, pow_zero, mul_one] using
      congrArg (fun D => column D r 0) h

/-- A direct column criterion for a periodic raw array to carry the shared coordinates. -/
structure AdmitsCoordinates (D : Raw ℂ) : Prop where
  periodic : Periodic ℓ D
  multiplier_unit : ∀ r : Fin ℓ, (column D r 0).constantCoeff ≠ 0
  substitution_zero : (recoverSubstitution (ℓ := ℓ) D).constantCoeff = 0
  substitution_linear : (recoverSubstitution (ℓ := ℓ) D).coeff 1 ≠ 0
  column_step : ∀ (r : Fin ℓ) (k : ℕ),
    column D r (k + 1) = column D r k * recoverSubstitution (ℓ := ℓ) D

private noncomputable def decode (D : Raw ℂ) (h : AdmitsCoordinates (ℓ := ℓ) D) :
    RiordanAverage.Coordinates ℓ :=
  ⟨recoverSubstitution (ℓ := ℓ) D, fun r => column D r 0,
    h.substitution_zero, h.substitution_linear, h.multiplier_unit⟩

private theorem admitsCoordinates_encode (x : RiordanAverage.Coordinates ℓ) :
    AdmitsCoordinates (ℓ := ℓ) (encode x) where
  periodic := encode_periodic x
  multiplier_unit r := by simpa using x.multiplier_unit r
  substitution_zero := by simpa only [recoverSubstitution_encode] using x.substitution_zero
  substitution_linear := by simpa only [recoverSubstitution_encode] using x.substitution_linear
  column_step r k := by simp only [column_encode, recoverSubstitution_encode, pow_succ, mul_assoc]

private theorem encode_decode (D : Raw ℂ) (h : AdmitsCoordinates (ℓ := ℓ) D) :
    encode (decode D h) = D := by
  have hcol (r : Fin ℓ) (k : ℕ) : column D r k =
      (decode D h).multiplier r * (decode D h).substitution ^ k := by
    induction k with
    | zero => simp [decode]
    | succ k ih => rw [h.column_step, ih, pow_succ, ← mul_assoc]; rfl
  have hb (r : Fin ℓ) : compress (encode (decode D h)) r = compress D r := by
    funext n k
    have hc := congrArg (coeff n : PowerSeries ℂ → ℂ)
      ((column_encode (decode D h) r k).trans (hcol r k).symm)
    simp only [column, coeff_mk] at hc
    exact (div_left_inj' (div_ne_zero (weight_ne_zero r n) (weight_ne_zero r k))).mp hc
  calc
    encode (decode D h) = interleave (compress (encode (decode D h))) :=
      (interleave_compress _ (encode_periodic _)).symm
    _ = interleave (compress D) := congrArg interleave (funext hb)
    _ = D := interleave_compress D h.periodic
end Exponential
end RiordanInterleave

open scoped BigOperators
open PowerSeries

namespace RiordanInterleave

variable {ℓ : ℕ} [NeZero ℓ]

/-- The symbols of He’s equation (22), with `g = G(t^ℓ)` and
`f_i = t Ψ_i(t^ℓ)`. The `Fin` indices for the factors start at zero. -/
structure CyclicSymbols (ℓ : ℕ) where
  G : PowerSeries ℂ
  ψ : Fin ℓ → PowerSeries ℂ
  G_unit : G.constantCoeff ≠ 0
  ψ_unit : ∀ r, (ψ r).constantCoeff ≠ 0

/-- The product of the first `k` factors. The uses below have `k ≤ ℓ`. -/
private noncomputable def prefixProduct (p : Fin ℓ → PowerSeries ℂ) (k : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range k, p (residue i)

private theorem prefixProduct_unit (p : Fin ℓ → PowerSeries ℂ)
    (hp : ∀ r, (p r).constantCoeff ≠ 0) (k : ℕ) :
    (prefixProduct p k).constantCoeff ≠ 0 := by
  induction k with
  | zero => simp [prefixProduct]
  | succ k ih =>
    unfold prefixProduct at ih ⊢
    rw [Finset.prod_range_succ, map_mul]
    exact mul_ne_zero ih (hp _)

private noncomputable def CyclicSymbols.coordinates (s : CyclicSymbols ℓ) :
    RiordanAverage.Coordinates ℓ where
  substitution := X * prefixProduct s.ψ ℓ
  multiplier r := s.G * prefixProduct s.ψ r.val
  substitution_zero := by simp
  substitution_linear := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    exact prefixProduct_unit s.ψ s.ψ_unit ℓ
  multiplier_unit r := by
    rw [map_mul]
    exact mul_ne_zero s.G_unit (prefixProduct_unit s.ψ s.ψ_unit r.val)

/-- The actual uncompressed series `f_i(t)` in equation (22). -/
private noncomputable def CyclicSymbols.factor (s : CyclicSymbols ℓ) (r : Fin ℓ) : PowerSeries ℂ :=
  X * (s.ψ r).expand ℓ (NeZero.ne ℓ)

/-- The raw matrix defined by the exponential generating columns in equation (22). -/
noncomputable def CyclicSymbols.raw (s : CyclicSymbols ℓ) : Raw ℂ := fun n j =>
  ((n.factorial : ℂ) / (j.factorial : ℂ)) *
    coeff n (s.G.expand ℓ (NeZero.ne ℓ) * prefixProduct s.factor (residue (ℓ := ℓ) j).val *
      prefixProduct s.factor ℓ ^ (j / ℓ))

private theorem prefixProduct_factor (s : CyclicSymbols ℓ) (k : ℕ) :
    prefixProduct s.factor k = X ^ k * (prefixProduct s.ψ k).expand ℓ (NeZero.ne ℓ) := by
  induction k with
  | zero => simp [prefixProduct]
  | succ k ih =>
    have step (p : Fin ℓ → PowerSeries ℂ) :
        prefixProduct p (k + 1) = prefixProduct p k * p (residue k) :=
      Finset.prod_range_succ _ _
    rw [step, step, ih, map_mul, pow_succ, CyclicSymbols.factor]
    ac_rfl

private theorem column_series (s : CyclicSymbols ℓ) (r : Fin ℓ) (k : ℕ) :
    s.G.expand ℓ (NeZero.ne ℓ) * prefixProduct s.factor r.val *
        prefixProduct s.factor ℓ ^ k =
      X ^ r.val * (s.coordinates.multiplier r * s.coordinates.substitution ^ k).expand
        ℓ (NeZero.ne ℓ) := by
  have hall : prefixProduct s.factor ℓ =
      s.coordinates.substitution.expand ℓ (NeZero.ne ℓ) := by
    rw [prefixProduct_factor]
    change _ = (X * prefixProduct s.ψ ℓ).expand ℓ (NeZero.ne ℓ)
    rw [map_mul, expand_X]
  rw [hall, prefixProduct_factor]
  change _ = X ^ r.val * ((s.G * prefixProduct s.ψ r.val) *
    s.coordinates.substitution ^ k).expand ℓ (NeZero.ne ℓ)
  simp only [map_mul, map_pow]
  ac_rfl

private theorem coeff_shift_expand (p : PowerSeries ℂ) (r : Fin ℓ) (n : ℕ) :
    coeff n (X ^ r.val * p.expand ℓ (NeZero.ne ℓ)) =
      if residue (ℓ := ℓ) n = r then coeff (n / ℓ) p else 0 := by
  by_cases hr : residue (ℓ := ℓ) n = r
  · rw [ite_eq_left hr]
    have hn : index r (n / ℓ) = n := by simpa only [hr] using index_residue (ℓ := ℓ) n
    calc
      _ = coeff (index r (n / ℓ)) (X ^ r.val * p.expand ℓ (NeZero.ne ℓ)) := by rw [hn]
      _ = _ := by rw [index, coeff_X_pow_mul, coeff_expand_mul]
  · rw [ite_eq_right hr, coeff_X_pow_mul']
    by_cases hle : r.val ≤ n
    · rw [ite_eq_left hle]
      apply coeff_expand_of_not_dvd
      intro hd
      apply hr
      apply Fin.ext
      change n % ℓ = r.val
      have hmod : (n - r.val) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hd
      calc
        n % ℓ = (n - r.val + r.val) % ℓ := by rw [Nat.sub_add_cancel hle]
        _ = r.val := by rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
    · exact ite_eq_right hle

/-- Equation (22) gives exactly the residue interleaving with the paper’s factorial weights. -/
private theorem CyclicSymbols.raw_eq_encode (s : CyclicSymbols ℓ) : s.raw = encode s.coordinates := by
  funext n j
  rw [CyclicSymbols.raw, column_series, coeff_shift_expand]
  by_cases hr : residue (ℓ := ℓ) n = residue j
  · rw [ite_eq_left hr, encode, interleave, ite_eq_left hr, RiordanWeighted.entry]
    have hn : weight (residue (ℓ := ℓ) n) (n / ℓ) = (n.factorial : ℂ) := by
      rw [weight, index_residue]
    have hj : weight (residue (ℓ := ℓ) n) (j / ℓ) = (j.factorial : ℂ) := by
      rw [hr, weight, index_residue]
    rw [hn, hj, hr]
  · rw [ite_eq_right hr, encode, interleave, ite_eq_right hr, mul_zero]
private noncomputable def shift (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => coeff (n + 1) F)

private theorem shift_unit (F : PowerSeries ℂ) (h : F.coeff 1 ≠ 0) :
    (shift F).constantCoeff ≠ 0 := by
  simpa [shift, ← coeff_zero_eq_constantCoeff] using h

private theorem X_mul_shift (F : PowerSeries ℂ) (h : F.constantCoeff = 0) :
    X * shift F = F := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h.symm
  | succ n => rw [coeff_succ_X_mul, shift, coeff_mk]

private noncomputable def extendedMultiplier (x : RiordanAverage.Coordinates ℓ) (j : ℕ) :
    PowerSeries ℂ :=
  if h : j < ℓ then x.multiplier ⟨j, h⟩ else x.multiplier 0 * shift x.substitution

private theorem extendedMultiplier_unit (x : RiordanAverage.Coordinates ℓ) (j : ℕ) :
    (extendedMultiplier x j).constantCoeff ≠ 0 := by
  unfold extendedMultiplier
  split
  · exact x.multiplier_unit _
  · rw [map_mul]
    exact mul_ne_zero (x.multiplier_unit 0) (shift_unit _ x.substitution_linear)

/-- Consecutive block multipliers determine the first `ℓ-1` factors. The final factor
uses the prescribed common substitution divided by `X`. -/
private noncomputable def symbolsOf (x : RiordanAverage.Coordinates ℓ) : CyclicSymbols ℓ where
  G := x.multiplier 0
  ψ r := extendedMultiplier x (r.val + 1) * (x.multiplier r)⁻¹
  G_unit := x.multiplier_unit _
  ψ_unit r := by
    rw [map_mul, constantCoeff_inv]
    exact mul_ne_zero (extendedMultiplier_unit x _) (inv_ne_zero (x.multiplier_unit r))

private theorem prefix_symbolsOf (x : RiordanAverage.Coordinates ℓ) (k : ℕ) (hk : k ≤ ℓ) :
    (symbolsOf x).G * prefixProduct (symbolsOf x).ψ k = extendedMultiplier x k := by
  induction k with
  | zero =>
    rw [prefixProduct, Finset.prod_range_zero, mul_one, extendedMultiplier,
      dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne ℓ))]
    rfl
  | succ k ih =>
    have hlt : k < ℓ := Nat.lt_of_succ_le hk
    have hr : residue (ℓ := ℓ) k = ⟨k, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    have hprev := ih (Nat.le_of_lt hlt)
    have hstep : prefixProduct (symbolsOf x).ψ (k + 1) =
        prefixProduct (symbolsOf x).ψ k * (symbolsOf x).ψ (residue k) :=
      Finset.prod_range_succ _ _
    rw [hstep, ← mul_assoc, hprev, extendedMultiplier, dite_eq_left hlt, hr]
    change x.multiplier ⟨k, hlt⟩ *
        (extendedMultiplier x (k + 1) * (x.multiplier ⟨k, hlt⟩)⁻¹) = _
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (x.multiplier_unit _), mul_one]

@[simp] private theorem coordinates_symbolsOf (x : RiordanAverage.Coordinates ℓ) :
    (symbolsOf x).coordinates = x := by
  apply RiordanAverage.Coordinates.ext
  · have h := prefix_symbolsOf x ℓ le_rfl
    rw [extendedMultiplier, dite_eq_right (Nat.lt_irrefl ℓ)] at h
    change x.multiplier 0 * prefixProduct (symbolsOf x).ψ ℓ =
      x.multiplier 0 * shift x.substitution at h
    have hu : IsUnit (x.multiplier 0) :=
      isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (x.multiplier_unit 0))
    change X * prefixProduct (symbolsOf x).ψ ℓ = x.substitution
    rw [hu.mul_right_injective h, X_mul_shift _ x.substitution_zero]
  · funext r
    change (symbolsOf x).G * prefixProduct (symbolsOf x).ψ r.val = x.multiplier r
    rw [prefix_symbolsOf x _ (Nat.le_of_lt r.isLt), extendedMultiplier, dite_eq_left r.isLt]
/-- The exact exponential column formula is equivalent to the weighted column criterion. -/
private theorem admitsCoordinates_iff_cyclic (D : Raw ℂ) :
    AdmitsCoordinates (ℓ := ℓ) D ↔ ∃ s : CyclicSymbols ℓ, s.raw = D := by
  constructor
  · intro h
    refine ⟨symbolsOf (decode D h), ?_⟩
    rw [CyclicSymbols.raw_eq_encode, coordinates_symbolsOf, encode_decode]
  · rintro ⟨s, rfl⟩
    rw [CyclicSymbols.raw_eq_encode]
    exact admitsCoordinates_encode s.coordinates
/-- Actual matrices of the form (22), with multiplication on their raw entries. -/
def ExponentialRaw (ℓ : ℕ) [NeZero ℓ] :=
  {D : Raw ℂ // ∃ s : CyclicSymbols ℓ, s.raw = D}

namespace ExponentialRaw

noncomputable def ofCoordinates (x : RiordanAverage.Coordinates ℓ) : ExponentialRaw ℓ :=
  ⟨encode x, (admitsCoordinates_iff_cyclic _).mp (admitsCoordinates_encode x)⟩

noncomputable def toCoordinates (D : ExponentialRaw ℓ) : RiordanAverage.Coordinates ℓ :=
  decode D.val ((admitsCoordinates_iff_cyclic D.val).mpr D.property)

@[simp] theorem ofCoordinates_toCoordinates (D : ExponentialRaw ℓ) :
    ofCoordinates (toCoordinates D) = D :=
  Subtype.ext (encode_decode D.val _)

@[simp] theorem toCoordinates_ofCoordinates (x : RiordanAverage.Coordinates ℓ) :
    toCoordinates (ofCoordinates x) = x := by
  apply encode_injective
  exact congrArg Subtype.val (ofCoordinates_toCoordinates (ofCoordinates x))

noncomputable instance : One (ExponentialRaw ℓ) := ⟨ofCoordinates 1⟩

noncomputable instance : Mul (ExponentialRaw ℓ) where
  mul D E :=
    ⟨rawMul D.val E.val, ⟨symbolsOf (toCoordinates D * toCoordinates E), by
      rw [CyclicSymbols.raw_eq_encode, coordinates_symbolsOf, encode_mul]
      exact congrArg₂ rawMul (congrArg Subtype.val (ofCoordinates_toCoordinates D))
        (congrArg Subtype.val (ofCoordinates_toCoordinates E))⟩⟩

noncomputable instance : Inv (ExponentialRaw ℓ) :=
  ⟨fun D => ofCoordinates (toCoordinates D)⁻¹⟩
private theorem ofCoordinates_mul (x y : RiordanAverage.Coordinates ℓ) :
    ofCoordinates (x * y) = ofCoordinates x * ofCoordinates y :=
  Subtype.ext (encode_mul x y)

noncomputable instance : Group (ExponentialRaw ℓ) where
  mul_assoc D E F := by
    rw [← ofCoordinates_toCoordinates D, ← ofCoordinates_toCoordinates E,
      ← ofCoordinates_toCoordinates F]
    simp only [← ofCoordinates_mul, mul_assoc]
  one_mul D := by
    rw [← ofCoordinates_toCoordinates D]
    change ofCoordinates 1 * ofCoordinates (toCoordinates D) = _
    rw [← ofCoordinates_mul, one_mul]
  mul_one D := by
    rw [← ofCoordinates_toCoordinates D]
    change ofCoordinates (toCoordinates D) * ofCoordinates 1 = _
    rw [← ofCoordinates_mul, mul_one]
  inv_mul_cancel D := by
    rw [← ofCoordinates_toCoordinates D]
    change ofCoordinates (toCoordinates (ofCoordinates (toCoordinates D)))⁻¹ *
      ofCoordinates (toCoordinates D) = ofCoordinates 1
    rw [toCoordinates_ofCoordinates, ← ofCoordinates_mul, inv_mul_cancel]

/-- The exponential array group with ordinary matrix multiplication is isomorphic
to the shared-substitution coordinates. -/
noncomputable def coordinatesEquiv : RiordanAverage.Coordinates ℓ ≃* ExponentialRaw ℓ where
  toFun := ofCoordinates
  invFun := toCoordinates
  left_inv := toCoordinates_ofCoordinates
  right_inv := ofCoordinates_toCoordinates
  map_mul' := ofCoordinates_mul

end ExponentialRaw
end RiordanInterleave
