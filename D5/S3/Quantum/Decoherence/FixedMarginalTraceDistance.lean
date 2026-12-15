/- GID: D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/FixedMarginalTraceDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-system-marginal trace distance and its lower equality. -/

import D5.S3.Quantum.Decoherence.LabelResetSupport
import D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality

/-!
# Fixed system marginal and pure environment reset

The complementary projection measures leakage from the prescribed environment
state. Its readout equals the trace distance precisely when the joint density
has zero coherence across the two environment supports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder InnerProductSpace
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open private mul_eq_zero_of_sandwich_zero from D5.S3.Quantum.Decoherence.LabelResetSupport

namespace D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

noncomputable section

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

/-- The projection retaining the prescribed environment vector. -/
def retained (a : E → ℂ) : Matrix (S × E) (S × E) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ LabelResetBandwidth.pure a

/-- Weight in the orthogonal environment support. -/
def leakage (a : E → ℂ) (X : DensityState (S × E)) : ℝ :=
  ((1 - retained a) * CStarMatrix.ofMatrix.symm X.val).trace.re

/-- Reset the environment while retaining the actual system marginal. -/
def comparison (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (X : DensityState (S × E)) : DensityState (S × E) :=
  productState (marginalRight X)
    ⟨CStarMatrix.ofMatrix (LabelResetBandwidth.pure a),
      map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (posSemidef_vecMulVec_self_star a).nonneg,
      LabelResetBandwidth.trace_pure a ha⟩

/-- Distance to the reset state with the same system marginal. -/
def distance (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E)) : ℝ :=
  traceDistance X (comparison a ha X)

omit [DecidableEq E] in
private theorem pure_square (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) :
    LabelResetBandwidth.pure a * LabelResetBandwidth.pure a = LabelResetBandwidth.pure a := by
  simp [LabelResetBandwidth.pure, Matrix.vecMulVec_mul_vecMulVec, ha]

omit [DecidableEq E] in
private theorem retained_square (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) :
    (retained a : Matrix (S × E) (S × E) ℂ) * retained a = retained a := by
  rw [retained, ← mul_kronecker_mul, Matrix.one_mul, pure_square a ha]

private theorem trace_compress {N : Type*} [Fintype N] (P A : Matrix N N ℂ)
    (hP : P * P = P) : (P * A * P).trace = (P * A).trace := by
  rw [Matrix.trace_mul_comm (P * A) P, ← Matrix.mul_assoc, hP]

private theorem trace_test_nonneg {N : Type*} [Fintype N]
    {P A : Matrix N N ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (hA : A.PosSemidef) :
    0 ≤ (P * A).trace.re := by
  have h := (hA.conjTranspose_mul_mul_same P).trace_nonneg
  rw [hP.eq, trace_compress P A hPP] at h
  exact (Complex.nonneg_iff.mp h).1

private theorem right_zero_of_trace_test_zero {N : Type*} [Fintype N]
    {P A : Matrix N N ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (hA : A.PosSemidef)
    (ht : (P * A).trace.re = 0) : A * P = 0 := by
  have hc := hA.conjTranspose_mul_mul_same P
  have hz : Pᴴ * A * P = 0 := by
    apply hc.trace_eq_zero_iff.mp
    apply Complex.ext
    · change (Pᴴ * A * P).trace.re = 0
      rwa [hP.eq, trace_compress P A hPP]
    · exact (Complex.nonneg_iff.mp hc.trace_nonneg).2.symm
  exact mul_eq_zero_of_sandwich_zero hA P hz

omit [DecidableEq E] in
private theorem retained_compression (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (A : Matrix (S × E) (S × E) ℂ) :
    retained a * A * retained a =
      partialTraceRight (retained a * A * retained a) ⊗ₖ LabelResetBandwidth.pure a := by
  let B : Matrix S S ℂ := fun i j =>
    ∑ y : E, ∑ x : E, star (a x) * A (i, x) (j, y) * a y
  have h : retained a * A * retained a = B ⊗ₖ LabelResetBandwidth.pure a := by
    ext ⟨i, x⟩ ⟨j, y⟩
    have hleft (z : E) :
        ((retained a : Matrix (S × E) (S × E) ℂ) * A) (i, x) (j, z) =
          ∑ w : E, a x * star (a w) * A (i, w) (j, z) := by
      simp [retained, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply, ite_mul]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have simplify (k : S) (z : E) :
        (retained a : Matrix (S × E) (S × E) ℂ) (k, z) (j, y) =
          if k = j then a z * star (a y) else 0 := by
      simp [retained, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, Matrix.one_apply, ite_mul]
    have hsum :
        (∑ k : S, ∑ z : E, ((retained a : Matrix (S × E) (S × E) ℂ) * A) (i, x) (k, z) *
            (if k = j then a z * star (a y) else 0)) =
          ∑ z : E, ((retained a : Matrix (S × E) (S × E) ℂ) * A) (i, x) (j, z) *
            (a z * star (a y)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    simp only [simplify, hsum]
    change (∑ z : E, ((retained a : Matrix (S × E) (S × E) ℂ) * A) (i, x) (j, z) *
      (a z * star (a y))) = B i j * (a x * star (a y))
    simp only [hleft, B, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hm : partialTraceRight (B ⊗ₖ LabelResetBandwidth.pure a) = B := by
    exact (partialTraceRight_kronecker B _).trans (by
      rw [LabelResetBandwidth.trace_pure a ha, one_smul])
  rw [h, hm]

/-- Leakage is a lower bound for the fixed-marginal distance. Equality
holds exactly when the joint density has zero retained-to-escaped block. -/
theorem lower_endpoint (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E)) :
    0 ≤ leakage a X ∧ leakage a X ≤ 1 ∧ leakage a X ≤ distance a ha X ∧
      (distance a ha X = leakage a X ↔
        retained a * CStarMatrix.ofMatrix.symm X.val * (1 - retained a) = 0) := by
  let A := CStarMatrix.ofMatrix.symm X.val
  let p := LabelResetBandwidth.pure a
  let P : Matrix (S × E) (S × E) ℂ := retained a
  let Q : Matrix (S × E) (S × E) ℂ := 1 - P
  let R := partialTraceRight A ⊗ₖ p
  let H := A - R
  have hp : p.PosSemidef := posSemidef_vecMulVec_self_star a
  have hA : A.PosSemidef := density_posSemidef X
  have hR : R.PosSemidef := (partialTraceRight_posSemidef hA).kronecker hp
  have hP : P.IsHermitian := ((PosSemidef.one (n := S)).kronecker hp).isHermitian
  have hPP : P * P = P := retained_square a ha
  have hQQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hPP]
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hAtrace : A.trace = 1 := X.prop.2
  have hRtrace : R.trace = 1 := by
    change ((partialTraceRight A) ⊗ₖ p).trace = 1
    rw [Matrix.trace_kronecker, trace_partialTraceRight,
      LabelResetBandwidth.trace_pure a ha, mul_one, hAtrace]
  have hsum (T : Matrix (S × E) (S × E) ℂ) :
      (P * T).trace.re + (Q * T).trace.re = T.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul,
      show P + Q = 1 by dsimp [Q]; abel, Matrix.one_mul]
  have hright (B : Matrix S S ℂ) : P * (B ⊗ₖ p) = B ⊗ₖ p := by
    change ((1 : Matrix S S ℂ) ⊗ₖ p) * (B ⊗ₖ p) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, pure_square a ha]
  have hleft (B : Matrix S S ℂ) : (B ⊗ₖ p) * P = B ⊗ₖ p := by
    change (B ⊗ₖ p) * ((1 : Matrix S S ℂ) ⊗ₖ p) = _
    rw [← mul_kronecker_mul, Matrix.mul_one, pure_square a ha]
  have hQR : Q * R = 0 := by simp [Q, R, Matrix.sub_mul, hright]
  have hRQ : R * Q = 0 := by simp [Q, R, Matrix.mul_sub, hleft]
  have hH : H.IsHermitian := hA.isHermitian.sub hR.isHermitian
  have hHtrace : H.trace = 0 := by simp [H, Matrix.trace_sub, hAtrace, hRtrace]
  have hread : leakage a X = (Q * H).trace.re := by
    change (Q * A).trace.re = (Q * H).trace.re
    simp [H, Matrix.mul_sub, hQR]
  have hdist : distance a ha X = traceNorm H / 2 := rfl
  let U := posPart H
  let V := negPart H
  have hU : U.PosSemidef := (CFC.posPart_nonneg H).posSemidef
  have hV : V.PosSemidef := (CFC.negPart_nonneg H).posSemidef
  have hUV : U - V = H := CFC.posPart_sub_negPart H hH
  have htr := congrArg Complex.re (congrArg Matrix.trace hUV)
  rw [Matrix.trace_sub, Complex.sub_re, hHtrace, Complex.zero_re] at htr
  have hmass := trace_norm_jordan_mass H hH
  change traceNorm H = U.trace.re + V.trace.re at hmass
  have htest : (Q * (U - V)).trace.re = (Q * H).trace.re :=
    congrArg (fun T : Matrix (S × E) (S × E) ℂ => (Q * T).trace.re) hUV
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← hread] at htest
  have hgap : distance a ha X - leakage a X = (P * U).trace.re + (Q * V).trace.re := by
    linarith [hsum U]
  have hpu := trace_test_nonneg hP hPP hU
  have hqv := trace_test_nonneg hQ hQQ hV
  have he : leakage a X = (Q * A).trace.re := rfl
  refine ⟨trace_test_nonneg hQ hQQ hA, ?_, ?_, ?_⟩
  · have hb := hsum A
    rw [hAtrace, Complex.one_re, ← he] at hb
    linarith [trace_test_nonneg hP hPP hA]
  · linarith
  constructor
  · intro eq
    have hu : U * P = 0 := right_zero_of_trace_test_zero hP hPP hU (by linarith)
    have hv : V * Q = 0 := right_zero_of_trace_test_zero hQ hQQ hV (by linarith)
    have hu' : P * U = 0 := by
      simpa [conjTranspose_mul, hP.eq, hU.isHermitian.eq] using congrArg conjTranspose hu
    change P * A * Q = 0
    have h := congrArg (fun T : Matrix (S × E) (S × E) ℂ => P * T * Q) hUV
    have hl : P * (U - V) * Q = 0 := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, hv, sub_zero, ← Matrix.mul_assoc, hu', Matrix.zero_mul]
    have hr : P * H * Q = P * A * Q := by
      change P * (A - R) * Q = _
      rw [Matrix.mul_assoc, Matrix.sub_mul, hRQ, sub_zero, ← Matrix.mul_assoc]
    exact hr.symm.trans (h.symm.trans hl)
  · intro hcross
    change P * A * Q = 0 at hcross
    have hcross' : Q * A * P = 0 := by
      simpa [conjTranspose_mul, hP.eq, hQ.eq, hA.isHermitian.eq, ← Matrix.mul_assoc] using
        congrArg conjTranspose hcross
    have hsplit : A = P * A * P + Q * A * Q := by
      calc
        A = (P + Q) * A * (P + Q) := by rw [show P + Q = 1 by dsimp [Q]; abel,
          Matrix.one_mul, Matrix.mul_one]
        _ = P * A * P + Q * A * Q := by
          simp [Matrix.add_mul, Matrix.mul_add, hcross, hcross']
    let B := partialTraceRight (Q * A * Q)
    have hB : B.PosSemidef := partialTraceRight_posSemidef
      (by simpa only [hQ.eq] using hA.conjTranspose_mul_mul_same Q)
    have hD : H = Q * A * Q - B ⊗ₖ p := by
      have hs : partialTraceRight A = partialTraceRight (P * A * P) + B := by
        conv_lhs => rw [hsplit, partialTraceRight_add]
      have hc : P * A * P = partialTraceRight (P * A * P) ⊗ₖ p :=
        retained_compression a ha A
      dsimp only [H, R]
      rw [hs, add_kronecker, ← hc]
      calc
        A - (P * A * P + B ⊗ₖ p) =
            (P * A * P + Q * A * Q) - (P * A * P + B ⊗ₖ p) :=
          congrArg (· - (P * A * P + B ⊗ₖ p)) hsplit
        _ = _ := by abel
    have horth : (Q * A * Q) * (B ⊗ₖ p) = 0 := by
      rw [Matrix.mul_assoc, show Q * (B ⊗ₖ p) = 0 by simp [Q, Matrix.sub_mul, hright],
        Matrix.mul_zero]
    have hnorm := traceNorm_sub_orthogonal _ _
      (by simpa only [hQ.eq] using hA.conjTranspose_mul_mul_same Q) (hB.kronecker hp) horth
    have hbt : (B ⊗ₖ p).trace = (Q * A * Q).trace := by
      rw [Matrix.trace_kronecker, LabelResetBandwidth.trace_pure a ha, mul_one]
      exact trace_partialTraceRight (Q * A * Q)
    rw [hD, hnorm, hbt, trace_compress Q A hQQ] at hdist
    linarith only [hdist, he]

/-- A vanishing or unit leakage fixes the distance at the same endpoint. -/
theorem distance_at_leakage_endpoints (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (X : DensityState (S × E)) (h : leakage a X = 0 ∨ leakage a X = 1) :
    distance a ha X = leakage a X := by
  obtain ⟨_, _, hlo, hiff⟩ := lower_endpoint a ha X
  rcases h with hz | ho
  · let Q : Matrix (S × E) (S × E) ℂ := 1 - retained a
    have hP : (retained a : Matrix (S × E) (S × E) ℂ).IsHermitian :=
      ((PosSemidef.one (n := S)).kronecker (posSemidef_vecMulVec_self_star a)).isHermitian
    have hQ : Q.IsHermitian := isHermitian_one.sub hP
    have hQQ : Q * Q = Q := by
      dsimp [Q]
      noncomm_ring [retained_square (S := S) a ha]
    have hAQ := right_zero_of_trace_test_zero hQ hQQ (density_posSemidef X) hz
    apply hiff.mpr
    change retained a * CStarMatrix.ofMatrix.symm X.val * Q = 0
    rw [Matrix.mul_assoc, hAQ, Matrix.mul_zero]
  · exact le_antisymm (by rw [ho]; exact traceDistance_le_one _ _) hlo

/-- A one-dimensional environment gives the origin for every joint density. -/
private theorem singleton_environment [Subsingleton E] (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (X : DensityState (S × E)) : leakage a X = 0 ∧ distance a ha X = 0 := by
  have hp : LabelResetBandwidth.pure a = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    have h := LabelResetBandwidth.trace_pure a ha
    rw [Matrix.one_apply_eq]
    change (∑ j, LabelResetBandwidth.pure a j j) = 1 at h
    rwa [Finset.sum_eq_single i (fun j _ hj => (hj (Subsingleton.elim j i)).elim)
      (fun hi => (hi (Finset.mem_univ i)).elim)] at h
  have hP : (retained a : Matrix (S × E) (S × E) ℂ) = 1 := by
    rw [retained, hp, one_kronecker_one]
  have he : leakage a X = 0 := by simp [leakage, hP]
  have hd := (lower_endpoint a ha X).2.2.2.mpr (by simp [hP])
  exact ⟨he, hd.trans he⟩

/-- The only jointly attainable pair for a one-dimensional environment is the
origin. A retained product direction gives a witness in every nonempty system. -/
theorem singleton_environment_region [Nonempty S] [Subsingleton E]
    (a : E → ℂ) (ha : star a ⬝ᵥ a = 1) (e d : ℝ) :
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
    e = 0 ∧ d = 0 := by
  constructor
  · rintro ⟨X, he, hd⟩
    obtain ⟨he', hd'⟩ := singleton_environment a ha X
    exact ⟨he.symm.trans he', hd.symm.trans hd'⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨i⟩ := ‹Nonempty S›
    let v : S → ℂ := fun j => if j = i then 1 else 0
    have hv : star v ⬝ᵥ v = 1 := by
      simp [v, dotProduct, Pi.star_apply, apply_ite (star : ℂ → ℂ)]
    let Y : DensityState S :=
      ⟨CStarMatrix.ofMatrix (LabelResetBandwidth.pure v),
        map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (posSemidef_vecMulVec_self_star v).nonneg,
        LabelResetBandwidth.trace_pure v hv⟩
    let Z : DensityState E :=
      ⟨CStarMatrix.ofMatrix (LabelResetBandwidth.pure a),
        map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (posSemidef_vecMulVec_self_star a).nonneg,
        LabelResetBandwidth.trace_pure a ha⟩
    exact ⟨productState Y Z, singleton_environment a ha (productState Y Z)⟩

omit [DecidableEq E] in
private theorem exists_orthogonal_unit [Nontrivial E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) : ∃ b : E → ℂ, star b ⬝ᵥ b = 1 ∧ star a ⬝ᵥ b = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne E
  let F : Matrix E Unit ℂ := fun x _ => if x = i then 1 else 0
  let G : Matrix E Unit ℂ := fun x _ => a x
  have hF : Fᴴ * F = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simp [F, apply_ite (star : ℂ → ℂ)]
  have hG : Gᴴ * G = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simpa [G, dotProduct, Pi.star_apply] using ha
  obtain ⟨U, hU⟩ := LabelResetBandwidth.exists_unitary_extension F G hF hG
  let V : Matrix E E ℂ := U
  have hv : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hVi (x : E) : V x i = a x := by
    have h : (V * F) x () = G x () := congrArg (fun M : Matrix E Unit ℂ => M x ()) hU
    rw [Matrix.mul_apply] at h
    simpa [F, G, mul_ite] using h
  let b : E → ℂ := fun x => V x j
  refine ⟨b, ?_, ?_⟩
  · have h := congrArg (fun M : Matrix E E ℂ => M j j) hv
    simpa [b, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h
  · have h := congrArg (fun M : Matrix E E ℂ => M i j) hv
    simpa [b, hVi, hij, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      dotProduct, Pi.star_apply] using h

/-- In an environment of dimension at least two, every lower-endpoint pair
is jointly realizable with the specified unit environment vector. -/
theorem lower_endpoint_attainable [Nonempty S] [Nontrivial E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (e : ℝ) :
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = e) ↔
    0 ≤ e ∧ e ≤ 1 := by
  constructor
  · rintro ⟨X, he, _⟩
    simpa only [he] using And.intro (lower_endpoint a ha X).1 (lower_endpoint a ha X).2.1
  · rintro ⟨he, he'⟩
    obtain ⟨i⟩ := ‹Nonempty S›
    obtain ⟨b, hb, hab⟩ := exists_orthogonal_unit a ha
    let v : S → ℂ := fun j => if j = i then 1 else 0
    have hv : star v ⬝ᵥ v = 1 := by
      simp [v, dotProduct, Pi.star_apply, apply_ite (star : ℂ → ℂ)]
    let A := LabelResetBandwidth.pure v
    let p := LabelResetBandwidth.pure a
    let q := LabelResetBandwidth.pure b
    let B := (1 - e) • p + e • q
    let Y : DensityState S :=
      ⟨CStarMatrix.ofMatrix A,
        map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (posSemidef_vecMulVec_self_star v).nonneg,
        LabelResetBandwidth.trace_pure v hv⟩
    have hp : p.PosSemidef := posSemidef_vecMulVec_self_star a
    have hq : q.PosSemidef := posSemidef_vecMulVec_self_star b
    have hB : B.PosSemidef := (hp.smul (sub_nonneg.mpr he')).add (hq.smul he)
    have htB : B.trace = 1 := by
      change ((1 - e) • p + e • q).trace = 1
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        LabelResetBandwidth.trace_pure a ha, LabelResetBandwidth.trace_pure b hb]
      simp [Complex.real_smul]
    let Z : DensityState E :=
      ⟨CStarMatrix.ofMatrix B, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hB.nonneg, htB⟩
    let X := productState Y Z
    have hpq : p * q = 0 := by
      simp [p, q, LabelResetBandwidth.pure, Matrix.vecMulVec_mul_vecMulVec, hab]
    have hpp : p * p = p := pure_square a ha
    have hpB : p * B = (1 - e) • p := by
      simp [B, Matrix.mul_add, hpp, hpq]
    have hPQ : retained a * (A ⊗ₖ B) = A ⊗ₖ ((1 - e) • p) := by
      change ((1 : Matrix S S ℂ) ⊗ₖ p) * (A ⊗ₖ B) = _
      rw [← mul_kronecker_mul, Matrix.one_mul, hpB]
    have hleak : leakage a X = e := by
      change (((1 - retained a) * (A ⊗ₖ B))).trace.re = e
      rw [Matrix.sub_mul, Matrix.one_mul, hPQ, Matrix.trace_sub,
        Matrix.trace_kronecker, Matrix.trace_kronecker,
        LabelResetBandwidth.trace_pure v hv, htB, Matrix.trace_smul,
        LabelResetBandwidth.trace_pure a ha]
      simp [Complex.real_smul]
    have hcross : retained a * (A ⊗ₖ B) * (1 - retained a) = 0 := by
      rw [hPQ, Matrix.mul_sub, Matrix.mul_one]
      rw [show retained a = ((1 : Matrix S S ℂ) ⊗ₖ p) from rfl, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.smul_mul, hpp, sub_self]
    exact ⟨X, hleak, ((lower_endpoint a ha X).2.2.2.mpr hcross).trans hleak⟩

end

end D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
