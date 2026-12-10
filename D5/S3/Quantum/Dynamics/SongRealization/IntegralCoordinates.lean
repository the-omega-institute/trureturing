/- GID: D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational skew orbit has connected integral coordinates with exact marked transfer times. -/

import D5.S3.Quantum.Dynamics.SongRealization.RationalOrbit
import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Batteries.Tactic.OpenPrivate

/-!
# Connected integral skew coordinates

This implements Song's orthonormal embedding and source-component restriction
in the proof of Theorem 5.5, followed by positive denominator clearing.
-/

namespace D5.S3.Quantum.Dynamics.SongRealization

open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer (SongAdmissible walk)
open private exp_intertwines from D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
open Matrix Real NormedSpace
open scoped Matrix
noncomputable section

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- Put the marked coordinates first and the complementary projection second. -/
private def coordinateEmbedding (U : Matrix n ι ℚ) : Matrix (ι ⊕ n) n ℚ :=
  fromRows Uᵀ (1 - U * Uᵀ)

private theorem coordinateEmbedding_gram (U : Matrix n ι ℚ) (hU : Uᵀ * U = 1) :
    (coordinateEmbedding U)ᵀ * coordinateEmbedding U = 1 := by
  have hp : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
  rw [coordinateEmbedding, transpose_fromRows, fromCols_mul_fromRows,
    transpose_transpose, transpose_sub, transpose_mul, transpose_transpose, transpose_one,
    sub_mul, mul_sub, mul_sub, hp]
  simp

private theorem coordinateEmbedding_mark (U : Matrix n ι ℚ) (hU : Uᵀ * U = 1) (i : ι) :
    coordinateEmbedding U *ᵥ U.col i = Pi.single (Sum.inl i) 1 := by
  have hp : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  rw [show U.col i = U *ᵥ Pi.single i 1 from (mulVec_single_one U i).symm,
    mulVec_mulVec, coordinateEmbedding, fromRows_mul, hU, hp, fromRows_mulVec,
    one_mulVec, zero_mulVec]
  funext v
  rcases v with j | j
  · by_cases h : j = i <;> simp [h]
  · simp

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
private theorem coordinate_skew (J : Matrix ι n ℚ) (A : Matrix n n ℚ) (hA : Aᵀ = -A) :
    (J * A * Jᵀ)ᵀ = -(J * A * Jᵀ) := by
  rw [transpose_mul, transpose_transpose, transpose_mul, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

omit [DecidableEq ι] in
private theorem coordinate_intertwines (J : Matrix ι n ℚ) (A : Matrix n n ℚ) (hJ : Jᵀ * J = 1) :
    (J * A * Jᵀ) * J = J * A := by
  rw [Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- Transport the existing complex intertwining identity through the real embedding. -/
private theorem exp_rectangular (A : Matrix ι ι ℝ) (B : Matrix n n ℝ) (C : Matrix ι n ℝ)
    (h : A * C = C * B) : exp A * C = C * exp B := by
  let f := Complex.ofRealHom
  have hc : A.map f * C.map f = C.map f * B.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  have he := exp_intertwines _ _ _ hc
  rw [← mapMatrix_real_exp, ← mapMatrix_real_exp, ← Matrix.map_mul, ← Matrix.map_mul] at he
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun he i) j)

private theorem exp_rectangular_smul (A : Matrix ι ι ℝ) (B : Matrix n n ℝ) (C : Matrix ι n ℝ)
    (h : A * C = C * B) (t : ℝ) : exp (t • A) * C = C * exp (t • B) :=
  exp_rectangular _ _ _ (by rw [Matrix.smul_mul, Matrix.mul_smul, h])

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
private theorem realEmbedding_mulVec (J : Matrix ι n ℚ) (v : n → ℚ) :
    J.map (Rat.castHom ℝ) *ᵥ realVector v = realVector (J *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) J v i).symm

private theorem coordinate_exp_mulVec (J : Matrix ι n ℚ) (A : Matrix n n ℚ)
    (hJ : Jᵀ * J = 1) (u : n → ℚ) (t : ℝ) :
    exp (t • realMatrix (J * A * Jᵀ)) *ᵥ realVector (J *ᵥ u) =
      J.map (Rat.castHom ℝ) *ᵥ (exp (t • realMatrix A) *ᵥ realVector u) := by
  have h : realMatrix (J * A * Jᵀ) * J.map (Rat.castHom ℝ) =
      J.map (Rat.castHom ℝ) * realMatrix A := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, coordinate_intertwines J A hJ]
  rw [← realEmbedding_mulVec, mulVec_mulVec, exp_rectangular_smul _ _ _ h, ← mulVec_mulVec]

/-- A coordinate walk entry equals the original dot product at every real time. -/
private theorem coordinate_marked_amplitude (w : ι → n → ℚ)
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (A₀ : Matrix n n ℚ) (i j : ι) (t : ℝ) :
    let U : Matrix n ι ℚ := Matrix.of fun k i => w i k
    let J := coordinateEmbedding U
    let A := J * A₀ * Jᵀ
    exp (t • realMatrix A) (Sum.inl i) (Sum.inl j) =
      realVector (w i) ⬝ᵥ (exp (t • realMatrix A₀) *ᵥ realVector (w j)) := by
  let U : Matrix n ι ℚ := Matrix.of fun k i => w i k
  let J := coordinateEmbedding U
  have hU : Uᵀ * U = 1 := rationalFrameGram w hw
  change exp (t • realMatrix (J * A₀ * Jᵀ)) (Sum.inl i) (Sum.inl j) = _
  have hmark : J *ᵥ w j = Pi.single (Sum.inl j) 1 :=
    coordinateEmbedding_mark U hU j
  have hreal : realVector (J *ᵥ w j) = Pi.single (Sum.inl j) 1 := by
    rw [hmark]
    ext k
    by_cases h : k = Sum.inl j <;> simp [realVector, h]
  have h := coordinate_exp_mulVec J A₀ (coordinateEmbedding_gram U hU) (w j) t
  rw [hreal, mulVec_single_one] at h
  exact congrFun h (Sum.inl i)

section Support

variable {R : Type*} [AddCommGroup R]

omit [Fintype n] [DecidableEq n] in
private theorem skew_entry (A : Matrix n n R) (hA : Aᵀ = -A) (i j : n) : A j i = -A i j :=
  congrFun (congrFun hA i) j

omit [Fintype n] [DecidableEq n] in
/-- The undirected graph of the off-diagonal nonzero entries of a skew matrix. -/
private def skewSupport (A : Matrix n n R) (hA : Aᵀ = -A) : SimpleGraph n where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := ⟨fun {i j} ⟨hij, h₀⟩ => ⟨hij.symm, by rwa [skew_entry A hA i j, neg_ne_zero]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [LinearOrder R] [IsOrderedAddMonoid R]

omit [Fintype n] [DecidableEq n] in
private theorem skewSupport_adj (A : Matrix n n R) (hA : Aᵀ = -A) (i j : n) :
    (skewSupport A hA).Adj i j ↔ A i j ≠ 0 := by
  refine ⟨And.right, fun hn => ⟨?_, hn⟩⟩
  rintro rfl
  exact hn (eq_zero_of_neg_eq (skew_entry A hA i i).symm)

end Support

omit [Fintype n] [Fintype ι] [DecidableEq ι] in
private def coordinateInclusion (e : ι ↪ n) : Matrix n ι ℝ :=
  Matrix.of fun i j => if i = e j then 1 else 0

omit [DecidableEq ι] in
private theorem coordinateInclusion_intertwines (A : Matrix n n ℝ) (e : ι ↪ n)
    (hclosed : ∀ i, i ∉ Set.range e → ∀ j, A i (e j) = 0) :
    A * coordinateInclusion e = coordinateInclusion e * A.submatrix e e := by
  classical
  ext i j
  have hleft : (A * coordinateInclusion e) i j = A i (e j) := by
    simp [coordinateInclusion, Matrix.mul_apply, mul_ite]
  rw [hleft]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hi
    simp [coordinateInclusion, Matrix.mul_apply, ite_mul, e.injective.eq_iff]
  · rw [hclosed i hi j, Matrix.mul_apply]
    apply (Finset.sum_eq_zero (fun k _ => ?_)).symm
    have hk : i ≠ e k := fun h => hi ⟨k, h.symm⟩
    simp [coordinateInclusion, hk]

/-- The exponential has zero entries from a component's columns to every outside row. -/
private theorem coordinateInclusion_exp (A : Matrix n n ℝ) (e : ι ↪ n)
    (hclosed : ∀ i, i ∉ Set.range e → ∀ j, A i (e j) = 0) (t : ℝ)
    (i : n) (j : ι) :
    exp (t • A) i (e j) =
      (coordinateInclusion e * exp (t • A.submatrix e e)) i j := by
  have h := congrFun (congrFun
    (exp_rectangular_smul _ _ _ (coordinateInclusion_intertwines A e hclosed) t) i) j
  simpa only [Matrix.mul_apply, coordinateInclusion, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

section Component

variable (A : Matrix n n ℚ) (hA : Aᵀ = -A)

private abbrev SourceComponent (s : n) := (skewSupport A hA).connectedComponentMk s

private def componentEmbedding (s : n) : SourceComponent A hA s ↪ n :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem component_exp (s i : n) (j : SourceComponent A hA s) (t : ℝ) :
    let C := SourceComponent A hA s
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    let e := componentEmbedding A hA s
    exp (t • realMatrix A) i j.val =
      (coordinateInclusion e * exp (t • (realMatrix A).submatrix e e)) i j := by
  dsimp only
  let C := SourceComponent A hA s
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let e := componentEmbedding A hA s
  have hclosed : ∀ i, i ∉ Set.range e → ∀ j, realMatrix A i (e j) = 0 := by
    intro k hk j
    by_contra h
    have hadj : (skewSupport A hA).Adj j.val k := by
      apply (skewSupport_adj A hA _ _).2
      rw [skew_entry A hA k j.val, neg_ne_zero]
      exact fun hz => h (by simp [show A k (e j) = 0 from hz])
    have hmem : k ∈ C.supp := C.mem_supp_of_adj_mem_supp j.property hadj
    exact hk ⟨⟨k, hmem⟩, rfl⟩
  exact coordinateInclusion_exp (realMatrix A) e hclosed t i j

/-- Every column from the component vanishes at outside rows for all real times. -/
private theorem component_exp_zero (s i : n) (j : SourceComponent A hA s) (t : ℝ)
    (hi : i ∉ (SourceComponent A hA s).supp) : exp (t • realMatrix A) i j.val = 0 := by
  let C := SourceComponent A hA s
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let e := componentEmbedding A hA s
  calc
    exp (t • realMatrix A) i j.val =
        (coordinateInclusion e * exp (t • (realMatrix A).submatrix e e)) i j :=
      component_exp A hA s i j t
    _ = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk : i ≠ e k := fun h => hi (h ▸ k.property)
      simp [coordinateInclusion, hk]

/-- Any nonzero source-column entry certifies membership in the source component. -/
private theorem mem_component_of_exp_ne_zero (s i : n) (t : ℝ)
    (h : exp (t • realMatrix A) i s ≠ 0) : i ∈ (SourceComponent A hA s).supp := by
  by_contra hi
  exact h (component_exp_zero A hA s i ⟨s, rfl⟩ t hi)

private theorem component_exp_entry (s : n) (i j : SourceComponent A hA s) (t : ℝ) :
    let C := SourceComponent A hA s
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    exp (t • realMatrix (A.submatrix Subtype.val Subtype.val)) i j =
      exp (t • realMatrix A) i.val j.val := by
  dsimp only
  let C := SourceComponent A hA s
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let e := componentEmbedding A hA s
  have h := component_exp A hA s (e i) j t
  dsimp only at h
  have hentry :
      (coordinateInclusion e * exp (t • (realMatrix A).submatrix e e)) (e i) j =
        exp (t • (realMatrix A).submatrix e e) i j := by
    simp [coordinateInclusion, Matrix.mul_apply, ite_mul, e.injective.eq_iff]
  exact (h.trans hentry).symm

end Component

section Integral

omit [DecidableEq n] in
/-- A positive common denominator works entrywise, including zero entries. -/
private theorem clearMatrixDenominators (A : Matrix n n ℚ) :
    ∃ (D : ℕ) (B : Matrix n n ℤ), 0 < D ∧
      ∀ i j, (B i j : ℚ) = (D : ℚ) * A i j := by
  classical
  let D := ∏ p : n × n, (A p.1 p.2).den
  have hD : 0 < D := Finset.prod_pos fun p _ => (A p.1 p.2).den_pos
  have hentries (i j : n) : ∃ z : ℤ, (z : ℚ) = (D : ℚ) * A i j := by
    have hdiv : (A i j).den ∣ D :=
      Finset.dvd_prod_of_mem (fun p : n × n => (A p.1 p.2).den)
        (Finset.mem_univ (i, j))
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨(k : ℤ) * (A i j).num, ?_⟩
    have hDq : (D : ℚ) = ((A i j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hq : ((A i j).num : ℚ) = A i j * ((A i j).den : ℚ) :=
      (div_eq_iff (by exact_mod_cast (A i j).den_ne_zero)).mp (A i j).num_div_den
    rw [Int.cast_mul, Int.cast_natCast, hDq, hq]
    ring
  choose entries hentries using hentries
  exact ⟨D, Matrix.of entries, hD, hentries⟩

omit [Fintype n] [DecidableEq n] in
private theorem integral_skew_of_scale (A : Matrix n n ℚ) (hA : Aᵀ = -A) (D : ℕ)
    (B : Matrix n n ℤ) (hB : ∀ i j, (B i j : ℚ) = (D : ℚ) * A i j) :
    Bᵀ = -B := by
  ext i j
  change B j i = -B i j
  have h : (B j i : ℚ) = -(B i j : ℚ) := by
    rw [hB, hB, skew_entry A hA i j, mul_neg]
  exact_mod_cast h

omit [Fintype n] [DecidableEq n] in
private theorem integral_zero_iff (A : Matrix n n ℚ) (D : ℕ) (hD : 0 < D)
    (B : Matrix n n ℤ) (hB : ∀ i j, (B i j : ℚ) = (D : ℚ) * A i j) (i j : n) :
    B i j = 0 ↔ A i j = 0 := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [← Int.cast_eq_zero (α := ℚ), hB, mul_eq_zero, or_iff_right hDq]

omit [Fintype n] [DecidableEq n] in
private theorem integral_real_scale (A : Matrix n n ℚ) (D : ℕ)
    (B : Matrix n n ℤ) (hB : ∀ i j, (B i j : ℚ) = (D : ℚ) * A i j) :
    B.map (Int.castRingHom ℝ) = (D : ℝ) • realMatrix A := by
  ext i j
  change (B i j : ℝ) = (D : ℝ) * (A i j : ℝ)
  have h := congrArg (fun q : ℚ => (q : ℝ)) (hB i j)
  simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using h

private theorem integral_exp_scale (A : Matrix n n ℚ) (D : ℕ) (B : Matrix n n ℤ)
    (hB : ∀ i j, (B i j : ℚ) = (D : ℚ) * A i j) (t : ℝ) :
    exp (t • B.map (Int.castRingHom ℝ)) = exp (((D : ℝ) * t) • realMatrix A) := by
  rw [integral_real_scale A D B hB, smul_smul, mul_comm t]

end Integral

omit [Fintype n] [DecidableEq n] in
/-- The integral matrix has precisely the edges of the original induced component. -/
private theorem integralComponent_support (A : Matrix n n ℚ) (hA : Aᵀ = -A) (s : n)
    (D : ℕ) (hD : 0 < D) (B : Matrix (SourceComponent A hA s) (SourceComponent A hA s) ℤ)
    (hB : Bᵀ = -B) (hscale : ∀ i j, (B i j : ℚ) = (D : ℚ) * A i.val j.val) :
    skewSupport B hB = (SourceComponent A hA s).toSimpleGraph := by
  let C := SourceComponent A hA s
  let Ac : Matrix C C ℚ := A.submatrix Subtype.val Subtype.val
  ext i j
  rw [skewSupport_adj]
  change B i j ≠ 0 ↔ (skewSupport A hA).Adj i.val j.val
  rw [skewSupport_adj, ne_eq, ne_eq, integral_zero_iff Ac D hD B hscale i j]
  rfl

/-- Real and complex walks use the same entries for a real generator. -/
private theorem integral_complex_exp (B : Matrix n n ℤ) (t : ℝ) :
    exp ((t : ℂ) • B.map (Int.castRingHom ℂ)) =
      (exp (t • B.map (Int.castRingHom ℝ))).map Complex.ofRealHom := by
  rw [mapMatrix_real_exp]
  congr 1
  ext i j
  change (t : ℂ) * (B i j : ℂ) = (((t * (B i j : ℝ)) : ℝ) : ℂ)
  simp

/-- Form the rational coordinate matrix, keep its exact source component and clear its denominators. -/
private theorem integralCoordinateComponent (w : ι → n → ℚ)
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (A₀ : Matrix n n ℚ) (hA₀ : A₀ᵀ = -A₀) (source : ι) (τ : ι → ℝ)
    (horbit : ∀ i, realVector (w i) =
      exp (τ i • realMatrix A₀) *ᵥ realVector (w source)) :
    let U : Matrix n ι ℚ := Matrix.of fun k i => w i k
    let J := coordinateEmbedding U
    let A := J * A₀ * Jᵀ
    let hA := coordinate_skew J A₀ hA₀
    let C := SourceComponent A hA (Sum.inl source)
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    ∃ (p : ι ↪ C) (D : ℕ) (B : Matrix C C ℤ) (hB : Bᵀ = -B),
      0 < D ∧ (∀ i, (p i).val = Sum.inl i) ∧
      (∀ i j : C, (B i j : ℚ) = (D : ℚ) * A i.val j.val) ∧
      skewSupport B hB = C.toSimpleGraph ∧ (skewSupport B hB).Connected ∧
      (∀ i j t, exp (t • B.map (Int.castRingHom ℝ)) (p i) (p j) =
        realVector (w i) ⬝ᵥ (exp (((D : ℝ) * t) • realMatrix A₀) *ᵥ realVector (w j))) ∧
      (∀ i, exp ((τ i / (D : ℝ)) • B.map (Int.castRingHom ℝ)) (p i) (p source) = 1) := by
  dsimp only
  let U : Matrix n ι ℚ := Matrix.of fun k i => w i k
  let J := coordinateEmbedding U
  let A := J * A₀ * Jᵀ
  let hA := coordinate_skew J A₀ hA₀
  let C := SourceComponent A hA (Sum.inl source)
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  let Ac : Matrix C C ℚ := A.submatrix Subtype.val Subtype.val
  have hAc : Acᵀ = -Ac := by
    ext i j
    exact skew_entry A hA i.val j.val
  have hunit (i : ι) : exp (τ i • realMatrix A) (Sum.inl i) (Sum.inl source) = 1 := by
    have h := coordinate_marked_amplitude w hw A₀ i source (τ i)
    dsimp only at h
    change exp (τ i • realMatrix A) (Sum.inl i) (Sum.inl source) = _
    rw [h, ← horbit i, realVector_dot]
    simp [hw]
  let p : ι ↪ C :=
    ⟨fun i => ⟨Sum.inl i, mem_component_of_exp_ne_zero A hA _ _ (τ i)
      (by rw [hunit]; exact one_ne_zero)⟩,
      fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)⟩
  obtain ⟨D, B, hD, hscale⟩ := clearMatrixDenominators Ac
  have hB := integral_skew_of_scale Ac hAc D B hscale
  have hG := integralComponent_support A hA _ D hD B hB hscale
  have he (i j : ι) (t : ℝ) :
      exp (t • B.map (Int.castRingHom ℝ)) (p i) (p j) =
        exp (((D : ℝ) * t) • realMatrix A) (Sum.inl i) (Sum.inl j) := by
    calc
      exp (t • B.map (Int.castRingHom ℝ)) (p i) (p j) =
          exp (((D : ℝ) * t) • realMatrix Ac) (p i) (p j) := by
        rw [integral_exp_scale Ac D B hscale]
      _ = _ := component_exp_entry A hA _ (p i) (p j) _
  refine ⟨p, D, B, hB, hD, fun _ => rfl, hscale, hG, hG.symm ▸ C.connected_toSimpleGraph,
    fun i j t => (he i j t).trans (coordinate_marked_amplitude w hw A₀ i j _), ?_⟩
  intro i
  have hD₀ : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [he, mul_div_cancel₀ _ hD₀, hunit]

/-- The rational orbit of an admissible set gives a finite connected integral skew
matrix whose marked source column has precisely the specified phase-one times. -/
theorem songIntegralCoordinateRealization {Λ : Set (AddCircle (1 : ℝ))}
    (hΛ : SongAdmissible Λ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (B : Matrix V V ℤ) (G : SimpleGraph V) (mark : Λ ↪ V) (P : ℝ),
      Bᵀ = -B ∧ G.Connected ∧ (∀ i j, G.Adj i j ↔ B i j ≠ 0) ∧ 0 < P ∧
        ∀ (i : Λ) (t : ℝ),
          let a := walk (B.map (Int.castRingHom ℂ)) t (mark i) (mark ⟨0, hΛ.2.1⟩)
          (‖a‖ = 1 ↔ ((t / P : ℝ) : AddCircle (1 : ℝ)) = i.val) ∧
            (((t / P : ℝ) : AddCircle (1 : ℝ)) = i.val → a = 1) := by
  classical
  obtain ⟨hfinite, hzero, hcos⟩ := hΛ
  let : Fintype Λ := hfinite.fintype
  let : DecidableEq Λ := Classical.decEq Λ
  let source : Λ := ⟨0, hzero⟩
  obtain ⟨x, d, b, _, _, hd, _, _, _, _, A₀, u, w, hA₀, _, hanchor, horbit,
    hdiag, hoffdiag, _, _, hphase⟩ := songRationalOrbit hfinite hzero hcos
  have hgram (i j : Λ) : w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simpa using hdiag i
    · simpa [h] using hoffdiag i j h
  let τ (i : Λ) := 2 * π * x i / √(d : ℝ)
  have hw (i : Λ) : realVector (w i) =
      exp (τ i • realMatrix A₀) *ᵥ realVector (w source) := by
    rw [show w source = u from hanchor]
    exact horbit i
  let U : Matrix (OrbitIndex b) Λ ℚ := Matrix.of fun k i => w i k
  let J := coordinateEmbedding U
  let A := J * A₀ * Jᵀ
  let hA := coordinate_skew J A₀ hA₀
  let C := SourceComponent A hA (Sum.inl source)
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  obtain ⟨p, D, B, hB, hD, _, _, _, hconn, htransport, _⟩ :=
    integralCoordinateComponent w hgram A₀ hA₀ source τ hw
  have hDReal : (0 : ℝ) < D := by exact_mod_cast hD
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  let P := 2 * π / (√(d : ℝ) * (D : ℝ))
  refine ⟨C, inferInstance, inferInstance, B, skewSupport B hB, p, P, hB, hconn,
    skewSupport_adj B hB, div_pos (by positivity) (mul_pos (sqrt_pos.2 hdReal) hDReal), ?_⟩
  intro i t
  have htime :
      ((D : ℝ) * t) / (2 * π / √(d : ℝ)) = t / P := by
    dsimp only [P]
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  have h := hphase i ((D : ℝ) * t)
  dsimp only at h ⊢
  rw [htime] at h
  have ha := htransport i source t
  rw [show w source = u from hanchor] at ha
  have hcast : walk (B.map (Int.castRingHom ℂ)) t (p i) (p source) =
      (exp (t • B.map (Int.castRingHom ℝ)) (p i) (p source) : ℂ) := by
    rw [walk, integral_complex_exp]
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, ha]
  exact ⟨h.1, fun ht => by rw [h.2 ht, Complex.ofReal_one]⟩

end

end D5.S3.Quantum.Dynamics.SongRealization
