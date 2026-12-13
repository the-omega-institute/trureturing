/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: A calibrated Bell frame reduces the normalized double-commutator Choi operator and transports rank tests. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

/-- Matrix-unit Choi entries for a two-sided multiplication, in reference-first order. -/
private theorem sandwich_choi_entries {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℂ) :
    (fun (p q : n × n) => (B * Matrix.single p.1 q.1 (1 : ℂ) * C : Matrix n n ℂ) p.2 q.2) =
      Matrix.vecMulVec B.vec (star Cᴴ.vec) := by
  ext ⟨r, a⟩ ⟨s, b⟩
  change (B * Matrix.single r s (1 : ℂ) * C : Matrix n n ℂ) a b = B a r * star (star (C s b))
  rw [star_star, Matrix.mul_assoc, Matrix.mul_apply]
  have h (j : n) : (Matrix.single r s (1 : ℂ) * C : Matrix n n ℂ) j b = if j = r then C s b else 0 := by
    by_cases hj : j = r
    · subst j
      simp
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj, ite_eq_right hj]
  simp [h, mul_ite]

/-- Matrix-unit Choi entries of a scalar multiple of trace times identity. -/
private theorem depolarizing_choi_entries {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) :
    (fun (p q : n × n) =>
        c * (Matrix.single p.1 q.1 (1 : ℂ)).trace * (1 : Matrix n n ℂ) p.2 q.2) =
      c • (1 : Matrix (n × n) (n × n) ℂ) := by
  ext ⟨r, a⟩ ⟨s, b⟩
  by_cases h : r = s
  · subst s
    simp [Matrix.trace_single_eq_same, Matrix.one_apply]
  · simp [Matrix.trace_single_eq_of_ne r s (1 : ℂ) h, Matrix.one_apply, h]


end D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

open Matrix
open scoped Kronecker
set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

abbrev Site := Fin 4
abbrev ChoiIndex := Site × Site

def pauli {R : Type*} [Ring R] (ι : R) (i : Fin 3) : Matrix (Fin 2) (Fin 2) R :=
  ![!![0, 1; 1, 0], !![0, -ι; ι, 0], !![1, 0; 0, -1]] i

/-- Lexicographic physical qubit coordinates, in site order A then B. -/
def qubits (a : Site) : Fin 2 × Fin 2 :=
  (⟨a.val / 2, by omega⟩, ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩)

def left {R : Type*} [Ring R] (ι : R) (i : Fin 3) : Matrix Site Site R :=
  (pauli ι i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)).submatrix qubits qubits

def right {R : Type*} [Ring R] (ι : R) (i : Fin 3) : Matrix Site Site R :=
  ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ pauli ι i).submatrix qubits qubits

def alignedAxis (cyclic : Bool) (i : Fin 3) : Fin 3 := if cyclic then i + 1 else i

def commutator {R : Type*} [Ring R] (B M : Matrix Site Site R) : Matrix Site Site R :=
  B * M - M * B

def doubleComm {R : Type*} [Ring R] (ι : R) (cyclic : Bool) (M : Matrix Site Site R) :
    Matrix Site Site R :=
  ∑ i : Fin 3, commutator (left ι i) (commutator (right ι (alignedAxis cyclic i)) M)

/-- Four times the slope W in J(t) = I/16 - t W/4. -/
def slope4 {R : Type*} [Ring R] (ι : R) (cyclic : Bool) :
    Matrix ChoiIndex ChoiIndex R :=
  fun p q => doubleComm ι cyclic (Matrix.single p.1 q.1 1) p.2 q.2

def sector2 {R : Type*} [Ring R] [StarRing R] : Matrix ChoiIndex ChoiIndex R :=
  let outer (m : Matrix Site Site R) := Matrix.vecMulVec m.vec (star m.vec)
  let E (i j : Site) := Matrix.single i j (1 : R)
  outer (Matrix.diagonal ![-1, 1, 1, 1]) - 4 • outer (E 0 0) +
    (outer (E 0 1 + E 1 0) + outer (E 0 2 + E 2 0) + outer (E 0 3 + E 3 0)) -
    (outer (E 1 2 - E 2 1) + outer (E 1 3 - E 3 1) + outer (E 2 3 - E 3 2))

/-- Columns are the singlet and its three left Pauli translates, scaled by √2. -/
def bell {R : Type*} [Ring R] (ι : R) : Matrix Site Site R :=
  let s : Site → R := ![0, 1, -1, 0]
  fun a j => Fin.cases (s a) (fun k => (left ι k *ᵥ s) a) j

/-- The left-qubit cyclic Pauli rotation, scaled by two. -/
def rotate {R : Type*} [Ring R] (ι : R) : Matrix Site Site R :=
  1 + ∑ i : Fin 3, ι • left ι i

def frame {R : Type*} [Ring R] (ι : R) (cyclic : Bool) : Matrix Site Site R :=
  if cyclic then rotate ι * bell ι else bell ι

def frameNormSq (cyclic : Bool) : ℕ := if cyclic then 8 else 2

/-- Reference-first lift of conjugation by a physical-site matrix. -/
def lift {R : Type*} [Ring R] [StarRing R] (H : Matrix Site Site R) :
    Matrix ChoiIndex ChoiIndex R := H.map star ⊗ₖ H

private abbrev gi : GaussianInt := ⟨0, 1⟩

-- The finite certificates are proved by kernel reduction in Gaussian integers.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem gaussianSectors (c : Bool) :
    slope4 gi c * lift (frame gi c) = 2 • (lift (frame gi c) * sector2) := by
  cases c <;> exact Matrix.ext (by decide +kernel)

private theorem gaussianGram (c : Bool) :
    (frame gi c)ᴴ * frame gi c = frameNormSq c • 1 := by
  cases c <;> exact Matrix.ext (by decide +kernel)

private theorem gaussianGram' (c : Bool) :
    frame gi c * (frame gi c)ᴴ = frameNormSq c • 1 := by
  cases c <;> exact Matrix.ext (by decide +kernel)


private abbrev gc := GaussianInt.toComplex

private theorem gc_i : gc gi = Complex.I := by
  change ((gi : GaussianInt) : ℂ) = _
  simp [gi, GaussianInt.toComplex_def']

private theorem gc_star (a : GaussianInt) : gc (star a) = star (gc a) :=
  GaussianInt.toComplex_star a

private theorem map_adjoint {m n : Type*} (M : Matrix m n GaussianInt) :
    Mᴴ.map gc = (M.map gc)ᴴ := by
  ext i j
  exact gc_star _

private theorem map_kron {m n p q : Type*}
    (A : Matrix m n GaussianInt) (B : Matrix p q GaussianInt) :
    (A ⊗ₖ B).map gc = A.map gc ⊗ₖ B.map gc := by
  ext i j
  exact gc.map_mul _ _

private theorem map_pauli (i : Fin 3) : (pauli gi i).map gc = pauli Complex.I i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    first | exact gc.map_zero | exact gc.map_one | exact gc_i |
      exact (gc.map_neg _).trans (congrArg Neg.neg gc_i) | exact ((gc.map_neg 1).trans (congrArg Neg.neg gc.map_one))

private theorem map_left (i : Fin 3) : (left gi i).map gc = left Complex.I i := by
  unfold left
  change ((pauli gi i ⊗ₖ 1).map gc).submatrix qubits qubits = _
  rw [map_kron, map_pauli, Matrix.map_one gc (gc.map_zero) (gc.map_one)]

private theorem map_right (i : Fin 3) : (right gi i).map gc = right Complex.I i := by
  unfold right
  change ((1 ⊗ₖ pauli gi i).map gc).submatrix qubits qubits = _
  rw [map_kron, map_pauli, Matrix.map_one gc (gc.map_zero) (gc.map_one)]

private theorem map_double (c : Bool) (M : Matrix Site Site GaussianInt) :
    (doubleComm gi c M).map gc = doubleComm Complex.I c (M.map gc) := by
  change gc.mapMatrix (doubleComm gi c M) = _
  simp only [doubleComm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [commutator, map_sub, map_mul]
  change ((left gi i).map gc * ((right gi (alignedAxis c i)).map gc * M.map gc -
      M.map gc * (right gi (alignedAxis c i)).map gc) -
      ((right gi (alignedAxis c i)).map gc * M.map gc -
      M.map gc * (right gi (alignedAxis c i)).map gc) * (left gi i).map gc) = _
  rw [map_left, map_right]

private theorem map_slope (c : Bool) : (slope4 gi c).map gc = slope4 Complex.I c := by
  ext p q
  change (doubleComm gi c (Matrix.single p.1 q.1 1)).map gc p.2 q.2 = _
  rw [map_double, Matrix.map_single, map_one]
  rfl

private theorem map_bell : (bell gi).map gc = bell Complex.I := by
  have hs (a : Site) : gc (![0, 1, -1, 0] a) = ![0, 1, -1, 0] a := by
    fin_cases a
    exacts [gc.map_zero, gc.map_one, ((gc.map_neg 1).trans (congrArg Neg.neg gc.map_one)), gc.map_zero]
  ext a j
  refine Fin.cases (hs a) (fun k => ?_) j
  change gc (∑ b, left gi k a b * ![0, 1, -1, 0] b) =
    ∑ b, left Complex.I k a b * ![0, 1, -1, 0] b
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl := congrFun (congrFun (map_left k) a) b
  rw [map_mul, hs, ← hl]
  rfl

private theorem map_rotate : (rotate gi).map gc = rotate Complex.I := by
  change gc.mapMatrix (rotate gi) = _
  simp only [rotate, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  change gc (gi * left gi i a b) = Complex.I * left Complex.I i a b
  rw [map_mul, gc_i]
  exact congrArg (Complex.I * ·) (congrFun (congrFun (map_left i) a) b)

private theorem map_frame (c : Bool) : (frame gi c).map gc = frame Complex.I c := by
  cases c <;> simp [frame, Matrix.map_mul, map_rotate, map_bell]

private theorem map_lift (H : Matrix Site Site GaussianInt) :
    (lift H).map gc = lift (H.map gc) := by
  rw [lift, map_kron, lift]
  congr 1
  ext a b
  exact gc_star _

private theorem map_sector : (sector2 : Matrix ChoiIndex ChoiIndex GaussianInt).map gc =
    (sector2 : Matrix ChoiIndex ChoiIndex ℂ) := by
  have hd : (Matrix.diagonal (![-1, 1, 1, 1] : Site → GaussianInt)).map gc =
      Matrix.diagonal (![-1, 1, 1, 1] : Site → ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
      fin_cases i
      exacts [((gc.map_neg 1).trans (congrArg Neg.neg gc.map_one)), gc.map_one, gc.map_one, gc.map_one]
    · simp [Matrix.diagonal_apply_ne _ h]
  have ho (M : Matrix Site Site GaussianInt) :
      (Matrix.vecMulVec M.vec (star M.vec)).map gc =
        Matrix.vecMulVec (M.map gc).vec (star (M.map gc).vec) := by
    ext p q
    exact (gc.map_mul _ _).trans (congrArg (gc (M.vec p) * ·) (gc_star _))
  change gc.mapMatrix (sector2 : Matrix ChoiIndex ChoiIndex GaussianInt) = _
  simp only [sector2, map_add, map_sub, map_nsmul]
  change (Matrix.vecMulVec _ _).map gc - 4 • (Matrix.vecMulVec _ _).map gc + _ - _ = _
  simp only [RingHom.mapMatrix_apply, ho, hd, Matrix.map_add gc gc.map_add,
    Matrix.map_sub gc gc.map_sub, Matrix.map_single, map_one]

private theorem slope_intertwines (c : Bool) :
    slope4 Complex.I c * lift (frame Complex.I c) =
      2 • (lift (frame Complex.I c) * sector2) := by
  have h := congrArg (fun M => gc.mapMatrix M) (gaussianSectors c)
  simp only [map_mul, map_nsmul, RingHom.mapMatrix_apply, map_slope, map_lift,
    map_frame, map_sector] at h
  exact h

private theorem frame_gram (c : Bool) :
    (frame Complex.I c)ᴴ * frame Complex.I c = frameNormSq c • 1 := by
  have h := congrArg (fun M => gc.mapMatrix M) (gaussianGram c)
  simp only [map_mul, map_nsmul, map_one, RingHom.mapMatrix_apply, map_adjoint,
    map_frame] at h
  exact h

private theorem frame_gram' (c : Bool) :
    frame Complex.I c * (frame Complex.I c)ᴴ = frameNormSq c • 1 := by
  have h := congrArg (fun M => gc.mapMatrix M) (gaussianGram' c)
  simp only [map_mul, map_nsmul, map_one, RingHom.mapMatrix_apply, map_adjoint,
    map_frame] at h
  exact h

noncomputable def lambda (c : Bool) (t : ℝ) (M : Matrix Site Site ℂ) : Matrix Site Site ℂ :=
  ((1/4 : ℂ) * M.trace) • 1 - ((t : ℂ)/4) • doubleComm Complex.I c M

noncomputable def normalizedChoi (c : Bool) (t : ℝ) : Matrix ChoiIndex ChoiIndex ℂ :=
  (1/4 : ℂ) • (Matrix.of fun (p q : ChoiIndex) => lambda c t (Matrix.single p.1 q.1 1) p.2 q.2)

private theorem normalizedChoi_entries (c : Bool) (t : ℝ) :
    normalizedChoi c t = (1/16 : ℂ) • 1 - ((t : ℂ)/16) • slope4 Complex.I c := by
  have h := congrArg (fun M => (1/4 : ℂ) • M)
    (D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal.depolarizing_choi_entries (n := Site) (1/4))
  ext p q
  have hpq := congrFun (congrFun h p) q
  change (1/4 : ℂ) * ((1/4 : ℂ) * (Matrix.single p.1 q.1 (1 : ℂ)).trace *
    (1 : Matrix Site Site ℂ) p.2 q.2) = (1/4 : ℂ) *
    ((1/4 : ℂ) * (1 : Matrix ChoiIndex ChoiIndex ℂ) p q) at hpq
  change (1/4 : ℂ) * (((1/4 : ℂ) * (Matrix.single p.1 q.1 (1 : ℂ)).trace) *
      (1 : Matrix Site Site ℂ) p.2 q.2 - ((t : ℂ)/4) * slope4 Complex.I c p q) = _
  rw [mul_sub, hpq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Unit physical-frame transport for either the identity or the positive cyclic ray. -/
noncomputable def unitFrame (c : Bool) : Matrix Site Site ℂ :=
  (((Real.sqrt (frameNormSq c : ℝ))⁻¹ : ℝ) : ℂ) • frame Complex.I c

private theorem frame_scale (c : Bool) :
    (((Real.sqrt (frameNormSq c : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (frameNormSq c : ℝ))⁻¹ : ℝ) : ℂ) *
          (frameNormSq c : ℂ) = 1 := by
  have hn : (0 : ℝ) < (frameNormSq c : ℝ) := by cases c <;> norm_num [frameNormSq]
  have hs := Real.sq_sqrt hn.le
  have hl : (Real.sqrt (frameNormSq c : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  push_cast
  field_simp
  exact_mod_cast hs.symm

private theorem unitFrame_adjoint (c : Bool) :
    (unitFrame c)ᴴ = (((Real.sqrt (frameNormSq c : ℝ))⁻¹ : ℝ) : ℂ) •
      (frame Complex.I c)ᴴ := by
  rw [unitFrame, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

private theorem unitFrame_gram (c : Bool) : (unitFrame c)ᴴ * unitFrame c = 1 := by
  rw [unitFrame_adjoint, unitFrame, Matrix.smul_mul, Matrix.mul_smul, frame_gram,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, frame_scale, one_smul]

private theorem unitFrame_gram' (c : Bool) : unitFrame c * (unitFrame c)ᴴ = 1 := by
  rw [unitFrame_adjoint, unitFrame, Matrix.smul_mul, Matrix.mul_smul, frame_gram',
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, frame_scale, one_smul]

private theorem lift_vec (H A : Matrix Site Site ℂ) :
    lift H *ᵥ A.vec = (H * A * Hᴴ).vec := by
  rw [lift, kronecker_mulVec_vec]
  rfl

private theorem lift_gram (H : Matrix Site Site ℂ) (hH : Hᴴ * H = 1) :
    (lift H)ᴴ * lift H = 1 := by
  have hh : (H.map star)ᴴ * H.map star = 1 := by
    change (H.map (starRingEnd ℂ))ᴴ * H.map (starRingEnd ℂ) = 1
    have ha : (H.map (starRingEnd ℂ))ᴴ = Hᴴ.map (starRingEnd ℂ) := by
      ext i j
      rfl
    rw [ha, ← Matrix.map_mul, hH, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [lift, conjTranspose_kronecker, ← mul_kronecker_mul, hh, hH, one_kronecker_one]

private theorem lift_unitFrame (c : Bool) :
    lift (unitFrame c) =
      ((((Real.sqrt (frameNormSq c : ℝ))⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) •
        lift (frame Complex.I c) := by
  ext p q
  simp only [unitFrame, lift, kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- Actual normalized matrix-unit Choi operator in the calibrated singlet/triplet frame. -/
private theorem normalizedChoi_sector (c : Bool) (t : ℝ) :
    (lift (unitFrame c))ᴴ * normalizedChoi c t * lift (unitFrame c) =
      (1/16 : ℂ) • 1 - ((t : ℂ)/8) • sector2 := by
  let L := lift (unitFrame c)
  have hg : Lᴴ * L = 1 := lift_gram _ (unitFrame_gram c)
  have hW : slope4 Complex.I c * L = 2 • (L * sector2) := by
    dsimp only [L]
    rw [lift_unitFrame, Matrix.mul_smul, Matrix.smul_mul, slope_intertwines, smul_comm]
  have hW' : slope4 Complex.I c * L = (2 : ℂ) • (L * sector2) := by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using hW
  change Lᴴ * normalizedChoi c t * L = _
  rw [Matrix.mul_assoc, normalizedChoi_entries, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, hW', Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, hg, Matrix.mul_smul, ← Matrix.mul_assoc, hg, Matrix.one_mul, smul_smul]
  norm_num
  congr 1
  ring


end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix Module
open scoped BigOperators ComplexOrder Kronecker
set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

private theorem factor_of_rank_le {a b k : ℕ}
    (A : Matrix (Fin b) (Fin a) ℂ) (hA : A.rank ≤ k) :
    ∃ B : Matrix (Fin b) (Fin k) ℂ, ∃ C : Matrix (Fin k) (Fin a) ℂ, B * C = A := by
  let E := LinearMap.range A.mulVecLin
  let e : Basis (Fin A.rank) ℂ E := Module.finBasis ℂ E
  let col (j : Fin a) : E := ⟨fun i => A i j, by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]⟩
  let B : Matrix (Fin b) (Fin A.rank) ℂ := fun i r => (e r).val i
  let C : Matrix (Fin A.rank) (Fin a) ℂ := fun r j => e.repr (col j) r
  have hBC : B * C = A := by
    ext i j
    have h := congrArg (fun v : E => v.val i) (e.sum_repr (col j))
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    change (∑ r : Fin A.rank, (e r).val i * e.repr (col j) r) = A i j
    simpa only [mul_comm] using h
  let P : Matrix (Fin A.rank) (Fin k) ℂ := fun i j => if Fin.castLE hA i = j then 1 else 0
  have hP : P * Pᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ l : Fin k, (if Fin.castLE hA i = l then (1 : ℂ) else 0) *
      star (if Fin.castLE hA j = l then (1 : ℂ) else 0)) = _
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.castLE_inj]
    exact if_congr eq_comm rfl rfl
  refine ⟨B * P, Pᴴ * C, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, hBC]

private theorem congruence_pairing {a b k : ℕ}
    (J : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ)
    (X : Matrix (Fin k) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin k) ℂ) :
    let L := X ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)
    star Y.vec ⬝ᵥ ((L * J * Lᴴ) *ᵥ Y.vec) =
      star (Y * X.map star).vec ⬝ᵥ (J *ᵥ (Y * X.map star).vec) := by
  dsimp only
  let L := X ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)
  have hL : Lᴴ *ᵥ Y.vec = (Y * X.map star).vec := by
    change (X ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ *ᵥ Y.vec = _
    rw [conjTranspose_kronecker, conjTranspose_one, kronecker_mulVec_vec]
    simp only [Matrix.one_mul]
    rfl
  change star Y.vec ⬝ᵥ ((L * J * Lᴴ) *ᵥ Y.vec) = _
  have hleft : star Y.vec ᵥ* L = star (Lᴴ *ᵥ Y.vec) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec, hleft, hL]

/-- The rank test is equivalent to positivity of every local rectangular Choi compression. -/
private theorem rank_test_iff_congruences {a b k : ℕ}
    (J : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (hJ : J.IsHermitian) :
    (∀ A : Matrix (Fin b) (Fin a) ℂ, A.rank ≤ k → 0 ≤ star A.vec ⬝ᵥ (J *ᵥ A.vec)) ↔
      ∀ X : Matrix (Fin k) (Fin a) ℂ,
        ((X ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)) * J *
          (X ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ).PosSemidef := by
  constructor
  · intro h X
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_mul_mul_conjTranspose _ hJ)
    intro y
    let Y : Matrix (Fin b) (Fin k) ℂ := fun i j => y (j, i)
    change 0 ≤ star Y.vec ⬝ᵥ ((_ * J * _) *ᵥ Y.vec)
    rw [congruence_pairing J X Y]
    exact h _ ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))
  · intro h A hA
    obtain ⟨Y, C, hYC⟩ := factor_of_rank_le A hA
    let X := C.map star
    have hX : X.map star = C := by
      ext i j
      exact star_star _
    have hp := (h X).dotProduct_mulVec_nonneg Y.vec
    rw [congruence_pairing, hX, hYC] at hp
    exact hp


end D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

/-- Squared Frobenius norm in the sector or physical frame. -/
def frobSq (A : Matrix Site Site ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

def pairing (J : Matrix ChoiIndex ChoiIndex ℂ) (A : Matrix Site Site ℂ) : ℂ :=
  star A.vec ⬝ᵥ (J *ᵥ A.vec)

private theorem pairing_one (A : Matrix Site Site ℂ) : pairing 1 A = (frobSq A : ℂ) := by
  rw [pairing, Matrix.one_mulVec]
  change (∑ p : ChoiIndex, star (A p.2 p.1) * A p.2 p.1) =
    Complex.ofRealHom (∑ i, ∑ j, Complex.normSq (A i j))
  simp only [Fintype.sum_prod_type, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem pairing_sub (J K : Matrix ChoiIndex ChoiIndex ℂ) (A : Matrix Site Site ℂ) :
    pairing (J - K) A = pairing J A - pairing K A := by
  simp only [pairing, Matrix.sub_mulVec, dotProduct_sub]

private theorem pairing_smul (z : ℂ) (J : Matrix ChoiIndex ChoiIndex ℂ) (A : Matrix Site Site ℂ) :
    pairing (z • J) A = z * pairing J A := by
  simp only [pairing, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem pairing_transport (c : Bool) (J : Matrix ChoiIndex ChoiIndex ℂ)
    (A : Matrix Site Site ℂ) :
    pairing J (unitFrame c * A * (unitFrame c)ᴴ) =
      pairing ((lift (unitFrame c))ᴴ * J * lift (unitFrame c)) A := by
  let L := lift (unitFrame c)
  have hleft : star (L *ᵥ A.vec) = star A.vec ᵥ* Lᴴ := Matrix.star_mulVec _ _
  unfold pairing
  rw [← lift_vec]
  change star (L *ᵥ A.vec) ⬝ᵥ (J *ᵥ (L *ᵥ A.vec)) =
    star A.vec ⬝ᵥ ((Lᴴ * J * L) *ᵥ A.vec)
  simp only [← mulVec_mulVec, Matrix.dotProduct_mulVec, hleft, Matrix.vecMul_vecMul]

/-- For a real sector generator, the contribution of its outer product is a squared modulus. -/
private theorem pairing_outer (B A : Matrix Site Site ℂ) :
    pairing (vecMulVec B.vec (star B.vec)) A =
      (Complex.normSq (star B.vec ⬝ᵥ A.vec) : ℂ) := by
  rw [pairing, Matrix.vecMulVec_mulVec, dotProduct_smul]
  change (star A.vec ⬝ᵥ B.vec) * (star B.vec ⬝ᵥ A.vec) = _
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  congr 1
  exact Matrix.star_dotProduct _ _

private theorem pairing_add (J K : Matrix ChoiIndex ChoiIndex ℂ) (A : Matrix Site Site ℂ) :
    pairing (J + K) A = pairing J A + pairing K A := by
  simp only [pairing, Matrix.add_mulVec, dotProduct_add]

private theorem pairing_nsmul (n : ℕ) (J : Matrix ChoiIndex ChoiIndex ℂ)
    (A : Matrix Site Site ℂ) : pairing (n • J) A = (n : ℂ) * pairing J A := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, pairing_smul]

/-- Exact singlet, triplet, symmetric, and antisymmetric sector contributions. -/
private theorem pairing_sector2 (A : Matrix Site Site ℂ) :
    pairing sector2 A =
      ((Complex.normSq (- A 0 0 + A 1 1 + A 2 2 + A 3 3) -
        4 * Complex.normSq (A 0 0) +
        (Complex.normSq (A 0 1 + A 1 0) + Complex.normSq (A 0 2 + A 2 0) +
          Complex.normSq (A 0 3 + A 3 0)) -
        (Complex.normSq (A 1 2 - A 2 1) + Complex.normSq (A 1 3 - A 3 1) +
          Complex.normSq (A 2 3 - A 3 2)) : ℝ) : ℂ) := by
  simp only [sector2, pairing_add, pairing_sub, pairing_nsmul, pairing_outer]
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.vec,
    Matrix.diagonal_apply, Matrix.single_apply, Complex.star_def]
  simp only [sub_eq_add_neg, add_comm (A 1 0), add_comm (A 2 0), add_comm (A 3 0),
    add_comm (-A 2 1), add_comm (-A 3 1), add_comm (-A 3 2)]

noncomputable def sharpSlope : ℝ := (5 + Real.sqrt 17) / 8
noncomputable def sharpCutoff : ℝ := (5 - Real.sqrt 17) / 4

/-- The unnormalized sharp witness has a rank-one singlet–triplet block. -/
noncomputable def sharpWitness : Matrix Site Site ℂ :=
  let z := Complex.I * (Real.sqrt 3 : ℂ)
  let k := ((Real.sqrt 17 - 1 : ℝ) : ℂ)
  !![-1, z, 0, 0; z, 3, 0, 0; 0, 0, k, 0; 0, 0, 0, 0]

private theorem sqrt_three_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sqrt_seventeen_sq : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)

private theorem sharpWitness_rank_le : sharpWitness.rank ≤ 2 := by
  let z := Complex.I * (Real.sqrt 3 : ℂ)
  let k := ((Real.sqrt 17 - 1 : ℝ) : ℂ)
  let B : Matrix Site (Fin 2) ℂ := !![-1, 0; z, 0; 0, k; 0, 0]
  let C : Matrix (Fin 2) Site ℂ := !![1, -z, 0, 0; 0, 0, 1, 0]
  have hz : z^2 = -3 := by
    have h : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast sqrt_three_sq
    rw [show z = Complex.I * (Real.sqrt 3 : ℂ) from rfl, mul_pow, Complex.I_sq, h]
    norm_num
  have h : B * C = sharpWitness := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two, sharpWitness, ← show
        z = Complex.I * (Real.sqrt 3 : ℂ) from rfl, ← pow_two, hz, k]
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

private theorem sharpWitness_rank : sharpWitness.rank = 2 := by
  let pick : Fin 2 → Site := ![0, 2]
  have hsub := Matrix.rank_submatrix_le sharpWitness pick pick
  have hdet : (sharpWitness.submatrix pick pick).det ≠ 0 := by
    have hk : 1 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hk' : (((Real.sqrt 17 - 1 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hk.ne')
    rw [Matrix.det_fin_two]
    change (-1 : ℂ) * ((Real.sqrt 17 - 1 : ℝ) : ℂ) - 0*0 ≠ 0
    simpa only [mul_zero, sub_zero] using mul_ne_zero (show (-1 : ℂ) ≠ 0 by norm_num) hk'
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub
  exact le_antisymm sharpWitness_rank_le hsub

private theorem frobSq_smul_real (r : ℝ) (A : Matrix Site Site ℂ) :
    frobSq ((r : ℂ) • A) = r^2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, pow_two, Finset.mul_sum]

private theorem pairing_smul_test_real (r : ℝ) (J : Matrix ChoiIndex ChoiIndex ℂ)
    (A : Matrix Site Site ℂ) :
    pairing J ((r : ℂ) • A) = ((r^2 : ℝ) : ℂ) * pairing J A := by
  simp only [pairing, Matrix.vec_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.ofReal_pow]
  ring

private theorem sharpWitness_frobSq : frobSq sharpWitness = 16 + (Real.sqrt 17 - 1)^2 := by
  simp [frobSq, sharpWitness, Fin.sum_univ_four, Complex.normSq_apply]
  nlinarith [sqrt_three_sq]

private theorem sharpWitness_sector :
    pairing sector2 sharpWitness = ((2 * sharpSlope * frobSq sharpWitness : ℝ) : ℂ) := by
  rw [pairing_sector2, sharpWitness_frobSq]
  apply congrArg Complex.ofReal
  have hs := sqrt_seventeen_sq
  simp [sharpWitness, sharpSlope, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring_nf at hs ⊢
  nlinarith [congrArg (fun v : ℝ => v * Real.sqrt 17) hs, sqrt_three_sq]

private theorem sharpCutoff_mul : 4 * sharpSlope * sharpCutoff = 1 := by
  unfold sharpSlope sharpCutoff
  nlinarith [sqrt_seventeen_sq]

/-- The normalized Choi value of a Frobenius-unit sharp witness changes sign at the cutoff. -/
theorem sharpChoiValue_nonneg_iff_cutoff (t : ℝ) :
    0 ≤ (1 - 4 * t * sharpSlope) / 16 ↔ t ≤ sharpCutoff := by
  have hs : 0 < 4 * sharpSlope := by unfold sharpSlope; positivity
  have hscale : 4 * sharpSlope * t ≤ 4 * sharpSlope * sharpCutoff ↔ t ≤ sharpCutoff :=
    mul_le_mul_iff_of_pos_left hs
  rw [sharpCutoff_mul] at hscale
  rw [← hscale]
  constructor <;> intro h <;> linarith

/-- An actual rank-at-most-two test of either normalized physical Choi matrix. -/
private theorem sharpWitness_physical (c : Bool) (t : ℝ) :
    ∃ A : Matrix Site Site ℂ, A.rank = 2 ∧ frobSq A = 16 + (Real.sqrt 17 - 1)^2 ∧
      pairing (normalizedChoi c t) A =
        ((frobSq A * ((1 - 4 * t * sharpSlope) / 16) : ℝ) : ℂ) := by
  let A := unitFrame c * sharpWitness * (unitFrame c)ᴴ
  have hn : frobSq A = frobSq sharpWitness := by
    apply Complex.ofReal_injective
    rw [← pairing_one, ← pairing_one, show A =
      unitFrame c * sharpWitness * (unitFrame c)ᴴ from rfl, pairing_transport,
      Matrix.mul_one, lift_gram _ (unitFrame_gram c)]
  refine ⟨A, ?_, hn.trans sharpWitness_frobSq, ?_⟩
  · rw [← sharpWitness_rank]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have hp : (unitFrame c)ᴴ * A * unitFrame c = sharpWitness := by
        dsimp only [A]
        simp only [← Matrix.mul_assoc, unitFrame_gram, Matrix.one_mul]
        rw [Matrix.mul_assoc, unitFrame_gram, Matrix.mul_one]
      rw [← hp]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hn, show A = unitFrame c * sharpWitness * (unitFrame c)ᴴ from rfl,
      pairing_transport, normalizedChoi_sector, pairing_sub, pairing_smul, pairing_smul,
      pairing_one, sharpWitness_sector]
    push_cast
    ring

/-- The explicit attainer gives the exact normalized Rayleigh value on both rays. -/
theorem sharpWitness_unit (c : Bool) (t : ℝ) :
    ∃ A : Matrix Site Site ℂ, A.rank = 2 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c t) A = (((1 - 4 * t * sharpSlope) / 16 : ℝ) : ℂ) := by
  obtain ⟨A, hr, hn, hp⟩ := sharpWitness_physical c t
  have hnpos : 0 < frobSq A := by rw [hn]; positivity
  let r := (Real.sqrt (frobSq A))⁻¹
  have hrpos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hnpos)
  have hunit : r^2 * frobSq A = 1 := by
    rw [show r = (Real.sqrt (frobSq A))⁻¹ from rfl, inv_pow, Real.sq_sqrt hnpos.le]
    exact inv_mul_cancel₀ hnpos.ne'
  refine ⟨(r : ℂ) • A, ?_, (frobSq_smul_real r A).trans hunit, ?_⟩
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne')), hr]
  · rw [pairing_smul_test_real, hp, ← Complex.ofReal_mul, ← mul_assoc, hunit, one_mul]

private theorem negative_rank_two_above_cutoff (c : Bool) (t : ℝ) (ht : sharpCutoff < t) :
    ∃ A : Matrix Site Site ℂ, A.rank ≤ 2 ∧ pairing (normalizedChoi c t) A < 0 := by
  obtain ⟨A, hr, _, hp⟩ := sharpWitness_unit c t
  refine ⟨A, hr.le, ?_⟩
  rw [hp, ← Complex.ofReal_zero, Complex.real_lt_real]
  exact lt_of_not_ge fun h => (not_le_of_gt ht) ((sharpChoiValue_nonneg_iff_cutoff t).mp h)


end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

def mixedSq (A : Matrix Site Site ℂ) : ℝ :=
  Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) +
    Complex.normSq (A 1 0) + Complex.normSq (A 2 0) + Complex.normSq (A 3 0)

def tripletSq (A : Matrix Site Site ℂ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (A i.succ j.succ)

def mixedSkewSq (A : Matrix Site Site ℂ) : ℝ :=
  Complex.normSq (A 0 1 - A 1 0) + Complex.normSq (A 0 2 - A 2 0) +
    Complex.normSq (A 0 3 - A 3 0)

def tripletSkewSq (A : Matrix Site Site ℂ) : ℝ :=
  Complex.normSq (A 1 2 - A 2 1) + Complex.normSq (A 1 3 - A 3 1) +
    Complex.normSq (A 2 3 - A 3 2)

def signedTrace (A : Matrix Site Site ℂ) : ℂ := -A 0 0 + A 1 1 + A 2 2 + A 3 3

def weightedFrobSq (x : ℝ) (A : Matrix Site Site ℂ) : ℝ :=
  (x+2) * Complex.normSq (A 0 0) + (x-1) * mixedSq A + x * tripletSq A

/-- The exact block square completion holds for every complex matrix and every real slope. -/
theorem sector_square_completion (x : ℝ) (A : Matrix Site Site ℂ) :
    x * frobSq A - (pairing sector2 A).re / 2 =
      weightedFrobSq x A - Complex.normSq (signedTrace A) / 2 +
        mixedSkewSq A / 2 + tripletSkewSq A / 2 := by
  rw [pairing_sector2, Complex.ofReal_re]
  norm_num [frobSq, weightedFrobSq, mixedSq, tripletSq, signedTrace, mixedSkewSq,
    tripletSkewSq, Fin.sum_univ_four, Fin.sum_univ_three, Complex.normSq_apply]
  ring

end D5.S3.Quantum.QuantumChannels.CyclicPauli

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

private theorem commutator_add (B M N : Matrix Site Site ℂ) :
    commutator B (M + N) = commutator B M + commutator B N := by
  simp only [commutator, Matrix.mul_add, Matrix.add_mul]
  abel

private theorem commutator_smul (z : ℂ) (B M : Matrix Site Site ℂ) :
    commutator B (z • M) = z • commutator B M := by
  simp only [commutator, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The R408 map acts complex-linearly on all matrices, before any positivity test. -/
noncomputable def lambdaLinear (c : Bool) (t : ℝ) :
    Matrix Site Site ℂ →ₗ[ℂ] Matrix Site Site ℂ where
  toFun := lambda c t
  map_add' M N := by
    simp only [lambda, doubleComm, Matrix.trace_add, mul_add, add_smul, commutator_add,
      Finset.sum_add_distrib, smul_add]
    abel
  map_smul' z M := by
    simp only [lambda, doubleComm, Matrix.trace_smul, smul_eq_mul, commutator_smul,
      ← Finset.smul_sum, smul_sub, smul_smul, RingHom.id_apply]
    congr 1 <;> congr 1 <;> ring

private def block {k : ℕ} (M : Matrix (Fin k × Site) (Fin k × Site) ℂ)
    (p q : Fin k) : Matrix Site Site ℂ :=
  M.submatrix (fun u => (p, u)) (fun v => (q, v))

/-- Entrywise action of the identity on the reference and λ on each physical block. -/
noncomputable def amplify (k : ℕ) (c : Bool) (t : ℝ) :
    Matrix (Fin k × Site) (Fin k × Site) ℂ →ₗ[ℂ]
      Matrix (Fin k × Site) (Fin k × Site) ℂ where
  toFun M := Matrix.of fun p q => lambdaLinear c t (block M p.1 q.1) p.2 q.2
  map_add' M N := by
    ext p q
    change lambdaLinear c t (block M p.1 q.1 + block N p.1 q.1) p.2 q.2 = _
    rw [map_add]
    rfl
  map_smul' z M := by
    ext p q
    change lambdaLinear c t (z • block M p.1 q.1) p.2 q.2 = _
    rw [map_smul]
    rfl

private theorem lambda_matrixUnits (c : Bool) (t : ℝ) (M : Matrix Site Site ℂ) :
    lambda c t M = ∑ i : Site, ∑ j : Site, M i j • lambda c t (Matrix.single i j 1) := by
  have hm : (∑ i : Site, ∑ j : Site, M i j • Matrix.single i j (1 : ℂ)) = M := by
    ext p q
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  change lambdaLinear c t M = ∑ i : Site, ∑ j : Site, M i j •
    lambdaLinear c t (Matrix.single i j 1)
  conv_lhs => rw [← hm]
  simp only [map_sum, map_smul]

/-- The pure-input congruence uses four times the normalized reference-first Choi matrix. -/
private theorem amplify_pure (k : ℕ) (c : Bool) (t : ℝ) (X : Matrix (Fin k) Site ℂ) :
    amplify k c t (vecMulVec (fun p => X p.1 p.2) (star (fun p => X p.1 p.2))) =
      (4 : ℂ) • ((X ⊗ₖ (1 : Matrix Site Site ℂ)) * normalizedChoi c t *
        (X ⊗ₖ (1 : Matrix Site Site ℂ))ᴴ) := by
  let J : Matrix ChoiIndex ChoiIndex ℂ :=
    Matrix.of fun p q => lambda c t (Matrix.single p.1 q.1 1) p.2 q.2
  have hscale : (4 : ℂ) • normalizedChoi c t = J := by
    change (4 : ℂ) • ((1/4 : ℂ) • J) = J
    rw [smul_smul]
    norm_num
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hscale]
  ext ⟨p, u⟩ ⟨q, v⟩
  change lambda c t (Matrix.of fun i j => X p i * star (X q j)) u v = _
  rw [lambda_matrixUnits]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, conjTranspose_kronecker, conjTranspose_one, kronecker_apply,
    one_apply, conjTranspose_apply, Matrix.of_apply, J]
  simp only [mul_ite, ite_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sector2_hermitian : (sector2 : Matrix ChoiIndex ChoiIndex ℂ).IsHermitian := by
  have h (A : Matrix Site Site ℂ) : (vecMulVec A.vec (star A.vec)).IsHermitian := by
    change (vecMulVec A.vec (star A.vec))ᴴ = _
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  simpa only [sector2, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using
    (((h (Matrix.diagonal ![-1, 1, 1, 1])).sub
        ((h (Matrix.single 0 0 1)).smul (k := (4 : ℂ)) (by simp [IsSelfAdjoint]))).add
      (((h (Matrix.single 0 1 1 + Matrix.single 1 0 1)).add
        (h (Matrix.single 0 2 1 + Matrix.single 2 0 1))).add
        (h (Matrix.single 0 3 1 + Matrix.single 3 0 1)))).sub
      (((h (Matrix.single 1 2 1 - Matrix.single 2 1 1)).add
        (h (Matrix.single 1 3 1 - Matrix.single 3 1 1))).add
        (h (Matrix.single 2 3 1 - Matrix.single 3 2 1)))

private theorem normalizedChoi_hermitian (c : Bool) (t : ℝ) :
    (normalizedChoi c t).IsHermitian := by
  let L := lift (unitFrame c)
  have hL : L * Lᴴ = 1 := mul_eq_one_comm.mp (lift_gram _ (unitFrame_gram c))
  have h : (Lᴴ * normalizedChoi c t * L).IsHermitian := by
    rw [normalizedChoi_sector]
    exact (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (sector2_hermitian.smul (by simp [IsSelfAdjoint]))
  have hp := Matrix.isHermitian_mul_mul_conjTranspose L h
  rwa [← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hL, Matrix.one_mul,
    Matrix.mul_assoc (normalizedChoi c t), hL, Matrix.mul_one] at hp

private theorem psd_four_smul_iff {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) : ((4 : ℂ) • M).PosSemidef ↔ M.PosSemidef := by
  have h4 : 0 ≤ (4 : ℂ) := by exact_mod_cast (show (0 : ℝ) ≤ 4 by norm_num)
  have hquarter : 0 ≤ (1/4 : ℂ) := by
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  constructor
  · intro h
    have h' := h.smul hquarter
    rwa [smul_smul, show (1/4 : ℂ) * 4 = 1 by norm_num, one_smul] at h'
  · intro h
    exact h.smul h4

/-- All PSD inputs reduce to the ordinary complex rank test in the normalized Choi matrix. -/
theorem amplify_psd_iff_rank_test (k : ℕ) (c : Bool) (t : ℝ) :
    (∀ M, M.PosSemidef → (amplify k c t M).PosSemidef) ↔
      (∀ A : Matrix Site Site ℂ, A.rank ≤ k → 0 ≤ pairing (normalizedChoi c t) A) := by
  rw [show (∀ A : Matrix Site Site ℂ, A.rank ≤ k → 0 ≤ pairing (normalizedChoi c t) A) ↔
    ∀ X : Matrix (Fin k) Site ℂ,
      ((X ⊗ₖ (1 : Matrix Site Site ℂ)) * normalizedChoi c t *
        (X ⊗ₖ (1 : Matrix Site Site ℂ))ᴴ).PosSemidef from
      D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal.rank_test_iff_congruences _ (normalizedChoi_hermitian c t)]
  constructor
  · intro h X
    rw [← psd_four_smul_iff, ← amplify_pure]
    exact h _ (Matrix.posSemidef_vecMulVec_self_star _)
  · intro h M hM
    obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
    rw [map_sum]
    apply Matrix.posSemidef_sum
    intro i _
    let X : Matrix (Fin k) Site ℂ := fun p q => v i (p, q)
    change (amplify k c t (vecMulVec (fun p => X p.1 p.2) (star (fun p => X p.1 p.2)))).PosSemidef
    rw [amplify_pure, psd_four_smul_iff]
    exact h X

/-- Above the exact cutoff an actual pure PSD input fails qubit-amplified positivity. -/
private theorem amplify_two_pure_failure (c : Bool) (t : ℝ) (ht : sharpCutoff < t) :
    ∃ v : Fin 2 × Site → ℂ, (vecMulVec v (star v)).PosSemidef ∧
      ¬ (amplify 2 c t (vecMulVec v (star v))).PosSemidef := by
  obtain ⟨A, hr, hn⟩ := negative_rank_two_above_cutoff c t ht
  have h : ¬ ∀ X : Matrix (Fin 2) Site ℂ,
      ((X ⊗ₖ (1 : Matrix Site Site ℂ)) * normalizedChoi c t *
        (X ⊗ₖ (1 : Matrix Site Site ℂ))ᴴ).PosSemidef := by
    intro hX
    exact hn.not_ge ((D5.S3.Quantum.QuantumChannels.CyclicPauli.Internal.rank_test_iff_congruences _
      (normalizedChoi_hermitian c t)).mpr hX A hr)
  obtain ⟨X, hX⟩ := not_forall.mp h
  refine ⟨fun p => X p.1 p.2, Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rwa [amplify_pure, psd_four_smul_iff]

theorem amplify_two_requires_cutoff (c : Bool) (t : ℝ)
    (h : ∀ M, M.PosSemidef → (amplify 2 c t M).PosSemidef) : t ≤ sharpCutoff := by
  by_contra! ht
  obtain ⟨v, hv, hv'⟩ := amplify_two_pure_failure c t ht
  exact hv' (h _ hv)

end D5.S3.Quantum.QuantumChannels.CyclicPauli

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

/-- Unitary transport preserves the norm and rank of the physical Choi test. -/
theorem normalized_rank_test (c : Bool) (t : ℝ) (A : Matrix Site Site ℂ) :
    ∃ B : Matrix Site Site ℂ, B.rank ≤ A.rank ∧ frobSq A = frobSq B ∧
      pairing (normalizedChoi c t) A =
        ((frobSq B / 16 - t * (pairing sector2 B).re / 8 : ℝ) : ℂ) := by
  let B := (unitFrame c)ᴴ * A * unitFrame c
  have hB : B.rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hA : unitFrame c * B * (unitFrame c)ᴴ = A := by
    dsimp only [B]
    simp only [← Matrix.mul_assoc, unitFrame_gram', Matrix.one_mul]
    rw [Matrix.mul_assoc, unitFrame_gram', Matrix.mul_one]
  refine ⟨B, hB, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← pairing_one, ← pairing_one, ← hA, pairing_transport, Matrix.mul_one,
      lift_gram _ (unitFrame_gram c)]
  · rw [← hA, pairing_transport, normalizedChoi_sector, pairing_sub, pairing_smul,
      pairing_smul, pairing_one, pairing_sector2, Complex.ofReal_re]
    push_cast
    ring

end D5.S3.Quantum.QuantumChannels.CyclicPauli
