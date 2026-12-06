/- GID: D5/S3/Quantum/Measurement/OneWaySchurPhase
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/OneWaySchurPhase
   mirror-E: none(waiver:arbitrary-finite-dimension)
   anchors: []
   utility: none
   digest: A Schur channel with a two-path receiver is semicausal exactly when one classical message selects one of at most twice Alice's path count many receiver phases. -/

import D5.S3.Quantum.Algebra.GramUnitaryExtension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.NormNum

/-! Omega original.

A one-way protocol for a Schur channel with a two-level receiver.
The positive matrices below are the symbols of Alice's trace-nonincreasing branches.
Their diagonal entries sum to one at each input path. -/
open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace D5.S3.Quantum.Measurement.OneWaySchurPhase

private theorem phase_resolution {m : Type} [Fintype m] [DecidableEq m]
    (U : unitaryGroup m ℂ) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (P : Fin n → Matrix m m ℂ),
      n ≤ Fintype.card m ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, (P i).PosSemidef) ∧
      ∑ i, P i = 1 ∧ ∑ i, z i • P i = (U : Matrix m m ℂ) := by
  classical
  let W := (U : Matrix m m ℂ)
  let X := spectrum ℂ W
  let : Fintype X := Fintype.ofFinite X
  let e := Fintype.equivFin X
  let hW : IsStarNormal W := inferInstance
  let F := cfcHom (R := ℂ) hW
  let p (i : X) : C(X, ℂ) :=
    ⟨fun j => if j = i then 1 else 0, continuous_of_discreteTopology⟩
  have hproj (i : X) : star (p i) * p i = p i := by
    ext j
    by_cases h : j = i <;> simp [p, h]
  have hsum : ∑ i : X, p i = 1 := by
    ext j
    simp [p, ContinuousMap.sum_apply]
  have hid : ∑ i : X, (i.val : ℂ) • p i =
      (ContinuousMap.id ℂ).restrict (spectrum ℂ W) := by
    ext j
    simp [p, ContinuousMap.sum_apply, mul_ite]
  refine ⟨Fintype.card X, fun i => (e.symm i).val, fun i => F (p (e.symm i)), ?_, ?_, ?_, ?_, ?_⟩
  · let roots := W.charpoly.roots.toFinset
    have root (x : X) : x.val ∈ roots := by
      simpa [roots, Polynomial.mem_roots W.charpoly_monic.ne_zero] using
        (W.mem_spectrum_iff_isRoot_charpoly.mp x.property)
    calc
      Fintype.card X ≤ Fintype.card roots :=
        Fintype.card_le_of_injective (fun x : X => (⟨x.val, root x⟩ : roots))
          (fun x y h => Subtype.ext (congrArg (fun t : roots => (t.val : ℂ)) h))
      _ = roots.card := Fintype.card_coe _
      _ ≤ W.charpoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ W.charpoly.natDegree := Polynomial.card_roots' _
      _ = Fintype.card m := W.charpoly_natDegree_eq_dim
  · intro i
    exact spectrum.norm_eq_one_of_unitary U.property (e.symm i).property
  · intro i
    change (F (p (e.symm i))).PosSemidef
    rw [← hproj (e.symm i), map_mul, map_star]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [e.symm.sum_comp (fun i => F (p i)), ← map_sum, hsum, map_one]
  · rw [e.symm.sum_comp (fun i => i.val • F (p i))]
    simpa only [map_sum, map_smul] using (congrArg F hid).trans (cfcHom_id (R := ℂ) hW)

private theorem phase_effects {a : Type} [Fintype a] [DecidableEq a]
    (C D : Matrix a a ℂ) (h : (fromBlocks C D Dᴴ C).PosSemidef) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (Q : Fin n → Matrix a a ℂ),
      n ≤ 2 * Fintype.card a ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, (Q i).PosSemidef) ∧
      ∑ i, Q i = C ∧ ∑ i, z i • Q i = D := by
  classical
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let A := L.submatrix id Sum.inl
  let B := L.submatrix id Sum.inr
  have gramA : Aᴴ * A = C := congrArg Matrix.toBlocks₁₁ hL.symm
  have gramB : Bᴴ * B = C := congrArg Matrix.toBlocks₂₂ hL.symm
  have cross : Aᴴ * B = D := congrArg Matrix.toBlocks₁₂ hL.symm
  obtain ⟨U, hU⟩ := D5.S3.Quantum.Algebra.GramUnitaryExtension.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    B A (gramB.trans gramA.symm)
  obtain ⟨n, z, P, hn, hnorm, hP, h1, hW⟩ := phase_resolution U
  refine ⟨n, z, fun i => Aᴴ * P i * A, by simpa [two_mul] using hn, hnorm, fun i => (hP i).conjTranspose_mul_mul_same A, ?_, ?_⟩
  · simpa only [← Matrix.sum_mul, ← Matrix.mul_sum, h1, Matrix.mul_one] using gramA
  · calc
      ∑ i, z i • (Aᴴ * P i * A) = Aᴴ * (∑ i, z i • P i) * A := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
      _ = D := by rw [hW, Matrix.mul_assoc, ← hU, cross]

variable {a : Type} [Fintype a] [DecidableEq a]
abbrev Joint (a : Type) := Matrix (a ⊕ a) (a ⊕ a) ℂ

/-- Partial trace over the two receiver paths. -/
def aliceMarginal (X : Joint a) : Matrix a a ℂ := X.toBlocks₁₁ + X.toBlocks₂₂

/-- Bob cannot affect Alice's output provided Alice's input marginal is fixed.
The equation is taken on the full matrix space of the Schur channel. -/
def Semicausal (R : Joint a) : Prop :=
  ∀ X Y : Joint a, aliceMarginal X = aliceMarginal Y →
    aliceMarginal (R.hadamard X) = aliceMarginal (R.hadamard Y)

omit [Fintype a] [DecidableEq a] in
private theorem extract_blocks (R : Joint a) (h : Semicausal R) :
    R.toBlocks₁₁ = R.toBlocks₂₂ := by
  let ones : Matrix a a ℂ := fun _ _ => 1
  let X : Joint a := fromBlocks ones 0 0 0
  let Y : Joint a := fromBlocks 0 0 0 ones
  have hXY : aliceMarginal X = aliceMarginal Y := by simp [aliceMarginal, X, Y]
  ext i j
  simpa [aliceMarginal, hadamard, X, Y, ones, toBlocks₁₁, toBlocks₂₂, fromBlocks] using
    congrFun (congrFun (h X Y hXY) i) j

/-- Alice's diagonal Kraus amplitudes carry a message and a private Kraus index.
Bob applies the message-dependent phase to the first of his two paths. -/
structure Protocol (a : Type) [Fintype a] where
  count : ℕ
  phase : Fin count → ℂ
  unitPhase : ∀ m, ‖phase m‖ = 1
  amplitude : Fin count → a → a → ℂ
  complete : ∀ i, ∑ m, ∑ l, amplitude m l i * star (amplitude m l i) = 1

def Protocol.kraus (p : Protocol a) (m : Fin p.count) (l : a) : Joint a :=
  diagonal (Sum.elim (fun i => p.phase m * p.amplitude m l i) (p.amplitude m l))

def Protocol.apply (p : Protocol a) (X : Joint a) : Joint a :=
  ∑ m, ∑ l, p.kraus m l * X * (p.kraus m l)ᴴ

private def gram (p : Protocol a) (m : Fin p.count) : Matrix a a ℂ :=
  fun i j => ∑ l, p.amplitude m l i * star (p.amplitude m l j)

private def symbol (p : Protocol a) : Joint a :=
  let C := ∑ m, gram p m
  let D := ∑ m, p.phase m • gram p m
  fromBlocks C D Dᴴ C

private theorem phase_cancel (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private theorem instrument_action (p : Protocol a) (X : Joint a) :
    p.apply X = (symbol p).hadamard X := by
  classical
  have norm1 (m) : p.phase m * (starRingEnd ℂ) (p.phase m) = 1 :=
    phase_cancel (p.phase m) (p.unitPhase m)
  ext i j
  cases i <;> cases j <;>
    simp [Protocol.apply, Protocol.kraus, symbol, Matrix.hadamard, Matrix.sum_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, gram, Finset.mul_sum,
      star_mul, mul_comm, mul_left_comm, mul_assoc]
  rename_i i j
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = X (.inl i) (.inl j) * ((p.phase m * (starRingEnd ℂ) (p.phase m)) *
        (p.amplitude m l i * (starRingEnd ℂ) (p.amplitude m l j))) := by ac_rfl
    _ = _ := by rw [norm1, one_mul]

omit [Fintype a] [DecidableEq a] in
private theorem equal_blocks_semicausal (R : Joint a) (h : R.toBlocks₁₁ = R.toBlocks₂₂) :
    Semicausal R := by
  intro X Y hXY
  ext i j
  have hab : R (.inl i) (.inl j) = R (.inr i) (.inr j) := congrFun (congrFun h i) j
  simp only [aliceMarginal, Matrix.add_apply, Matrix.hadamard_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply]
  rw [hab, ← mul_add, ← mul_add]
  exact congrArg _ (congrFun (congrFun hXY i) j)

/-- For a positive unit-diagonal Schur symbol with a two-level receiver,
Bob-to-Alice non-signalling is equivalent to an exact one-message instrument. -/
theorem one_way_iff_semicausal (R : Joint a) (hpos : R.PosSemidef)
    (hd : ∀ i, R i i = 1) :
    Semicausal R ↔ ∃ p : Protocol a, p.count ≤ 2 * Fintype.card a ∧ ∀ X : Joint a, p.apply X = R.hadamard X := by
  classical
  constructor
  · intro h
    let C := R.toBlocks₁₁
    let D := R.toBlocks₁₂
    have hC : C = R.toBlocks₂₂ := extract_blocks R h
    have hD : Dᴴ = R.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun hpos.isHermitian (.inr i)) (.inl j)
    have hblock : fromBlocks C D Dᴴ C = R := by
      conv_lhs => arg 3; rw [hD]
      conv_lhs => arg 4; rw [hC]
      exact Matrix.fromBlocks_toBlocks R
    obtain ⟨n, z, Q, hn, hz, hQ, h1, hzQ⟩ := phase_effects C D (hblock ▸ hpos)
    have factor (m : Fin n) : ∃ L : Matrix a a ℂ, Q m = Lᴴ * L :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hQ m).nonneg
    choose L hL using factor
    let p : Protocol a :=
      { count := n, phase := z, unitPhase := hz, amplitude := fun m l i => star (L m l i)
        complete := by
          intro i
          have hi := congrFun (congrFun h1 i) i
          simpa [Matrix.sum_apply, hL, Matrix.mul_apply, Matrix.conjTranspose_apply,
            C, Matrix.toBlocks₁₁, hd] using hi }
    have gram_p (m : Fin n) : gram p m = Q m := by
      ext i j
      simp [gram, p, hL, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hs : symbol p = R := by
      change fromBlocks (∑ m : Fin n, gram p m) (∑ m : Fin n, z m • gram p m)
        (∑ m : Fin n, z m • gram p m)ᴴ (∑ m : Fin n, gram p m) = R
      simpa only [gram_p, h1, hzQ] using hblock
    exact ⟨p, hn, fun X => (instrument_action p X).trans (congrArg (fun A => Matrix.hadamard A X) hs)⟩
  · rintro ⟨p, _, hp⟩
    let ones : Joint a := fun _ _ => 1
    have hs : symbol p = R := by
      ext i j
      simpa [ones, hadamard] using congrFun (congrFun ((instrument_action p ones).symm.trans (hp ones)) i) j
    apply equal_blocks_semicausal
    rw [← hs]
    rfl
end D5.S3.Quantum.Measurement.OneWaySchurPhase
