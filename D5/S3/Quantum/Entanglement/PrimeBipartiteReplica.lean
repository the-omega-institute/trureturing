/- GID: D5/S3/Quantum/Entanglement/PrimeBipartiteReplica
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/PrimeBipartiteReplica
   mirror-E: none(waiver:generic-identity)
   anchors: []
   utility: none
   digest: Prime-dimensional weighted bipartite amplitudes and their replica contractions. -/

import D5.S3.Observer.WindowRegister
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open Matrix
open scoped BigOperators Classical

variable {L R V : Type*} [Fintype L] [Fintype R] [Fintype V]

/-- The bipartite phase has one term per left-right edge, including zero weights. -/
def phase {p : ℕ} (A : Matrix L R (ZMod p)) (x : L ⊕ R → ZMod p) : ZMod p :=
  ∑ u, ∑ v, A u v * x (.inl u) * x (.inr v)

/-- The real normalization uses the square root of the whole configuration cardinality. -/
def amplitudeScale (p : ℕ) (V : Type*) [Fintype V] : ℂ :=
  ((Real.sqrt ((p : ℝ) ^ Fintype.card V))⁻¹ : ℝ)

/-- The normalized weighted bipartite graph amplitude in the computational basis. -/
def graphState {p : ℕ} [NeZero p] (A : Matrix L R (ZMod p))
    (x : L ⊕ R → ZMod p) : ℂ :=
  amplitudeScale p (L ⊕ R) * ZMod.stdAddChar (phase A x)

/-- Replica labels are rebuilt at each number of parties. -/
abbrev Replica (n k : ℕ) := Fin (k - 1) → ZMod n

/-- The last party has zero displacement; all earlier parties translate one coordinate. -/
def delta (n k : ℕ) (j : Fin k) : Replica n k :=
  fun i => if i.val = j.val then 1 else 0

/-- The source convention conjugates the translated amplitude. -/
def sourceZ (p n k : ℕ) [NeZero p] [NeZero n] (c : V → Fin k)
    (ψ : (V → ZMod p) → ℂ) : ℂ :=
  ∑ x : Replica n k → V → ZMod p,
    ∏ r : Replica n k,
      ψ (x r) * star (ψ (fun u => x (r + delta n k (c u)) u))

/-- The native convention conjugates the unshifted amplitude. -/
def nativeZ (p n k : ℕ) [NeZero p] [NeZero n] (c : V → Fin k)
    (ψ : (V → ZMod p) → ℂ) : ℂ :=
  ∑ x : Replica n k → V → ZMod p,
    ∏ r : Replica n k,
      star (ψ (x r)) * ψ (fun u => x (r + delta n k (c u)) u)

/-- The actual normalized entropy, with the one-party pure-state case defined separately. -/
def SPrime (p n k : ℕ) [NeZero p] [NeZero n] (c : V → Fin k)
    (ψ : (V → ZMod p) → ℂ) : ℝ :=
  if k = 1 then 0 else
    1 / ((1 - (n : ℝ)) * (n : ℝ) ^ (k - 2)) *
      Real.log ((nativeZ p n k c ψ / (nativeZ p 1 k c ψ) ^ (n ^ (k - 1))).re)

/-- The rectangular matrix whose rank controls the bipartite replica contraction. -/
def replicaMatrix {p : ℕ} (n k : ℕ) [NeZero n] (A : Matrix L R (ZMod p))
    (c : L ⊕ R → Fin k) : Matrix (L × Replica n k) (R × Replica n k) (ZMod p) :=
  fun ur vs => A ur.1 vs.1 *
    ((if vs.2 = ur.2 then 1 else 0) -
      (if vs.2 = ur.2 + delta n k (c (.inr vs.1)) - delta n k (c (.inl ur.1))
        then 1 else 0))

/-- Finite conjugation exchanges the source and native conventions. -/
theorem native_eq_conj_source (p n k : ℕ) [NeZero p] [NeZero n]
    (c : V → Fin k) (ψ : (V → ZMod p) → ℂ) :
    nativeZ p n k c ψ = star (sourceZ p n k c ψ) := by
  classical
  simp [nativeZ, sourceZ, star_sum, star_prod, star_mul, mul_comm]

lemma scale_sq (p : ℕ) [NeZero p] (V : Type*) [Fintype V] :
    ‖amplitudeScale p V‖ ^ 2 = ((p : ℝ) ^ Fintype.card V)⁻¹ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have h : 0 < (p : ℝ) ^ Fintype.card V := pow_pos hp _
  simp only [amplitudeScale, Complex.norm_real, Real.norm_eq_abs, abs_inv, sq_abs,
    inv_pow, Real.sq_sqrt h.le]

/-- Normalization holds also for either empty side and for the empty graph. -/
theorem graphState_normalized {p : ℕ} [NeZero p] (A : Matrix L R (ZMod p)) :
    ∑ x : L ⊕ R → ZMod p, ‖graphState A x‖ ^ 2 = 1 := by
  classical
  have hc (t : ZMod p) : ‖ZMod.stdAddChar t‖ = 1 := by
    exact Circle.norm_coe _
  simp only [graphState, norm_mul, hc, mul_one, scale_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))

/-- At index one the actual contraction is the squared Hilbert norm. -/
theorem nativeZ_one (p k : ℕ) [NeZero p] (c : V → Fin k)
    (ψ : (V → ZMod p) → ℂ) :
    nativeZ p 1 k c ψ = ((∑ x : V → ZMod p, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let T := Replica 1 k
  have ht (r : T) (u : V) : r + delta 1 k (c u) = r := Subsingleton.elim _ _
  change (∑ x : T → V → ZMod p,
    ∏ r : T, star (ψ (x r)) * ψ (fun u => x (r + delta 1 k (c u)) u)) = _
  simp_rw [ht]
  simp only [Fintype.prod_unique]
  rw [Complex.ofReal_sum]
  apply Fintype.sum_equiv (Equiv.funUnique T (V → ZMod p))
  intro x
  change star (ψ (x default)) * ψ (x default) = (↑(‖ψ (x default)‖ ^ 2) : ℂ)
  simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.conj_mul' (ψ (x default))

end D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
