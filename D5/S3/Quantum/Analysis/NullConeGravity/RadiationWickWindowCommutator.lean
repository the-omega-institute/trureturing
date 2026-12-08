/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The pair-block commutator and the distinct lattice samples for radiation Wick windows. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator

/-- The block in the ordered basis of the vacuum and the opposite-momentum pair. -/
def pairBlock (a : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, star b; b, 2 * (a : ℂ)]

/-- The vacuum-to-pair matrix entry of the block commutator. -/
def pairEntry (d : ℂ) (a c : ℝ) (b : ℂ) : ℂ :=
  (pairBlock a b * pairBlock c d - pairBlock c d * pairBlock a b) 1 0

/-- The squared Euclidean length of the lattice point `(n,m,0)`. -/
def squaredFrequency (n m : ℕ) : ℕ := n^2 + m^2

/-- The sample at `n = L² + i` and `m = j + 1`. -/
def sample (l : ℕ) (ij : Fin (l^2) × Fin l) : ℕ :=
  squaredFrequency (l^2 + ij.1.val) (ij.2.val + 1)

private theorem square_interval (n m : ℕ) (hm : m^2 ≤ n) :
    n^2 ≤ squaredFrequency n m ∧ squaredFrequency n m < (n + 1)^2 := by
  dsimp [squaredFrequency]
  exact ⟨by omega, by nlinarith⟩

private theorem lattice_injective {n m n' m' : ℕ}
    (hm : m^2 ≤ n) (hm' : m'^2 ≤ n')
    (heq : squaredFrequency n m = squaredFrequency n' m') :
    n = n' ∧ m = m' := by
  have left := square_interval n m hm
  have right := square_interval n' m' hm'
  have hn : n = n' := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hpow : (n + 1)^2 ≤ n'^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have hpow : (n' + 1)^2 ≤ n^2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have hm_sq : m^2 = m'^2 := by simp only [squaredFrequency, hn, Nat.add_left_cancel_iff] at heq; exact heq
  refine ⟨hn, ?_⟩
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hpow : m^2 < m'^2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · have hpow : m'^2 < m^2 := Nat.pow_lt_pow_left hgt (by decide)
    omega

private theorem sample_interval (l : ℕ) (ij : Fin (l^2) × Fin l) :
    (ij.2.val + 1)^2 ≤ l^2 + ij.1.val ∧ sample l ij < (2*l^2)^2 := by
  have hm_le : ij.2.val + 1 ≤ l := ij.2.isLt
  have hm : (ij.2.val + 1)^2 ≤ l^2 + ij.1.val :=
    le_trans (Nat.pow_le_pow_left hm_le 2) (by omega)
  have hn : l^2 + ij.1.val + 1 ≤ 2*l^2 := by omega
  exact ⟨hm, lt_of_lt_of_le (square_interval _ _ hm).2 (Nat.pow_le_pow_left hn 2)⟩

private theorem sample_injective (l : ℕ) : Function.Injective (sample l) := by
  intro ij kl heq
  have eq := lattice_injective (sample_interval l ij).1 (sample_interval l kl).1 heq
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- The finite commutator observation and the distinct square-length family. -/
theorem radiation_wick_window_commutator :
    let readout := pairEntry
    ∀ (d : ℂ) (a c : ℝ) (b : ℂ),
      readout d a c b = 2 * ((a : ℂ) * d - (c : ℂ) * b) ∧
      (∀ (n m n' m' : ℕ), 1 ≤ m → 1 ≤ m' → m^2 ≤ n → m'^2 ≤ n' →
        squaredFrequency n m = squaredFrequency n' m' → n = n' ∧ m = m') ∧
      (∀ l : ℕ, Function.Injective (sample l) ∧
        (Finset.univ.image (sample l)).card = l^3 ∧
        ∀ ij, sample l ij < (2*l^2)^2) := by
  dsimp only
  intro d a c b
  refine ⟨?_, ?_, ?_⟩
  · simp [pairEntry, pairBlock]
    ring
  · intro n m n' m' _ _ hm hm' heq
    exact lattice_injective hm hm' heq
  · intro l
    have hi := sample_injective l
    refine ⟨hi, ?_, fun ij => (sample_interval l ij).2⟩
    rw [Finset.card_image_of_injective _ hi]
    simp [pow_succ]

end D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator
