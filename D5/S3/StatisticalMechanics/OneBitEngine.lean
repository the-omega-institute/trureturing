/- GID: D5/S3/StatisticalMechanics/OneBitEngine
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitEngine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two memory states are necessary and sufficient for a uniform improvement at every aligned length. -/

import D5.S3.StatisticalMechanics.OneBitImprovement
import D5.S3.StatisticalMechanics.OneBitGain
import D5.S3.StatisticalMechanics.OneBitEvidence
import D5.S3.StatisticalMechanics.OneBitTransport
import D5.S3.StatisticalMechanics.OneBitRefresh
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Reindex
import D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two memory states are necessary and sufficient for a uniform improvement at every aligned length.
Part of the finite-time construction for trureturing-research #495 and
trureturing-requests #4432, based on Merhav, arXiv:2611.33984v1, §7.3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.StatisticalMechanics.OneBitImprovement
open D5.S3.StatisticalMechanics.OneBitGain
open D5.S3.StatisticalMechanics.OneBitEvidence
open D5.S3.StatisticalMechanics.OneBitTransport
open D5.S3.StatisticalMechanics.OneBitRefresh

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitEngine

private def coordinateSize : ℕ → ℕ
  | 0 => 2
  | _ + 1 => 1

def memorySize (n : ℕ) (r : Fin (n + 1)) : ℕ :=
  coordinateSize r.val

@[simp] private theorem memorySize_zero (n : ℕ) :
    memorySize n 0 = 2 := rfl

@[simp] private theorem memorySize_succ {n : ℕ} (r : Fin n) :
    memorySize n r.succ = 1 := rfl

theorem memorySize_pos (n : ℕ) (r : Fin (n + 1)) :
    0 < memorySize n r := by
  refine Fin.cases ?_ (fun i => ?_) r
  · simp
  · simp

private theorem memorySize_eq_one_of_ne_zero {n : ℕ} (r : Fin (n + 1))
    (hr : r ≠ 0) : memorySize n r = 1 := by
  revert hr
  refine Fin.cases ?_ (fun i => ?_) r
  · simp
  · simp

@[simp] theorem memorySize_prod (n : ℕ) :
    (∏ r : Fin (n + 1), memorySize n r) = 2 := by
  rw [Fin.prod_univ_succ]
  simp

abbrev Memory (n : ℕ) :=
  (r : Fin (n + 1)) → Fin (memorySize n r)

def bitToFin : Bool → Fin 2
  | false => 0
  | true => 1

def finToBit (u : Fin 2) : Bool :=
  decide (u.val = 1)

@[simp] private theorem finToBit_bitToFin (b : Bool) :
    finToBit (bitToFin b) = b := by
  cases b <;> rfl

@[simp] private theorem bitToFin_finToBit (u : Fin 2) :
    bitToFin (finToBit u) = u := by
  exact (by decide : ∀ v : Fin 2, bitToFin (finToBit v) = v) u

def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun := finToBit
  invFun := bitToFin
  left_inv := bitToFin_finToBit
  right_inv := finToBit_bitToFin

def memoryOfBit (n : ℕ) (b : Bool) : Memory n :=
  fun r =>
    Fin.cases (motive := fun t => Fin (memorySize n t))
      (bitToFin b) (fun _ => (0 : Fin 1)) r

def memoryBit {n : ℕ} (u : Memory n) : Bool :=
  finToBit (u 0)

@[simp] private theorem memory_succ_eq_zero {n : ℕ} (u : Memory n) (r : Fin n) :
    u r.succ = (0 : Fin 1) := by
  exact Subsingleton.elim (α := Fin 1) _ _

private theorem memory_eq_of_ne_zero {n : ℕ} (u v : Memory n)
    (t : Fin (n + 1)) (ht : t ≠ 0) : u t = v t := by
  have h : Subsingleton (Fin (memorySize n t)) := by
    rw [memorySize_eq_one_of_ne_zero t ht]
    infer_instance
  exact h.elim _ _

private theorem memory_ext_zero {n : ℕ} {u v : Memory n}
    (h : u 0 = v 0) : u = v := by
  funext t
  by_cases ht : t = 0
  · subst t
    exact h
  · exact memory_eq_of_ne_zero u v t ht

@[simp] private theorem memoryBit_memoryOfBit (n : ℕ) (b : Bool) :
    memoryBit (memoryOfBit n b) = b := by
  exact finToBit_bitToFin b

@[simp] private theorem memoryOfBit_memoryBit {n : ℕ} (u : Memory n) :
    memoryOfBit n (memoryBit u) = u := by
  apply memory_ext_zero
  exact bitToFin_finToBit (u 0)

def memoryEquivBool (n : ℕ) : Memory n ≃ Bool where
  toFun := memoryBit
  invFun := memoryOfBit n
  left_inv := memoryOfBit_memoryBit
  right_inv := memoryBit_memoryOfBit n

private theorem inactive_zero {n : ℕ} (u v : Memory n) :
    ∀ t : Fin (n + 1), t ≠ 0 → u t = v t :=
  memory_eq_of_ne_zero u v

private theorem inactive_iff_eq_of_ne_zero {n : ℕ} (r : Fin (n + 1))
    (hr : r ≠ 0) (u v : Memory n) :
    (∀ t : Fin (n + 1), t ≠ r → u t = v t) ↔ u = v := by
  constructor
  · intro h
    exact memory_ext_zero (h 0 (Ne.symm hr))
  · intro h t _
    rw [h]

private theorem inactive_succ_iff_eq {n : ℕ} (r : Fin n) (u v : Memory n) :
    (∀ t : Fin (n + 1), t ≠ r.succ → u t = v t) ↔ u = v :=
  inactive_iff_eq_of_ne_zero r.succ (Fin.succ_ne_zero r) u v

end D5.S3.StatisticalMechanics.OneBitEngine

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitEngine

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}

/-- The first generator acts on the persistent bit. All subsequent
generators act on singleton local memories. -/
def oneBitGenerator (G : Generator (B × Fin 2))
    (H : Fin n → Generator (B × Fin 1)) :
    (r : Fin (n + 1)) → Generator (B × Fin (memorySize n r)) :=
  fun r =>
    Fin.cases
      (motive := fun i => Generator (B × Fin (memorySize n i)))
      G (fun i => H i) r

/-- The interaction times in the same order as the local generators. -/
def oneBitTime (τ : ℝ) (T : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun r => Fin.cases (motive := fun _ => ℝ) τ T r

variable (G : Generator (B × Fin 2))
    (H : Fin n → Generator (B × Fin 1))
    (τ : ℝ) (T : Fin n → ℝ)

@[simp] private theorem oneBitGenerator_succ (i : Fin n) :
    oneBitGenerator G H i.succ = H i := by
  cases i
  rfl

@[simp] private theorem oneBitTime_zero :
    oneBitTime τ T 0 = τ := by
  rfl

@[simp] private theorem oneBitTime_succ (i : Fin n) :
    oneBitTime τ T i.succ = T i := by
  simp only [oneBitTime, Fin.cases_succ]

private theorem oneBitTime_nonneg (hτ : 0 ≤ τ) (hT : ∀ i, 0 ≤ T i) :
    ∀ r, 0 ≤ oneBitTime τ T r := by
  intro r
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [oneBitTime_zero]
    exact hτ
  · rw [oneBitTime_succ]
    exact hT i

/-- At stage zero all inactive coordinates agree automatically. -/
@[simp] private theorem liftedKernel_oneBit_zero (z z' : B × Memory n) :
    liftedKernel (memorySize n) (oneBitGenerator G H) (oneBitTime τ T)
      0 z z' =
    NormedSpace.exp (τ • G.rates)
      (z.1, z.2 0) (z'.1, z'.2 0) := by
  unfold liftedKernel
  rw [if_pos (inactive_zero z.2 z'.2)] <;> rfl

/-- Each later stage preserves the entire physical memory. -/
@[simp] private theorem liftedKernel_oneBit_succ (i : Fin n)
    (z z' : B × Memory n) :
    liftedKernel (memorySize n) (oneBitGenerator G H) (oneBitTime τ T)
      i.succ z z' =
    if z.2 = z'.2 then
      NormedSpace.exp (T i • (H i).rates)
        (z.1, (0 : Fin 1)) (z'.1, (0 : Fin 1))
    else 0 := by
  unfold liftedKernel
  by_cases h : z.2 = z'.2
  · rw [if_pos ((inactive_succ_iff_eq i z.2 z'.2).mpr h), if_pos h]
    rw [oneBitTime_succ, oneBitGenerator_succ,
      memory_succ_eq_zero z.2 i, memory_succ_eq_zero z'.2 i] <;> rfl
  · rw [if_neg (mt (inactive_succ_iff_eq i z.2 z'.2).mp h), if_neg h]

/-- The initial energy reads the block and the persistent coordinate. -/
@[simp] private theorem liftedEnergy_oneBit_zero (z : B × Memory n) :
    liftedEnergy (memorySize n) (oneBitGenerator G H) 0 z =
      G.energy (z.1, z.2 0) := by
  rfl

/-- Later energies depend only on the block. -/
@[simp] private theorem liftedEnergy_oneBit_succ (i : Fin n)
    (z : B × Memory n) :
    liftedEnergy (memorySize n) (oneBitGenerator G H) i.succ z =
      (H i).energy (z.1, (0 : Fin 1)) := by
  unfold liftedEnergy
  rw [oneBitGenerator_succ, memory_succ_eq_zero z.2 i] <;> rfl

end D5.S3.StatisticalMechanics.OneBitEngine
end

namespace D5.S3.StatisticalMechanics.OneBitEngine

open scoped BigOperators Matrix Matrix.Norms.Operator
open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Relabeling is a continuous ring equivalence, hence preserves exponentials. -/
private theorem exp_reindex (e : X ≃ Y) (A : Matrix X X ℝ) :
    NormedSpace.exp (Matrix.reindex e e A) =
      Matrix.reindex e e (NormedSpace.exp A) := by
  have hc : Continuous (Matrix.reindexRingEquiv ℝ e) := by
    apply continuous_matrix
    intro i j
    exact (show Continuous (id : Matrix X X ℝ → Matrix X X ℝ) from continuous_id).matrix_elem (e.symm i) (e.symm j)
  exact (NormedSpace.map_exp (Matrix.reindexRingEquiv ℝ e) hc A).symm

/-- The same transport identity with an arbitrary real time parameter. -/
private theorem exp_smul_reindex (e : X ≃ Y) (A : Matrix X X ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.reindex e e A) =
      Matrix.reindex e e (NormedSpace.exp (t • A)) := by
  have hs : t • Matrix.reindex e e A = Matrix.reindex e e (t • A) := by
    ext i j
    rfl
  rw [hs, exp_reindex]

private theorem exp_smul_reindex_entry (e : X ≃ Y) (A : Matrix X X ℝ)
    (t : ℝ) (i j : Y) :
    NormedSpace.exp (t • Matrix.reindex e e A) i j =
      NormedSpace.exp (t • A) (e.symm i) (e.symm j) := by
  rw [exp_smul_reindex] <;> rfl

/-- Transport rates and energies together along a finite state equivalence. -/
noncomputable def reindexGenerator (G : Generator X) (e : X ≃ Y) : Generator Y where
  rates := Matrix.reindex e e G.rates
  energy := fun i => G.energy (e.symm i)
  offDiagonal_nonneg := by
    intro i j hij
    exact G.offDiagonal_nonneg (e.symm i) (e.symm j)
      (fun h => hij (e.symm.injective h))
  rowSum_zero := by
    intro i
    change (∑ j : Y, G.rates (e.symm i) (e.symm j)) = 0
    calc
      _ = ∑ x : X, G.rates (e.symm i) x :=
        Equiv.sum_comp e.symm (fun x : X => G.rates (e.symm i) x)
      _ = 0 := G.rowSum_zero (e.symm i)
  balance := by
    intro i j
    exact G.balance (e.symm i) (e.symm j)

private theorem reindexGenerator_exp_entry (G : Generator X) (e : X ≃ Y)
    (t : ℝ) (i j : Y) :
    NormedSpace.exp (t • (reindexGenerator G e).rates) i j =
      NormedSpace.exp (t • G.rates) (e.symm i) (e.symm j) :=
  exp_smul_reindex_entry e G.rates t i j

end D5.S3.StatisticalMechanics.OneBitEngine

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitEngine

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix

def bitPenalty (i u : Bool) : ℝ :=
  if i && u then 3 else 0

variable {B : Type*} (π : B → ℝ) (label : B → Bool)

def bitBound (t r : ℝ) (i : Bool) (b : B) : ℝ :=
  if label b = i then t * r / 300 else -(3 * t)

private theorem potential_eq_correction_sub_phi (i : Bool) (x : B × Bool) :
    potential i (tag label x) = correction (tag label x) - bitPenalty i x.2 := by
  rfl

/-- The outgoing bit penalty leaves the incoming penalty and the signed
potential increment after cancellation of the outgoing log probability. -/
private theorem bit_payment_identity (M η : ℝ) (i : Bool) (x y : B × Bool) :
    energy π label y - energy π label x +
        (Real.log M + Real.log (π y.1) - η - bitPenalty i y.2) =
      (Real.log M + Real.log (π x.1) - η - bitPenalty i x.2) +
        (potential i (tag label y) - potential i (tag label x)) := by
  rw [potential_eq_correction_sub_phi label i y,
    potential_eq_correction_sub_phi label i x]
  unfold energy
  ring

variable [Fintype B] [DecidableEq B]

/-- A pointwise continuation bound transfers to the actual bit-stage row
with the exact expected potential increment. -/
private theorem bit_row_lower_of_gain
    (t : ℝ) (ht : 0 ≤ t) (M η : ℝ) (i : Bool)
    (continuation : B × Bool → ℝ)
    (hcontinuation : ∀ y : B × Bool,
      Real.log M + Real.log (π y.1) - η - bitPenalty i y.2 ≤ continuation y)
    (x : B × Bool) :
    Real.log M + Real.log (π x.1) - η - bitPenalty i x.2 +
        gain π label t ht i x ≤
      ∑ y, ((bitGenerator π label).cycle t ht).kernel x y *
        (energy π label y - energy π label x + continuation y) := by
  let P := ((bitGenerator π label).cycle t ht).kernel
  let A := Real.log M + Real.log (π x.1) - η - bitPenalty i x.2
  let F := fun y : B × Bool => potential i (tag label y)
  have hst := Matrix.mem_rowStochastic_iff_sum.mp
    ((bitGenerator π label).cycle t ht).stochastic
  have hnonneg (y : B × Bool) : 0 ≤ P x y := hst.1 x y
  have hsum : ∑ y, P x y = 1 := hst.2 x
  have hpoint (y : B × Bool) :
      A + (F y - F x) ≤
        energy π label y - energy π label x + continuation y := by
    change (Real.log M + Real.log (π x.1) - η - bitPenalty i x.2) +
        (potential i (tag label y) - potential i (tag label x)) ≤ _
    rw [← bit_payment_identity π label M η i x y]
    exact add_le_add_right (hcontinuation y) _
  change A + (∑ y, P x y * (F y - F x)) ≤
    ∑ y, P x y * (energy π label y - energy π label x + continuation y)
  calc
    _ = ∑ y, P x y * (A + (F y - F x)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hpoint y) (hnonneg y)

/-- Conditional aggregate payment for the bit stage followed by an arbitrary
continuation satisfying the pointwise memoryless lower bound. -/
private theorem bit_row_lower
    (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (r q t : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (hq : 1 ≤ q)
    (ht : t = r / (1000 * q)) (ht0 : 0 ≤ t)
    (hm : ∀ i, r ≤ oppositeMass π label i)
    (M η : ℝ) (i : Bool)
    (continuation : B × Bool → ℝ)
    (hcontinuation : ∀ y : B × Bool,
      Real.log M + Real.log (π y.1) - η - bitPenalty i y.2 ≤ continuation y)
    (x : B × Bool) :
    Real.log M + Real.log (π x.1) - η - bitPenalty i x.2 +
        bitBound label t r i x.1 ≤
      ∑ y, ((bitGenerator π label).cycle t ht0).kernel x y *
        (energy π label y - energy π label x + continuation y) := by
  have hg : bitBound label t r i x.1 ≤ gain π label t ht0 i x :=
    actual_gain_lower π label hπ hs r q t hr hr' hq ht ht0 hm i x
  exact le_trans (add_le_add_right hg _)
    (bit_row_lower_of_gain π label t ht0 M η i continuation hcontinuation x)

end D5.S3.StatisticalMechanics.OneBitEngine

end

namespace D5.S3.StatisticalMechanics.OneBitEngine

open scoped BigOperators

private theorem scalar_endgame
    (d p q J m : ℕ) (k : ℝ) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q) (hJ : 0 < J)
    (hm : m = q * p)
    (S r τ entropy meanWork : ℝ)
    (H : Fin J → ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hτ : τ = r / (1000 * (q : ℝ)))
    (hentropy :
      (k / (J : ℝ)) / (4 * (q : ℝ)) ≤
        (q : ℝ) * (entropy - (∑ j : Fin J, H j) / (J : ℝ)))
    (hwork :
      (∑ j : Fin J,
        (Real.log ((d : ℝ) ^ m) - Real.log S - (q : ℝ) * H j)) +
        ((J : ℝ) - k) * τ * r / 300 -
        k * (3 * τ) -
        (J : ℝ) * τ * r / 600 ≤ meanWork) :
    0 < τ * r / (600 * (m : ℝ)) ∧
    Real.log (d : ℝ) - entropy / (p : ℝ) -
        meanWork / ((m : ℝ) * (J : ℝ)) ≤
      Real.log S / (m : ℝ) - τ * r / (600 * (m : ℝ)) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hq
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hmR : (m : ℝ) = (q : ℝ) * (p : ℝ) := by
    rw [hm, Nat.cast_mul]
  have hmpos : 0 < (m : ℝ) := by
    rw [hmR]
    exact mul_pos hqR hpR
  obtain ⟨hτpos, _, _, hminor⟩ :=
    fixed_parameter_gap r (q : ℝ) τ hr hr' hq1 hτ
  refine ⟨by positivity, ?_⟩
  have hcost :
      k * (3 * τ + τ * r / 300) ≤
        k * (1 / (4 * (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hminor hk
  have hslack :
      k * (1 / (4 * (q : ℝ))) ≤
        (J : ℝ) * (q : ℝ) * entropy -
          (q : ℝ) * (∑ j : Fin J, H j) := by
    calc
      _ = (J : ℝ) * ((k / (J : ℝ)) / (4 * (q : ℝ))) := by
        field_simp <;> ring
      _ ≤ (J : ℝ) * ((q : ℝ) *
          (entropy - (∑ j : Fin J, H j) / (J : ℝ))) :=
        mul_le_mul_of_nonneg_left hentropy hJR.le
      _ = _ := by
        field_simp <;> ring
  have hsum :
      (∑ j : Fin J,
        (Real.log ((d : ℝ) ^ m) - Real.log S - (q : ℝ) * H j)) =
        (J : ℝ) * ((m : ℝ) * Real.log (d : ℝ) - Real.log S) -
          (q : ℝ) * (∑ j : Fin J, H j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_pow]
  rw [hsum] at hwork
  have htotal :
      (J : ℝ) * ((m : ℝ) * Real.log (d : ℝ) - Real.log S -
        (q : ℝ) * entropy) + (J : ℝ) * τ * r / 600 ≤ meanWork := by
    linarith only [hwork, hcost, hslack]
  have hden : 0 < (m : ℝ) * (J : ℝ) := mul_pos hmpos hJR
  apply (mul_le_mul_iff_of_pos_right hden).mp
  calc
    _ = (J : ℝ) * ((m : ℝ) * Real.log (d : ℝ) -
        (q : ℝ) * entropy) - meanWork := by
      rw [hmR]
      field_simp <;> ring
    _ ≤ (J : ℝ) * Real.log S - (J : ℝ) * τ * r / 600 := by
      linarith only [htotal]
    _ = (Real.log S / (m : ℝ) - τ * r / (600 * (m : ℝ))) *
        ((m : ℝ) * (J : ℝ)) := by
      field_simp <;> ring

end D5.S3.StatisticalMechanics.OneBitEngine

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitEngine

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Relabel a bit transition without altering its expected continuation. -/
private theorem first_stage_value (n : ℕ) (H : Fin n → Generator (B × Fin 1))
    (T : ℝ) (G : Generator (B × Bool)) (τ : ℝ) (ht : 0 ≤ τ)
    (V : B × Memory n → ℝ) (x : B × Memory n) :
    let e := Equiv.prodCongr (Equiv.refl B) (memoryEquivBool n)
    let g := reindexGenerator G (Equiv.prodCongr (Equiv.refl B) finTwoEquivBool.symm)
    beforeStage (liftedKernel (memorySize n) (oneBitGenerator g H)
        (oneBitTime τ (fun _ => T)))
      (liftedEnergy (memorySize n) (oneBitGenerator g H)) 0 V x =
      ∑ y, (G.cycle τ ht).kernel (e x) y *
        (G.energy y - G.energy (e x) + V (e.symm y)) := by
  let e := Equiv.prodCongr (Equiv.refl B) (memoryEquivBool n)
  let W : B × Bool → ℝ := fun y => (G.cycle τ ht).kernel (e x) y *
    (G.energy y - G.energy (e x) + V (e.symm y))
  refine Eq.trans ?_ (e.sum_comp W)
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [W]
  rw [liftedKernel_oneBit_zero, liftedEnergy_oneBit_zero, liftedEnergy_oneBit_zero,
    reindexGenerator_exp_entry, e.symm_apply_apply] <;> rfl

theorem exists_fixed_engine (π : B → ℝ) (label : B → Bool)
    (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (r q τ : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (hq : 1 ≤ q)
    (ht : τ = r / (1000 * q)) (hm : ∀ i, r ≤ oppositeMass π label i) :
    ∃ (n : ℕ)
      (g : ∀ j, Generator (B × Fin (memorySize n j)))
      (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
      (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      ∀ (J : ℕ) (input : Fin J → B) (i : Bool),
        (∑ j, (Real.log (Fintype.card B : ℝ) + Real.log (π (input j)) - τ*r/600)) +
          (∑ j, bitBound label τ r i (input j)) ≤
          actualMeanWork (memorySize n) g time u J input := by
  have ht0 := (fixed_parameter_gap r q τ hr hr' hq ht).1
  let η := τ*r/600
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n,T,H,_,hT,htail⟩ := exists_refresh_tail π hπ hs η hη
  let G := bitGenerator π label
  let f := Equiv.prodCongr (Equiv.refl B) finTwoEquivBool.symm
  let A := reindexGenerator G f
  let g := oneBitGenerator A H
  let time := oneBitTime τ (fun _ : Fin n => T)
  let u := fun v : Memory n => if v = memoryOfBit n false then (1 : ℝ) else 0
  have ht' : ∀ j, 0 ≤ time j :=
    oneBitTime_nonneg τ (fun _ => T) ht0.le (fun _ => hT)
  have hu (v) : 0 ≤ u v := by unfold u; split <;> simp
  have hu' : ∑ v, u v = 1 := by simp [u]
  refine ⟨n, g, time, u, ht', hu, hu', ?_⟩
  intro J input i
  let P := liftedKernel (memorySize n) g time
  let E := liftedEnergy (memorySize n) g
  let φ := fun v : Memory n => bitPenalty i (memoryBit v)
  let M := (Fintype.card B : ℝ)
  let L := fun b => Real.log M + Real.log (π b) - η
  let V := (List.ofFn (fun j : Fin n => j.succ)).foldr
    (beforeStage P E) (fun z => -φ z.2)
  have hφ (v) : 0 ≤ φ v := by unfold φ bitPenalty; split <;> simp
  have hinit : ∑ v, u v * φ v = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : v = memoryOfBit n false
    · subst v
      simp [φ, bitPenalty]
    · simp [u, h]
  have hst (j : Fin (n+1)) :=
    Matrix.mem_rowStochastic_iff_sum.mp
      (liftedKernel_stochastic (memorySize n) (memorySize_pos n) g time ht' j)
  have hP (j : Fin (n+1)) (x y : B × Memory n) : 0 ≤ P j x y := (hst j).1 x y
  have hS (j : Fin (n+1)) (x : B × Memory n) : ∑ y, P j x y = 1 := (hst j).2 x
  have hcontinuation := htail (Memory n) P E (fun i => hP i.succ)
    (fun i z => liftedEnergy_oneBit_succ A H i z)
    (fun i x u y v =>
      liftedKernel_oneBit_succ A H τ (fun _ => T) i (x,u) (y,v)) φ
  refine work_from_rows P E hP hS (List.ofFn (fun j : Fin (n+1) => j))
    u hu hu' φ hφ hinit L (bitBound label τ r i) ?_ input
  intro b v
  let e := Equiv.prodCongr (Equiv.refl B) (memoryEquivBool n)
  have hv (y : B × Bool) :
      Real.log M + Real.log (π y.1) - η - bitPenalty i y.2 ≤ V (e.symm y) := by
    have hh : Real.log M + Real.log (π (e.symm y).1) - η - φ (e.symm y).2 ≤
        V (e.symm y) := hcontinuation _
    change Real.log M + Real.log (π y.1) - η -
      bitPenalty i (memoryBit (memoryOfBit n y.2)) ≤ V (e.symm y) at hh
    rw [memoryBit_memoryOfBit] at hh
    exact hh
  rw [List.ofFn_succ, List.foldr_cons]
  change L b - φ v + bitBound label τ r i b ≤ beforeStage P E 0 V (b,v)
  refine le_trans ?_ (first_stage_value n H T G τ ht0.le V (b,v)).symm.le
  exact bit_row_lower π label hπ hs r q τ hr hr' hq ht ht0.le hm M η i
    (fun y => V (e.symm y)) hv (e (b,v))

end D5.S3.StatisticalMechanics.OneBitEngine
end

noncomputable section
namespace D5.S3.StatisticalMechanics.OneBitEngine

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

theorem two_states_work_explicit (d p q : ℕ)
    (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    let B := Fin (q * p) → Fin d
    let read := alignedRead d p q
    let a := alignedZeroWord hd p
    let H := targetEntropy read
    let h := fun b : B => H 1 (fun _ => b)
    let S := oneSegmentSum q h
    let π := oneSegmentLaw q h
    let cls := classBit read a
    let r := min (oppositeMass π cls false) (oppositeMass π cls true)
    let margin : ℝ := r ^ 2 / (600000 * (q : ℝ) ^ 2 * (p : ℝ))
    ∃ (n : ℕ)
      (g : ∀ j, Generator (B × Fin (memorySize n j)))
      (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
      (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      0 < margin ∧ ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (d : ℝ) - H J input / (p : ℝ) -
          actualMeanWork (memorySize n) g time u J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log S / ((q * p : ℕ) : ℝ) - margin := by
  intro B read a H h S π cls r margin
  letI : NeZero d := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hd).ne'⟩
  have hπ : ∀ b, 0 < π b := oneSegmentLaw_pos q h
  have hs : ∑ b, π b = 1 := oneSegmentLaw_sum q h
  have hb : 0 < r ∧ r ≤ 1 / 2 ∧ ∀ i, r ≤ oppositeMass π cls i :=
    min_oppositeMass_bounds π cls hπ hs (alignedLabel_surjective hd hp hq)
  obtain ⟨hr, hr', hm⟩ := hb
  let τ := r / (1000 * (q : ℝ))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have heq : margin = τ * r / (600 * ((q * p : ℕ) : ℝ)) := by
    dsimp only [margin, τ]
    rw [Nat.cast_mul]
    field_simp <;> ring
  obtain ⟨n,g,time,u,h1,h2,h3,hwork⟩ :=
    exists_fixed_engine π cls hπ hs r (q : ℝ) τ hr hr' hq' rfl hm
  refine ⟨n,g,time,u,h1,h2,h3,?_,?_⟩
  · dsimp only [margin]
    positivity
  rw [heq]
  intro J hJ input
  let K := ∑ j, indicator read a (input j)
  let k := min K ((J : ℝ) - K)
  obtain ⟨i, hki, hg⟩ := exists_majority_label_gain read a input
  have hk : 0 ≤ k := by
    change (∑ j, if cls (input j) ≠ i then (1 : ℝ) else 0) = k at hki
    rw [← hki]
    exact Finset.sum_nonneg fun j _ => by split <;> simp
  have hcard : Fintype.card B = d ^ (q * p) := by
    simp [B, Fintype.card_fun]
  have hlog (b : B) : Real.log (Fintype.card B : ℝ) + Real.log (π b) =
      Real.log ((d : ℝ) ^ (q * p)) - Real.log S - (q : ℝ) * h b := by
    rw [Real.log_pow]
    exact oneSegment_log_identity d p q hcard h b
  have w := hwork J input i
  have hsum :
      (∑ j, (Real.log (Fintype.card B : ℝ) + Real.log (π (input j)) - τ*r/600)) =
        (∑ j, (Real.log ((d : ℝ) ^ (q * p)) - Real.log S -
          (q : ℝ) * h (input j))) - (J : ℝ) * (τ*r/600) := by
    simp_rw [hlog]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hg' : (∑ j, bitBound cls τ r i (input j)) =
      ((J : ℝ) - k) * (τ*r/300) + k * (-(3*τ)) := hg (τ*r/300) (-(3*τ))
  rw [hsum, hg'] at w
  have hv := empirical_slack read hq a J hJ input
  refine (scalar_endgame d p q J (q*p) k hk hp hq hJ rfl S r τ (H J input)
    (actualMeanWork (memorySize n) g time u J input) (fun j => h (input j))
    hr hr' rfl hv ?_).2
  linarith only [w]

theorem two_states_work (d p q : ℕ) (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    let B := Fin (q * p) → Fin d
    let H := targetEntropy (alignedRead d p q)
    ∃ (n : ℕ)
      (g : ∀ j, Generator (B × Fin (memorySize n j)))
      (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
      (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      ∃ margin : ℝ, 0 < margin ∧ ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (d : ℝ) - H J input / (p : ℝ) -
          actualMeanWork (memorySize n) g time u J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log (oneSegmentSum q (fun b => H 1 (fun _ => b))) /
            ((q * p : ℕ) : ℝ) - margin := by
  obtain ⟨n,g,time,u,h1,h2,h3,hpos,hw⟩ :=
    two_states_work_explicit d p q hd hp hq
  exact ⟨n,g,time,u,h1,h2,h3,_,hpos,hw⟩

end D5.S3.StatisticalMechanics.OneBitEngine
end

noncomputable section
namespace D5.S3.StatisticalMechanics.OneBitEngine
open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

/-- The cap counts only the product of the persistent coordinate sizes. -/
def admitsImprovement (d p q cap : ℕ) : Prop :=
    let B := Fin (q * p) → Fin d
    let H := targetEntropy (alignedRead d p q)
    ∃ (L : ℕ) (s : Fin L → ℕ)
      (g : ∀ j, Generator (B × Fin (s j)))
      (time : Fin L → ℝ) (u : Joint s → ℝ),
      0 < L ∧ (∀ j, 0 < s j) ∧ (∏ j, s j) ≤ cap ∧
      (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      ∃ margin : ℝ, 0 < margin ∧ ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (d : ℝ) - H J input / (p : ℝ) -
          actualMeanWork s g time u J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log (oneSegmentSum q (fun b => H 1 (fun _ => b))) /
            ((q * p : ℕ) : ℝ) - margin

theorem admitsImprovement_iff (d p q cap : ℕ)
    (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    admitsImprovement d p q cap ↔ 2 ≤ cap := by
  constructor
  · rintro ⟨L,s,g,time,u,_,hs,hsize,ht,_,hu,hm⟩
    by_contra h
    have hsmall : (∏ j, s j) ≤ 1 :=
      hsize.trans (Nat.le_of_lt_succ (lt_of_not_ge h))
    letI : NeZero d := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hd).ne'⟩
    let B := Fin (q * p) → Fin d
    have hc : Fintype.card B = d ^ (q * p) := by simp [B, Fintype.card_fun]
    exact singleton_no_uniform_margin d p q hp hq hc
      (targetEntropy (alignedRead d p q)) s hs hsmall g time ht u hu hm
  · intro hc
    obtain ⟨n,g,time,u,ht,hn,hu,hmargin⟩ := two_states_work d p q hd hp hq
    exact ⟨n+1, memorySize n, g, time, u, Nat.succ_pos n, memorySize_pos n,
      (memorySize_prod n).le.trans hc, ht, hn, hu, hmargin⟩

/-- The exact minimum, including the empty-cap boundary. -/
theorem minimum_budget (d p q : ℕ) (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    IsLeast {cap | admitsImprovement d p q cap} 2 :=
  ⟨(admitsImprovement_iff d p q 2 hd hp hq).mpr le_rfl,
    fun cap h => (admitsImprovement_iff d p q cap hd hp hq).mp h⟩

end D5.S3.StatisticalMechanics.OneBitEngine
end
