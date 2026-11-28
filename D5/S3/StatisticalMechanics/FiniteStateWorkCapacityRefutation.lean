/- GID: D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim; result=D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result; claim=D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim
   digest: A constant tape has full work capacity and every fixed finite-time engine falls short. -/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import OmegaBuild.Commands

/-! Finite path sums for Merhav's segment-first cascade, arXiv:2611.33984v1,
Section 3 and Appendix D. Energies and extracted work are in units of kT. -/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

open scoped BigOperators Matrix

noncomputable section

variable {B R X : Type*}

/-- Restrict the source block and sum over the outgoing block. -/
def blockRestriction [Fintype B] (K : Matrix (B × R) (B × R) ℝ) (b : B) :
    Matrix R R ℝ :=
  fun u v => ∑ c : B, K (b, u) (c, v)

/-- Each other source block excludes the corresponding diagonal entry from the column sum. -/
theorem blockRestriction_colSum_le [Fintype B] [Fintype R] [DecidableEq B]
    {K : Matrix (B × R) (B × R) ℝ}
    (hK : letI := Classical.decEq R; K ∈ Matrix.colStochastic ℝ (B × R)) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hdiag : ∀ z, δ ≤ K z z) (b : B) (v : R) :
    (∑ u : R, ∑ c : B, K (b, u) (c, v)) ≤
      (Fintype.card B : ℝ) - ((Fintype.card B : ℝ) - 1) * δ := by
  let _ := Classical.decEq R
  have ⟨hnonneg, hsum⟩ := Matrix.mem_colStochastic_iff_sum.mp hK
  let f (c a : B) := ∑ u : R, K (a, u) (c, v)
  have htotal (c : B) : (∑ a : B, f c a) = 1 := by
    exact (Fintype.sum_prod_type (fun x : B × R => K x (c, v))).symm.trans (hsum (c, v))
  have hsplit (c : B) : (∑ a ∈ Finset.univ.erase b, f c a) + f c b = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ b)).trans (htotal c)
  have hnonneg' (c a : B) : 0 ≤ f c a := Finset.sum_nonneg fun u _ => hnonneg _ _
  have hb : f b b ≤ 1 := by
    have h := Finset.sum_nonneg (s := Finset.univ.erase b) (fun a _ => hnonneg' b a)
    linarith [hsplit b]
  have hother (c : B) (hc : c ∈ Finset.univ.erase b) : f c b ≤ 1 - δ := by
    have hstay : K (c, v) (c, v) ≤ f c c :=
      Finset.single_le_sum (fun u _ => hnonneg (c, u) (c, v)) (Finset.mem_univ v)
    have homitted : f c c ≤ ∑ a ∈ Finset.univ.erase b, f c a :=
      Finset.single_le_sum (fun a _ => hnonneg' c a) hc
    linarith [hsplit c, hdiag (c, v)]
  have hcard : ((Finset.univ.erase b).card : ℝ) = (Fintype.card B : ℝ) - 1 := by
    have h := Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ b)
    rw [Finset.card_univ] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  rw [Finset.sum_comm]
  change (∑ c : B, f c b) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  calc
    _ ≤ (∑ _c ∈ Finset.univ.erase b, (1 - δ)) + 1 :=
      add_le_add (Finset.sum_le_sum hother) hb
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring


section PhysicalPaths

variable [Fintype X] [DecidableEq X]

/-- A physical cycle with row transition probabilities and dimensionless endpoint energies. -/
structure Cycle (X : Type*) [Fintype X] [DecidableEq X] where
  kernel : Matrix X X ℝ
  energy : X → ℝ
  stochastic : kernel ∈ Matrix.rowStochastic ℝ X

/-- The sum of the endpoint increments is the extracted work in units of kT. -/
def Cycle.work (cycle : Cycle X) (x y : X) : ℝ := cycle.energy y - cycle.energy x

private def Cycle.tilt (cycle : Cycle X) (t : ℝ) : Matrix X X ℝ :=
  fun x y => cycle.kernel x y * Real.exp (t * cycle.work x y)

universe u

/-- A list of successor states, indexed by the number of cycles. -/
def Path (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × Path X n

instance pathFintype : (n : ℕ) → Fintype (Path X n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := pathFintype n
    inferInstanceAs (Fintype (X × Path X n))

/-- The probability of a path conditional on its starting state. -/
def pathProbability : (cycles : List (Cycle X)) → X → Path X cycles.length → ℝ
  | [], _, _ => 1
  | cycle :: cycles, x, (y, path) =>
    cycle.kernel x y * pathProbability cycles y path

/-- The extracted work of a physical path, adding successive endpoint increments. -/
def pathWork : (cycles : List (Cycle X)) → X → Path X cycles.length → ℝ
  | [], _, _ => 0
  | cycle :: cycles, x, (y, path) => cycle.work x y + pathWork cycles y path

private def pathEnd : (n : ℕ) → X → Path X n → X
  | 0, x, _ => x
  | n + 1, _, (y, path) => pathEnd n y path

private theorem pathProbability_nonneg (cycles : List (Cycle X)) (x : X)
    (path : Path X cycles.length) : 0 ≤ pathProbability cycles x path := by
  induction cycles generalizing x with
  | nil => simp [pathProbability]
  | cons cycle cycles ih =>
    obtain ⟨y, path⟩ := path
    exact mul_nonneg (cycle.stochastic.1 _ _) (ih y path)

private def cycleProduct (t : ℝ) (cycles : List (Cycle X)) : Matrix X X ℝ :=
  (cycles.map (fun cycle => cycle.tilt t)).prod

private theorem pathSum_eq_mulVec (t : ℝ) (cycles : List (Cycle X))
    (x : X) (f : X → ℝ) :
    (∑ p : Path X cycles.length,
      pathProbability cycles x p * Real.exp (t * pathWork cycles x p) *
        f (pathEnd cycles.length x p)) = (cycleProduct t cycles *ᵥ f) x := by
  induction cycles generalizing x with
  | nil =>
    change (∑ _p : PUnit, (1 : ℝ) * Real.exp (t * 0) * f x) = (1 *ᵥ f) x
    simp
  | cons cycle cycles ih =>
    change (∑ p : X × Path X cycles.length,
      (cycle.kernel x p.1 * pathProbability cycles p.1 p.2) *
        Real.exp (t * (cycle.work x p.1 + pathWork cycles p.1 p.2)) *
        f (pathEnd cycles.length p.1 p.2)) =
      ((cycle.tilt t * cycleProduct t cycles) *ᵥ f) x
    rw [Fintype.sum_prod_type, ← Matrix.mulVec_mulVec]
    apply Finset.sum_congr rfl
    intro y _
    change _ = cycle.tilt t x y * (cycleProduct t cycles *ᵥ f) y
    rw [← ih y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_add, Real.exp_add]
    unfold Cycle.tilt
    ring

private theorem initialPathSum_eq (t : ℝ) (cycles : List (Cycle X))
    {I : Type*} [Fintype I] (start : I → X) (μ : I → ℝ) :
    (∑ p : I × Path X cycles.length,
      (μ p.1 * pathProbability cycles (start p.1) p.2) *
        Real.exp (t * pathWork cycles (start p.1) p.2)) =
      ∑ i, μ i * (cycleProduct t cycles *ᵥ (1 : X → ℝ)) (start i) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pathSum_eq_mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [mul_assoc]

private theorem cycleProduct_zero_stochastic (cycles : List (Cycle X)) :
    cycleProduct 0 cycles ∈ Matrix.rowStochastic ℝ X := by
  induction cycles with
  | nil => exact (Matrix.rowStochastic ℝ X).one_mem
  | cons cycle cycles ih =>
    change cycle.tilt 0 * cycleProduct 0 cycles ∈ Matrix.rowStochastic ℝ X
    apply (Matrix.rowStochastic ℝ X).mul_mem _ ih
    have h : cycle.tilt 0 = cycle.kernel := by ext; simp [Cycle.tilt]
    rw [h]
    exact cycle.stochastic

end PhysicalPaths

section Tape

variable [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]

/-- The deterministic zero-work switch exposes the next input block and retains all memory. -/
private def loadBlock (b : B) : Cycle (B × R) where
  kernel x y := if y = (b, x.2) then 1 else 0
  energy _ := 0
  stochastic := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun x y => by split <;> norm_num, fun x => by simp⟩

/-- The cycles in physical order. A load step has a single possible successor. -/
def tapeCycles (stages : List (Cycle (B × R))) : List B → List (Cycle (B × R))
  | [] => []
  | b :: tape => loadBlock b :: stages ++ tapeCycles stages tape

/-- The transfer matrix on retained memories for an ordered list of tape blocks. -/
def tapeTransfer (t : ℝ) (stages : List (Cycle (B × R))) (tape : List B) :
    Matrix R R ℝ :=
  (tape.map (blockRestriction (cycleProduct t stages))).prod

private theorem tapeCycles_mulVec (t : ℝ) (stages : List (Cycle (B × R)))
    (tape : List B) (f : R → ℝ) (x : B × R) :
    (cycleProduct t (tapeCycles stages tape) *ᵥ (fun z => f z.2)) x =
      (tapeTransfer t stages tape *ᵥ f) x.2 := by
  induction tape generalizing x with
  | nil => simp [tapeCycles, cycleProduct, tapeTransfer]
  | cons b tape ih =>
    change (((loadBlock (R := R) b).tilt t * cycleProduct t (stages ++ tapeCycles stages tape)) *ᵥ
      (fun z => f z.2)) x =
      ((blockRestriction (cycleProduct t stages) b * tapeTransfer t stages tape) *ᵥ f) x.2
    have happend : cycleProduct t (stages ++ tapeCycles stages tape) =
        cycleProduct t stages * cycleProduct t (tapeCycles stages tape) := by
      simp [cycleProduct, List.prod_append]
    rw [happend, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hload (g : B × R → ℝ) : ((loadBlock (R := R) b).tilt t *ᵥ g) x = g (b, x.2) := by
      simp [Matrix.mulVec, dotProduct, Cycle.tilt, Cycle.work, loadBlock, ite_mul]
    rw [hload]
    simp only [Matrix.mulVec, dotProduct] at ih ⊢
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro v _
    rw [blockRestriction, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih (c, v)]

/-- The path law includes an arbitrary joint law on the retained memories. -/
def tapePathProbability (stages : List (Cycle (B × R))) (tape : List B)
    (initialBlock : B) (μ : R → ℝ) (p : R × Path (B × R) (tapeCycles stages tape).length) :
    ℝ := μ p.1 * pathProbability (tapeCycles stages tape) (initialBlock, p.1) p.2

/-- Physical dimensionless work for the chosen tape and joint initial memory path. -/
def tapePathWork (stages : List (Cycle (B × R))) (tape : List B) (initialBlock : B)
    (p : R × Path (B × R) (tapeCycles stages tape).length) : ℝ :=
  pathWork (tapeCycles stages tape) (initialBlock, p.1) p.2

/-- The segment-first finite path sum contracts to a product over input blocks. -/
theorem physical_pathSum (t : ℝ) (stages : List (Cycle (B × R))) (tape : List B)
    (initialBlock : B) (μ : R → ℝ) :
    (∑ p, tapePathProbability stages tape initialBlock μ p *
      Real.exp (t * tapePathWork stages tape initialBlock p)) =
      μ ⬝ᵥ (tapeTransfer t stages tape *ᵥ (1 : R → ℝ)) := by
  simp only [tapePathProbability, tapePathWork]
  rw [initialPathSum_eq t (tapeCycles stages tape) (fun u => (initialBlock, u)) μ]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun u _ => congrArg (μ u * ·)
    (tapeCycles_mulVec t stages tape (1 : R → ℝ) (initialBlock, u))

/-- The physical path probabilities sum to the mass of the initial memory law. -/
theorem tapePathProbability_sum (stages : List (Cycle (B × R))) (tape : List B)
    (initialBlock : B) (μ : R → ℝ) :
    (∑ p, tapePathProbability stages tape initialBlock μ p) = ∑ u, μ u := by
  have h := initialPathSum_eq 0 (tapeCycles stages tape) (fun u => (initialBlock, u)) μ
  rw [Matrix.one_vecMul_of_mem_rowStochastic
    (cycleProduct_zero_stochastic (tapeCycles stages tape))] at h
  simpa [tapePathProbability] using h

end Tape

section FixedEngine

variable [Fintype X] [DecidableEq X]

/-- An endpoint ratchet with Gibbs detailed balance and a positive diagonal floor. -/
structure Ratchet (X : Type*) [Fintype X] [DecidableEq X] extends Cycle X where
  balance : ∀ x y,
    kernel x y * Real.exp (-energy x) = kernel y x * Real.exp (-energy y)
  floor : ℝ
  floor_pos : 0 < floor
  floor_le_diagonal : ∀ x, floor ≤ kernel x x

private theorem Ratchet.tilt_one (stage : Ratchet X) :
    stage.toCycle.tilt 1 = stage.kernelᵀ := by
  ext x y
  change stage.kernel x y * Real.exp (1 * (stage.energy y - stage.energy x)) =
    stage.kernel y x
  rw [one_mul, show stage.energy y - stage.energy x = -stage.energy x + stage.energy y by ring,
    Real.exp_add, ← mul_assoc, stage.balance, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- The product of the per-stage diagonal floors. -/
def cascadeFloor (stages : List (Ratchet X)) : ℝ := (stages.map Ratchet.floor).prod

private theorem cascadeFloor_pos (stages : List (Ratchet X)) : 0 < cascadeFloor stages := by
  induction stages with
  | nil => exact zero_lt_one
  | cons stage stages ih => exact mul_pos stage.floor_pos ih

private theorem cascade_stochastic_diagonal (stages : List (Ratchet X)) :
    let K := cycleProduct 1 (stages.map Ratchet.toCycle)
    K ∈ Matrix.colStochastic ℝ X ∧ ∀ x, cascadeFloor stages ≤ K x x := by
  induction stages with
  | nil =>
    exact ⟨(Matrix.colStochastic ℝ X).one_mem, fun x => by
      change (1 : ℝ) ≤ (1 : Matrix X X ℝ) x x
      simp⟩
  | cons stage stages ih =>
    let T := stage.toCycle.tilt 1
    let K := cycleProduct 1 (stages.map Ratchet.toCycle)
    change T * K ∈ Matrix.colStochastic ℝ X ∧
      ∀ x, stage.floor * cascadeFloor stages ≤ (T * K) x x
    have hT : T ∈ Matrix.colStochastic ℝ X := by
      change stage.toCycle.tilt 1 ∈ _
      rw [stage.tilt_one, Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic]
      exact stage.stochastic
    refine ⟨(Matrix.colStochastic ℝ X).mul_mem hT ih.1, fun x => ?_⟩
    have hdiag : stage.floor ≤ T x x := by
      simpa [T, stage.tilt_one] using stage.floor_le_diagonal x
    calc
      _ ≤ T x x * K x x :=
        mul_le_mul hdiag (ih.2 x) (cascadeFloor_pos stages).le (hT.1 _ _)
      _ ≤ (T * K) x x := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun y => T x y * K y x)
          (fun y _ => mul_nonneg (hT.1 x y) (ih.1.1 y x))
          (Finset.mem_univ x)

variable [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]

private theorem transfer_nonneg_colSum [Nonempty R] (K : Matrix (B × R) (B × R) ℝ)
    (hK : K ∈ Matrix.colStochastic ℝ (B × R)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hdiag : ∀ z, δ ≤ K z z) (tape : List B) :
    let bound := (Fintype.card B : ℝ) - ((Fintype.card B : ℝ) - 1) * δ
    let T := (tape.map (blockRestriction K)).prod
    (∀ u v, 0 ≤ T u v) ∧ ∀ v, (∑ u, T u v) ≤ bound ^ tape.length := by
  induction tape with
  | nil =>
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · change 0 ≤ (1 : Matrix R R ℝ) u v
      rw [Matrix.one_apply]
      split <;> norm_num
    · change (∑ u, (1 : Matrix R R ℝ) u v) ≤ _ ^ (0 : ℕ)
      simp [Matrix.one_apply]
  | cons b tape ih =>
    let bound := (Fintype.card B : ℝ) - ((Fintype.card B : ℝ) - 1) * δ
    let A := blockRestriction K b
    let T := (tape.map (blockRestriction K)).prod
    change (∀ u v, 0 ≤ (A * T) u v) ∧
      ∀ v, (∑ u, (A * T) u v) ≤ bound ^ (tape.length + 1)
    have hA (u v : R) : 0 ≤ A u v := Finset.sum_nonneg fun c _ => hK.1 _ _
    have hcolumns : letI := Classical.decEq R; K ∈ Matrix.colStochastic ℝ (B × R) := by
      have h := Matrix.mem_colStochastic_iff_sum.mp hK
      let _ := Classical.decEq R
      exact Matrix.mem_colStochastic_iff_sum.mpr h
    have hcol (v : R) : (∑ u, A u v) ≤ bound :=
      blockRestriction_colSum_le hcolumns hδ hdiag b v
    have hbound : 0 ≤ bound :=
      (Finset.sum_nonneg fun u _ => hA u (Classical.choice ‹Nonempty R›)).trans (hcol _)
    refine ⟨fun u v => Finset.sum_nonneg fun j _ => mul_nonneg (hA u j) (ih.1 j v),
      fun v => ?_⟩
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    calc
      _ ≤ ∑ j, bound * T j v :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (ih.1 j v)
      _ = bound * ∑ j, T j v := (Finset.mul_sum ..).symm
      _ ≤ bound * bound ^ tape.length := mul_le_mul_of_nonneg_left (ih.2 v) hbound
      _ = _ := by rw [pow_succ']

/-- The dimensionless mean work of the normalized physical finite path law. -/
def meanWork (stages : List (Cycle (B × R))) (tape : List B) (initialBlock : B)
    (μ : R → ℝ) : ℝ :=
  ∑ p, tapePathProbability stages tape initialBlock μ p *
    tapePathWork stages tape initialBlock p

/-- Every deterministic block sequence obeys the same strict fixed-engine work bound. -/
theorem meanWork_le [Nonempty R] (stages : List (Ratchet (B × R))) (tape : List B)
    (initialBlock : B) (μ : R → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1)
    (hB : 1 < Fintype.card B) :
    let bound := (Fintype.card B : ℝ) - ((Fintype.card B : ℝ) - 1) * cascadeFloor stages
    1 ≤ bound ∧ bound < (Fintype.card B : ℝ) ∧
      meanWork (stages.map Ratchet.toCycle) tape initialBlock μ ≤
        Real.log (Fintype.card R : ℝ) + (tape.length : ℝ) * Real.log bound := by
  let δ := cascadeFloor stages
  let M : ℝ := Fintype.card B
  let bound := M - (M - 1) * δ
  let cycles := stages.map Ratchet.toCycle
  let K := cycleProduct 1 cycles
  have hK := cascade_stochastic_diagonal stages
  have hδ : 0 < δ := cascadeFloor_pos stages
  have hδone : δ ≤ 1 :=
    (hK.2 (initialBlock, Classical.choice ‹Nonempty R›)).trans
      (Matrix.le_one_of_mem_colStochastic hK.1)
  have hM : 1 < M := by
    change (1 : ℝ) < (Fintype.card B : ℝ)
    exact_mod_cast hB
  have hbound : 1 ≤ bound := by
    change 1 ≤ M - (M - 1) * δ
    nlinarith [mul_nonneg (sub_nonneg.mpr hM.le) (sub_nonneg.mpr hδone)]
  refine ⟨hbound, sub_lt_self _ (mul_pos (sub_pos.mpr hM) hδ), ?_⟩
  let T := tapeTransfer 1 cycles tape
  have hT := transfer_nonneg_colSum K hK.1 δ hδ.le hK.2 tape
  have hμle (u : R) : μ u ≤ 1 := by
    rw [← hμsum]
    exact Finset.single_le_sum (fun v _ => hμ v) (Finset.mem_univ u)
  have hmoment :
      (∑ p, tapePathProbability cycles tape initialBlock μ p *
        Real.exp (tapePathWork cycles tape initialBlock p)) ≤
        (Fintype.card R : ℝ) * bound ^ tape.length := by
    rw [show (∑ p, tapePathProbability cycles tape initialBlock μ p *
        Real.exp (tapePathWork cycles tape initialBlock p)) =
        μ ⬝ᵥ (T *ᵥ (1 : R → ℝ)) by
          simpa only [one_mul, T] using (physical_pathSum 1 cycles tape initialBlock μ)]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one]
    calc
      _ ≤ ∑ u, ∑ v, T u v := Finset.sum_le_sum fun u _ =>
        mul_le_of_le_one_left (Finset.sum_nonneg fun v _ => hT.1 u v) (hμle u)
      _ = ∑ v, ∑ u, T u v := Finset.sum_comm
      _ ≤ ∑ _v : R, bound ^ tape.length := Finset.sum_le_sum fun v _ => hT.2 v
      _ = _ := by simp [nsmul_eq_mul]
  have hJensen := ConvexOn.map_sum_le convexOn_exp
    (t := Finset.univ) (w := tapePathProbability cycles tape initialBlock μ)
    (p := tapePathWork cycles tape initialBlock)
    (fun p _ => mul_nonneg (hμ p.1) (pathProbability_nonneg _ _ _))
    (by rw [tapePathProbability_sum, hμsum])
    (fun _ _ => Set.mem_univ _)
  have hcard : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast (Fintype.card_pos (α := R))
  change meanWork cycles tape initialBlock μ ≤ _ + (tape.length : ℝ) * Real.log bound
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_log hcard, Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le hbound)]
  simp only [smul_eq_mul] at hJensen
  exact hJensen.trans hmoment

end FixedEngine

section HalfTime

variable [Fintype X] [DecidableEq X]

private theorem square_balance (Q : Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) (x z : X) :
    (Q.kernel * Q.kernel) x z * Real.exp (-Q.energy x) =
      (Q.kernel * Q.kernel) z x * Real.exp (-Q.energy z) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (Q.kernel x y * Real.exp (-Q.energy x)) * Q.kernel y z := by ring
    _ = Q.kernel y x * (Q.kernel y z * Real.exp (-Q.energy y)) := by
      rw [hQ x y]
      ring
    _ = _ := by rw [hQ y z]; ring

private def gibbsWeight (Q : Cycle X) (x : X) : ℝ :=
  Real.exp (-Q.energy x) / ∑ y, Real.exp (-Q.energy y)

variable [Nonempty X]

private theorem gibbsWeight_pos (Q : Cycle X) (x : X) : 0 < gibbsWeight Q x :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

omit [Nonempty X] in
private theorem gibbsWeight_le_square_diagonal (Q : Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) (x : X) :
    gibbsWeight Q x ≤ (Q.kernel * Q.kernel) x x := by
  let g (y : X) := Real.exp (-Q.energy y)
  have hg (y : X) : 0 < g y := Real.exp_pos _
  have hCS := Finset.sq_sum_div_le_sum_sq_div Finset.univ (Q.kernel x)
    (fun y _ => hg y)
  rw [Matrix.sum_row_of_mem_rowStochastic Q.stochastic, one_pow] at hCS
  have hterm (y : X) : Q.kernel x y * Q.kernel y x =
      g x * (Q.kernel x y ^ 2 / g y) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (hg y).ne').2
    calc
      _ = Q.kernel x y * (Q.kernel y x * g y) := by ring
      _ = _ := by
        change Q.kernel x y * (Q.kernel y x * Real.exp (-Q.energy y)) = _
        rw [← hQ x y]
        change Q.kernel x y * (Q.kernel x y * g x) = _
        ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.mul_sum]
  change g x / (∑ y, g y) ≤ _
  rw [← mul_one_div (g x) (∑ y, g y)]
  exact mul_le_mul_of_nonneg_left hCS (hg x).le

/-- Squaring the reversible half-time kernel gives a full-time endpoint ratchet with the
minimum normalized Gibbs probability as its uniform diagonal floor. -/
def Ratchet.ofHalfTime (Q : Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) : Ratchet X := by
  let masses := Finset.univ.image (gibbsWeight Q)
  have hmasses : masses.Nonempty := Finset.univ_nonempty.image _
  refine
    { kernel := Q.kernel * Q.kernel
      energy := Q.energy
      stochastic := (Matrix.rowStochastic ℝ X).mul_mem Q.stochastic Q.stochastic
      balance := square_balance Q hQ
      floor := masses.min' hmasses
      floor_pos := ?_
      floor_le_diagonal := ?_ }
  · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.min'_mem masses hmasses)
    rw [← hx]
    exact gibbsWeight_pos Q x
  · intro x
    exact (Finset.min'_le masses _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))).trans
      (gibbsWeight_le_square_diagonal Q hQ x)

end HalfTime

section ActiveMemory

variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
variable [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Lift a ratchet on the active coordinates by fixing the inactive memory coordinates. -/
def Ratchet.lift (stage : Ratchet X) (split : (B × R) ≃ X × Y) : Ratchet (B × R) where
  kernel x y := if (split x).2 = (split y).2 then stage.kernel (split x).1 (split y).1 else 0
  energy x := stage.energy (split x).1
  stochastic := by
    apply Matrix.mem_rowStochastic_iff_sum.mpr
    constructor
    · intro x y
      split
      · exact stage.stochastic.1 _ _
      · exact le_rfl
    · intro x
      let f (v : X × Y) := if (split x).2 = v.2 then stage.kernel (split x).1 v.1 else 0
      change (∑ y : B × R, f (split y)) = 1
      rw [split.sum_comp f, Fintype.sum_prod_type]
      simpa [f, eq_comm] using Matrix.sum_row_of_mem_rowStochastic stage.stochastic (split x).1
  balance := by
    intro x y
    by_cases h : (split x).2 = (split y).2
    · simpa [h] using stage.balance (split x).1 (split y).1
    · simp [h, Ne.symm h]
  floor := stage.floor
  floor_pos := stage.floor_pos
  floor_le_diagonal x := by simpa using stage.floor_le_diagonal (split x).1

end ActiveMemory

section LocalStages

variable [Fintype B] [DecidableEq B] {L : ℕ} (S : Fin L → Type*)
variable [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)]

private def liftStages (stages : (r : Fin L) → Ratchet (B × S r)) :
    List (Ratchet (B × ((r : Fin L) → S r))) :=
  (List.finRange L).map fun r =>
    (stages r).lift
      ((Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt r S)).trans
        (Equiv.prodAssoc B (S r) ((j : { j // j ≠ r }) → S j)).symm)

end LocalStages

section Generator

open scoped Matrix.Norms.Operator

variable [Fintype X] [DecidableEq X]

/-- A finite continuous-time generator at fixed dimensionless energies. -/
structure Generator (X : Type*) [Fintype X] [DecidableEq X] where
  rates : Matrix X X ℝ
  energy : X → ℝ
  offDiagonal_nonneg : ∀ x y, x ≠ y → 0 ≤ rates x y
  rowSum_zero : ∀ x, ∑ y, rates x y = 0
  balance : ∀ x y,
    rates x y * Real.exp (-energy x) = rates y x * Real.exp (-energy y)

private theorem exp_hasSum_entry (A : Matrix X X ℝ) (x y : X) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (A ^ n) x y) (NormedSpace.exp A x y) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hc : Continuous (Matrix.entryAddMonoidHom ℝ x y) :=
    continuous_id.matrix_elem x y
  have he := h.map (Matrix.entryAddMonoidHom ℝ x y) hc
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) x y)
    (NormedSpace.exp A x y) at he
  exact he

private theorem exp_entry_nonneg (A : Matrix X X ℝ) (hA : ∀ x y, 0 ≤ A x y) (x y : X) :
    0 ≤ NormedSpace.exp A x y := by
  have hpow (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  rw [← (exp_hasSum_entry A x y).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (hpow n x y)

private theorem Generator.exp_nonneg (G : Generator X) (t : ℝ) (ht : 0 ≤ t) (x y : X) :
    0 ≤ NormedSpace.exp (t • G.rates) x y := by
  let c : ℝ := ∑ z, |t * G.rates z z|
  let H : Matrix X X ℝ := t • G.rates + algebraMap ℝ (Matrix X X ℝ) c
  have hH (i j : X) : 0 ≤ H i j := by
    change 0 ≤ (t • G.rates + algebraMap ℝ (Matrix X X ℝ) c) i j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, smul_eq_mul, mul_one]
      have h := Finset.single_le_sum (f := fun z : X => |t * G.rates z z|)
        (fun z _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (t * G.rates i i)]
    · simpa [hij, smul_eq_mul] using mul_nonneg ht (G.offDiagonal_nonneg i j hij)
  have he := exp_entry_nonneg H hH x y
  have hshift :
      NormedSpace.exp H = Real.exp c • NormedSpace.exp (t • G.rates) := by
    change NormedSpace.exp (t • G.rates + algebraMap ℝ (Matrix X X ℝ) c) = _
    have hmap (r : ℝ) :
        algebraMap ℝ (Matrix X X ℝ) r = Matrix.diagonal (fun _ : X => r) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    calc
      _ = NormedSpace.exp (t • G.rates) * NormedSpace.exp (algebraMap ℝ (Matrix X X ℝ) c) :=
        Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_left c (t • G.rates)).symm
      _ = NormedSpace.exp (t • G.rates) * algebraMap ℝ (Matrix X X ℝ) (Real.exp c) := by
        rw [hmap c, Matrix.exp_diagonal, hmap (Real.exp c), Real.exp_eq_exp_ℝ]
        congr 2
        funext i
        exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : X => ℝ) i)
          (continuous_apply i) (fun _ : X => c)
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
  rw [hshift, Matrix.smul_apply, smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he (Real.exp_pos c)

private theorem Generator.exp_rowSum (G : Generator X) (t : ℝ) (x : X) :
    (∑ y, NormedSpace.exp (t • G.rates) x y) = 1 := by
  let A : Matrix X X ℝ := t • G.rates
  have hA : A *ᵥ (1 : X → ℝ) = 0 := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Matrix.smul_apply, ← Finset.mul_sum, G.rowSum_zero]
  have hpow (n : ℕ) : A ^ (n + 1) *ᵥ (1 : X → ℝ) = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  change (∑ y, NormedSpace.exp A x y) = 1
  simp_rw [← (exp_hasSum_entry A x _).tsum_eq]
  rw [← Summable.tsum_finsetSum (fun y _ => (exp_hasSum_entry A x y).summable)]
  rw [tsum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [← Finset.mul_sum]
    have h := congrFun (hpow n) x
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
    rw [h, mul_zero]

private theorem balance_pow (A : Matrix X X ℝ) (g : X → ℝ)
    (hA : ∀ x y, A x y * g x = A y x * g y) (n : ℕ) (x y : X) :
    (A ^ n) x y * g x = (A ^ n) y x * g y := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      rfl
    · simp [h, Ne.symm h]
  | succ n ih =>
    conv_lhs => rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    conv_rhs => rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    calc
      _ = (A x z * g x) * (A ^ n) z y := by ring
      _ = A z x * ((A ^ n) z y * g z) := by rw [hA]; ring
      _ = _ := by rw [ih]; ring

private theorem Generator.exp_balance (G : Generator X) (t : ℝ) (x y : X) :
    NormedSpace.exp (t • G.rates) x y * Real.exp (-G.energy x) =
      NormedSpace.exp (t • G.rates) y x * Real.exp (-G.energy y) := by
  let A : Matrix X X ℝ := t • G.rates
  let g (i : X) := Real.exp (-G.energy i)
  have hA (i j : X) : A i j * g i = A j i * g j := by
    simp only [A, g, Matrix.smul_apply, smul_eq_mul, mul_assoc, G.balance i j]
  change NormedSpace.exp A x y * g x = NormedSpace.exp A y x * g y
  have hy := (exp_hasSum_entry A y x).mul_right (g y)
  have hterm :
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) y x * g y) =
        (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) x y * g x) := by
    funext n
    rw [mul_assoc, mul_assoc, balance_pow A g hA n x y]
  rw [hterm] at hy
  exact ((exp_hasSum_entry A x y).mul_right (g x)).unique hy

/-- The matrix exponential at a nonnegative interaction time defines a physical cycle. -/
def Generator.cycle (G : Generator X) (t : ℝ) (ht : 0 ≤ t) : Cycle X where
  kernel := NormedSpace.exp (t • G.rates)
  energy := G.energy
  stochastic := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨G.exp_nonneg t ht, G.exp_rowSum t⟩

variable [Nonempty X]

omit [Nonempty X] in
private theorem exp_half_mul_exp_half (G : Generator X) (t : ℝ) :
    NormedSpace.exp ((t / 2) • G.rates) * NormedSpace.exp ((t / 2) • G.rates) =
      NormedSpace.exp (t • G.rates) := by
  let A : Matrix X X ℝ := (t / 2) • G.rates
  change NormedSpace.exp A * NormedSpace.exp A = _
  rw [← Matrix.exp_add_of_commute A A (Commute.refl A)]
  congr 1
  simp [A, ← add_smul, show t / 2 + t / 2 = t by ring]

/-- The finite-time ratchet has the source endpoint and the minimum Gibbs diagonal floor. -/
def Generator.ratchet (G : Generator X) (t : ℝ) (ht : 0 ≤ t) : Ratchet X := by
  let square := Ratchet.ofHalfTime (G.cycle (t / 2) (by positivity)) (G.exp_balance (t / 2))
  have hk : square.kernel = NormedSpace.exp (t • G.rates) := exp_half_mul_exp_half G t
  exact
    { kernel := NormedSpace.exp (t • G.rates)
      energy := G.energy
      stochastic := (G.cycle t ht).stochastic
      balance := G.exp_balance t
      floor := square.floor
      floor_pos := square.floor_pos
      floor_le_diagonal := fun x => by rw [← hk]; exact square.floor_le_diagonal x }

end Generator

section WorkRate

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {m : ℕ} [Nonempty R] [Fintype R] [DecidableEq R]

/-- The ceiling for the work per symbol is uniform over input prefixes of the fixed engine. -/
private theorem workRate_eventually_le (hm : 0 < m) (hA : 1 < Fintype.card A)
    (stages : List (Ratchet ((Fin m → A) × R))) (a : A)
    (μ : R → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1) :
    ∃ ceiling : ℝ, ceiling < Real.log (Fintype.card A : ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ tape : List (Fin m → A), J₀ ≤ tape.length →
        meanWork (stages.map Ratchet.toCycle) tape (fun _ => a) μ /
          ((m : ℝ) * (tape.length : ℝ)) ≤ ceiling + ε := by
  let M : ℝ := Fintype.card (Fin m → A)
  let bound := M - (M - 1) * cascadeFloor stages
  have hcard : Fintype.card (Fin m → A) = Fintype.card A ^ m := by
    simp
  have hB : 1 < Fintype.card (Fin m → A) := by
    rw [hcard]
    exact one_lt_pow₀ hA hm.ne'
  have hM : M = (Fintype.card A : ℝ) ^ m := by
    simp [M, hcard]
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hb (tape : List (Fin m → A)) :=
    meanWork_le stages tape (fun _ => a) μ hμ hμsum hB
  have hbound : 0 < bound := zero_lt_one.trans_le (hb []).1
  refine ⟨Real.log bound / m, ?_, ?_⟩
  · apply (div_lt_iff₀ hmreal).2
    have hlog := Real.log_lt_log hbound (hb []).2.1
    change Real.log bound < Real.log M at hlog
    rwa [hM, Real.log_pow, mul_comm (m : ℝ)] at hlog
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (Fintype.card R : ℝ) / (ε * m))
    refine ⟨N + 1, fun tape hlen => ?_⟩
    have hNJ : (N : ℝ) ≤ (tape.length : ℝ) := by
      exact_mod_cast (Nat.le_succ N).trans hlen
    have hJ : (0 : ℝ) < tape.length := by
      exact_mod_cast (Nat.zero_lt_succ N).trans_le hlen
    have hsmall := (div_lt_iff₀ (mul_pos hε hmreal)).1 (hN.trans_le hNJ)
    apply (div_le_iff₀ (mul_pos hmreal hJ)).2
    calc
      _ ≤ Real.log (Fintype.card R : ℝ) + (tape.length : ℝ) * Real.log bound :=
        (hb tape).2.2
      _ ≤ (Real.log bound / (m : ℝ) + ε) * ((m : ℝ) * (tape.length : ℝ)) := by
        rw [add_mul, ← mul_assoc (Real.log bound / (m : ℝ)), div_mul_cancel₀ _ hmreal.ne']
        nlinarith only [hsmall]

/-- The ordered Merhav cascade has a separate finite continuous-time generator on each
block and active memory. Every other memory is retained in a cycle. -/
def finiteTimeStages [Nonempty A] {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r) :
    List (Ratchet ((Fin m → A) × ((r : Fin L) → S r))) :=
  liftStages S fun r => (G r).ratchet (τ r) (hτ r)

/-- The physical finite-time engine has an eventual work-rate ceiling strictly below the
log alphabet size, uniformly in the input prefix. -/
private theorem finiteTime_workRate_eventually_le (hm : 0 < m) (hA : 1 < Fintype.card A)
    (a : A) {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    (μ : ((r : Fin L) → S r) → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1) :
    let stages := @finiteTimeStages A _ _ m ⟨a⟩ L S _ _ _ G τ hτ
    ∃ ceiling : ℝ, ceiling < Real.log (Fintype.card A : ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ tape : List (Fin m → A), J₀ ≤ tape.length →
        meanWork (stages.map Ratchet.toCycle) tape (fun _ => a) μ /
          ((m : ℝ) * (tape.length : ℝ)) ≤ ceiling + ε := by
  let _ : Nonempty A := ⟨a⟩
  exact workRate_eventually_le hm hA (finiteTimeStages S G τ hτ) a μ hμ hμsum

/-- The first J aligned blocks of a deterministic one-sided tape. -/
def alignedBlocks (tape : ℕ → A) (m J : ℕ) : List (Fin m → A) :=
  List.ofFn fun i : Fin J => fun j : Fin m => tape (m * i.val + j.val)

/-- Even on an arbitrary deterministic tape, the fixed finite-time engine's limsup of
mean extracted work per symbol is strictly below the log alphabet size. -/
theorem finiteTime_workRate_limsup_lt (hm : 0 < m) (hA : 1 < Fintype.card A)
    (a : A) {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    (μ : ((r : Fin L) → S r) → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1)
    (tape : ℕ → A) :
    let stages := @finiteTimeStages A _ _ m ⟨a⟩ L S _ _ _ G τ hτ
    Filter.limsup (fun J : ℕ =>
      ((meanWork (stages.map Ratchet.toCycle) (alignedBlocks tape m J) (fun _ => a) μ /
        ((m : ℝ) * (J : ℝ)) : ℝ) : EReal)) Filter.atTop <
      (Real.log (Fintype.card A : ℝ) : EReal) := by
  dsimp only
  obtain ⟨ceiling, hceiling, h⟩ :=
    finiteTime_workRate_eventually_le hm hA a S G τ hτ μ hμ hμsum
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe hceiling)
  apply (Filter.limsup_le_iff (f := Filter.atTop)).2
  intro y hy
  obtain ⟨z, hz, hzy⟩ := EReal.exists_between_coe_real hy
  obtain ⟨N, hN⟩ := h (z - ceiling) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz))
  filter_upwards [Filter.eventually_ge_atTop N] with J hJ
  refine lt_of_le_of_lt (EReal.coe_le_coe ?_) hzy
  have hlen : (alignedBlocks tape m J).length = J := by simp [alignedBlocks]
  simpa only [hlen, show ceiling + (z - ceiling) = z by ring] using
    hN (alignedBlocks tape m J) (hlen.symm ▸ hJ)

end WorkRate


section Reset

open scoped Matrix.Norms.Operator

variable [Fintype X] [Nonempty X]

private def resetProb (energy : X → ℝ) (x : X) : ℝ :=
  Real.exp (-energy x) / ∑ y, Real.exp (-energy y)

private theorem resetProb_pos (energy : X → ℝ) (x : X) : 0 < resetProb energy x :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun y _ => Real.exp_pos (-energy y)) Finset.univ_nonempty)

private theorem resetProb_sum (energy : X → ℝ) : ∑ x, resetProb energy x = 1 := by
  unfold resetProb
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun y _ => Real.exp_pos (-energy y)) Finset.univ_nonempty).ne'

private def resetMatrix (energy : X → ℝ) : Matrix X X ℝ :=
  fun _ y => resetProb energy y

variable [DecidableEq X]

private def resetGenerator (energy : X → ℝ) : Generator X where
  energy := energy
  rates := resetMatrix energy - 1
  offDiagonal_nonneg x y hxy := by
    simpa [Matrix.sub_apply, Matrix.one_apply, hxy, resetMatrix] using
      (resetProb_pos energy y).le
  rowSum_zero x := by
    change (∑ y : X, (resetProb energy y - (1 : Matrix X X ℝ) x y)) = 0
    simp [Finset.sum_sub_distrib, resetProb_sum, Matrix.one_apply]
  balance x y := by
    by_cases h : x = y
    · subst y
      rfl
    · simp only [Matrix.sub_apply, Matrix.one_apply, ite_eq_right h, ite_eq_right (Ne.symm h),
        sub_zero, resetMatrix, resetProb]
      ring

omit [Nonempty X] in
private theorem exp_smul_idempotent_real (Q : Matrix X X ℝ) (hQ : IsIdempotentElem Q)
    (t : ℝ) : NormedSpace.exp (t • Q) = 1 + (Real.exp t - 1) • Q := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) t
  have hs' : Summable (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) * t ^ (k + 1)) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).mpr hs
  have ht : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * t ^ (k + 1)) = Real.exp t - 1 := by
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum ℝ) t, hs.tsum_eq_zero_add]
    simp [smul_eq_mul]
  ext x y
  have hseries := exp_hasSum_entry (t • Q) x y
  have hcoeff (k : ℕ) :
      (((k + 1).factorial : ℝ)⁻¹) * ((t • Q) ^ (k + 1)) x y =
        (((k + 1).factorial : ℝ)⁻¹ * t ^ (k + 1)) * Q x y := by
    rw [smul_pow, hQ.pow_succ_eq, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← hseries.tsum_eq, hseries.summable.tsum_eq_zero_add]
  simp_rw [hcoeff]
  rw [hs'.tsum_mul_right, ht]
  simp

private theorem resetKernel (energy : X → ℝ) (t : ℝ) :
    NormedSpace.exp (t • (resetGenerator energy).rates) =
      Real.exp (-t) • (1 : Matrix X X ℝ) + (1 - Real.exp (-t)) • resetMatrix energy := by
  let P := resetMatrix energy
  have hP : IsIdempotentElem P := by
    ext x y
    change (∑ z, resetProb energy z * resetProb energy y) = resetProb energy y
    rw [← Finset.sum_mul, resetProb_sum, one_mul]
  have hsmul : t • (resetGenerator energy).rates = (-t) • (1 - P) := by
    change t • (P - 1) = _
    module
  rw [hsmul, exp_smul_idempotent_real _ hP.one_sub]
  module

end Reset

section OneStage

variable [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

private def pathMean [Fintype X] [DecidableEq X] (cycles : List (Cycle X)) (x : X) : ℝ :=
  ∑ p : Path X cycles.length, pathProbability cycles x p * pathWork cycles x p

private theorem pathMean_cons [Fintype X] [DecidableEq X] (cycle : Cycle X)
    (cycles : List (Cycle X)) (x : X) :
    pathMean (cycle :: cycles) x =
      ∑ y, cycle.kernel x y * (cycle.work x y + pathMean cycles y) := by
  have hmass (y : X) : (∑ p, pathProbability cycles y p) = 1 := by
    have h := pathSum_eq_mulVec 0 cycles y (1 : X → ℝ)
    rw [Matrix.one_vecMul_of_mem_rowStochastic (cycleProduct_zero_stochastic cycles)] at h
    simpa using h
  change (∑ p : X × Path X cycles.length, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  simp only [pathProbability, pathWork]
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hmass, one_mul, pathMean]
  exact mul_add _ _ _

private theorem oneStage_pathMean [Subsingleton R] (cycle : Cycle (B × R))
    (b : B) (r : R) (J : ℕ) (x : B × R) :
    pathMean (tapeCycles [cycle] (List.replicate J b)) x =
      (J : ℝ) * (∑ y, cycle.kernel (b, r) y * cycle.work (b, r) y) := by
  induction J generalizing x with
  | zero => simp [tapeCycles, pathMean, pathWork]
  | succ J ih =>
    rw [List.replicate_succ, tapeCycles]
    change pathMean (loadBlock b :: cycle :: tapeCycles [cycle] (List.replicate J b)) x = _
    rw [pathMean_cons]
    simp only [loadBlock, Cycle.work, sub_self, zero_add, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show x.2 = r from Subsingleton.elim _ _, pathMean_cons]
    simp_rw [ih]
    conv_lhs =>
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Matrix.sum_row_of_mem_rowStochastic cycle.stochastic, one_mul]
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_comm _ _

private theorem oneStage_meanWork [Subsingleton R] (cycle : Cycle (B × R))
    (b initialBlock : B) (r : R) (μ : R → ℝ) (hμ : ∑ u, μ u = 1) (J : ℕ) :
    meanWork [cycle] (List.replicate J b) initialBlock μ =
      (J : ℝ) * (∑ y, cycle.kernel (b, r) y * cycle.work (b, r) y) := by
  unfold meanWork
  rw [Fintype.sum_prod_type]
  simp only [tapePathProbability, tapePathWork, mul_assoc, ← Finset.mul_sum]
  change (∑ u, μ u * pathMean (tapeCycles [cycle] (List.replicate J b)) (initialBlock, u)) = _
  simp_rw [oneStage_pathMean cycle b r J, ← Finset.sum_mul, hμ, one_mul]

end OneStage

section Capacity

universe u

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- A finite-time cascade with its joint initial memory law. -/
structure Engine (A : Type u) [Fintype A] [DecidableEq A] (m : ℕ) where
  stageCount : ℕ
  memory : Fin stageCount → Type u
  [memoryFintype : ∀ r, Fintype (memory r)]
  [memoryDecidableEq : ∀ r, DecidableEq (memory r)]
  [memoryNonempty : ∀ r, Nonempty (memory r)]
  generator : (r : Fin stageCount) → Generator ((Fin m → A) × memory r)
  time : Fin stageCount → ℝ
  time_nonneg : ∀ r, 0 ≤ time r
  initial : ((r : Fin stageCount) → memory r) → ℝ
  initial_nonneg : ∀ x, 0 ≤ initial x
  initial_sum : ∑ x, initial x = 1

attribute [instance] Engine.memoryFintype Engine.memoryDecidableEq Engine.memoryNonempty

/-- The class with block length m and product of memory sizes at most s. -/
def EngineClass (A : Type u) [Fintype A] [DecidableEq A] (m s : ℕ) :=
  {E : Engine A m // Fintype.card ((r : Fin E.stageCount) → E.memory r) ≤ s}

/-- Work in units of kT per input symbol on the first J whole blocks.
The initial block parameter is overwritten by the first load. -/
def Engine.workRate [Nonempty A] {m : ℕ} (E : Engine A m) (tape : ℕ → A) (J : ℕ) : ℝ :=
  meanWork ((finiteTimeStages E.memory E.generator E.time E.time_nonneg).map Ratchet.toCycle)
    (alignedBlocks tape m J) (fun _ => Classical.choice ‹Nonempty A›) E.initial /
    ((m : ℝ) * (J : ℝ))

/-- Definition 1 on aligned prefixes. The competitor may vary with J and the tape. -/
def classCapacity [Nonempty A] (tape : ℕ → A) (m s : ℕ) : EReal :=
  Filter.liminf (fun J : ℕ => ⨆ E : EngineClass A m s, (E.val.workRate tape J : EReal))
    Filter.atTop

/-- The outer supremum over positive block lengths and memory budgets. -/
def capacity [Nonempty A] (tape : ℕ → A) : EReal :=
  ⨆ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}), classCapacity tape m s

private theorem classCapacity_le [Nonempty A] {m s : ℕ} (hm : 0 < m)
    (hA : 1 < Fintype.card A) (tape : ℕ → A) :
    classCapacity tape m s ≤ (Real.log (Fintype.card A : ℝ) : EReal) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  obtain ⟨z, hz, hzy⟩ := EReal.exists_between_coe_real hy
  let ε := z - Real.log (Fintype.card A : ℝ)
  have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (s : ℝ) / (ε * m))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : Fintype.card (Fin m → A) = Fintype.card A ^ m := by simp
  have hB : 1 < Fintype.card (Fin m → A) := by
    rw [hcard]
    exact one_lt_pow₀ hA hm.ne'
  apply (Filter.liminf_le_of_frequently_le' ?_).trans hzy.le
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with J hJ
  apply iSup_le
  intro E
  apply EReal.coe_le_coe
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_succ N).trans_le hJ
  have hNJ : (N : ℝ) ≤ J := by exact_mod_cast (Nat.le_succ N).trans hJ
  have hs : Real.log (s : ℝ) ≤ ε * m * J :=
    by simpa only [mul_comm (ε * (m : ℝ))] using
      ((div_lt_iff₀ (mul_pos hε hm')).mp (hN.trans_le hNJ)).le
  let stages := finiteTimeStages E.val.memory E.val.generator E.val.time E.val.time_nonneg
  have hw := meanWork_le stages (alignedBlocks tape m J)
    (fun _ => Classical.choice ‹Nonempty A›) E.val.initial E.val.initial_nonneg E.val.initial_sum hB
  dsimp only at hw
  have hlog := Real.log_le_log (zero_lt_one.trans_le hw.1) hw.2.1.le
  have hlogB : Real.log (Fintype.card (Fin m → A) : ℝ) =
      m * Real.log (Fintype.card A : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow]
  rw [hlogB] at hlog
  have hmemo : Real.log (Fintype.card ((r : Fin E.val.stageCount) → E.val.memory r) : ℝ)
      ≤ Real.log s :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast E.property)
  unfold Engine.workRate
  apply (div_le_iff₀ (mul_pos hm' hJ')).2
  have hlen : (alignedBlocks tape m J).length = J := by simp [alignedBlocks]
  rw [hlen] at hw
  calc
    _ ≤ _ := hw.2.2
    _ ≤ Real.log s + J * (m * Real.log (Fintype.card A : ℝ)) :=
      add_le_add hmemo (mul_le_mul_of_nonneg_left hlog hJ'.le)
    _ ≤ _ := by dsimp [ε] at hs; nlinarith only [hs]

private theorem capacity_le [Nonempty A] (hA : 1 < Fintype.card A) (tape : ℕ → A) :
    capacity tape ≤ (Real.log (Fintype.card A : ℝ) : EReal) :=
  iSup_le fun m => iSup_le fun _ => classCapacity_le m.property hA tape

/-- The Section 9 existential for one finite alphabet. -/
def AttainsCapacity (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] : Prop :=
  ∃ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}) (E : EngineClass A m s),
    ∀ tape : ℕ → A,
      Filter.liminf (fun J : ℕ => (E.val.workRate tape J : EReal)) Filter.atTop = capacity tape

private theorem not_attainsCapacity_of_constant [Nonempty A] (hA : 1 < Fintype.card A)
    (a : A) (hcap : (Real.log (Fintype.card A : ℝ) : EReal) ≤ capacity (fun _ => a)) :
    ¬ AttainsCapacity A := by
  rintro ⟨m, s, E, hE⟩
  have hgap := finiteTime_workRate_limsup_lt m.property hA (Classical.choice ‹Nonempty A›)
    E.val.memory E.val.generator E.val.time E.val.time_nonneg
    E.val.initial E.val.initial_nonneg E.val.initial_sum (fun _ => a)
  have hliminf := Filter.liminf_le_limsup (f := Filter.atTop)
    (u := fun J : ℕ => (E.val.workRate (fun _ => a) J : EReal))
  exact (hliminf.trans_lt hgap).not_ge ((hE (fun _ => a)).symm ▸ hcap)

open scoped Matrix.Norms.Operator

private def resetEnergy {X : Type*} [DecidableEq X] (b : X) (height : ℝ) (x : X) : ℝ :=
  if x = b then 0 else height

private theorem sum_excluding_point {X : Type*} [Fintype X] [DecidableEq X] (b : X)
    (x y : ℝ) : (∑ a : X, if a = b then x else y) = x + ((Fintype.card X : ℝ) - 1) * y := by
  have hcard : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨b⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  have hsum : (∑ a ∈ (Finset.univ : Finset X).erase b, (if a = b then x else y)) =
      ∑ _a ∈ (Finset.univ : Finset X).erase b, y := by
    exact Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Nat.cast_sub (Nat.one_le_of_lt hcard)]
  simp [add_comm]

private theorem resetProb_at_point {X : Type*} [Fintype X] [DecidableEq X] (b : X)
    (height : ℝ) :
    resetProb (resetEnergy b height) b =
      1 / (1 + ((Fintype.card X : ℝ) - 1) * Real.exp (-height)) := by
  unfold resetProb
  have h (x : X) : Real.exp (-resetEnergy b height x) =
      if x = b then 1 else Real.exp (-height) := by
    by_cases hx : x = b <;> simp [resetEnergy, hx]
  simp only [h, eq_self, ite_true, sum_excluding_point]

private def resetEngine [Nonempty A] (m : ℕ) (b : Fin m → A) (height t : ℝ) (ht : 0 ≤ t) :
    EngineClass A m 1 :=
  ⟨{ stageCount := 1
     memory := fun _ => PUnit.{u + 1}
     generator := fun _ => resetGenerator (resetEnergy (b, (PUnit.unit : PUnit.{u + 1})) height)
     time := fun _ => t
     time_nonneg := fun _ => ht
     initial := fun _ => 1
     initial_nonneg := fun _ => zero_le_one
     initial_sum := by simp }, by simp⟩

private theorem resetEngine_workRate [Nonempty A] {m J : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (a : A) (height t : ℝ) (ht : 0 ≤ t) :
    let b : Fin m → A := fun _ => a
    let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
    let p := resetProb (resetEnergy x₀ height) x₀
    (resetEngine m b height t ht).val.workRate (fun _ => a) J =
      (1 - Real.exp (-t)) * (1 - p) * height / m := by
  dsimp only
  let b : Fin m → A := fun _ => a
  let energy : (Fin m → A) × PUnit.{u + 1} → ℝ := resetEnergy (b, (PUnit.unit : PUnit.{u + 1})) height
  let E := (resetEngine m b height t ht).val
  let stages := finiteTimeStages E.memory E.generator E.time E.time_nonneg
  let S : Fin 1 → Type u := fun _ => PUnit
  let mem : (r : Fin 1) → S r := fun _ => PUnit.unit
  let start : Fin m → A := fun _ => Classical.choice ‹Nonempty A›
  let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
  let split := (Equiv.prodCongr (Equiv.refl (Fin m → A))
    (Equiv.piSplitAt (0 : Fin 1) S)).trans
      (Equiv.prodAssoc (Fin m → A) (S 0) ((j : { j : Fin 1 // j ≠ 0 }) → S j)).symm
  let C := ((resetGenerator energy).ratchet t ht).lift split
  have hstages : stages.map Ratchet.toCycle = [C.toCycle] := rfl
  have halign : alignedBlocks (fun _ => a) m J = List.replicate J b := by
    simp [alignedBlocks, b, List.ofFn_const]
  change meanWork (stages.map Ratchet.toCycle) (alignedBlocks (fun _ => a) m J)
      (fun _ => Classical.choice ‹Nonempty A›) E.initial / ((m : ℝ) * J) = _
  rw [hstages, halign]
  change meanWork [C.toCycle] (List.replicate J b) start
    (fun _ : (r : Fin 1) → S r => 1) / ((m : ℝ) * J) = _
  rw [oneStage_meanWork C.toCycle b start mem _ (by simp [S]) J]
  have hsum : (∑ y, C.kernel (b, mem) y * C.toCycle.work (b, mem) y) =
      (1 - Real.exp (-t)) * (1 - resetProb energy x₀) * height := by
    let toLocal : (Fin m → A) × ((r : Fin 1) → S r) ≃ (Fin m → A) × PUnit.{u + 1} :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.ofUnique _ _)
    have hlocal (x : (Fin m → A) × ((r : Fin 1) → S r)) :
        (split x).1 = toLocal x :=
      Prod.ext rfl (Subsingleton.elim _ _)
    have hstart : toLocal (b, mem) = x₀ := rfl
    let f (y : (Fin m → A) × PUnit.{u + 1}) : ℝ :=
      if y = x₀ then 0 else (1 - Real.exp (-t)) * resetProb energy y * height
    have hpoint (y : (Fin m → A) × ((r : Fin 1) → S r)) :
        C.kernel (b, mem) y * C.toCycle.work (b, mem) y = f (toLocal y) := by
      have hkernel : C.kernel (b, mem) y =
          NormedSpace.exp (t • (resetGenerator energy).rates) x₀ (toLocal y) := by
        change (if (split (b, mem)).2 = (split y).2 then
          NormedSpace.exp (t • (resetGenerator energy).rates) (split (b, mem)).1 (split y).1
          else 0) = _
        rw [ite_eq_left (Subsingleton.elim (split (b, mem)).2 (split y).2),
          hlocal, hlocal, hstart]
      have hwork : C.toCycle.work (b, mem) y = energy (toLocal y) - energy x₀ := by
        change energy (split y).1 - energy (split (b, mem)).1 = _
        rw [hlocal, hlocal, hstart]
      rw [hkernel, hwork, resetKernel]
      have hzero : energy x₀ = 0 := by simp [energy, x₀, resetEnergy]
      by_cases hy : toLocal y = x₀
      · simp [f, hy]
      · have hheight : energy (toLocal y) = height := ite_eq_right hy
        simp [f, hy, hzero, hheight, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Ne.symm hy, resetMatrix]
    simp_rw [hpoint]
    rw [toLocal.sum_comp]
    have hf (y : (Fin m → A) × PUnit.{u + 1}) : f y =
        (1 - Real.exp (-t)) * (resetProb energy y -
          (if y = x₀ then resetProb energy x₀ else 0)) * height := by
      by_cases hy : y = x₀ <;> simp [f, hy]
    simp_rw [hf, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      resetProb_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change ((J : ℝ) * (∑ y, C.kernel (b, mem) y * C.toCycle.work (b, mem) y)) /
      ((m : ℝ) * J) = (1 - Real.exp (-t)) * (1 - resetProb energy x₀) * height / m
  rw [hsum]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp

private theorem classCapacity_ge_reset [Nonempty A] {m : ℕ} (hm : 0 < m) (a : A)
    (height t : ℝ) (ht : 0 ≤ t) :
    let b : Fin m → A := fun _ => a
    let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
    let p := resetProb (resetEnergy x₀ height) x₀
    (((1 - Real.exp (-t)) * (1 - p) * height / m : ℝ) : EReal) ≤
      classCapacity (fun _ => a) m 1 := by
  dsimp only
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [Filter.eventually_ge_atTop 1] with J hJ
  rw [← resetEngine_workRate hm hJ a height t ht]
  exact le_iSup (fun E : EngineClass A m 1 => (E.val.workRate (fun _ => a) J : EReal))
    (resetEngine m (fun _ => a) height t ht)

/-- A constant tape has capacity log alphabet size in units of kT per symbol. -/
theorem constant_capacity [Nonempty A] (hA : 1 < Fintype.card A) (a : A) :
    capacity (fun _ => a) = (Real.log (Fintype.card A : ℝ) : EReal) := by
  refine le_antisymm (capacity_le hA _) (le_of_not_gt fun h => ?_)
  obtain ⟨z, hz, hzlog⟩ := EReal.exists_between_coe_real h
  let q : ℝ := Fintype.card A
  have hq : 2 ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card A : ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card A from hA)
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  let c := (max z 0 + Real.log q) / 2
  have hz' : z < Real.log q := EReal.coe_lt_coe_iff.mp hzlog
  have hmax : max z 0 < Real.log q := max_lt hz' hlog
  have hcpos : 0 < c := by dsimp [c]; linarith [le_max_right z 0]
  have hclog : c < Real.log q := by dsimp [c]; linarith
  have hzc : z < c := by dsimp [c]; linarith [le_max_left z 0]
  let δ := min (1 / 2 : ℝ) ((c - z) / (4 * c))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hzc) (by positivity))
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have htight : δ * (4 * c) ≤ c - z :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcoef : z < (1 - δ) * (1 - δ) * c := by
    nlinarith [mul_pos hδ hcpos, mul_nonneg (sq_nonneg δ) hcpos.le]
  let t := -Real.log δ
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hδ.le (by linarith))
  have hexp : Real.exp (-t) = δ := by simp [t, Real.exp_log hδ]
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log q + t) / (Real.log q - c))
  let m := n + 1
  have hm : 0 < m := Nat.zero_lt_succ n
  let height := (m : ℝ) * c
  have hheight : 0 ≤ height := mul_nonneg (Nat.cast_nonneg _) hcpos.le
  have hscale : height + t ≤ (n : ℝ) * Real.log q := by
    have hn' := (div_lt_iff₀ (sub_pos.mpr hclog)).mp hn
    dsimp [height, m]
    push_cast
    nlinarith only [hn', hclog]
  let b : Fin m → A := fun _ => a
  let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
  let p := resetProb (resetEnergy x₀ height) x₀
  have hcount : q ^ n ≤ (Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) - 1 := by
    have hpow : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hcard : (Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) = q ^ m := by
      simp [q]
    rw [hcard]
    change q ^ n ≤ q ^ (n + 1) - 1
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ q - 2 by linarith)]
  have hden : Real.exp t ≤
      1 + ((Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) - 1) * Real.exp (-height) := by
    have hh := Real.exp_le_exp.mpr hscale
    rw [Real.exp_add, Real.exp_nat_mul (Real.log q) n,
      Real.exp_log (show 0 < q by linarith)] at hh
    have hdiv : Real.exp t ≤ q ^ n / Real.exp height :=
      (le_div_iff₀ (Real.exp_pos height)).2 (by rwa [mul_comm])
    rw [div_eq_mul_inv, ← Real.exp_neg] at hdiv
    linarith [mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-height)).le]
  have hp : p ≤ δ := by
    dsimp [p]
    rw [resetProb_at_point, ← hexp, Real.exp_neg t, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hden
  have hrate := classCapacity_ge_reset hm a height t ht
  change (((1 - Real.exp (-t)) * (1 - p) * height / m : ℝ) : EReal) ≤
    classCapacity (fun _ => a) m 1 at hrate
  rw [hexp] at hrate
  have hcomp : (1 - δ) * (1 - δ) * c ≤ (1 - δ) * (1 - p) * height / m := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [show (1 - δ) * (1 - p) * height / m =
        (1 - δ) * (1 - p) * c by dsimp [height]; field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) (by linarith)) hcpos.le
  have houter : classCapacity (fun _ => a) m 1 ≤ capacity (fun _ => a) :=
    le_iSup_of_le ⟨m, hm⟩ (le_iSup_of_le ⟨1, Nat.one_pos⟩ le_rfl)
  exact hz.not_ge ((EReal.coe_le_coe (hcoef.le.trans hcomp)).trans (hrate.trans houter))

/-- The Section 9 question across all finite alphabets of size at least two. -/
def claim : Prop :=
  ∃ (A : Type u) (f : Fintype A) (d : DecidableEq A) (n : Nonempty A),
    @Fintype.card A f > 1 ∧ @AttainsCapacity A f d n

/-- No fixed finite-time engine attains capacity on every deterministic tape. -/
theorem result : ¬ claim.{u} := by
  rintro ⟨A, f, d, n, hA, hE⟩
  let a : A := Classical.choice n
  exact @not_attainsCapacity_of_constant A f d n hA a (@constant_capacity A f d n hA a).ge hE

end Capacity

/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.constant_capacity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_capacity
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.result'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms result

/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.blockRestriction_colSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockRestriction_colSum_le
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.physical_pathSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_pathSum
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.tapePathProbability_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tapePathProbability_sum
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.meanWork_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms meanWork_le
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTime_workRate_limsup_lt

end

end D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

end
