/- GID: D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical path sum of a finite fixed-energy cascade has a strict work bound. -/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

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

variable [Fintype B] [DecidableEq B] [Nonempty B] {L : ℕ} (S : Fin L → Type*)
variable [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]

/-- The stage list in order, with each full-time local kernel acting only on its own memory. -/
def localStages (Q : (r : Fin L) → Cycle (B × S r))
    (hQ : ∀ r x y, (Q r).kernel x y * Real.exp (-(Q r).energy x) =
      (Q r).kernel y x * Real.exp (-(Q r).energy y)) :
    List (Ratchet (B × ((r : Fin L) → S r))) :=
  (List.finRange L).map fun r =>
    (Ratchet.ofHalfTime (Q r) (hQ r)).lift
      ((Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt r S)).trans
        (Equiv.prodAssoc B (S r) ((j : { j // j ≠ r }) → S j)).symm)

end LocalStages

end

end D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

end
