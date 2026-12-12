/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical return gaps and detection from three symmetric rotation blocks. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayInstruments
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm

open Matrix Filter
open scoped BigOperators Topology

noncomputable def frobeniusSquared {n : Type} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem frobeniusSquared_nonneg {n : Type} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ frobeniusSquared A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSquared_eq_zero {n : Type} [Fintype n] (A : Matrix n n ℝ) :
    frobeniusSquared A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have zi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).1 h i (Finset.mem_univ i)
    have zij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (A i j))).1 zi j (Finset.mem_univ j)
    have hmul : A i j * A i j = 0 := by simpa [pow_two] using zij
    exact (mul_eq_zero.mp hmul).elim id id
  · rintro rfl
    simp [frobeniusSquared]

/-- The finite sum of squared coordinates takes limits to the squared norm of the limit. -/
theorem frobeniusSquared_tendsto {α n : Type} [Fintype n] {f : Filter α}
    {A : α → Matrix n n ℝ} {B : Matrix n n ℝ}
    (entry : ∀ i j, Tendsto (fun x => A x i j) f (𝓝 (B i j))) :
    Tendsto (fun x => frobeniusSquared (A x)) f (𝓝 (frobeniusSquared B)) := by
  unfold frobeniusSquared
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (entry i j).pow 2

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OrderedBlockLimits

open Filter Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm
open scoped Topology

private noncomputable def bellCoefficient (L R : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Matrix (Fin 9) (Fin 9) ℝ) : ℝ :=
  (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K) / 16

private noncomputable def realCoefficient (K : Matrix (Fin 9) (Fin 9) ℝ) : ℝ :=
  frobeniusSquared K / 12

/-- The surviving even Walsh biases fill the three off-diagonal pairs. -/
noncomputable def marginalBlock (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a/2, b/2; a/2, 0, c/2; b/2, c/2, 0]

theorem marginal_norm (a b c : ℝ) :
    frobeniusSquared (marginalBlock a b c) = (a^2 + b^2 + c^2)/2 := by
  simp [frobeniusSquared, marginalBlock, Fin.sum_univ_succ]
  ring

private theorem bell_continuous {α : Type} {f : Filter α}
    {L R : α → Matrix (Fin 3) (Fin 3) ℝ} {K : α → Matrix (Fin 9) (Fin 9) ℝ}
    {l r : Matrix (Fin 3) (Fin 3) ℝ} {k : Matrix (Fin 9) (Fin 9) ℝ}
    (left : ∀ i j, Tendsto (fun u => L u i j) f (𝓝 (l i j)))
    (right : ∀ i j, Tendsto (fun u => R u i j) f (𝓝 (r i j)))
    (joint : ∀ i j, Tendsto (fun u => K u i j) f (𝓝 (k i j))) :
    Tendsto (fun u => bellCoefficient (L u) (R u) (K u)) f (𝓝 (bellCoefficient l r k)) :=
  (((frobeniusSquared_tendsto left).add (frobeniusSquared_tendsto right)).add
    (frobeniusSquared_tendsto joint)).div_const 16

/-- Entrywise ordered limits of the rescaled blocks give the two return coefficients. -/
theorem ordered_limits
    (L R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (K : ℕ → ℝ → Matrix (Fin 9) (Fin 9) ℝ)
    (l r : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (a b c d e g : ℝ)
    (left : ∀ M i j, Tendsto (fun H => L M H i j) atTop (𝓝 (l M i j)))
    (right : ∀ M i j, Tendsto (fun H => R M H i j) atTop (𝓝 (r M i j)))
    (joint : ∀ M i j, Tendsto (fun H => K M H i j) atTop (𝓝 0))
    (leftLimit : ∀ i j, Tendsto (fun M => l M i j) atTop (𝓝 (marginalBlock a b c i j)))
    (rightLimit : ∀ i j, Tendsto (fun M => r M i j) atTop (𝓝 (marginalBlock d e g i j))) :
    (∀ M, Tendsto (fun H => bellCoefficient (L M H) (R M H) (K M H)) atTop
      (𝓝 (bellCoefficient (l M) (r M) 0))) ∧
    Tendsto (fun M => bellCoefficient (l M) (r M) 0) atTop
      (𝓝 ((a^2+b^2+c^2+d^2+e^2+g^2)/32)) ∧
    ∀ M, Tendsto (fun H => realCoefficient (K M H)) atTop (𝓝 0) := by
  refine ⟨fun M => bell_continuous (left M) (right M) (joint M), ?_, ?_⟩
  · have limit := bell_continuous leftLimit rightLimit
      (K := fun _ => 0) (k := 0) (fun _ _ => tendsto_const_nhds)
    convert limit using 1
    simp [bellCoefficient, marginal_norm,
      show frobeniusSquared (0 : Matrix (Fin 9) (Fin 9) ℝ) = 0 from
        (frobeniusSquared_eq_zero _).2 rfl]
    ring
  · intro M
    have limit := (frobeniusSquared_tendsto (B := (0 : Matrix (Fin 9) (Fin 9) ℝ))
      (joint M)).div_const 12
    simpa [realCoefficient, (frobeniusSquared_eq_zero _).2 rfl] using limit

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OrderedBlockLimits

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OrderedBlockLimits
open Filter Matrix
open scoped Topology

abbrev Axes := Fin 3
abbrev Correlation := Fin 9

def evenEntry : Matrix Axes Axes (Fin 8) :=
  !![0,3,5; 3,0,6; 5,6,0]

def oddEntry : Matrix Axes Axes (Fin 8) :=
  !![0,4,2; 4,0,1; 2,1,0]

def orientation : Matrix Axes Axes ℤ :=
  !![0,-1,1; 1,0,-1; -1,1,0]

/-- A coordinate of the native rotation consists of a degree-two mask and
one signed degree-one mask. Torus octants use the same bit order. -/
theorem rotation_character (s : Fin 8) (i j : Axes) :
    rotation s i j = if i = j then 0 else
      ((walsh (evenEntry i j) s : ℚ) + (orientation i j : ℚ) * (walsh (oddEntry i j) s : ℚ))/2 := by
  have check : ∀ v : Fin 8 × Axes × Axes,
      rotation v.1 v.2.1 v.2.2 = if v.2.1 = v.2.2 then 0 else
        ((walsh (evenEntry v.2.1 v.2.2) v.1 : ℚ) +
          (orientation v.2.1 v.2.2 : ℚ) * (walsh (oddEntry v.2.1 v.2.2) v.1 : ℚ))/2 := by
    decide +kernel
  exact check (s,i,j)

private theorem entry_parities (i j : Axes) (distinct : i ≠ j) :
    evenEntry i j ≠ 0 ∧ oddEntry i j ≠ 0 ∧
    oddMask (evenEntry i j) = false ∧ oddMask (oddEntry i j) = true := by
  have check : ∀ p : Axes × Axes, p.1 ≠ p.2 →
      evenEntry p.1 p.2 ≠ 0 ∧ oddEntry p.1 p.2 ≠ 0 ∧
      oddMask (evenEntry p.1 p.2) = false ∧ oddMask (oddEntry p.1 p.2) = true := by decide +kernel
  exact check (i,j) distinct

private def major (i : Correlation) : Axes := ⟨i.val / 3, by omega⟩
private def minor (i : Correlation) : Axes := ⟨i.val % 3, by omega⟩

noncomputable def marginalMatrix (m : Fin 8 → ℝ) : Matrix Axes Axes ℝ :=
  fun i j => if i = j then 0 else m (evenEntry i j)/2

/-- Common reflection leaves the even-even and odd-odd terms of the paired
tensor block. Reflection on the two clocks is a single shared sign. -/
noncomputable def correlationMatrix (m : Fin 8 → Fin 8 → ℝ) :
    Matrix Correlation Correlation ℝ := fun i j =>
  let a := major i
  let b := major j
  let c := minor i
  let d := minor j
  if a = b ∨ c = d then 0 else
    (m (evenEntry a b) (evenEntry c d) +
      (orientation a b : ℝ) * (orientation c d : ℝ) * m (oddEntry a b) (oddEntry c d))/4

theorem marginalMatrix_eq (m : Fin 8 → ℝ) :
    marginalMatrix m = marginalBlock (m 3) (m 5) (m 6) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exactly the three degree-two Walsh masks read by the marginal matrix. -/
def marginalMask (a : Fin 8) : Prop := a = 3 ∨ a = 5 ∨ a = 6

/-- Exactly the degree-one Walsh masks that contribute to the mixed rotation. -/
def linearMask (a : Fin 8) : Prop := a = 1 ∨ a = 2 ∨ a = 4

/-- Only pairs with both masks in the same one of the two active sets enter the mixed block. -/
def correlationMaskPair (a b : Fin 8) : Prop :=
  (marginalMask a ∧ marginalMask b) ∨ (linearMask a ∧ linearMask b)

private theorem activeEntries : ∀ pair : Axes × Axes, pair.1 ≠ pair.2 →
    marginalMask (evenEntry pair.1 pair.2) ∧ linearMask (oddEntry pair.1 pair.2) := by
  have checked : ∀ pair : Axes × Axes, pair.1 ≠ pair.2 →
      (evenEntry pair.1 pair.2 = 3 ∨ evenEntry pair.1 pair.2 = 5 ∨ evenEntry pair.1 pair.2 = 6) ∧
      (oddEntry pair.1 pair.2 = 1 ∨ oddEntry pair.1 pair.2 = 2 ∨ oddEntry pair.1 pair.2 = 4) := by
    decide +kernel
  exact checked

theorem marginal_tendsto {α : Type} {F : Filter α} {m : α → Fin 8 → ℝ}
    {target : Fin 8 → ℝ} (hm : ∀ a, marginalMask a →
      Tendsto (fun z => m z a) F (𝓝 (target a))) (i j : Axes) :
    Tendsto (fun z => marginalMatrix (m z) i j) F (𝓝 (marginalMatrix target i j)) := by
  by_cases h : i = j
  · simpa [marginalMatrix, h] using (tendsto_const_nhds (x := (0 : ℝ)) (f := F))
  · simpa [marginalMatrix, h] using (hm _ (activeEntries (i,j) h).1).div_const 2

theorem correlation_tendsto_zero {α : Type} {F : Filter α}
    {m : α → Fin 8 → Fin 8 → ℝ} (hm : ∀ a b, correlationMaskPair a b → Tendsto (fun z => m z a b) F (𝓝 0)) (i j : Correlation) :
    Tendsto (fun z => correlationMatrix (m z) i j) F (𝓝 0) := by
  by_cases h : major i = major j ∨ minor i = minor j
  · simpa [correlationMatrix, h] using (tendsto_const_nhds (x := (0 : ℝ)) (f := F))
  · have hl := activeEntries (major i, major j) (fun equal => h (Or.inl equal))
    have hr := activeEntries (minor i, minor j) (fun equal => h (Or.inr equal))
    have even := hm _ _ (Or.inl ⟨hl.1,hr.1⟩)
    have odd := (hm _ _ (Or.inr ⟨hl.2,hr.2⟩)).const_mul
      ((orientation (major i) (major j) : ℝ) * (orientation (minor i) (minor j) : ℝ))
    simpa [correlationMatrix, h] using (even.add odd).div_const (4:ℝ)

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedRotationBlocks

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments

private theorem zero_mask (bin : Fin 8) : walsh 0 bin = 1 := by simp [walsh]

private def margEntry (s : Label) (i j : Axes) : ℚ :=
  if i = j then 0 else (walsh (evenEntry i j) s : ℚ)/2

private def jointEntry (s t : Label) (a b c d : Axes) : ℚ :=
  if a = b ∨ c = d then 0 else
    ((walsh (evenEntry a b) s : ℚ) * (walsh (evenEntry c d) t : ℚ) +
      (orientation a b : ℚ) * (orientation c d : ℚ) *
        (walsh (oddEntry a b) s : ℚ) * (walsh (oddEntry c d) t : ℚ))/4

private theorem sampleMarginal (s : Label) (i j : Axes) :
    (rotation s i j + rotation s.rev i j)/2 = margEntry s i j := by
  have h : ∀ v : Label × Axes × Axes,
      (rotation v.1 v.2.1 v.2.2 + rotation v.1.rev v.2.1 v.2.2)/2 =
        margEntry v.1 v.2.1 v.2.2 := by decide +kernel
  exact h (s,i,j)

private theorem sampleJoint (s t : Label) (a b c d : Axes) :
    (rotation s a b * rotation t c d + rotation s.rev a b * rotation t.rev c d)/2 =
      jointEntry s t a b c d := by
  by_cases h : a = b ∨ c = d
  · rcases h with h | h
    · simp [rotation_character, jointEntry, h]
    · simp [rotation_character, jointEntry, h]
  · have hl : a ≠ b := fun eq => h (Or.inl eq)
    have hr : c ≠ d := fun eq => h (Or.inr eq)
    have getParity (x y : Axes) (ne : x ≠ y) :
        oddMask (evenEntry x y) = false ∧ oddMask (oddEntry x y) = true := by
      have checked : ∀ pair : Axes × Axes, pair.1 ≠ pair.2 →
          oddMask (evenEntry pair.1 pair.2) = false ∧
            oddMask (oddEntry pair.1 pair.2) = true := by decide +kernel
      exact checked (x,y) ne
    have h₁ := getParity a b hl
    have h₂ := getParity c d hr
    simp only [rotation_character, hl, hr, ↓reduceIte, jointEntry, false_or, Bool.false_eq_true, walsh_reflection,
      h₁.1, h₁.2, h₂.1, h₂.2, Int.cast_neg]
    ring

/-- Expected ordinary Walsh moment under the common-ordinate distribution before reflection. -/
noncomputable def maskMoment (weight : GateLabel → ℝ) (a b : Fin 8) : ℝ :=
  ∑ key, ((walsh a key.1 : ℝ) * (walsh b key.2 : ℝ)) * weight key

private theorem leftRotor (s : Label) (i j : Axes) :
    rotorEntry s i.succ j.succ = rotation s i j := by
  simp [rotor_block]

private theorem scalarRotor (s : Label) : rotorEntry s 0 0 = 1 := by
  simp [rotor_block]

theorem pairedAction_left (weight : GateLabel → ℝ) (i j : Axes) :
    pairedAction weight (i.succ,0) (j.succ,0) =
      marginalMatrix (fun a => maskMoment weight a 0) i j := by
  unfold pairedAction
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    addressedAction, reflected, leftRotor, scalarRotor, Rat.cast_one, mul_one]
  have h (key : GateLabel) :
      (1/2 : ℝ) * ((rotation key.1 i j : ℝ) + (rotation key.1.rev i j : ℝ)) =
        (margEntry key.1 i j : ℝ) := by
    have casted : ((rotation key.1 i j : ℝ) + (rotation key.1.rev i j : ℝ))/2 =
        (margEntry key.1 i j : ℝ) := by exact_mod_cast sampleMarginal key.1 i j
    rw [← casted]
    ring
  simp_rw [h]
  by_cases eq : i = j
  · simp [margEntry, marginalMatrix, eq]
  · simp only [margEntry, marginalMatrix, eq, ↓reduceIte, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, maskMoment, zero_mask, Int.cast_one, mul_one, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro key _
    ring

theorem pairedAction_right (weight : GateLabel → ℝ) (i j : Axes) :
    pairedAction weight (0,i.succ) (0,j.succ) =
      marginalMatrix (fun b => maskMoment weight 0 b) i j := by
  unfold pairedAction
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    addressedAction, reflected, leftRotor, scalarRotor, Rat.cast_one, one_mul]
  have h (key : GateLabel) :
      (1/2 : ℝ) * ((rotation key.2 i j : ℝ) + (rotation key.2.rev i j : ℝ)) =
        (margEntry key.2 i j : ℝ) := by
    have casted : ((rotation key.2 i j : ℝ) + (rotation key.2.rev i j : ℝ))/2 =
        (margEntry key.2 i j : ℝ) := by exact_mod_cast sampleMarginal key.2 i j
    rw [← casted]
    ring
  simp_rw [h]
  by_cases eq : i = j
  · simp [margEntry, marginalMatrix, eq]
  · simp only [margEntry, marginalMatrix, eq, ↓reduceIte, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, maskMoment, zero_mask, Int.cast_one, one_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro key _
    ring

theorem pairedAction_correlation (weight : GateLabel → ℝ) (a b c d : Axes) :
    pairedAction weight (a.succ,c.succ) (b.succ,d.succ) =
      if a = b ∨ c = d then 0 else
        (maskMoment weight (evenEntry a b) (evenEntry c d) +
          (orientation a b : ℝ) * (orientation c d : ℝ) *
            maskMoment weight (oddEntry a b) (oddEntry c d))/4 := by
  unfold pairedAction
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    addressedAction, reflected, leftRotor]
  have h (key : GateLabel) :
      (1/2 : ℝ) * ((rotation key.1 a b : ℝ) * (rotation key.2 c d : ℝ) +
        (rotation key.1.rev a b : ℝ) * (rotation key.2.rev c d : ℝ)) =
        (jointEntry key.1 key.2 a b c d : ℝ) := by
    have casted : ((rotation key.1 a b : ℝ) * (rotation key.2 c d : ℝ) +
        (rotation key.1.rev a b : ℝ) * (rotation key.2.rev c d : ℝ))/2 =
        (jointEntry key.1 key.2 a b c d : ℝ) := by
      exact_mod_cast sampleJoint key.1 key.2 a b c d
    rw [← casted]
    ring
  simp_rw [h]
  by_cases eq : a = b ∨ c = d
  · simp [jointEntry, eq]
  · simp only [jointEntry, eq, ↓reduceIte, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
      Rat.cast_intCast, Rat.cast_ofNat, maskMoment]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro key _
    ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedRotationBlocks

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BlockTraceIdentities

open Matrix Filter D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm
open scoped BigOperators Topology
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

theorem trace_square_eq {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (symmetric : Aᵀ = A) : trace (A * A) = frobeniusSquared A := by
  unfold trace frobeniusSquared
  simp only [diag_apply, mul_apply, pow_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from congrFun (congrFun symmetric i) j]

/-- At zero sign correlation the independent second step squares the paired channel blocks. -/
theorem return_identities {l r k : Type} [Fintype l] [Fintype r] [Fintype k]
    (L : Matrix l l ℝ) (R : Matrix r r ℝ) (K : Matrix k k ℝ)
    (lSymm : Lᵀ = L) (rSymm : Rᵀ = R) (kSymm : Kᵀ = K)
    (lTrace : trace L = 0) (rTrace : trace R = 0) (kTrace : trace K = 0) :
    bellReturn 16 L R K = 1/16 ∧ 1/4 + trace K/12 = 1/4 ∧
    bellReturn 16 (L*L) (R*R) (K*K) - bellReturn 16 L R K =
      (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16 ∧
    (1/4 + trace (K*K)/12) - (1/4 + trace K/12) = frobeniusSquared K/12 := by
  simp [bellReturn, lTrace, rTrace, kTrace, trace_square_eq lSymm, trace_square_eq rSymm,
    trace_square_eq kSymm]
  ring

/-- Equality of Bell returns forces all three traceless blocks to vanish. -/
theorem bell_gap_zero {l r k : Type} [Fintype l] [Fintype r] [Fintype k]
    (L : Matrix l l ℝ) (R : Matrix r r ℝ) (K : Matrix k k ℝ) :
    (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16 = 0 ↔
      L = 0 ∧ R = 0 ∧ K = 0 := by
  constructor
  · intro h
    have hL := frobeniusSquared_nonneg L
    have hR := frobeniusSquared_nonneg R
    have hK := frobeniusSquared_nonneg K
    exact ⟨(frobeniusSquared_eq_zero L).1 (by linarith),
      (frobeniusSquared_eq_zero R).1 (by linarith), (frobeniusSquared_eq_zero K).1 (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [frobeniusSquared]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BlockTraceIdentities

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalReturnFormulas

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OneUseRayReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TwoUseReturns
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedRotationBlocks D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BlockTraceIdentities (trace_square_eq bell_gap_zero)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns (oneStep)

noncomputable def leftBlock (weight : GateLabel → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => pairedAction weight (i.succ, 0) (j.succ, 0)

noncomputable def rightBlock (weight : GateLabel → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => pairedAction weight (0, i.succ) (0, j.succ)

noncomputable def joinedBlock (weight : GateLabel → ℝ) : Matrix JointAxis JointAxis ℝ :=
  fun i j => pairedAction weight (i.1.succ, i.2.succ) (j.1.succ, j.2.succ)

private theorem symmetric_submatrix (weight : GateLabel → ℝ) {ι : Type*}
    (index : ι → Coordinate) :
    ((pairedAction weight).submatrix index index)ᵀ = (pairedAction weight).submatrix index index := by
  ext i j
  exact congrFun (congrFun (pairedAction_symmetric weight) (index i)) (index j)

/-- Fair common reflection is the Hilbert–Schmidt self-adjoint part of the
forward channel in the orthonormal operator coordinates. -/
theorem paired_channel_eq_self_adjoint_part (weight : GateLabel → ℝ) :
    pairedAction weight = oneStep (∑ label, weight label • addressedAction label) := by
  unfold pairedAction oneStep
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, addressedAction_reflection,
    ← Finset.sum_add_distrib]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← smul_add, smul_comm (weight k) (1/2 : ℝ)]

/-- The three non-scalar blocks are symmetric and traceless for every
common-reflection law. -/
theorem blocks_symmetric_traceless (weight : GateLabel → ℝ) :
    (leftBlock weight)ᵀ = leftBlock weight ∧ (rightBlock weight)ᵀ = rightBlock weight ∧
    (joinedBlock weight)ᵀ = joinedBlock weight ∧
    (leftBlock weight).trace = 0 ∧ (rightBlock weight).trace = 0 ∧
    (joinedBlock weight).trace = 0 := by
  refine ⟨symmetric_submatrix _ (fun i : Fin 3 => (i.succ,0)),
    symmetric_submatrix _ (fun i : Fin 3 => (0,i.succ)),
    symmetric_submatrix _ (fun i : JointAxis => (i.1.succ,i.2.succ)), ?_, ?_, ?_⟩
  · simp [trace, leftBlock, pairedAction_left, marginalMatrix]
  · simp [trace, rightBlock, pairedAction_right, marginalMatrix]
  · simp [trace, joinedBlock, pairedAction_correlation]

/-- The Bell and real-ray instruments start at their one-use baselines. Their
independent second-use increments are the corresponding squared block norms. -/
theorem physical_paired_return_formulas (weight : GateLabel → ℝ)
    (normalized : (∑ label, weight label) = 1) :
    let C := physicalPairedChannel weight
    let L := leftBlock weight
    let R := rightBlock weight
    let K := joinedBlock weight
    C.trace / 16 = 1 / 16 ∧
    (∑ q : Fin 12, physicalRayReturn C q) / 12 = 1 / 4 ∧
    ((C*C).trace - C.trace) / 16 =
      (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K) / 16 ∧
    ((∑ q : Fin 12, physicalRayReturn (C*C) q) - ∑ q : Fin 12, physicalRayReturn C q) / 12 =
      frobeniusSquared K / 12 := by
  dsimp only
  obtain ⟨ls, rs, ks, lt, rt, kt⟩ := blocks_symmetric_traceless weight
  have ⟨b1, b2, r2⟩ := paired_two_step_returns weight normalized
  have r1 := physical_mean_same_ray weight normalized
  change _ = 1/4 + (joinedBlock weight).trace / 12 at r1
  rw [kt, zero_div, add_zero] at r1
  change _ = (1 + ((leftBlock weight)*(leftBlock weight)).trace +
    ((rightBlock weight)*(rightBlock weight)).trace +
    ((joinedBlock weight)*(joinedBlock weight)).trace)/16 at b2
  change _ = 1/4 + ((joinedBlock weight)*(joinedBlock weight)).trace/12 at r2
  rw [trace_square_eq ls, trace_square_eq rs, trace_square_eq ks] at b2
  rw [trace_square_eq ks] at r2
  exact ⟨b1, r1, by linarith, by linarith⟩

/-- The physical real instrument detects exactly a nonzero joined block. -/
theorem physical_real_detects_joint (weight : GateLabel → ℝ)
    (normalized : (∑ label, weight label) = 1) :
    let C := physicalPairedChannel weight
    ((∑ q : Fin 12, physicalRayReturn (C*C) q) - ∑ q : Fin 12, physicalRayReturn C q) / 12 > 0
      ↔ joinedBlock weight ≠ 0 := by
  dsimp only
  rw [(physical_paired_return_formulas weight normalized).2.2.2]
  change 0 < frobeniusSquared (joinedBlock weight) / 12 ↔ _
  rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 12), lt_iff_le_and_ne]
  rw [and_iff_right (frobeniusSquared_nonneg _)]
  exact not_congr (eq_comm.trans (frobeniusSquared_eq_zero (joinedBlock weight)))

/-- The physical Bell instrument detects a nonzero traceless block. -/
theorem physical_bell_detects_blocks (weight : GateLabel → ℝ)
    (normalized : (∑ label, weight label) = 1) :
    let C := physicalPairedChannel weight
    ((C*C).trace - C.trace) / 16 > 0 ↔
      ¬ (leftBlock weight = 0 ∧ rightBlock weight = 0 ∧ joinedBlock weight = 0) := by
  dsimp only
  rw [(physical_paired_return_formulas weight normalized).2.2.1]
  change 0 < (frobeniusSquared (leftBlock weight) + frobeniusSquared (rightBlock weight) +
    frobeniusSquared (joinedBlock weight)) / 16 ↔ _
  rw [lt_iff_le_and_ne]
  have nonnegative : 0 ≤ (frobeniusSquared (leftBlock weight) + frobeniusSquared (rightBlock weight) +
      frobeniusSquared (joinedBlock weight)) / 16 := by
    exact div_nonneg (add_nonneg (add_nonneg (frobeniusSquared_nonneg _) (frobeniusSquared_nonneg _))
      (frobeniusSquared_nonneg _)) (by norm_num)
  rw [and_iff_right nonnegative]
  exact not_congr (eq_comm.trans (bell_gap_zero _ _ _))

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalReturnFormulas
