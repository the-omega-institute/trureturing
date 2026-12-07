/- GID: D5/S3/Arith/Lattices/Golay/TwoAnchorLeech
   generality: I
   mirror-B: D5/B/S3/Arith/Lattices/Golay/TwoAnchorLeech
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Literal six-tetrad support bridge for uniform two-anchor reconstruction. -/

import D5.S3.Arith.Lattices.Golay.TwoAnchorInverse
import D5.S3.Arith.Lattices.Golay.LeechCubicRotation
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! The uniform sparse inverse is specialized through the literal original Golay supports. -/

open scoped BigOperators
open Matrix

namespace D5.S3.Arith.Lattices.Golay.TwoAnchorLeech
open TwoAnchorInverse LeechCubicRotation

set_option maxRecDepth 65536

abbrev K := QuadraticAlgebra ℚ (-3) 0
def a : K := ⟨3/4, 1/4⟩
def b : K := ⟨1/4, -1/4⟩

/-- The chart of the four axes, in the original ordered tetrad convention. -/
def axis : Fin 4 → Fin 2 → K :=
  ![![a,b], ![-b,b], ![-b,a], ![-b,-b]]

/-- The original sixty-six rows, in decreasing block lengths eleven through one. -/
abbrev LiteralIndex := (t : Fin 11) × Fin (11-t.val)

def lower (r : LiteralIndex) : Fin 12 := ⟨r.1.val, by omega⟩
def upper (r : LiteralIndex) : Fin 12 := ⟨r.1.val+1+r.2.val, by have := r.2.isLt; omega⟩

/-- The literal support formula of the registered original family. -/
def supports (r : LiteralIndex) : (Fin 6 × Fin 4) × (Fin 6 × Fin 4) :=
  let t := r.1.val
  let k := r.2.val
  if t < 10 then
    if k < 9-t then
      let p := t+1+k
      ((5,0), if t%2=0 ∧ k=0 then (⟨t/2, by omega⟩,2)
        else (⟨p/2, by omega⟩,⟨p%2, by omega⟩))
    else if k = 9-t then ((5,0),(5,1)) else ((5,2),(5,3))
  else ((5,2),(0,0))

/-- Explicit reindexing of all row kinds; the same map indexes exterior columns. -/
def literal : Index 6 → LiteralIndex
  | .anchor t k => ⟨⟨t.val, by have := t.isLt; omega⟩,
      ⟨9-t.val+k.val, by
        change 9-t.val+k.val < 11-t.val
        have := t.isLt; have := k.isLt; omega⟩⟩
  | .singleton t => ⟨⟨t.val.val, by have := t.val.isLt; omega⟩,⟨0, by have := t.val.isLt; omega⟩⟩
  | .pair p k => ⟨⟨p.val.1.val, by have := p.val.1.isLt; omega⟩,
      ⟨2*p.val.2.val+k.val-p.val.1.val-1, by
        change 2*p.val.2.val+k.val-p.val.1.val-1 < 11-p.val.1.val
        have := p.val.1.isLt; have := p.val.2.isLt; have := p.property
        have := k.isLt; omega⟩⟩
  | .final => ⟨⟨10, by decide⟩,⟨0, by decide⟩⟩

/-- No row or exterior coefficient is lost or duplicated by the typed indexing. -/
theorem literal_bijective : Function.Bijective literal := by decide +kernel

def alphaAxes (t : Fin 12) : Fin 24 × Fin 24 :=
  (tetrad ⟨t.val/2, by omega⟩ ⟨2*(t.val%2), by omega⟩,
   tetrad ⟨t.val/2, by omega⟩ ⟨2*(t.val%2)+1, by omega⟩)

def alphaPreimage (t : Fin 12) : IntegerLeech.IntVector :=
  shortVector (alphaAxes t).1 (alphaAxes t).2 1 (-1)

def gammaPreimage (r : LiteralIndex) : IntegerLeech.IntVector :=
  shortVector (tetrad (supports r).1.1 (supports r).1.2)
    (tetrad (supports r).2.1 (supports r).2.2) 1 1

def coordinates (x : IntegerLeech.IntVector) (k : Fin 12) : K :=
  ∑ j : Fin 4, axis j ⟨k.val%2, by omega⟩ *
    algebraMap ℚ K ((x (tetrad ⟨k.val/2, by omega⟩ j) : ℚ)/4)

def gammaCoordinates (r : LiteralIndex) (k : Fin 12) : K :=
  let s := supports r
  (if s.1.1.val = k.val/2 then axis s.1.2 ⟨k.val%2, by omega⟩ else 0) +
  (if s.2.1.val = k.val/2 then axis s.2.2 ⟨k.val%2, by omega⟩ else 0)

private theorem alpha_coordinates : ∀ t k : Fin 12,
    coordinates (alphaPreimage t) k = if t=k then 1 else 0 := by decide +kernel

/-- Coordinates are computed from the actual integer support vectors. -/
theorem gamma_coordinates : ∀ r k,
    coordinates (gammaPreimage r) k = gammaCoordinates r k := by decide +kernel

/-- Alternating coefficients in the literal coordinate chart. -/
def coefficient (r c : LiteralIndex) : K :=
  (if lower r = lower c then gammaCoordinates r (upper c) else 0) -
  (if lower r = upper c then gammaCoordinates r (lower c) else 0)

/-- The coefficient is the alternating determinant of the actual preimages. -/
theorem coefficient_actual (r c : LiteralIndex) :
    coefficient r c =
      coordinates (alphaPreimage (lower r)) (lower c)*coordinates (gammaPreimage r) (upper c)-
      coordinates (alphaPreimage (lower r)) (upper c)*coordinates (gammaPreimage r) (lower c) := by
  rw [alpha_coordinates, alpha_coordinates, gamma_coordinates, gamma_coordinates]
  simp [coefficient, ite_mul]

/-- Exact specialization against the literal support formula, entry by entry.
This checks forward coefficients, not an assumed matrix identity or a stored inverse. -/
theorem forward_coefficient : ∀ r c : Index 6,
    forward a b (by decide) (fun i => if i=c then 1 else 0) r =
      coefficient (literal r) (literal c) := by
  decide +kernel

/-- Spectral projection and defect of the existing signed cubic block. -/
def projection : Matrix (Fin 4) (Fin 4) K := fun i j =>
  ⟨(if i=j then 1/2 else 0),-((hadamard i j : ℚ)+if i=j then 1 else 0)/6⟩
def cubicBlock : Matrix (Fin 4) (Fin 4) K :=
  fun i j => algebraMap ℚ K ((hadamard i j : ℚ)/2)
def defect : Matrix (Fin 4) (Fin 4) K := 1 - cubicBlock
def frame : Matrix (Fin 4) (Fin 2) K := fun i k =>
  (projection*defect) i ⟨2*k.val, by omega⟩-
    (projection*defect) i ⟨2*k.val+1, by omega⟩

/-- The axis chart is derived from the actual projected cubic defects. -/
theorem axis_chart : frame * Matrix.transpose axis = projection*defect := by decide +kernel

private theorem support_facts :
    (∀ t, (alphaAxes t).1 ≠ (alphaAxes t).2) ∧
    (∀ r, tetrad (supports r).1.1 (supports r).1.2 ≠ tetrad (supports r).2.1 (supports r).2.2) ∧
    (∀ r i, alphaPreimage (lower r) i=0 ∨ gammaPreimage r i=0) := by decide +kernel

/-- Every literal row comes from orthogonal square-twelve vectors of the actual lattice. -/
theorem actual_probes (r : LiteralIndex) :
    let x := RealLeech.castLinear (alphaPreimage (lower r))
    let y := RealLeech.castLinear (gammaPreimage r)
    x-cubic x ∈ RealLeech.lattice ∧ y-cubic y ∈ RealLeech.lattice ∧
    RealLeech.pairing (x-cubic x) (x-cubic x)=12 ∧
    RealLeech.pairing (y-cubic y) (y-cubic y)=12 ∧
    RealLeech.pairing (x-cubic x) (y-cubic y)=0 := by
  have hx := short_probe _ _ (support_facts.1 (lower r)) 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hy := short_probe _ _ (support_facts.2.1 r) 1 1 (Or.inl rfl) (Or.inl rfl)
  refine ⟨hx.2.2.1,hy.2.2.1,hx.2.2.2,hy.2.2.2,?_⟩
  apply defect_orthogonal
  intro i
  rcases support_facts.2.2 r i with h | h
  · left; change (alphaPreimage (lower r) i : ℝ)=0; rw [h]; norm_num
  · right; change (gammaPreimage r i : ℝ)=0; rw [h]; norm_num

/-- The characteristic-zero complex root, with the positive square root convention. -/
noncomputable def root : ℂ := (Real.sqrt 3 : ℂ)*Complex.I

private theorem root_square : root*root=(-3 : ℂ) := by
  have h : (Real.sqrt 3 : ℂ)^2=3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  dsimp [root]
  calc
    _ = (Real.sqrt 3 : ℂ)^2*Complex.I^2 := by ring
    _ = -3 := by rw [h, Complex.I_sq]; norm_num

noncomputable def lift : K →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨root, by simpa using root_square⟩

private theorem parameters : a+b=1 ∧ a*(⟨1,-1/3⟩ : K)=1 ∧
    b*(⟨1,1⟩ : K)=1 ∧ (a-b)^2+4*b^2 = -1 := by decide +kernel

private theorem complex_parameters : lift a+lift b=1 ∧ lift a ≠ 0 ∧
    lift b ≠ 0 ∧ delta (lift a) (lift b) ≠ 0 := by
  refine ⟨by rw [← map_add, parameters.1, map_one], ?_, ?_, ?_⟩
  · exact left_ne_zero_of_mul_eq_one (by
      simpa only [map_mul,map_one] using congrArg lift parameters.2.1)
  · exact left_ne_zero_of_mul_eq_one (by
      simpa only [map_mul,map_one] using congrArg lift parameters.2.2.1)
  · have h := congrArg lift parameters.2.2.2
    have h4 : lift (4 : K) = (4 : ℂ) := by
      change lift (algebraMap ℚ K 4) = 4
      simp
    have hd : delta (lift a) (lift b)=(-1 : ℂ) := by simpa [delta,h4] using h
    rw [hd]
    norm_num

/-- Complex coefficients pulled back along the checked literal row/column reindexing. -/
noncomputable def complexMatrix : Matrix (Index 6) (Index 6) ℂ :=
  fun r c => lift (coefficient (literal r) (literal c))

private theorem map_forward {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) {m : ℕ} (hm : 2 ≤ m) (x : Index m → R) (r : Index m) :
    f (forward a b hm x r) = forward (f a) (f b) hm (fun i => f (x i)) r := by
  have h2 : f (2 : R) = (2 : S) := by
    calc
      f (2 : R) = f ((1 : R)+1) := by congr 1; ring
      _ = f 1+f 1 := map_add f _ _
      _ = (2 : S) := by simp; ring
  cases r <;> dsimp only [forward,tail] <;> (try split_ifs) <;> simp [h2]

private theorem matrix_forward :
    LinearMap.toMatrix' (forwardMap (lift a) (lift b) (by decide : 2 ≤ 6)) = complexMatrix := by
  ext r c
  rw [LinearMap.toMatrix'_apply]
  change forward (lift a) (lift b) (by decide) (Pi.single c 1) r =
    lift (coefficient (literal r) (literal c))
  have h := congrArg lift (forward_coefficient r c)
  have hn := map_forward lift.toRingHom a b (by decide : 2 ≤ 6)
    (fun i => if i=c then 1 else 0) r
  have hs : (fun i : Index 6 => lift.toRingHom (if i=c then 1 else 0)) = Pi.single c 1 := by
    funext i
    by_cases hi : i=c <;> simp [hi,Pi.single_apply]
  rw [hs] at hn
  exact hn.symm.trans h

/-- The uniform formula recovers every coefficient of the actual six-tetrad matrix. -/
theorem actual_inverse_left (x : Index 6 → ℂ) :
    inverse (lift a) (lift b) (by decide) (complexMatrix *ᵥ x) = x := by
  rw [← matrix_forward, LinearMap.toMatrix'_mulVec]
  exact inverse_forward _ _ complex_parameters.1 complex_parameters.2.1
    complex_parameters.2.2.2 (by decide) (Or.inr complex_parameters.2.2.1) x

/-- Arbitrary measurements are recovered in the other direction as well. -/
theorem actual_inverse_right (y : Index 6 → ℂ) :
    complexMatrix *ᵥ inverse (lift a) (lift b) (by decide) y = y := by
  rw [← matrix_forward, LinearMap.toMatrix'_mulVec]
  exact forward_inverse _ _ complex_parameters.1 complex_parameters.2.1
    complex_parameters.2.2.2 (by decide) (Or.inr complex_parameters.2.2.1) y

abbrev Cartan := Fin 12 → ℂ

/-- Coordinate covector of an actual integer preimage in the projected difference chart. -/
noncomputable def covector (x : IntegerLeech.IntVector) : Module.Dual ℂ Cartan where
  toFun v := ∑ k, lift (coordinates x k)*v k
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

/-- The actual exterior-dual row, using exterior duality rather than a restricted metric. -/
noncomputable def exteriorRow (r : LiteralIndex) : Module.Dual ℂ (⋀[ℂ]^2 Cartan) :=
  exteriorPower.pairingDual ℂ Cartan 2 (exteriorPower.ιMulti ℂ 2
    ![covector (alphaPreimage (lower r)),covector (gammaPreimage r)])

private noncomputable def coordinateWedge (c : LiteralIndex) : ⋀[ℂ]^2 Cartan :=
  exteriorPower.ιMulti ℂ 2 ![Pi.single (lower c) 1,Pi.single (upper c) 1]

private theorem covector_single (x : IntegerLeech.IntVector) (k : Fin 12) :
    covector x (Pi.single k 1) = lift (coordinates x k) := by
  classical
  simp [covector,Pi.single_apply]

/-- The literal matrix is evaluation of the actual exterior-dual rows on increasing wedges. -/
theorem exterior_coefficients (r c : Index 6) :
    exteriorRow (literal r) (coordinateWedge (literal c)) = complexMatrix r c := by
  rw [exteriorRow,coordinateWedge,exteriorPower.pairingDual_ιMulti_ιMulti,Matrix.det_fin_two]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,covector_single]
  rw [complexMatrix,coefficient_actual]
  simp only [map_sub,map_mul]
  ring

#print axioms forward_coefficient
#print axioms actual_probes
#print axioms axis_chart
#print axioms actual_inverse_left
#print axioms actual_inverse_right
#print axioms exterior_coefficients

end D5.S3.Arith.Lattices.Golay.TwoAnchorLeech
