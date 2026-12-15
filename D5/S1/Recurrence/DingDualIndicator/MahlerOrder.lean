/- GID: D5/S1/Recurrence/DingDualIndicator/MahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/MahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand, mathlib/module/Mathlib.LinearAlgebra.Matrix.Adjugate]
   utility: none
   digest: The modulus-two dual indicator series has least homogeneous 2-Mahler order five. -/

import D5.S1.Recurrence.DingDualIndicator.KernelRank
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Expand

/-!
The modulus-two digit transitions give a seven-coordinate series system. Two polynomial
identities reduce it to five coordinates, whose independence is tested by Cartier descent.
-/

open scoped BigOperators Matrix DirectSum

namespace D5.S1.Recurrence.DingDualIndicator

open Matrix

open private liftedState_of_contains Block.leftMap Block.rightMap Block.leftLinear
  powResidue rationalState rationalPair from D5.S1.Recurrence.DingDualIndicator.ResidueModel

private def evenDigit : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1,0,0,0,0,0,0; 1,1,0,0,0,0,0; 0,0,1,0,0,0,0; 0,0,1,1,0,0,0;
     0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,1,0,1]

private def oddDigit : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0,0,0,0,2,0,0; 0,0,0,0,0,1,0; 0,0,1,1,0,0,2; 0,0,0,1,0,0,2;
     1,1,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0]

private def initial : Fin 7 → ℤ := ![0,1,0,0,0,0,0]

private def keep : Fin 5 → Fin 7 := ![0,1,3,5,6]

/-- The seven coordinates of the frozen residue blocks, in order C0, C1, A, B. -/
private def place (k : Block 1) : (ℚ × ℚ) →ₗ[ℚ] (Fin 7 → ℚ) :=
  let f := LinearMap.fst ℚ ℚ ℚ
  let g := LinearMap.snd ℚ ℚ ℚ
  LinearMap.pi <| match k with
  | .C j => if j = 0 then ![f,g,0,0,0,0,0] else ![0,0,f,g,0,0,0]
  | .A .. => ![0,0,0,0,f,g,0]
  | .B _ => ![0,0,0,0,0,0,f]

private noncomputable def coordinates : StateSpace 1 →ₗ[ℚ] (Fin 7 → ℚ) :=
  DirectSum.toModule ℚ _ _ fun k => (place k).comp k.space.subtype

@[simp] private theorem coordinates_inject (k : Block 1) (v : k.space) :
    coordinates (injectBlock k v) = place k v.val := by
  simp [coordinates, injectBlock]

private def readCoordinates : (Fin 7 → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i : Fin 7, ![1,0,1,0,1,0,1] i • LinearMap.proj i

private theorem coordinates_read (v : StateSpace 1) :
    readCoordinates (coordinates v) = readState 1 v := by
  change (readCoordinates.comp coordinates) v = readState 1 v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change readCoordinates (coordinates (injectBlock k w)) = readState 1 (injectBlock k w)
  rw [coordinates_inject, readState_injectBlock]
  cases k with
  | C j => fin_cases j <;>
      simp [readCoordinates, place, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  | A i j h => simp [readCoordinates, place, Fin.sum_univ_succ]
  | B i => simp [readCoordinates, place, Fin.sum_univ_succ]

private def rationalDigit (D : Matrix (Fin 7) (Fin 7) ℤ) :
    Matrix (Fin 7) (Fin 7) ℚ := D.map (Int.castRingHom ℚ)

private theorem coordinates_even (v : StateSpace 1) :
    coordinates (stepLeft 1 v) = rationalDigit evenDigit *ᵥ coordinates v := by
  change (coordinates.comp (stepLeft 1)) v =
    (((rationalDigit evenDigit).mulVecLin).comp coordinates) v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change coordinates (stepLeft 1 (injectBlock k w)) =
    rationalDigit evenDigit *ᵥ coordinates (injectBlock k w)
  rw [stepLeft_injectBlock, coordinates_inject, coordinates_inject]
  cases k with
  | C j =>
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear] <;> rfl
  | A i j h =>
    ext k
    fin_cases k <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear]
    rfl
  | B i =>
    ext k
    fin_cases k <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear]
    rfl

private theorem coordinates_odd (v : StateSpace 1) :
    coordinates (stepRight 1 v) = rationalDigit oddDigit *ᵥ coordinates v := by
  change (coordinates.comp (stepRight 1)) v =
    (((rationalDigit oddDigit).mulVecLin).comp coordinates) v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change coordinates (stepRight 1 (injectBlock k w)) =
    rationalDigit oddDigit *ᵥ coordinates (injectBlock k w)
  rw [stepRight_injectBlock, coordinates_inject, coordinates_inject]
  cases k with
  | C j =>
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> rfl
  | A i j h =>
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    ext k
    fin_cases k <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> rfl
  | B i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hw := (mem_slopeTwo w.val).mp w.property
    ext k
    fin_cases k <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> first | rfl | exact hw

private noncomputable def digitVector (n : ℕ) : Fin 7 → ℚ :=
  coordinates (liftedState (r := 1) (by decide) n)

private theorem digitVector_zero : digitVector 0 = fun i => (initial i : ℚ) := by
  have h : (Block.C (0 : Fin 2)).contains (state 1 0) := by
    simp [Block.contains, Block.residue, powResidue, state, modulus]
  rw [digitVector, liftedState_of_contains (by decide) h, coordinates_inject]
  ext i
  fin_cases i <;> simp [place, initial, rationalState, rationalPair, state]

private theorem digitVector_even (n : ℕ) :
    digitVector (2*n) = rationalDigit evenDigit *ᵥ digitVector n := by
  rw [digitVector, ← stepLeft_liftedState (by decide), coordinates_even]
  rfl

private theorem digitVector_odd (n : ℕ) :
    digitVector (2*n+1) = rationalDigit oddDigit *ᵥ digitVector n := by
  rw [digitVector, ← stepRight_liftedState (by decide), coordinates_odd]
  rfl

/-! ## Polynomial matrices for the reduction -/

private def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 7) (Fin 7) R :=
  of fun i j => (evenDigit i j : R) + x * (oddDigit i j : R)

private def constraints {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 7) R :=
  !![0,x,0,0,-1,x,-1; -1,0,-1,x,0,0,2*x]

private def lift {R : Type*} [CommRing R] (x : R) : Matrix (Fin 7) (Fin 5) R :=
  !![1,0,0,0,0; 0,1,0,0,0; -1,0,x,0,2*x; 0,0,1,0,0;
     0,x,0,x,-1; 0,0,0,1,0; 0,0,0,0,1]

private def reduced {R : Type*} [CommRing R] (x : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1,2*x^3,0,2*x^3,-2*x; 1,1,0,x,0; -1,0,1+x+x^2,0,2*x+2*x^2;
     0,x,0,0,0; 0,x^2,0,x^2,0]

private def output {R : Type*} [CommRing R] (x : R) : Fin 5 → R :=
  ![0,x,x,x,2*x]

private theorem constraints_transition {R : Type*} [CommRing R] (x : R) :
    constraints x * transition x = constraints (x^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [constraints, transition, evenDigit, oddDigit, mul_apply, Fin.sum_univ_succ] <;> ring

private theorem projected_transition {R : Type*} [CommRing R] (x : R) :
    (transition x * lift (x^2)).submatrix keep id = reduced x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transition, evenDigit, oddDigit, lift, keep, reduced, mul_apply, Fin.sum_univ_succ] <;> ring

private theorem read_lift {R : Type*} [CommRing R] (x : R) :
    ![1,0,1,0,1,0,1] ᵥ* lift x = output x := by
  ext j
  fin_cases j <;> simp [lift, output, vecMul, dotProduct, Fin.sum_univ_succ]

private theorem lift_of_constraints {R : Type*} [CommRing R] (x : R) (v : Fin 7 → R)
    (hv : constraints x *ᵥ v = 0) : v = lift x *ᵥ (v ∘ keep) := by
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  simp [constraints, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
  ext i
  fin_cases i <;> simp [lift, keep, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first | linear_combination -h₁ | linear_combination -h₀

private theorem det_reduced {R : Type*} [CommRing R] (x : R) :
    (reduced x).det = 2*x^4*(1+x+x^2) := by
  simp [Matrix.det_succ_row_zero, reduced, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

/-! ## Identities of formal power series -/

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

private noncomputable abbrev expand (d : ℕ) (hd : d ≠ 0) :=
  PowerSeries.expand (R := ℚ) d hd

private noncomputable abbrev twice := expand 2 (by decide)

private noncomputable def V (i : Fin 7) : Series :=
  PowerSeries.mk fun n => digitVector n i

private noncomputable def U (i : Fin 5) : Series := V (keep i)

/-- The ordinary generating series of the dual indicator sequence at modulus two. -/
noncomputable def modulusTwoSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (b 1 n : ℚ)

private theorem coeff_transition (i j : Fin 7) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * f) =
      (evenDigit i j : ℚ) * PowerSeries.coeff n f +
        (oddDigit i j : ℚ) * PowerSeries.coeff n (PowerSeries.X * f) := by
  change PowerSeries.coeff n (((evenDigit i j : Series) +
    PowerSeries.X * (oddDigit i j : Series)) * f) = _
  rw [add_mul, mul_assoc, mul_left_comm PowerSeries.X]
  have cast (z : ℤ) : (z : Series) = PowerSeries.C (z : ℚ) := by
    simp only [map_intCast]
  rw [cast, cast]
  simp

private theorem V_recurrence :
    V = transition (PowerSeries.X : Series) *ᵥ (twice ∘ V) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, coeff_transition, V, PowerSeries.coeff_mk,
    Function.comp_apply]
  rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with he | ho
  · generalize n / 2 = m at he
    subst n
    have hvanish (j : Fin 7) :
        PowerSeries.coeff (2*m) (PowerSeries.X * twice (PowerSeries.mk fun n => digitVector n j)) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by omega, PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, add_zero, expand, twice, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_mk]
    exact congrFun (digitVector_even m) i
  · generalize n / 2 = m at ho
    subst n
    have hvanish (j : Fin 7) :
        PowerSeries.coeff (2*m+1) (twice (PowerSeries.mk fun n => digitVector n j)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul,
      expand, twice, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    exact congrFun (digitVector_odd m) i

private theorem map_constraints {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (constraints x).map f = constraints (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constraints, show f 2 = 2 from map_ofNat f 2]

private theorem eq_zero_of_expand_eq_self (f : Series) (h : f = twice f)
    (h₀ : PowerSeries.coeff 0 f = 0) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h₀
    rw [h, twice, expand, PowerSeries.coeff_expand]
    split_ifs
    · exact ih _ (by omega)
    · rfl

private theorem V_constraints : constraints (PowerSeries.X : Series) *ᵥ V = 0 := by
  let x : Series := PowerSeries.X
  let w := constraints x *ᵥ V
  have hw : w = twice ∘ w := by
    dsimp only [w]
    funext i
    change _ = twice.toRingHom _
    rw [RingHom.map_mulVec twice.toRingHom, map_constraints]
    change _ = (constraints (twice x) *ᵥ (twice ∘ V)) i
    rw [show twice x = x^2 from PowerSeries.expand_X ..]
    conv_lhs => rw [V_recurrence]
    rw [mulVec_mulVec, constraints_transition]
  funext i
  apply eq_zero_of_expand_eq_self (w i) (congrFun hw i)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.constantCoeff ((constraints x *ᵥ V) i) = 0
  rw [RingHom.map_mulVec PowerSeries.constantCoeff, map_constraints]
  have hv : PowerSeries.constantCoeff ∘ V = fun i => (initial i : ℚ) := by
    funext j
    rw [Function.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [V] using congrFun digitVector_zero j
  rw [hv]
  fin_cases i <;> norm_num [x, constraints, initial, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem V_lift : V = lift (PowerSeries.X : Series) *ᵥ U :=
  lift_of_constraints _ _ V_constraints

private theorem U_recurrence :
    U = reduced (PowerSeries.X : Series) *ᵥ (twice ∘ U) := by
  have hl : (lift (PowerSeries.X : Series)).map twice = lift (PowerSeries.X ^ 2) := by
    ext i j
    have hTwo : twice (2 : Series) = 2 := map_ofNat twice 2
    fin_cases i <;> fin_cases j <;>
      simp [lift, hTwo, show twice (PowerSeries.X : Series) = PowerSeries.X^2 from
        PowerSeries.expand_X ..]
  funext i
  change V (keep i) = _
  conv_lhs => rw [V_recurrence]
  have hV : twice ∘ V = lift (PowerSeries.X ^ 2 : Series) *ᵥ (twice ∘ U) := by
    conv_lhs => rw [V_lift]
    funext j
    change twice.toRingHom _ = _
    rw [RingHom.map_mulVec twice.toRingHom]
    exact congrArg (fun A => (A *ᵥ _) j) hl
  rw [hV, mulVec_mulVec, ← projected_transition]
  rfl

private theorem series_output :
    modulusTwoSeries = output (PowerSeries.X : Series) ⬝ᵥ U := by
  have hread : modulusTwoSeries = ![1,0,1,0,1,0,1] ⬝ᵥ V := by
    ext n
    simp only [modulusTwoSeries, dotProduct, map_sum, V, PowerSeries.coeff_mk]
    simp [Fin.sum_univ_succ]
    have h := (coordinates_read (liftedState (r := 1) (by decide) n)).trans
      (readState_liftedState (by decide) n)
    simpa [readCoordinates, digitVector, dotProduct, Fin.sum_univ_succ] using h.symm
  rw [hread, V_lift, dotProduct_mulVec, read_lift]

/-! ## Cartier sections of polynomial relations -/

private abbrev emb : Poly →+* Series := Polynomial.coeToPowerSeries.ringHom

private noncomputable def sectionPoly {d : ℕ} (r : Fin d) (p : Poly) : Poly :=
  PowerSeries.trunc (p.natDegree + 1) (PowerSeries.mk fun n => p.coeff (d*n + r.val))

private theorem coeff_sectionPoly {d : ℕ} (r : Fin d) (p : Poly) (n : ℕ) :
    (sectionPoly r p).coeff n = p.coeff (d*n + r.val) := by
  rw [sectionPoly, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · apply Eq.symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt r.isLt)
    have hm : n ≤ d*n := by simpa using Nat.mul_le_mul_right n hd
    omega

private theorem coeff_shift_expand {d : ℕ} (r s : Fin d) (n : ℕ) (f : Series) :
    PowerSeries.coeff (d*n + s.val)
      (PowerSeries.X ^ r.val * expand d (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt r.isLt)) f) =
        if r = s then PowerSeries.coeff n f else 0 := by
  by_cases h : r = s
  · subst r
    rw [ite_eq_left rfl, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]
  rw [ite_eq_right h, PowerSeries.coeff_X_pow_mul']
  split_ifs with hr
  swap
  · rfl
  apply PowerSeries.coeff_expand_of_not_dvd
  rintro ⟨k, hk⟩
  have hsum : d*n + s.val = d*k + r.val := by omega
  have hmod (m : ℕ) (t : Fin d) : (d*m + t.val) % d = t.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt t.isLt]
  apply h
  apply Fin.ext
  rw [← hmod n s, ← hmod k r, hsum]

private theorem section_decomposition {d : ℕ} (hd : d ≠ 0) (p : Poly) :
    emb p = ∑ r : Fin d, PowerSeries.X ^ r.val * expand d hd (emb (sectionPoly r p)) := by
  ext n
  let s : Fin d := ⟨n % d, Nat.mod_lt _ (by omega)⟩
  have hn : d * (n/d) + s.val = n := by
    exact Nat.div_add_mod n d
  rw [← hn]
  simp only [map_sum, coeff_shift_expand]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  simp [emb, coeff_sectionPoly]

private theorem section_relation {d : ℕ} (hd : d ≠ 0) {ι : Type*} [Fintype ι]
    (r : Fin d) (p : ι → Poly) (u : ι → Series)
    (h : (emb ∘ p) ⬝ᵥ (expand d hd ∘ u) = 0) :
    (emb ∘ sectionPoly r ∘ p) ⬝ᵥ u = 0 := by
  classical
  have hsplit (i : ι) : emb (p i) * expand d hd (u i) =
      ∑ s : Fin d, PowerSeries.X ^ s.val *
        expand d hd (emb (sectionPoly s (p i)) * u i) := by
    conv_lhs => rw [section_decomposition hd (p i)]
    rw [Finset.sum_mul]
    simp only [map_mul, mul_assoc]
  ext n
  have hn := congrArg (PowerSeries.coeff (d*n + r.val)) h
  simp only [dotProduct, Function.comp_apply, hsplit, map_sum, coeff_shift_expand, map_zero] at hn
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hn
  simpa only [dotProduct, Function.comp_apply, map_sum, map_zero] using hn

private theorem eq_zero_of_sections {d : ℕ} (hd : d ≠ 0) (p : Poly)
    (h : ∀ r : Fin d, sectionPoly r p = 0) : p = 0 := by
  apply Polynomial.coe_injective ℚ
  change emb p = emb 0
  rw [section_decomposition hd p]
  simp [h]

private theorem vecMul_eq_zero_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [IsDomain R] {A : Matrix ι ι R} (hA : A.det ≠ 0)
    {p : ι → R} (hp : p ᵥ* A = 0) : p = 0 := by
  have h := congrArg (fun v => v ᵥ* A.adjugate) hp
  rw [vecMul_vecMul, mul_adjugate, zero_vecMul, vecMul_smul, vecMul_one] at h
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_left hA

private theorem section_degree (r : Fin 2) (p : Poly) (D : ℕ)
    (hp : p.natDegree ≤ D + 3) :
    (sectionPoly r p).natDegree ≤ (D + 3)/2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sectionPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

set_option maxHeartbeats 800000 in
private theorem reduced_degree (i j : Fin 5) : (reduced (Polynomial.X : Poly) i j).natDegree ≤ 3 := by
  fin_cases i <;> fin_cases j <;> norm_num [reduced, Polynomial.natDegree_neg,
    Polynomial.natDegree_pow]
  all_goals
    repeat' apply Polynomial.natDegree_add_le_of_degree_le
    all_goals norm_num [Polynomial.natDegree_pow]

private theorem reduced_det_ne_zero : (reduced (Polynomial.X : Poly)).det ≠ 0 := by
  intro h
  have hh := congrArg (Polynomial.eval (1 : ℚ)) h
  norm_num [det_reduced] at hh

private theorem map_reduced {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (reduced x).map f = reduced (f x) := by
  funext i j
  have hTwo : f 2 = 2 := map_ofNat f 2
  fin_cases i <;> fin_cases j <;> simp [reduced, hTwo]

private theorem relation_after_transition (p : Fin 5 → Poly) (h : (emb ∘ p) ⬝ᵥ U = 0) :
    (emb ∘ (p ᵥ* reduced (Polynomial.X : Poly))) ⬝ᵥ (twice ∘ U) = 0 := by
  have hp : emb ∘ (p ᵥ* reduced (Polynomial.X : Poly)) =
      (emb ∘ p) ᵥ* reduced (PowerSeries.X : Series) := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_reduced]
    simp [emb]
  rw [hp, ← dotProduct_mulVec, ← U_recurrence]
  exact h

/-! ## Observations at a common level of substitution -/

private def observation {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Matrix (Fin (s+1)) (Fin 5) R
  | 0 => of fun _ => output x
  | s+1 => of <| Fin.snoc (fun i => observation x s i ᵥ* reduced (x^(2^s)))
      (output (x^(2^(s+1))))

private theorem map_output {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : f ∘ output x = output (f x) := by
  funext i
  have hTwo : f 2 = 2 := map_ofNat f 2
  fin_cases i <;> simp [output, hTwo]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) :
    (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    exact congrFun (map_output f x) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_last]
      rw [← map_pow]
      exact congrFun (map_output f (x^(2^(s+1)))) j
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [RingHom.map_vecMul, map_reduced, map_pow]
      exact congrArg (fun A : Matrix (Fin (s+1)) (Fin 5) S => (A k ᵥ* _) j) ih

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s+1)).submatrix Fin.castSucc id =
      observation x s * reduced (x^(2^s)) := by
  funext i j
  simp [Matrix.submatrix_apply, observation, vecMul, Matrix.mul_apply, dotProduct]

private noncomputable abbrev dilate (s : ℕ) : Series →ₐ[ℚ] Series :=
  expand (2^s) (pow_ne_zero _ (by decide))

private theorem dilate_succ (s : ℕ) (f : Series) : dilate (s+1) f = dilate s (twice f) := by
  simpa only [dilate, twice, expand, pow_succ] using
    PowerSeries.expand_mul (2^s) (pow_ne_zero _ (by decide)) 2 (by decide) f

private theorem dilate_X (s : ℕ) : dilate s PowerSeries.X = PowerSeries.X ^ (2^s) :=
  PowerSeries.expand_X ..

private theorem dilate_U (s : ℕ) : dilate s ∘ U =
    reduced ((PowerSeries.X : Series)^(2^s)) *ᵥ (dilate (s+1) ∘ U) := by
  funext i
  change (dilate s).toRingHom (U i) = _
  conv_lhs => rw [U_recurrence]
  rw [RingHom.map_mulVec, map_reduced]
  change (reduced (dilate s PowerSeries.X) *ᵥ _) i = _
  rw [dilate_X]
  have h : (dilate s).toRingHom ∘ (twice ∘ U) = dilate (s+1) ∘ U :=
    funext fun j => (dilate_succ s (U j)).symm
  rw [h]

private theorem dilate_output (s : ℕ) : dilate s modulusTwoSeries =
    output ((PowerSeries.X : Series)^(2^s)) ⬝ᵥ (dilate s ∘ U) := by
  conv_lhs => rw [series_output]
  change (dilate s).toRingHom (_ ⬝ᵥ _) = _
  rw [RingHom.map_dotProduct, map_output]
  change output (dilate s PowerSeries.X) ⬝ᵥ _ = _
  rw [dilate_X]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s+1)) :
    dilate i.val modulusTwoSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ U) := by
  induction s with
  | zero =>
    have hi : i.val = 0 := Nat.lt_succ_iff.mp i.isLt |> Nat.eq_zero_of_le_zero
    rw [hi]
    change dilate 0 modulusTwoSeries = output PowerSeries.X ⬝ᵥ (dilate 0 ∘ U)
    simpa only [pow_zero, pow_one] using dilate_output 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hrow : observation (PowerSeries.X : Series) (s+1) (Fin.last (s+1)) =
          output (PowerSeries.X^(2^(s+1))) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_last]
      rw [hrow, Fin.val_last]
      exact dilate_output (s+1)
    · have hrow : observation (PowerSeries.X : Series) (s+1) k.castSucc =
          observation (PowerSeries.X : Series) s k ᵥ* reduced (PowerSeries.X^(2^s)) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, ih k, hrow]
      conv_lhs => rw [dilate_U s]
      rw [dotProduct_mulVec]

private theorem map_observation_series (s : ℕ) :
    (observation (Polynomial.X : Poly) s).map emb =
      observation (PowerSeries.X : Series) s := by
  rw [map_observation, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem scalar_relation (s : ℕ) (p : Fin (s+1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val modulusTwoSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ U) := by
  have hp : emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s) =
      (emb ∘ p) ᵥ* observation (PowerSeries.X : Series) s := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_observation_series]
  rw [hp, ← dotProduct_mulVec]
  congr 1
  exact funext (observation_series s)

/-! ## The cofactor operator -/

private noncomputable def paddedObservation : Matrix (Fin 6) (Fin 6) Poly :=
  of fun i => Fin.cons 0 (observation (Polynomial.X : Poly) 5 i)

/-- Order-five operator obtained by signed maximal minors of the six observation rows. -/
noncomputable def modulusTwoOperator (i : Fin 6) : Polynomial ℚ :=
  paddedObservation.adjugate 0 i

private theorem operator_mul_observation :
    modulusTwoOperator ᵥ* observation (Polynomial.X : Poly) 5 = 0 := by
  have hdet : paddedObservation.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; rfl)
  have h := Matrix.adjugate_mul paddedObservation
  rw [hdet, zero_smul] at h
  funext j
  exact congrFun (congrFun h 0) j.succ

private theorem operator_last_formula :
    modulusTwoOperator (Fin.last 5) =
      -(observation (Polynomial.X : Poly) 4).det *
        (reduced ((Polynomial.X : Poly)^(2^4))).det := by
  rw [modulusTwoOperator, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : paddedObservation.submatrix (Fin.last 5).succAbove (0 : Fin 6).succAbove =
      observation (Polynomial.X : Poly) 4 * reduced ((Polynomial.X : Poly)^(2^4)) := by
    rw [← observation_prefix]
    funext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      paddedObservation, of_apply, Fin.cons_succ, id_eq]
  rw [hsub, det_mul]
  norm_num

/-- A homogeneous relation of order k has a nonzero coefficient at the last dilation. -/
def HasHomogeneousMahlerOrder (f : PowerSeries ℚ) (k : ℕ) : Prop :=
  ∃ p : Fin (k+1) → Polynomial ℚ, p (Fin.last k) ≠ 0 ∧
    (∑ i : Fin (k+1), (p i : PowerSeries ℚ) *
      PowerSeries.expand (2^i.val) (pow_ne_zero _ (by decide)) f) = 0


/-! ## The coefficient test through degree three -/

private def digitSampleArray : ℕ → ℕ → Array ℤ
  | 0, _ => Array.ofFn initial
  | t+1, n =>
    let prev := digitSampleArray t (n/2)
    Array.ofFn ((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      fun i => prev.getD (i : Fin 7).val 0)

private def digitSample (t n : ℕ) (i : Fin 7) : ℤ :=
  (digitSampleArray t n).getD i.val 0

private theorem digitSample_succ (t n : ℕ) :
    digitSample (t+1) n = (if n % 2 = 0 then evenDigit else oddDigit) *ᵥ digitSample t (n/2) := by
  funext i
  simp [digitSample, digitSampleArray, Array.getD]
  rfl

private theorem digitSample_eq (t n : ℕ) (hn : n < 2^t) :
    (fun i => (digitSample t n i : ℚ)) = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    simpa [digitSample, digitSampleArray, Array.getD] using (congrFun digitVector_zero i).symm
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    rw [digitSample_succ]
    funext i
    change (Int.castRingHom ℚ) (((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      digitSample t (n/2)) i) = digitVector n i
    rw [RingHom.map_mulVec]
    have hcast : (Int.castRingHom ℚ) ∘ digitSample t (n/2) = digitVector (n/2) := ih _ hm
    rw [hcast]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h]
      change (rationalDigit evenDigit *ᵥ digitVector (n/2)) i = _
      rw [← digitVector_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h]
      change (rationalDigit oddDigit *ᵥ digitVector (n/2)) i = _
      rw [← digitVector_odd, show 2*(n/2)+1 = n by omega]

private def testIndex : Fin 20 → ℕ :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,20,21]

private def coefficientColumn : Fin 20 ≃ Fin 4 × Fin 5 := (finProdFinEquiv (m := 4) (n := 5)).symm

private def coefficientTest : Matrix (Fin 20) (Fin 20) ℤ :=
  of fun i j =>
    if (coefficientColumn j).1.val ≤ testIndex i then
      digitSample 5 (testIndex i - (coefficientColumn j).1.val) (keep ((coefficientColumn j).2))
    else 0

private theorem testIndex_lt (i : Fin 20) : testIndex i < 2^5 := by
  fin_cases i <;> decide

private theorem coefficientTest_entry (i j : Fin 20) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val) (U ((coefficientColumn j).2))
      else 0 := by
  unfold coefficientTest
  dsimp only [Matrix.of_apply]
  split_ifs with h
  · rw [U, V, PowerSeries.coeff_mk]
    exact congrFun (digitSample_eq 5 _ (lt_of_le_of_lt (Nat.sub_le ..) (testIndex_lt i))) _
  · simp

private theorem coeff_poly_mul_of_degree_le_three (p : Poly) (hp : p.natDegree ≤ 3)
    (f : Series) (n : ℕ) :
    PowerSeries.coeff n (emb p * f) =
      ∑ j : Fin 4, p.coeff j.val * if j.val ≤ n then PowerSeries.coeff (n-j.val) f else 0 := by
  have hx : emb p = ∑ j : Fin 4, PowerSeries.C (p.coeff j.val) * PowerSeries.X ^ j.val := by
    have h := p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
    rw [← Fin.sum_univ_eq_sum_range] at h
    conv_lhs => rw [h]
    simp [emb]
  rw [hx, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem bounded_relation_zero (hdet : coefficientTest.det = -98304) (p : Fin 5 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 3) (hp : (emb ∘ p) ⬝ᵥ U = 0) : p = 0 := by
  let A := coefficientTest.map (Int.castRingHom ℚ)
  let v : Fin 20 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix coefficientTest).det ≠ _
    rw [← RingHom.map_det, hdet]
    norm_num
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      coeff_poly_mul_of_degree_le_three _ (hdegree _)] at h
    change (∑ j : Fin 20, (coefficientTest i j : ℚ) * v j) = 0
    simp only [v, coefficientTest_entry, mul_comm (ite _ _ _) (_ : ℚ)]
    rw [← coefficientColumn.symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact h
  have hv : v = 0 :=
    vecMul_eq_zero_of_det_ne_zero (by simpa using hA : Aᵀ.det ≠ 0)
      (by simpa only [vecMul_transpose] using hAv)
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n < 4
  · have he := congrFun hv (coefficientColumn.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegree i) (by omega))

/-! ## Descent and minimality -/

private theorem independent_U (hdet : coefficientTest.det = -98304) (p : Fin 5 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ U = 0) : p = 0 := by
  suffices hb : ∀ (D : ℕ) (r : Fin 5 → Poly), (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ U = 0 → r = 0 by
    exact hb (∑ i : Fin 5, (p i).natDegree) p
      (fun i => Finset.single_le_sum (f := fun j : Fin 5 => (p j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrU
    by_cases hD : D ≤ 3
    · exact bounded_relation_zero hdet r (fun i => (hr i).trans hD) hrU
    let q := r ᵥ* reduced (Polynomial.X : Poly)
    have hq (i : Fin 5) : (q i).natDegree ≤ D+3 := by
      change (∑ j : Fin 5, r j * reduced (Polynomial.X : Poly) j i).natDegree ≤ D+3
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hr j) (reduced_degree j i)
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 := by
      apply ih ((D+3)/2) (by omega)
      · intro i
        exact section_degree k _ _ (hq i)
      · exact section_relation (by decide) k q U (relation_after_transition r hrU)
    apply vecMul_eq_zero_of_det_ne_zero reduced_det_ne_zero
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

private theorem independent_dilated_U (hdet : coefficientTest.det = -98304) (s : ℕ)
    (p : Fin 5 → Poly) (hp : (emb ∘ p) ⬝ᵥ (dilate s ∘ U) = 0) : p = 0 := by
  let hd : 2^s ≠ 0 := pow_ne_zero _ (by decide)
  have hs (r : Fin (2^s)) : sectionPoly r ∘ p = 0 :=
    independent_U hdet _ (section_relation hd r p U hp)
  funext i
  exact eq_zero_of_sections hd _ (fun r => congrFun (hs r) i)

private theorem independent_observations (hdet : coefficientTest.det = -98304)
    (hObs : (observation (Polynomial.X : Poly) 4).det ≠ 0) (p : Fin 5 → Poly)
    (h : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val modulusTwoSeries) = 0) : p = 0 := by
  apply vecMul_eq_zero_of_det_ne_zero hObs
  exact independent_dilated_U hdet 4 _ ((scalar_relation 4 p).symm.trans h)

private theorem no_order_lt_five (hdet : coefficientTest.det = -98304)
    (hObs : (observation (Polynomial.X : Poly) 4).det ≠ 0) (k : ℕ) (hk : k < 5)
    (h : HasHomogeneousMahlerOrder modulusTwoSeries k) : False := by
  obtain ⟨p, hlast, hp⟩ := h
  let q : Fin 5 → Poly := fun i => if hi : i.val < k+1 then p ⟨i.val, hi⟩ else 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val modulusTwoSeries) = 0 := by
    let e : Fin (k+1) ↪ Fin 5 := Fin.castLEEmb (by omega)
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have hle (i : Fin (k+1)) : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      simpa [q, e, emb, dilate, expand, hle] using hp
    · intro i _ hi
      have hlt : ¬ i.val < k+1 := by
        intro h
        apply hi
        exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [q, show ¬ i.val ≤ k by omega, emb]
  have hzero := congrFun (independent_observations hdet hObs q hq) (⟨k, hk⟩ : Fin 5)
  apply hlast
  simpa [q, Fin.last] using hzero

private theorem operator_relation :
    (emb ∘ modulusTwoOperator) ⬝ᵥ (fun i => dilate i.val modulusTwoSeries) = 0 := by
  rw [scalar_relation, operator_mul_observation]
  simp [dotProduct, emb]


/-! ## Kernel computation of the two finite determinants -/

open private BirdDet.birdDetSpec_eq_det from Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

private def storeMatrix {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Array (Array R) :=
  Array.ofFn fun i => Array.ofFn (A i)

private def loadMatrix {R : Type*} [Zero R] {n : ℕ} (a : Array (Array R)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (a.getD i.val #[]).getD j.val 0

private theorem load_store {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    loadMatrix (storeMatrix A) = A := by
  ext i j
  simp [loadMatrix, storeMatrix, Array.getD]

private def birdIter {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ℕ → Array (Array R)
  | 0 => storeMatrix A
  | t+1 => storeMatrix (BirdDet.Spec.stepEntry A (loadMatrix (birdIter A t)))

private theorem load_birdIter {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    loadMatrix (birdIter A t) = (BirdDet.Spec.stepEntry A)^[t] A := by
  induction t with
  | zero => simp [birdIter, load_store]
  | succ t ih => rw [birdIter, load_store, ih, Function.iterate_succ_apply']

private theorem det_small {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.det = (-1)^n * loadMatrix (n := n+1) (birdIter (loadMatrix (n := n+1) (storeMatrix A)) n) 0 0 := by
  rw [load_store, BirdDet.birdDetSpec_eq_det, BirdDet.Spec.birdDetSpec_succ, load_birdIter]


/-- Row swaps put usable pivots on the diagonal of the coefficient test. -/
private def pivotOrder : Equiv.Perm (Fin 20) :=
  Equiv.swap 0 3 *
  Equiv.swap 1 3 *
  Equiv.swap 2 5 *
  Equiv.swap 6 7 *
  Equiv.swap 8 15 *
  Equiv.swap 9 10 *
  Equiv.swap 11 15 *
  Equiv.swap 13 16 *
  Equiv.swap 14 15 *
  Equiv.swap 16 17

/-- Integer row multipliers for an exact triangularization certificate. -/
private def elimination : Matrix (Fin 20) (Fin 20) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -2, -5, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 2, -2, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -5, 0, 0, -2, 0, 0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0;
     6, 14, 0, 0, 0, 0, 0, -5, 0, 2, -6, 0, -1, 0, 2, 0, 0, 0, 0, 0;
     -3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     9, -6, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -3, 1, 0, 0, 0;
     0, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     22, -18, 0, 0, 0, 0, 0, 10, 0, -8, 5, 0, -5, 0, 0, -9, -2, 0, 5, 0;
     8, -24, 0, 14, 0, 0, 7, 0, 0, 0, 4, 0, 4, 0, -10, -4, 0, -7, -2, 6]

private def triangularTest : Matrix (Fin 20) (Fin 20) ℤ :=
  elimination * coefficientTest.submatrix pivotOrder id

private def checkTriangle (A : Matrix (Fin 20) (Fin 20) ℤ) (upper : Bool) : Bool :=
  (List.finRange 20).all fun i => (List.finRange 20).all fun j =>
    if (if upper then j < i else i < j) then A i j == 0 else true

private theorem checkTriangle_spec (A : Matrix (Fin 20) (Fin 20) ℤ) (upper : Bool)
    (h : checkTriangle A upper = true) (i j : Fin 20)
    (hij : if upper then j < i else i < j) : A i j = 0 := by
  have hi := List.all_eq_true.mp h i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  simpa [hij] using hj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem lower_elimination : elimination.IsLowerTriangular := by
  have h : checkTriangle elimination false = true := by decide +kernel
  intro i j hij
  exact checkTriangle_spec _ false h i j hij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem upper_test : triangularTest.IsUpperTriangular := by
  have h : checkTriangle triangularTest true = true := by decide +kernel
  intro i j hij
  exact checkTriangle_spec _ true h i j hij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem elimination_diag : (∏ i : Fin 20, elimination i i) = 60 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem test_diag : (∏ i : Fin 20, triangularTest i i) = -5898240 := by
  decide +kernel

private theorem coefficientTest_det : coefficientTest.det = -98304 := by
  have hsign : Equiv.Perm.sign pivotOrder = 1 := by
    simp [pivotOrder, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  have h := det_of_isUpperTriangular upper_test
  rw [test_diag, triangularTest, det_mul, det_permute, hsign,
    det_of_isLowerTriangular elimination lower_elimination, elimination_diag] at h
  norm_num at h
  linarith

set_option cbv.maxSteps 200000 in
private theorem observation_integer_det : (observation (1 : ℤ) 4).det = 6 := by
  rw [det_small]
  cbv


private theorem observation_at_one :
    Polynomial.eval 1 (observation (Polynomial.X : Poly) 4).det = 6 := by
  change (Polynomial.evalRingHom (1 : ℚ)) _ = _
  rw [RingHom.map_det]
  change ((observation (Polynomial.X : Poly) 4).map (Polynomial.evalRingHom (1 : ℚ))).det = _
  rw [map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [← show (Int.castRingHom ℚ) (1 : ℤ) = 1 from map_one _,
    ← map_observation]
  change ((Int.castRingHom ℚ).mapMatrix (observation (1 : ℤ) 4)).det = _
  rw [← RingHom.map_det, observation_integer_det]
  norm_num

private theorem observation_det_ne_zero : (observation (Polynomial.X : Poly) 4).det ≠ 0 := by
  intro h
  have he := observation_at_one
  rw [h, Polynomial.eval_zero] at he
  norm_num at he

private theorem operator_last_at_one :
    (modulusTwoOperator (Fin.last 5)).eval 1 = -36 := by
  rw [operator_last_formula, Polynomial.eval_mul, Polynomial.eval_neg, observation_at_one, det_reduced]
  norm_num

set_option maxRecDepth 2000 in
private theorem order_five : HasHomogeneousMahlerOrder modulusTwoSeries 5 := by
  refine ⟨modulusTwoOperator, ?_, ?_⟩
  · intro h
    have he := operator_last_at_one
    rw [h, Polynomial.eval_zero] at he
    norm_num at he
  · simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
      using operator_relation

/-- The set of all homogeneous 2-Mahler orders of a rational formal series. -/
def homogeneousMahlerOrders (f : PowerSeries ℚ) : Set ℕ :=
  {k | HasHomogeneousMahlerOrder f k}

/-- Five is attained and every smaller homogeneous order is excluded. -/
theorem ding_q5_modulus_two : IsLeast (homogeneousMahlerOrders modulusTwoSeries) 5 := by
  refine ⟨order_five, ?_⟩
  intro k hk
  by_contra! h
  exact no_order_lt_five coefficientTest_det observation_det_ne_zero k h hk

end D5.S1.Recurrence.DingDualIndicator
