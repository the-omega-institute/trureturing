/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The nonabelian order-six Cayley walk realizes Song's complete six-point grid. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Witness
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongQuestion4
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
The connected oriented Cayley witness for the six-point case of Song Question 4.
https://arxiv.org/html/2610.08333v1#Thmquestion4
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix

open Quaternion SongQuestion4

private noncomputable local instance : DecidableEq Q := Classical.decEq Q
private noncomputable local instance : Fintype Q := @Fintype.ofFinite Q q_finite
private local instance : DecidableEq Witness.D := (inferInstance : DecidableEq Abelian.D)
private local instance : Fintype Witness.D := (inferInstance : Fintype Abelian.D)

section Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exp_mulVec_eigen (A : Matrix V V ℂ) (v : V → ℂ) (a : ℂ)
    (hv : A *ᵥ v = a • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp a • v := by
  let M : Matrix V V ℂ := Matrix.of fun i _ => v i
  have h : SemiconjBy M (Matrix.diagonal (fun _ : V => a)) A := by
    change M * Matrix.diagonal (fun _ : V => a) = A * M
    ext i j
    rw [Matrix.mul_diagonal]
    have hi := congrFun hv i
    change (A *ᵥ v) i = a * v i at hi
    simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hi.symm
  have he := h.exp_right
  change M * NormedSpace.exp (Matrix.diagonal (fun _ : V => a)) = NormedSpace.exp A * M at he
  rw [Matrix.exp_diagonal] at he
  ext i
  have hi := congrArg (fun X : Matrix V V ℂ => X i i) he
  simp only [Matrix.mul_diagonal] at hi
  change (NormedSpace.exp A *ᵥ v) i = Complex.exp a * v i
  simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Complex.exp_eq_exp_ℂ, mul_comm]
    using hi.symm

end Matrix

section Cayley

variable {V : Type*} [Group V] [Fintype V] [DecidableEq V]

private theorem rowShift_character (χ : V → ℂ) (hχ : ∀ x y, χ (x * y) = χ x * χ y)
    (g : V) :
    Complex.ofRealHom.mapMatrix (Product.rowShift g) *ᵥ χ = χ g • χ := by
  change (Product.rowShift g).map Complex.ofReal *ᵥ χ = _
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Product.rowShift, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hχ, mul_comm]

omit [DecidableEq V] in
private theorem skewAdj_character (S : Finset V) (χ : V → ℂ)
    (hχ : ∀ x y, χ (x * y) = χ x * χ y) :
    (Product.skewAdj (S : Set V)).map Complex.ofReal *ᵥ χ =
      (∑ g ∈ S, (χ g - χ (g⁻¹))) • χ := by
  classical
  change Complex.ofRealHom.mapMatrix (Product.skewAdj (S : Set V)) *ᵥ χ = _
  rw [Product.skewAdj_eq_sum_rowShift, map_sum, Matrix.sum_mulVec]
  simp only [map_sub, Matrix.sub_mulVec, rowShift_character χ hχ, sub_smul, Finset.sum_smul]

end Cayley

private noncomputable def root : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem root_sq : root ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [root, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem root_cube : root ^ 3 = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pow_succ, root_sq]
  apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im] <;> nlinarith

private def coord (d : Abelian.D) : ZMod 3 := d.2.1

private def projection (g : Witness.G) : ZMod 3 := coord g.2.toAdd

private noncomputable def characterValue (k : ZMod 3) : ℂ := root ^ k.val

private theorem characterValue_add (k l : ZMod 3) :
    characterValue (k + l) = characterValue k * characterValue l := by
  simp only [characterValue, ZMod.val_add, ← pow_add]
  calc
    _ = root ^ ((k.val + l.val) % 3) * (root ^ 3) ^ ((k.val + l.val) / 3) := by
      rw [root_cube, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private noncomputable def character (g : Witness.G) : ℂ := characterValue (projection g)

private theorem character_mul (x y : Witness.G) : character (x * y) = character x * character y :=
  characterValue_add (projection x) (projection y)

private theorem character_cube (g : Witness.G) : character g ^ 3 = 1 := by
  change (root ^ (projection g).val) ^ 3 = 1
  rw [← pow_mul, mul_comm, pow_mul, root_cube, one_pow]

private abbrev Index := Abelian.H × Abelian.H × Bool

private def projectedCount (k : ZMod 3) : ℕ :=
  (Finset.univ.filter (fun j : Index => coord (Abelian.connection j) = k)).card

private theorem projectedCounts :
    ∀ k : ZMod 3, projectedCount k = if k = 0 then 16 else if k = 1 then 10 else 6 := by
  decide

private theorem projectedCharacterSum :
    (∑ j : Index, (characterValue (coord (Abelian.connection j)) -
      characterValue (-coord (Abelian.connection j)))) =
      4 * (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j : Index => coord (Abelian.connection j))]
  have h (k : ZMod 3) :
      (∑ j ∈ Finset.univ with coord (Abelian.connection j) = k,
        (characterValue (coord (Abelian.connection j)) -
          characterValue (-coord (Abelian.connection j)))) =
        projectedCount k • (characterValue k - characterValue (-k)) := by
    rw [projectedCount, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  simp only [h]
  change (∑ k : Fin 3, projectedCount k • (characterValue k - characterValue (-k))) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change projectedCount 0 • (characterValue 0 - characterValue 0) +
    (projectedCount 1 • (characterValue 1 - characterValue 2) +
    (projectedCount 2 • (characterValue 2 - characterValue 1) + 0)) = _
  have h1 : projectedCount 1 = 10 := by rw [projectedCounts]; decide
  have h2 : projectedCount 2 = 6 := by rw [projectedCounts]; decide
  norm_num [h1, h2, nsmul_eq_mul, characterValue,
    show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide, root_sq]
  apply Complex.ext <;> simp [root, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring

private def leftAxis : Q ↪ Witness.G :=
  ⟨fun q => (q, 1), fun _ _ h => congrArg Prod.fst h⟩

private def rightAxis : Witness.D ↪ Witness.G :=
  ⟨fun d => (1, d), fun _ _ h => congrArg Prod.snd h⟩

private noncomputable def connectionFinset : Finset Witness.G :=
  Witness.qConnections.map leftAxis ∪ Witness.dConnections.map rightAxis

private theorem coe_connectionFinset :
    (connectionFinset : Set Witness.G) = Witness.connections := by
  ext ⟨q, d⟩
  change (q, d) ∈ connectionFinset ↔
    (q ∈ Witness.qConnections ∧ d = 1) ∨ (q = 1 ∧ d ∈ Witness.dConnections)
  rw [connectionFinset, Finset.mem_union]
  constructor
  · rintro (hm | hm)
    · obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hm
      change (a, (1 : Witness.D)) = (q, d) at he
      cases he
      exact Or.inl ⟨ha, rfl⟩
    · obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hm
      change ((1 : Q), a) = (q, d) at he
      cases he
      exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨hq, rfl⟩ | ⟨rfl, hd⟩)
    · exact Or.inl (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨d, hd, rfl⟩)

private theorem disjoint_axes :
    Disjoint (Witness.qConnections.map leftAxis) (Witness.dConnections.map rightAxis) := by
  rw [Finset.disjoint_left]
  intro g hg hg'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hg
  obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hg'
  have hq1 : q = 1 := (congrArg Prod.fst hd).symm
  subst q
  have hone : (1 : Witness.G) ∈ Witness.connections :=
    Or.inl ⟨hq, rfl⟩
  obtain ⟨_, _, _, ⟨horiented, _, _⟩, _⟩ := Witness.six_vertex_transfer
  exact horiented 1 hone (by simpa using hone)

private noncomputable abbrev A : Matrix Witness.G Witness.G ℝ :=
  Product.skewAdj Witness.connections

private noncomputable abbrev AC : Matrix Witness.G Witness.G ℂ := A.map Complex.ofReal

private theorem ternary_character_eigenvector :
    AC *ᵥ character = (4 * (Real.sqrt 3 : ℂ) * Complex.I) • character := by
  change (Product.skewAdj Witness.connections).map Complex.ofReal *ᵥ character = _
  rw [← coe_connectionFinset, skewAdj_character _ character character_mul]
  congr 1
  rw [connectionFinset, Finset.sum_union disjoint_axes, Finset.sum_map, Finset.sum_map]
  have hleft (q : Q) : character (leftAxis q) - character ((leftAxis q)⁻¹) = 0 := by
    change characterValue 0 - characterValue (-(0 : ZMod 3)) = 0
    rw [neg_zero, sub_self]
  simp only [hleft, Finset.sum_const_zero, zero_add]
  rw [Witness.dConnections, Finset.sum_image
    (Multiplicative.ofAdd.injective.comp Abelian.connection_injective).injOn]
  exact projectedCharacterSum

private theorem skewAdj_ones : AC *ᵥ (fun _ => (1 : ℂ)) = 0 := by
  change (Product.skewAdj Witness.connections).map Complex.ofReal *ᵥ (fun _ => (1 : ℂ)) = _
  rw [← coe_connectionFinset, skewAdj_character _ (fun _ => (1 : ℂ)) (by simp)]
  simp

local notation "U₆" => songWalk Witness.connections

private theorem adjacency_transpose : ACᵀ = -AC := by
  ext x y
  change (A y x : ℂ) = -(A x y : ℂ)
  rw [← Complex.ofReal_neg]
  congr 1
  classical
  simp only [Product.skewAdj, Matrix.of_apply]
  ring

private theorem songWalk_transpose (t : ℝ) : (U₆ t)ᵀ = U₆ (-t) := by
  rw [songWalk_eq_exp, songWalk_eq_exp, ← Matrix.exp_transpose, Matrix.transpose_smul,
    adjacency_transpose, Complex.ofReal_neg, smul_neg, neg_smul]

private theorem walk_character (t : ℝ) :
    U₆ t *ᵥ character =
      Complex.exp ((t : ℂ) * (4 * (Real.sqrt 3 : ℂ) * Complex.I)) • character := by
  rw [songWalk_eq_exp]
  apply exp_mulVec_eigen
  rw [Matrix.smul_mulVec, ternary_character_eigenvector, smul_smul]

private theorem transfer_time_multiple {t : ℝ} {u v : Witness.G} {γ : ℂ}
    (h : U₆ t *ᵥ Pi.single u 1 = Pi.single v γ) :
    ∃ n : ℤ, t = (n : ℝ) * Witness.τ := by
  have hγ := ((song_transfer_column_iff Witness.connections t u v γ).mp h).1
  have hp : ((U₆ t)ᵀ *ᵥ character) u = character v := by
    rw [Matrix.mulVec_transpose, ← dotProduct_single_one (character ᵥ* U₆ t) u,
      ← Matrix.dotProduct_mulVec, h, hγ, dotProduct_single_one]
  rw [songWalk_transpose, walk_character] at hp
  change Complex.exp ((↑(-t) : ℂ) * (4 * (Real.sqrt 3 : ℂ) * Complex.I)) * character u =
    character v at hp
  have hc := congrArg (fun z : ℂ => z ^ 3) hp
  simp only [mul_pow, character_cube, mul_one] at hc
  rw [← Complex.exp_nsmul] at hc
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hc
  have hi := congrArg Complex.im hn
  have ht : 3 * (-t * (4 * Real.sqrt 3)) = (n : ℝ) * (2 * Real.pi) := by
    simpa [nsmul_eq_mul, Complex.mul_im, Complex.mul_re, Complex.ofReal_neg] using hi
  refine ⟨-n, ?_⟩
  rw [Int.cast_neg, Witness.τ, ← mul_div_assoc]
  apply (eq_div_iff (by positivity : 6 * Real.sqrt 3 ≠ 0)).2
  linarith only [ht]

private theorem walk_int (n : ℤ) :
    walk Witness.connections ((n : ℝ) * Witness.τ) = Product.rowShift (Witness.shift ^ n) := by
  obtain ⟨_, _, _, _, _, hstep, _⟩ := Witness.six_vertex_transfer
  change walk Witness.connections Witness.τ = Product.rowShift Witness.shift at hstep
  rw [walk_zmul, hstep, rowShift_zpow]

/-- Exact times, destinations and phases in Song's convention. -/
theorem forward_transfer_iff (t : ℝ) (u v : Witness.G) (γ : ℂ) :
    songWalk Witness.connections t *ᵥ Pi.single u 1 = Pi.single v γ ↔
      ∃ n : ℤ, t = (n : ℝ) * Witness.τ ∧ v = u * Witness.shift ^ (-n) ∧ γ = 1 := by
  constructor
  · intro h
    obtain ⟨hγ, hshift⟩ := (song_transfer_column_iff Witness.connections t u v γ).mp h
    obtain ⟨n, rfl⟩ := transfer_time_multiple h
    have he := rowShift_injective ((walk_int n).symm.trans hshift)
    refine ⟨n, rfl, ?_, hγ⟩
    rw [_root_.zpow_neg, he, _root_.mul_inv_rev]
    simp
  · rintro ⟨n, rfl, rfl, rfl⟩
    apply (song_transfer_column_iff Witness.connections _ _ _ _).mpr
    refine ⟨rfl, (walk_int n).trans ?_⟩
    congr 1
    rw [_root_.mul_inv_rev, inv_mul_cancel_right, ← _root_.zpow_neg, neg_neg]

/-- The opposite sign in the propagator reverses the transfer destinations. -/
theorem inverse_transfer_iff (t : ℝ) (u v : Witness.G) (γ : ℂ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • hermitianAdj Witness.connections) *ᵥ
        Pi.single u 1 = Pi.single v γ ↔
      ∃ n : ℤ, t = (n : ℝ) * Witness.τ ∧ v = u * Witness.shift ^ n ∧ γ = 1 := by
  rw [positiveSignWalk_eq_songWalk_neg, forward_transfer_iff]
  constructor
  · rintro ⟨n, hn, hv, hγ⟩
    refine ⟨-n, ?_, hv, hγ⟩
    rw [Int.cast_neg, neg_mul, ← hn, neg_neg]
  · rintro ⟨n, hn, hv, hγ⟩
    refine ⟨-n, ?_, by simpa using hv, hγ⟩
    rw [Int.cast_neg, neg_mul, ← hn]

private theorem transfers_iff (t : ℝ) (u v : Witness.G) :
    SongTransfers Witness.connections t u v ↔
      ∃ n : ℤ, t = (n : ℝ) * Witness.τ ∧ v = u * Witness.shift ^ (-n) := by
  constructor
  · rintro ⟨γ, _, h⟩
    obtain ⟨n, ht, hv, _⟩ := (forward_transfer_iff t u v γ).mp h
    exact ⟨n, ht, hv⟩
  · rintro ⟨n, ht, hv⟩
    exact ⟨1, norm_one, (forward_transfer_iff t u v 1).mpr ⟨n, ht, hv, rfl⟩⟩

/-- The positive return period of the order-six witness. -/
noncomputable def period : ℝ := Real.pi / Real.sqrt 3

private theorem period_eq_six_tau : period = 6 * Witness.τ := by
  unfold period Witness.τ
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]

private theorem period_pos : 0 < period := by
  unfold period
  positivity

private theorem shift_zpow_one (n : ℤ) :
    Witness.shift ^ n = 1 ↔ (6 : ℤ) ∣ n := by
  obtain ⟨_, _, _, _, horder, _⟩ := Witness.six_vertex_transfer
  rw [← orderOf_dvd_iff_zpow_eq_one, horder]
  rfl

private theorem walk_return_iff (t : ℝ) :
    walk Witness.connections t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) * period := by
  rw [← song_return_iff_global Witness.connections t 1, transfers_iff]
  simp only [one_mul, _root_.zpow_neg, one_eq_inv, shift_zpow_one]
  constructor
  · rintro ⟨n, hn, ⟨k, rfl⟩⟩
    refine ⟨k, ?_⟩
    rw [hn, Int.cast_mul, period_eq_six_tau]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨6 * k, ?_, dvd_mul_right _ _⟩
    rw [period_eq_six_tau, Int.cast_mul]
    push_cast
    ring

/-- The least positive global return time is π/√3. -/
theorem least_global_period : MinimumGlobalPeriod Witness.connections period := by
  refine ⟨⟨period_pos, (walk_return_iff period).mpr ⟨1, by simp⟩⟩, ?_⟩
  rintro t ⟨ht, hwalk⟩
  obtain ⟨k, rfl⟩ := (walk_return_iff t).mp hwalk
  have hk : 0 < (k : ℝ) := pos_of_mul_pos_left ht period_pos.le
  have hk' : 0 < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  simpa using mul_le_mul_of_nonneg_right h1 period_pos.le

private theorem nonstationary (u : Witness.G) : Nonstationary Witness.connections u := by
  have hzero : (0 : ℝ) ∈ eigenvalueSupport Witness.connections u := by
    refine ⟨fun _ => 1, ?_, one_ne_zero⟩
    change (Complex.I • AC) *ᵥ (fun _ => (1 : ℂ)) = ((0 : ℝ) : ℂ) • (fun _ => 1)
    rw [Matrix.smul_mulVec, skewAdj_ones]
    simp
  have hnonzero : -4 * Real.sqrt 3 ∈ eigenvalueSupport Witness.connections u := by
    refine ⟨character, ?_, ?_⟩
    · change (Complex.I • AC) *ᵥ character = ((-4 * Real.sqrt 3 : ℝ) : ℂ) • character
      rw [Matrix.smul_mulVec, ternary_character_eigenvector, smul_smul]
      congr 1
      push_cast
      calc
        Complex.I * (4 * (Real.sqrt 3 : ℂ) * Complex.I) =
            4 * (Real.sqrt 3 : ℂ) * Complex.I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    · intro h
      have he := character_cube u
      rw [h] at he
      norm_num at he
  exact ⟨0, hzero, -4 * Real.sqrt 3, hnonzero, by positivity⟩

/-- Every source in the frozen connected oriented Cayley graph realizes the complete six-grid. -/
theorem connected_oriented_cayley_six_grid (u : Witness.G) :
    Realizes Witness.connections u period (grid 6 : Set TimeCircle) := by
  obtain ⟨_, _, _, ⟨hC, hconn, _⟩, _⟩ := Witness.six_vertex_transfer
  apply (realizes_iff_normalizedTimes Witness.connections u period _).mpr
  refine ⟨⟨hC, hconn⟩, nonstationary u, least_global_period, ?_⟩
  have hτ : Witness.τ ≠ 0 := by unfold Witness.τ; positivity
  have he : period = ((6 : ℕ) : ℝ) * Witness.τ := by
    simpa using period_eq_six_tau
  have ht (t : ℝ) :
      (∃ v : Witness.G, SongTransfers Witness.connections t u v) ↔
        ∃ n : ℤ, t = (n : ℝ) * Witness.τ := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨n, hn, _⟩ := (transfers_iff t u v).mp hv
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, (transfers_iff t u _).mpr ⟨n, hn, rfl⟩⟩
  rw [normalizedTimes_eq_grid_of_transfer_lattice Witness.connections u hτ (by decide) he ht]

end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix
