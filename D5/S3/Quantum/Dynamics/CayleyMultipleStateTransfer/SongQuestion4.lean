/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongQuestion4
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongQuestion4
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Song’s rational cosine condition restricts Cayley transfer times to five grids. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.CayleyProduct
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
Xingkun Song, *Perfect state transfer on mixed graphs: complete classes and transfer times*,
arXiv:2610.08333v1, Question 4 and Theorem 1.1(iv).
https://arxiv.org/html/2610.08333v1#Thmquestion4

On a Cayley graph a single transfer column determines the full walk as a right
shift with phase one. Modulo the least positive vertex period, transfer times
form a finite subgroup of the unit circle. The rational pairwise cosines in
condition (iv) restrict the order of this subgroup.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix NormedSpace
open scoped Matrix BigOperators

namespace SongQuestion4

open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product

abbrev TimeCircle := AddCircle (1 : ℝ)

/-- The subgroup of residues represented by integer multiples of 1/h. -/
noncomputable def grid (h : ℕ) : AddSubgroup TimeCircle :=
  AddSubgroup.zmultiples (((1 : ℝ) / h : ℝ) : TimeCircle)

/-- Song's condition (iv), quantified over real representatives of both residues. -/
def cosineCondition (Λ : Set TimeCircle) : Prop :=
  ∀ x y : ℝ, (x : TimeCircle) ∈ Λ → (y : TimeCircle) ∈ Λ →
    ∃ q : ℚ, Real.cos (2 * Real.pi * (x - y)) = (q : ℝ)

private theorem cos_sub_congr {x x' y y' : ℝ}
    (hx : (x' : TimeCircle) = (x : TimeCircle)) (hy : (y' : TimeCircle) = (y : TimeCircle)) :
    Real.cos (2 * Real.pi * (x' - y')) = Real.cos (2 * Real.pi * (x - y)) := by
  have hx0 : ((x' - x : ℝ) : TimeCircle) = 0 := by rw [AddCircle.coe_sub, hx, sub_self]
  have hy0 : ((y' - y : ℝ) : TimeCircle) = 0 := by rw [AddCircle.coe_sub, hy, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hx0
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hy0
  rw [zsmul_eq_mul, mul_one] at hm hn
  have he : 2 * Real.pi * (x' - y') =
      2 * Real.pi * (x - y) + ((m - n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [hm, hn]
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

theorem cosineCondition_iff_Ico (Λ : Set TimeCircle) :
    cosineCondition Λ ↔
      ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ Set.Ico (0 : ℝ) 1,
        (x : TimeCircle) ∈ Λ → (y : TimeCircle) ∈ Λ →
          ∃ q : ℚ, Real.cos (2 * Real.pi * (x - y)) = (q : ℝ) := by
  constructor
  · intro h x hx y hy hxΛ hyΛ
    exact h x y hxΛ hyΛ
  · intro h x y hx hy
    let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let x' := AddCircle.equivIco (1 : ℝ) 0 (x : TimeCircle)
    let y' := AddCircle.equivIco (1 : ℝ) 0 (y : TimeCircle)
    have hx' : ((x' : ℝ) : TimeCircle) = (x : TimeCircle) := AddCircle.coe_equivIco
    have hy' : ((y' : ℝ) : TimeCircle) = (y : TimeCircle) := AddCircle.coe_equivIco
    obtain ⟨q, hq⟩ := h x' (by simpa using x'.property) y' (by simpa using y'.property)
      (hx' ▸ hx) (hy' ▸ hy)
    exact ⟨q, (cos_sub_congr hx' hy').symm.trans hq⟩

theorem grid_card {h : ℕ} (hh : 0 < h) : Nat.card (grid h) = h := by
  rw [grid, Nat.card_zmultiples]
  exact AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hh

private theorem mem_grid_iff {h : ℕ} (hh : 0 < h) (x : TimeCircle) :
    x ∈ grid h ↔ h • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change (x : TimeCircle) ∈ grid h ↔ h • (x : TimeCircle) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      change n • (((1 : ℝ) / h : ℝ) : TimeCircle) = (x : TimeCircle) at hn
      have hgen : h • (((1 : ℝ) / h : ℝ) : TimeCircle) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [AddCircle.addOrderOf_period_div hh])
      have hz : h • (x : TimeCircle) = 0 := by
        rw [← hn, smul_comm, hgen, smul_zero]
      exact (AddCircle.coe_eq_zero_iff _).mp hz
    · rintro ⟨n, hn⟩
      apply AddSubgroup.mem_zmultiples_iff.mpr
      refine ⟨n, ?_⟩
      rw [← AddCircle.coe_zsmul]
      congr 1
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hn
      rw [zsmul_eq_mul]
      have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      rw [mul_one_div, eq_comm]
      apply (eq_div_iff hh').2
      rw [mul_comm x, ← hn]

theorem finite_subgroup_eq_grid (K : AddSubgroup TimeCircle) [Finite K] :
    K = grid (Nat.card K) := by
  have hh : 0 < Nat.card K := Nat.card_pos
  have hfin : Finite (grid (Nat.card K)) :=
    Nat.finite_of_card_ne_zero (by rw [grid_card hh]; exact hh.ne')
  apply AddSubgroup.eq_of_le_of_card_ge
  · intro x hx
    apply (mem_grid_iff hh x).mpr
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : K)))
  · rw [grid_card hh]

private theorem grid_denominator {h : ℕ} (hh : 0 < h)
    (hc : ∃ q : ℚ, Real.cos (2 * Real.pi / h) = (q : ℝ)) :
    h ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  by_cases h1 : h = 1
  · simp [h1]
  have h2 : (2 : ℚ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
  have hq : (0 : ℚ) < h := by positivity
  have hcos : ∃ q : ℚ, Real.cos (((2 / (h : ℚ) : ℚ) : ℝ) * Real.pi) = (q : ℝ) := by
    push_cast
    simpa [div_mul_eq_mul_div, mul_comm Real.pi] using hc
  have hn := niven_angle_div_pi_eq hcos
    (show 2 / (h : ℚ) ∈ Set.Icc 0 1 from ⟨by positivity, (div_le_one hq).2 h2⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
  rcases hn with he | he | he | he | he
  · exact False.elim ((div_pos (by norm_num) hq).ne' he)
  · right; right; right; right
    exact_mod_cast (show (h : ℚ) = 6 by linarith [(div_eq_iff hq.ne').mp he])
  · right; right; right; left
    exact_mod_cast (show (h : ℚ) = 4 by linarith [(div_eq_iff hq.ne').mp he])
  · right; right; left
    exact_mod_cast (show (h : ℚ) = 3 by linarith [(div_eq_iff hq.ne').mp he])
  · right; left
    exact_mod_cast (show (h : ℚ) = 2 by linarith [(div_eq_iff hq.ne').mp he])

private theorem finite_subgroup_necessity (K : AddSubgroup TimeCircle) [Finite K]
    (hc : cosineCondition (K : Set TimeCircle)) :
    ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), K = grid h := by
  have hh : 0 < Nat.card K := Nat.card_pos
  have hk := finite_subgroup_eq_grid K
  have hm : (((1 : ℝ) / Nat.card K : ℝ) : TimeCircle) ∈ K := by
    rw [show ∀ x, x ∈ K ↔ x ∈ grid (Nat.card K) from fun x => SetLike.ext_iff.mp hk x]
    exact AddSubgroup.mem_zmultiples (((1 : ℝ) / Nat.card K : ℝ) : TimeCircle)
  have hz : ((0 : ℝ) : TimeCircle) ∈ (K : Set TimeCircle) := by
    rw [AddCircle.coe_zero]
    exact K.zero_mem
  obtain ⟨q, hq⟩ := hc _ 0 hm hz
  refine ⟨Nat.card K, grid_denominator hh ⟨q, ?_⟩, hk⟩
  rwa [sub_zero, mul_one_div] at hq

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def walk (S : Set G) (t : ℝ) : Matrix G G ℝ := exp (t • skewAdj S)

private theorem walk_zero (S : Set G) : walk S 0 = 1 := by simp [walk]

theorem walk_add (S : Set G) (s t : ℝ) :
    walk S (s + t) = walk S s * walk S t := by
  unfold walk
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl (skewAdj S)).smul_left s).smul_right t

theorem walk_zmul (S : Set G) (n : ℤ) (t : ℝ) :
    walk S ((n : ℝ) * t) = (walk S t) ^ n := by
  rw [walk, mul_smul, Int.cast_smul_eq_zsmul ℝ, Matrix.exp_zsmul, walk]

omit [Fintype G] in
private theorem rowShift_one : rowShift (1 : G) = 1 := by
  ext x y
  simp [rowShift, Matrix.one_apply]

private theorem rowShift_mul (g h : G) : rowShift (g * h) = rowShift g * rowShift h := by
  ext x y
  simp only [rowShift, Matrix.of_apply, Matrix.mul_apply, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

/-- Row shifts compose under integer powers, with the same right-shift convention. -/
theorem rowShift_zpow (g : G) (n : ℤ) : rowShift (g ^ n) = rowShift g ^ n := by
  have hpow (m : ℕ) : rowShift (g ^ m) = rowShift g ^ m := by
    induction m with
    | zero => simp [rowShift_one]
    | succ m ih => rw [pow_succ, pow_succ, rowShift_mul, ih]
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← hpow]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← rowShift_mul, mul_inv_cancel, rowShift_one]

omit [Fintype G] in
theorem rowShift_injective : Function.Injective (rowShift (G := G)) := by
  intro g h he
  have hh := congrArg (fun A : Matrix G G ℝ => A 1 g) he
  by_contra hne
  simp [rowShift, Ne.symm hne] at hh

private theorem walk_left (S : Set G) (t : ℝ) (a x y : G) :
    walk S t (a * x) (a * y) = walk S t x y := by
  let e := (Equiv.mulLeft a).symm
  let f := (Matrix.reindexAlgEquiv ℝ ℝ e).toRingHom
  have apply_f (A : Matrix G G ℝ) (i j : G) : f A i j = A (a * i) (a * j) := rfl
  have hf : Continuous f :=
    continuous_matrix fun i j => by
      change Continuous (fun A : Matrix G G ℝ => f A i j)
      simp only [apply_f]
      exact continuous_apply_apply (a * i) (a * j)
  have hA : f (t • skewAdj S) = t • skewAdj S := by
    ext i j
    have hmul (v w : G) : (a * v)⁻¹ * (a * w) = v⁻¹ * w := by
      rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [apply_f, Matrix.smul_apply, Matrix.smul_apply]
    apply congrArg (t • ·)
    unfold skewAdj
    simp only [Matrix.of_apply]
    classical
    rw [hmul, hmul]
  have h : f (walk S t) = walk S t := by
    unfold walk
    open scoped Norms.Operator in
    exact (NormedSpace.map_exp f hf _).trans (congrArg exp hA)
  exact (apply_f (walk S t) x y).symm.trans (congrArg (fun A : Matrix G G ℝ => A x y) h)

omit [DecidableEq G] in
private theorem skewAdj_col_sum (S : Set G) (y : G) :
    ∑ x : G, skewAdj S x y = 0 := by
  classical
  let f : G → ℝ := fun x => if x ∈ S then 1 else 0
  change ∑ x : G, (f (x⁻¹ * y) - f (y⁻¹ * x)) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have h₁ : ∑ x : G, f (x⁻¹ * y) = ∑ x : G, f x := by
    simpa using ((Equiv.mulLeft y⁻¹).trans (Equiv.inv G)).sum_comp f
  have h₂ : ∑ x : G, f (y⁻¹ * x) = ∑ x : G, f x :=
    Equiv.sum_comp (Equiv.mulLeft y⁻¹) f
  exact h₁.trans h₂.symm

private theorem walk_col_sum (S : Set G) (t : ℝ) (y : G) :
    ∑ x : G, walk S t x y = 1 := by
  let J : Matrix G G ℝ := Matrix.of fun _ _ => 1
  have h : SemiconjBy J (t • skewAdj S) 0 := by
    change J * (t • skewAdj S) = 0 * J
    rw [Matrix.mul_smul, zero_mul]
    have hzero : J * skewAdj S = 0 := by
      ext i j
      simpa [Matrix.mul_apply, J] using skewAdj_col_sum S j
    rw [hzero, smul_zero]
  open scoped Norms.Operator in
  have hex := h.exp_right
  change J * walk S t = exp (0 : Matrix G G ℝ) * J at hex
  rw [NormedSpace.exp_zero, one_mul] at hex
  simpa [Matrix.mul_apply, J] using congrArg (fun A : Matrix G G ℝ => A 1 y) hex

/-- A transfer from column u to row v is a specific right shift with phase one. -/
private theorem transfer_column_iff (S : Set G) (t : ℝ) (u v : G) (γ : ℝ) :
    walk S t *ᵥ Pi.single u 1 = Pi.single v γ ↔
      γ = 1 ∧ walk S t = rowShift (v⁻¹ * u) := by
  rw [Matrix.mulVec_single_one]
  constructor
  · intro h
    have hcol (x : G) : walk S t x u = if x = v then γ else 0 := by
      simpa [Matrix.col_apply, Pi.single_apply] using congrFun h x
    have hγ : γ = 1 := by
      simpa only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using walk_col_sum S t u
    refine ⟨hγ, ?_⟩
    ext x y
    have he : walk S t x y = walk S t ((u * y⁻¹) * x) u := by
      simpa [mul_assoc] using (walk_left S t (u * y⁻¹) x y).symm
    have hi : (u * y⁻¹) * x = v ↔ x * (v⁻¹ * u) = y := by
      constructor
      · intro hh
        calc
          x * (v⁻¹ * u) = x * (((u * y⁻¹) * x)⁻¹ * u) := by rw [hh]
          _ = y := by simp [mul_assoc]
      · intro hh
        calc
          (u * y⁻¹) * x = (u * (x * (v⁻¹ * u))⁻¹) * x := by rw [hh]
          _ = v := by simp [mul_assoc]
    rw [he, hcol, hγ]
    simp [rowShift, hi]
  · rintro ⟨rfl, hw⟩
    rw [hw]
    ext x
    have hi : x * (v⁻¹ * u) = u ↔ x = v := by
      calc
        x * (v⁻¹ * u) = u ↔ x * (v⁻¹ * u) = v * (v⁻¹ * u) := by
          rw [mul_inv_cancel_left]
        _ ↔ x = v := mul_left_inj _
    simp [Matrix.col_apply, rowShift, Pi.single_apply, hi]

/-- Song's Hermitian adjacency for the actual unweighted oriented Cayley graph. -/
noncomputable def hermitianAdj (S : Set G) : Matrix G G ℂ :=
  Complex.I • (skewAdj S).map Complex.ofReal

omit [Fintype G] [DecidableEq G] in
theorem hermitianAdj_isHermitian (S : Set G) : (hermitianAdj S).IsHermitian := by
  classical
  unfold Matrix.IsHermitian
  ext x y
  have hA : skewAdj S y x = -skewAdj S x y := by
    unfold skewAdj
    simp only [Matrix.of_apply]
    ring
  simp [hermitianAdj, Matrix.conjTranspose_apply, Matrix.smul_apply, hA]

/-- The paper uses exp(-itH), so its real matrix is exp(tA). -/
noncomputable def songWalk (S : Set G) (t : ℝ) : Matrix G G ℂ :=
  exp ((-Complex.I * (t : ℂ)) • hermitianAdj S)

theorem songWalk_eq_exp (S : Set G) (t : ℝ) :
    songWalk S t = exp ((t : ℂ) • (skewAdj S).map Complex.ofReal) := by
  unfold songWalk hermitianAdj
  rw [smul_smul]
  congr 2
  calc
    -Complex.I * (t : ℂ) * Complex.I = -((t : ℂ) * Complex.I ^ 2) := by ring
    _ = (t : ℂ) := by rw [Complex.I_sq]; ring

theorem songWalk_eq_map (S : Set G) (t : ℝ) :
    songWalk S t = (walk S t).map Complex.ofReal := by
  let f : Matrix G G ℝ →+* Matrix G G ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f :=
    continuous_matrix fun i j =>
      Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hmap : f (t • skewAdj S) = (t : ℂ) • (skewAdj S).map Complex.ofReal := by
    ext i j
    change ((t * skewAdj S i j : ℝ) : ℂ) = (t : ℂ) * (skewAdj S i j : ℂ)
    push_cast
    rfl
  rw [songWalk_eq_exp, ← hmap]
  change exp (f (t • skewAdj S)) = f (exp (t • skewAdj S))
  open scoped Norms.Operator in
  exact (NormedSpace.map_exp f hf _).symm

theorem positiveSignWalk_eq_songWalk_neg (S : Set G) (t : ℝ) :
    exp ((Complex.I * (t : ℂ)) • hermitianAdj S) = songWalk S (-t) := by
  unfold songWalk
  simp

theorem song_transfer_column_iff (S : Set G) (t : ℝ) (u v : G) (γ : ℂ) :
    songWalk S t *ᵥ Pi.single u 1 = Pi.single v γ ↔
      γ = 1 ∧ walk S t = rowShift (v⁻¹ * u) := by
  rw [songWalk_eq_map, Matrix.mulVec_single_one]
  constructor
  · intro h
    have hγ : ((walk S t v u : ℝ) : ℂ) = γ := by
      simpa [Matrix.col_apply] using congrFun h v
    rw [← hγ] at h
    have hr : walk S t *ᵥ Pi.single u 1 = Pi.single v (walk S t v u) := by
      rw [Matrix.mulVec_single_one]
      ext x
      apply Complex.ofReal_injective
      simpa [Matrix.col_apply, Pi.single_apply, apply_ite] using congrFun h x
    obtain ⟨hphase, hshift⟩ := (transfer_column_iff S t u v _).mp hr
    exact ⟨by rw [← hγ, hphase, Complex.ofReal_one], hshift⟩
  · rintro ⟨rfl, hshift⟩
    have hr := (transfer_column_iff S t u v 1).mpr ⟨rfl, hshift⟩
    rw [Matrix.mulVec_single_one] at hr
    ext x
    simpa [Matrix.col_apply, Pi.single_apply, apply_ite] using
      congrArg Complex.ofReal (congrFun hr x)

def SongTransfers (S : Set G) (t : ℝ) (u v : G) : Prop :=
  ∃ γ : ℂ, ‖γ‖ = 1 ∧ songWalk S t *ᵥ Pi.single u 1 = Pi.single v γ

/-- Transfer in Song's convention is equivalent to the corresponding row shift. -/
theorem songTransfers_iff_walk_eq (S : Set G) (t : ℝ) (u v : G) :
    SongTransfers S t u v ↔ walk S t = rowShift (v⁻¹ * u) := by
  constructor
  · rintro ⟨γ, _, hγ⟩
    exact ((song_transfer_column_iff S t u v γ).mp hγ).2
  · intro h
    exact ⟨1, norm_one, (song_transfer_column_iff S t u v 1).mpr ⟨rfl, h⟩⟩

theorem song_return_iff_global (S : Set G) (t : ℝ) (u : G) :
    SongTransfers S t u u ↔ walk S t = 1 := by
  rw [songTransfers_iff_walk_eq, inv_mul_cancel, rowShift_one]

theorem song_globalPhase_iff (S : Set G) (t : ℝ) (γ : ℂ) :
    songWalk S t = γ • (1 : Matrix G G ℂ) ↔ γ = 1 ∧ walk S t = 1 := by
  constructor
  · intro h
    have hcol : songWalk S t *ᵥ Pi.single (1 : G) 1 = Pi.single (1 : G) γ := by
      rw [h, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext x
      by_cases hx : x = 1 <;> simp [hx]
    obtain ⟨hγ, _⟩ := (song_transfer_column_iff S t 1 1 γ).mp hcol
    have hret : SongTransfers S t (1 : G) 1 := ⟨γ, by simp [hγ], hcol⟩
    exact ⟨hγ, (song_return_iff_global S t 1).mp hret⟩
  · rintro ⟨rfl, ht⟩
    rw [one_smul, songWalk_eq_map, ht]
    exact (Complex.ofRealHom.mapMatrix : Matrix G G ℝ →+* Matrix G G ℂ).map_one

/-- Times at which the walk transfers from any specified source to some vertex. -/
def transferTimes (S : Set G) : AddSubgroup ℝ where
  carrier := {t | ∃ g : G, walk S t = rowShift g}
  zero_mem' := ⟨1, (walk_zero S).trans rowShift_one.symm⟩
  add_mem' := by
    rintro s t ⟨g, hg⟩ ⟨k, hk⟩
    exact ⟨g * k, by rw [walk_add, hg, hk, rowShift_mul]⟩
  neg_mem' := by
    rintro t ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    have hp : rowShift g * walk S (-t) = 1 := by
      rw [← hg, ← walk_add, add_neg_cancel, walk_zero]
    calc
      walk S (-t) = 1 * walk S (-t) := (one_mul _).symm
      _ = (rowShift g⁻¹ * rowShift g) * walk S (-t) := by
        rw [← rowShift_mul, inv_mul_cancel, rowShift_one]
      _ = rowShift g⁻¹ := by rw [mul_assoc, hp, mul_one]

private theorem mem_transferTimes_iff (S : Set G) (t : ℝ) (u : G) :
    t ∈ transferTimes S ↔ ∃ v : G, SongTransfers S t u v := by
  change (∃ g : G, walk S t = rowShift g) ↔ _
  simp only [songTransfers_iff_walk_eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨u * g⁻¹, by simpa [mul_assoc] using hg⟩
  · rintro ⟨v, hv⟩
    exact ⟨v⁻¹ * u, hv⟩

/-- The minimum positive global phase-one return period. -/
def MinimumGlobalPeriod (S : Set G) (T : ℝ) : Prop :=
  IsLeast {t : ℝ | 0 < t ∧ walk S t = 1} T

/-- The complete class includes the source and uses all real transfer times. -/
def completeClass (S : Set G) (u : G) : Set G :=
  {v | ∃ t : ℝ, SongTransfers S t u v}

/-- Normalize a real time by T, then reduce modulo one. -/
noncomputable def normalizeTime (T : ℝ) : ℝ →+ TimeCircle where
  toFun t := ((t / T : ℝ) : TimeCircle)
  map_zero' := by simp
  map_add' s t := by rw [add_div, AddCircle.coe_add]

noncomputable def normalizedTimes (S : Set G) (T : ℝ) : AddSubgroup TimeCircle :=
  (transferTimes S).map (normalizeTime T)

theorem mem_normalizedTimes_iff (S : Set G) (T : ℝ) (u : G) (x : TimeCircle) :
    x ∈ normalizedTimes S T ↔
      ∃ t : ℝ, (∃ v : G, SongTransfers S t u v) ∧ ((t / T : ℝ) : TimeCircle) = x := by
  simp only [normalizedTimes, AddSubgroup.mem_map, mem_transferTimes_iff S _ u]
  rfl

private theorem walk_eq_iff_sub_return (S : Set G) (s t : ℝ) :
    walk S s = walk S t ↔ walk S (s - t) = 1 := by
  constructor
  · intro h
    rw [sub_eq_add_neg, walk_add, h, ← walk_add, add_neg_cancel, walk_zero]
  · intro h
    calc
      walk S s = walk S ((s - t) + t) := by rw [sub_add_cancel]
      _ = walk S (s - t) * walk S t := walk_add S _ _
      _ = walk S t := by rw [h, one_mul]

theorem global_return_iff_int_mul {S : Set G} {T : ℝ} (hT : MinimumGlobalPeriod S T) (t : ℝ) :
    walk S t = 1 ↔ ∃ n : ℤ, t = (n : ℝ) * T := by
  have hpos : 0 < T := hT.1.1
  have hret : walk S T = 1 := hT.1.2
  have hmul (n : ℤ) : walk S ((n : ℝ) * T) = 1 := by
    rw [walk_zmul, hret, Matrix.one_zpow]
  constructor
  · intro ht
    let r := toIcoMod hpos 0 t
    let n := toIcoDiv hpos 0 t
    have hr : r ∈ Set.Ico 0 T := by simpa [r] using toIcoMod_mem_Ico hpos 0 t
    have he : t - r = (n : ℝ) * T := self_sub_toIcoMod_eq_mul hpos 0 t
    have hrret : walk S r = 1 := by
      have he' : r = t - (n : ℝ) * T := by linarith
      rw [he', ← walk_eq_iff_sub_return, ht, hmul]
    have hr0 : r = 0 := by
      by_contra hn
      have hlt : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hn)
      exact (not_le_of_gt hr.2) (hT.2 ⟨hlt, hrret⟩)
    exact ⟨n, by simpa [hr0] using he⟩
  · rintro ⟨n, rfl⟩
    exact hmul n

private theorem normalizeTime_eq_iff {T : ℝ} (hT : T ≠ 0) (s t : ℝ) :
    normalizeTime T s = normalizeTime T t ↔ ∃ n : ℤ, s - t = (n : ℝ) * T := by
  rw [← sub_eq_zero, ← map_sub]
  change (((s - t) / T : ℝ) : TimeCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one, eq_comm, div_eq_iff hT] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [zsmul_eq_mul, mul_one, eq_comm, div_eq_iff hT, hn]⟩

private theorem normalizeTime_eq_iff_walk_eq {S : Set G} {T : ℝ}
    (hT : MinimumGlobalPeriod S T) (s t : ℝ) :
    normalizeTime T s = normalizeTime T t ↔ walk S s = walk S t := by
  rw [normalizeTime_eq_iff (ne_of_gt hT.1.1), walk_eq_iff_sub_return, global_return_iff_int_mul hT]

/-- For destinations reached at s and r from u, the transfer from b to c occurs
precisely at their difference modulo the minimum period. -/
theorem song_transfer_between_iff {S : Set G} {T s r : ℝ} {u b c : G}
    (hT : MinimumGlobalPeriod S T) (hb : SongTransfers S s u b) (hc : SongTransfers S r u c)
    (t : ℝ) :
    SongTransfers S t b c ↔ normalizeTime T t = normalizeTime T r - normalizeTime T s := by
  have hb' := (songTransfers_iff_walk_eq S s u b).mp hb
  have hc' := (songTransfers_iff_walk_eq S r u c).mp hc
  rw [eq_sub_iff_add_eq, ← map_add, normalizeTime_eq_iff_walk_eq hT,
    songTransfers_iff_walk_eq, walk_add]
  have hshift : rowShift (c⁻¹ * b) * walk S s = walk S r := by
    rw [hb', hc', ← rowShift_mul, mul_assoc, mul_inv_cancel_left]
  constructor
  · intro h
    rw [h, hshift]
  · intro h
    have hi : walk S s * walk S (-s) = 1 := by
      rw [← walk_add, add_neg_cancel, walk_zero]
    calc
      walk S t = (walk S t * walk S s) * walk S (-s) := by rw [mul_assoc, hi, mul_one]
      _ = (rowShift (c⁻¹ * b) * walk S s) * walk S (-s) := by rw [h, hshift]
      _ = rowShift (c⁻¹ * b) := by rw [mul_assoc, hi, mul_one]

/-- A destination has a unique normalized time, and every normalized time has a destination. -/
noncomputable def normalizedTimesEquivClass {S : Set G} {T : ℝ}
    (hT : MinimumGlobalPeriod S T) (u : G) :
    completeClass S u ≃ normalizedTimes S T := by
  classical
  let time (v : completeClass S u) : ℝ := Classical.choose v.property
  have htime (v : completeClass S u) : SongTransfers S (time v) u v :=
    Classical.choose_spec v.property
  let f (v : completeClass S u) : normalizedTimes S T :=
    ⟨normalizeTime T (time v),
      (mem_normalizedTimes_iff S T u _).mpr ⟨time v, ⟨v, htime v⟩, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w he
    apply Subtype.ext
    have he' : normalizeTime T (time v) = normalizeTime T (time w) := congrArg Subtype.val he
    have hw := (normalizeTime_eq_iff_walk_eq hT _ _).mp he'
    rw [(songTransfers_iff_walk_eq S _ _ _).mp (htime v),
      (songTransfers_iff_walk_eq S _ _ _).mp (htime w)] at hw
    exact inv_injective (mul_right_cancel (rowShift_injective hw))
  · intro x
    obtain ⟨t, ⟨v, hv⟩, ht⟩ := (mem_normalizedTimes_iff S T u x).mp x.property
    let v' : completeClass S u := ⟨v, t, hv⟩
    refine ⟨v', Subtype.ext ?_⟩
    change normalizeTime T (time v') = (x : TimeCircle)
    have he : walk S (time v') = walk S t := by
      rw [(songTransfers_iff_walk_eq S _ _ _).mp (htime v'),
        (songTransfers_iff_walk_eq S _ _ _).mp hv]
    exact ((normalizeTime_eq_iff_walk_eq hT _ _).mpr he).trans ht

private theorem normalizedTimes_finite {S : Set G} {T : ℝ} (hT : MinimumGlobalPeriod S T) :
    Finite (normalizedTimes S T) :=
  Finite.of_surjective _ (normalizedTimesEquivClass hT (1 : G)).surjective

private theorem normalizedTimes_necessity {S : Set G} {T : ℝ}
    (hT : MinimumGlobalPeriod S T)
    (hc : cosineCondition (normalizedTimes S T : Set TimeCircle)) :
    ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), normalizedTimes S T = grid h := by
  let _ := normalizedTimes_finite hT
  exact finite_subgroup_necessity (normalizedTimes S T) hc

/-- The support of a vertex consists of eigenvalues whose eigenspaces contain a
vector with nonzero coordinate at that vertex. -/
def eigenvalueSupport (S : Set G) (u : G) : Set ℝ :=
  {θ | ∃ v : G → ℂ, hermitianAdj S *ᵥ v = (θ : ℂ) • v ∧ v u ≠ 0}

theorem mem_eigenvalueSupport_iff_projection (S : Set G) (u : G) (θ : ℝ) :
    θ ∈ eigenvalueSupport S u ↔
      Submodule.orthogonalProjectionOnto
        (Module.End.eigenspace (Matrix.toEuclideanLin (hermitianAdj S)) (θ : ℂ))
        (EuclideanSpace.single u 1) ≠ 0 := by
  classical
  let K := Module.End.eigenspace (Matrix.toEuclideanLin (hermitianAdj S)) (θ : ℂ)
  change (∃ v : G → ℂ, hermitianAdj S *ᵥ v = (θ : ℂ) • v ∧ v u ≠ 0) ↔
    K.orthogonalProjectionOnto (EuclideanSpace.single u 1) ≠ 0
  rw [ne_eq, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal']
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, not_forall]
  have hmem (v : EuclideanSpace ℂ G) :
      v ∈ K ↔ hermitianAdj S *ᵥ (⇑v : G → ℂ) = (θ : ℂ) • (⇑v : G → ℂ) := by
    change v ∈ Module.End.eigenspace _ _ ↔ _
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      exact congrArg (WithLp.ofLp : EuclideanSpace ℂ G → G → ℂ) h
    · intro h
      exact WithLp.ofLp_injective 2 h
  constructor
  · rintro ⟨v, hv, hu⟩
    exact ⟨WithLp.toLp 2 v, (hmem _).mpr hv, hu⟩
  · rintro ⟨v, hv, hu⟩
    exact ⟨⇑v, (hmem _).mp hv, hu⟩

/-- A vertex is nonstationary when its eigenvalue support has at least two elements. -/
def Nonstationary (S : Set G) (u : G) : Prop :=
  (eigenvalueSupport S u).Nontrivial

/-- The hypotheses and normalization of a connected oriented Cayley realization in Question 4. -/
def Realizes (S : Set G) (u : G) (T : ℝ) (Λ : Set TimeCircle) : Prop :=
  (∃ hS : Oriented S, (underlyingGraph S hS).Connected) ∧
  Nonstationary S u ∧
  IsLeast {t : ℝ | 0 < t ∧ SongTransfers S t u u} T ∧
  Λ = {x | ∃ t : ℝ, (∃ v : G, SongTransfers S t u v) ∧ ((t / T : ℝ) : TimeCircle) = x}

theorem song_minimumPeriod_iff_global (S : Set G) (u : G) (T : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ SongTransfers S t u u} T ↔ MinimumGlobalPeriod S T := by
  simp only [MinimumGlobalPeriod, song_return_iff_global]

/-- The finite input set, its specified residue zero, and condition (iv). -/
def Question4Input (Λ : Set TimeCircle) : Prop :=
  Λ.Finite ∧ 0 ∈ Λ ∧ cosineCondition Λ

theorem realizes_iff_normalizedTimes (S : Set G) (u : G) (T : ℝ) (Λ : Set TimeCircle) :
    Realizes S u T Λ ↔
      (∃ hS : Oriented S, (underlyingGraph S hS).Connected) ∧
        Nonstationary S u ∧ MinimumGlobalPeriod S T ∧
        Λ = (normalizedTimes S T : Set TimeCircle) := by
  have he : {x : TimeCircle | ∃ t : ℝ, (∃ v : G, SongTransfers S t u v) ∧
      ((t / T : ℝ) : TimeCircle) = x} = (normalizedTimes S T : Set TimeCircle) := by
    ext x
    exact (mem_normalizedTimes_iff S T u x).symm
  rw [Realizes, song_minimumPeriod_iff_global, he]

/-- An exact transfer lattice of step δ yields the h-point grid when T = hδ. -/
theorem normalizedTimes_eq_grid_of_transfer_lattice (S : Set G) (u : G)
    {T δ : ℝ} {h : ℕ} (hδ : δ ≠ 0) (hh : 0 < h) (hT : T = (h : ℝ) * δ)
    (ht : ∀ t : ℝ, (∃ v : G, SongTransfers S t u v) ↔ ∃ n : ℤ, t = (n : ℝ) * δ) :
    normalizedTimes S T = grid h := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have he (n : ℤ) : ((n : ℝ) * δ) / T = (n : ℝ) * (1 / (h : ℝ)) := by
    rw [hT]
    field_simp
  ext x
  rw [mem_normalizedTimes_iff S T u, grid, AddSubgroup.mem_zmultiples_iff]
  simp only [ht]
  constructor
  · rintro ⟨t, ⟨n, rfl⟩, hx⟩
    refine ⟨n, ?_⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← he, hx]
  · rintro ⟨n, hx⟩
    refine ⟨(n : ℝ) * δ, ⟨n, rfl⟩, ?_⟩
    rw [he, ← zsmul_eq_mul, AddCircle.coe_zsmul, hx]

theorem question4_necessity {S : Set G} {u : G} {T : ℝ} {Λ : Set TimeCircle}
    (hreal : Realizes S u T Λ) (hinput : Question4Input Λ) :
    ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = (grid h : Set TimeCircle) := by
  obtain ⟨_, _, hmin, he⟩ := (realizes_iff_normalizedTimes S u T Λ).mp hreal
  have hc := hinput.2.2
  rw [he] at hc
  obtain ⟨h, hh, he'⟩ := normalizedTimes_necessity hmin hc
  refine ⟨h, hh, he.trans ?_⟩
  exact congrArg (fun K : AddSubgroup TimeCircle => (K : Set TimeCircle)) he'

section GridInput

open Polynomial.Chebyshev

private theorem grid_generator_cosine {h : ℕ}
    (hh : h ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    ∃ q : ℚ, Real.cos (2 * Real.pi / h) = (q : ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · refine ⟨-1, ?_⟩
    rw [show 2 * Real.pi / (↑(2 : ℕ) : ℝ) = Real.pi by norm_num]
    simp
  · refine ⟨-(1 / 2), ?_⟩
    rw [show 2 * Real.pi / (↑(3 : ℕ) : ℝ) = 2 * (Real.pi / 3) by
      norm_num
      ring,
      Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  · refine ⟨0, ?_⟩
    rw [show 2 * Real.pi / (↑(4 : ℕ) : ℝ) = Real.pi / 2 by
      norm_num
      ring]
    simp
  · refine ⟨1 / 2, ?_⟩
    rw [show 2 * Real.pi / (↑(6 : ℕ) : ℝ) = Real.pi / 3 by
      norm_num
      ring]
    simp

/-- The cosine condition holds for every pair of real lifts of candidate grid points. -/
theorem grid_cosineCondition {h : ℕ} (hh : h ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    cosineCondition (grid h : Set TimeCircle) := by
  intro x y hx hy
  have hxy : ((x - y : ℝ) : TimeCircle) ∈ grid h := by
    rw [AddCircle.coe_sub]
    exact (grid h).sub_mem hx hy
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hxy
  change n • (((1 : ℝ) / h : ℝ) : TimeCircle) = ((x - y : ℝ) : TimeCircle) at hn
  rw [← AddCircle.coe_zsmul] at hn
  have hrep := cos_sub_congr (x' := x - y) (x := n • ((1 : ℝ) / h))
    (y' := 0) (y := 0) hn.symm rfl
  simp only [sub_zero, zsmul_eq_mul] at hrep
  obtain ⟨q, hq⟩ := grid_generator_cosine hh
  refine ⟨(T ℚ n).eval q, ?_⟩
  rw [hrep, show 2 * Real.pi * ((n : ℝ) * (1 / h)) = n * (2 * Real.pi / h) by ring,
    ← T_real_cos, hq]
  exact (algebraMap_eval_T (R := ℚ) (R' := ℝ) q n).symm

/-- Every candidate grid is finite, contains zero, and satisfies Song's condition (iv). -/
theorem grid_question4Input {h : ℕ} (hh : h ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    Question4Input (grid h : Set TimeCircle) := by
  have hpos : 0 < h := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    omega
  let _ : Finite (grid h) :=
    Nat.finite_of_card_ne_zero (by rw [grid_card hpos]; exact hpos.ne')
  exact ⟨Set.toFinite _, (grid h).zero_mem, grid_cosineCondition hh⟩

end GridInput

end SongQuestion4
