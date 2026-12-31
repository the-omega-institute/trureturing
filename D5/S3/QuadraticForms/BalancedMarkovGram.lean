/- GID: D5/S3/QuadraticForms/BalancedMarkovGram
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/BalancedMarkovGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact balanced Markov Gram centering, connected-group recovery, spectral and stochastic factor transfer. -/
import D5.S3.QuadraticForms.PositiveCollisionGram

open Matrix
open scoped Matrix
set_option autoImplicit false

namespace D5.S3.QuadraticForms.BalancedMarkovGram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

def table (c : α → K) : Matrix (ι × α) ι K :=
  fun v i => if v.1 = i then c v.2 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem table_col_sum (c : α → K) (i : ι) :
    ∑ v : ι × α, table c v i = ∑ a, c a := by
  rw [Fintype.sum_prod_type]
  simp [table, Finset.sum_ite_eq']

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem table_gram (c : α → K) :
    (table (ι:=ι) c).transpose * table c =
      (∑ a, c a ^ 2) • (1 : Matrix ι ι K) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simp [table, Matrix.transpose_apply, pow_two, Matrix.smul_apply,
      smul_eq_mul, ite_mul, mul_ite, Finset.sum_ite_eq']
  · simp [table, Matrix.transpose_apply, h, Ne.symm h, Matrix.smul_apply,
      smul_eq_mul, ite_mul, mul_ite, Finset.sum_ite_eq']

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem table_transpose_ones (c : α → K) (hc : ∑ a, c a = 0) :
    (table (ι:=ι) c).transpose *ᵥ (1 : ι × α → K) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, table_col_sum, hc]

def uMatrix (β : Type*) [Fintype β] : Matrix β β K :=
  fun _ _ => 1 / (Fintype.card β : K)

def RowsOne {β : Type*} [Fintype β] (A : Matrix β β K) : Prop :=
  ∀ i, ∑ j, A i j = 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem uMatrix_rows {β : Type*} [Fintype β] (hD : (Fintype.card β : K) ≠ 0) :
    RowsOne (uMatrix (K:=K) β) := by
  intro i
  simp [uMatrix, Finset.sum_const, nsmul_eq_mul, hD]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem uMatrix_symmetric (β : Type*) [Fintype β] :
    (uMatrix (K:=K) β).transpose = uMatrix β := by
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem right_uMatrix {β : Type*} [Fintype β] (A : Matrix β β K)
    (hA : RowsOne A) : A * uMatrix β = uMatrix β := by
  ext i j
  simp only [Matrix.mul_apply, uMatrix, ← Finset.sum_mul, hA i, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem left_uMatrix {β : Type*} [Fintype β] (A : Matrix β β K)
    (hA : RowsOne A.transpose) : uMatrix β * A = uMatrix β := by
  ext i j
  have hh := hA j
  change (∑ k, A k j) = 1 at hh
  simp only [Matrix.mul_apply, uMatrix, ← Finset.mul_sum, hh, mul_one]

theorem uMatrix_psd (β : Type*) [Fintype β] :
    (uMatrix (K:=ℝ) β).PosSemidef := by
  let V : Matrix β (Fin 1) ℝ := fun _ _ => Real.sqrt (1/(Fintype.card β:ℝ))
  have he : V * V.conjTranspose = uMatrix β := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, star_trivial]
    change Real.sqrt (1/(Fintype.card β:ℝ)) * Real.sqrt (1/(Fintype.card β:ℝ)) = _
    rw [← pow_two, Real.sq_sqrt (by positivity)]
    rfl
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose V

theorem center_psd {β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix β β ℝ) (hA : A.PosSemidef) (hr : RowsOne A)
    (hD : (Fintype.card β : ℝ) ≠ 0) :
    (A-uMatrix β).PosSemidef := by
  let U : Matrix β β ℝ := uMatrix β
  let C : Matrix β β ℝ := 1-U
  have hs : A.transpose = A := by
    exact Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hrr : RowsOne A.transpose := by rwa [hs]
  have hAU : A*U=U := right_uMatrix A hr
  have hUA : U*A=U := left_uMatrix A hrr
  have hUU : U*U=U := right_uMatrix U (uMatrix_rows hD)
  have hC : C.conjTranspose = C := by
    simp [C, U, Matrix.conjTranspose_eq_transpose_of_trivial, uMatrix_symmetric]
  have he : C.conjTranspose * A * C = A-U := by
    rw [hC]
    simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hUA, hAU,
      hUU, sub_self, sub_zero]
  rw [← he]
  exact hA.conjTranspose_mul_mul_same C

def balancedGram (c : α → K) (ell : K) (X : Matrix ι ι K) :
    Matrix (ι × α) (ι × α) K :=
  fun v w => uMatrix (ι × α) v w + ell^2*c v.2*c w.2*X v.1 w.1

omit [DecidableEq α] in
theorem balancedGram_matrix (c : α → K) (ell : K) (X : Matrix ι ι K) :
    balancedGram c ell X = uMatrix _ +
      (table (fun a => ell*c a)) * X * (table (fun a => ell*c a)).transpose := by
  ext v w
  simp [balancedGram, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, table,
    ite_mul, mul_ite]
  ring

omit [DecidableEq α] in
theorem balancedGram_psd (c : α → ℝ) (ell : ℝ) (X : Matrix ι ι ℝ) (hX : X.PosSemidef) :
    (balancedGram c ell X).PosSemidef := by
  rw [balancedGram_matrix]
  apply (uMatrix_psd _).add
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hX.conjTranspose_mul_mul_same (table (ι:=ι) (fun a => ell*c a)).transpose

omit [DecidableEq ι] [DecidableEq α] in
theorem balancedGram_rows (c : α → K) (ell : K) (X : Matrix ι ι K)
    (hc : ∑ a, c a = 0) (hD : (Fintype.card (ι × α) : K) ≠ 0) :
    RowsOne (balancedGram c ell X) := by
  intro v
  simp only [balancedGram, Finset.sum_add_distrib]
  rw [uMatrix_rows hD v, Fintype.sum_prod_type]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero, zero_mul]


def normalizedCenter (c : α → K) (ell : K) (A : Matrix (ι × α) (ι × α) K) :
    Matrix (ι × α) (ι × α) K :=
  PositiveCollisionGram.rescale (fun v => (ell*c v.2)⁻¹) (A-uMatrix _)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem normalizedCenter_entry (c : α → K) (ell : K) (A : Matrix (ι × α) (ι × α) K)
    (v w : ι × α) :
    normalizedCenter c ell A v w =
      (ell*c v.2)⁻¹ * (A v w-uMatrix _ v w) * (ell*c w.2)⁻¹ := by
  rfl

theorem normalizedCenter_psd (c : α → ℝ) (ell : ℝ) (A : Matrix (ι × α) (ι × α) ℝ)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (hA : A.PosSemidef) (hr : RowsOne A)
    (hD : (Fintype.card (ι × α) : ℝ) ≠ 0) :
    (normalizedCenter c ell A).PosSemidef := by
  unfold normalizedCenter
  apply (PositiveCollisionGram.rescale_psd_iff (fun v : ι × α => (ell*c v.2)⁻¹)
    (A-uMatrix _) (fun v => inv_ne_zero (mul_ne_zero he (hc v.2)))).mpr
  exact center_psd A hA hr hD

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem normalizedCenter_restore (c : α → K) (ell : K)
    (A : Matrix (ι × α) (ι × α) K) (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0)
    (v w : ι × α) :
    A v w = uMatrix _ v w + ell^2*c v.2*c w.2*normalizedCenter c ell A v w := by
  rw [normalizedCenter_entry]
  field_simp [he,hc v.2,hc w.2]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem normalizedCenter_observed (c : α → K) (ell : K)
    (A : Matrix (ι × α) (ι × α) K) (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0)
    (v w : ι × α) (x : K)
    (h : A v w = uMatrix _ v w + ell^2*c v.2*c w.2*x) :
    normalizedCenter c ell A v w = x := by
  rw [normalizedCenter_entry,h,add_sub_cancel_left]
  field_simp [he,hc v.2,hc w.2]

theorem unit_columns {β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix β β ℝ) (hA : A.PosSemidef) (i j : β)
    (hi : A i i = 1) (hj : A j j = 1) (hij : A i j = 1) :
    ∀ k, A k i = A k j := by
  let x : β → ℝ := Pi.single i 1 - Pi.single j 1
  have hs : A j i = A i j := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply i j
  have hmul : A *ᵥ x = (fun k => A k i-A k j) := by
    ext k
    simp [x, Matrix.mulVec_sub]
  have hx : star x ⬝ᵥ A *ᵥ x = 0 := by
    rw [hmul]
    simp [x, sub_dotProduct, single_dotProduct, hi,hj,hij,hs]
  have hz := hA.dotProduct_mulVec_zero_iff.mp hx
  rw [hmul] at hz
  intro k
  exact sub_eq_zero.mp (congrFun hz k)

theorem connected_columns (R : Matrix (ι × α) (ι × α) ℝ) (hR : R.PosSemidef)
    (hdiag : ∀ v, R v v = 1) (E : α → α → Prop)
    (hedge : ∀ i a b, E a b → R (i,a) (i,b) = 1)
    (a b : α) (hpath : Relation.ReflTransGen E a b) (i : ι) :
    ∀ w, R w (i,a) = R w (i,b) := by
  induction hpath with
  | refl => intro w; rfl
  | tail h₁ h₂ ih =>
    intro w
    rw [ih w]
    exact unit_columns R hR _ _ (hdiag _) (hdiag _) (hedge _ _ _ h₂) w

def recover (R : Matrix (ι × α) (ι × α) K) (a₀ : α) : Matrix ι ι K :=
  R.submatrix (fun i => (i,a₀)) (fun i => (i,a₀))

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
theorem recover_psd (R : Matrix (ι × α) (ι × α) ℝ) (a₀ : α) (hR : R.PosSemidef) :
    (recover R a₀).PosSemidef := by
  exact hR.submatrix _

theorem connected_recover (R : Matrix (ι × α) (ι × α) ℝ) (hR : R.PosSemidef)
    (hdiag : ∀ v, R v v = 1) (E : α → α → Prop)
    (hedge : ∀ i a b, E a b → R (i,a) (i,b) = 1)
    (a₀ : α) (hconn : ∀ a, Relation.ReflTransGen E a a₀)
    (v w : ι × α) :
    R v w = recover R a₀ v.1 w.1 := by
  have hh := connected_columns R hR hdiag E hedge w.2 a₀ (hconn w.2) w.1 v
  change R v w = R v (w.1,a₀) at hh
  rw [hh]
  have hs := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  rw [hs.apply (w.1,a₀) v]
  have hv := connected_columns R hR hdiag E hedge v.2 a₀ (hconn v.2) v.1 (w.1,a₀)
  change R (w.1,a₀) v = R (w.1,a₀) (v.1,a₀) at hv
  rw [hv, hs.apply (v.1,a₀) (w.1,a₀)]
  rfl

/-- The complete connected-group balanced fiber: literal diagonal and tree
observations force every hidden normalized Gram coordinate. -/
theorem balanced_full_recover
    (c : α → ℝ) (ell : ℝ) (A : Matrix (ι × α) (ι × α) ℝ)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0)
    (hA : A.PosSemidef) (hr : RowsOne A) (hD : (Fintype.card (ι × α) : ℝ) ≠ 0)
    (hd : ∀ v, A v v = uMatrix _ v v + ell^2*c v.2*c v.2)
    (E : α → α → Prop) (hed : ∀ i a b, E a b →
      A (i,a) (i,b) = uMatrix _ (i,a) (i,b) + ell^2*c a*c b)
    (a₀ : α) (hconn : ∀ a, Relation.ReflTransGen E a a₀) :
    let X := recover (normalizedCenter c ell A) a₀
    X.PosSemidef ∧ (∀ i, X i i = 1) ∧ A = balancedGram c ell X := by
  let R := normalizedCenter c ell A
  have hR : R.PosSemidef := normalizedCenter_psd c ell A he hc hA hr hD
  have hdiag : ∀ v, R v v = 1 := by
    intro v
    apply normalizedCenter_observed c ell A he hc v v 1
    simpa using hd v
  have hedge : ∀ i a b, E a b → R (i,a) (i,b) = 1 := by
    intro i a b h
    apply normalizedCenter_observed c ell A he hc (i,a) (i,b) 1
    simpa using hed i a b h
  refine ⟨recover_psd R a₀ hR, fun i => hdiag (i,a₀), ?_⟩
  ext v w
  rw [normalizedCenter_restore c ell A he hc v w]
  exact congrArg (fun x => uMatrix _ v w + ell^2*c v.2*c w.2*x)
    (connected_recover R hR hdiag E hedge a₀ hconn v w)



omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem table_uniform_zero (c : α → K) (hc : ∑ a, c a = 0) :
    uMatrix (K:=K) (ι × α) * table (ι:=ι) c = 0 := by
  ext v i
  simp [Matrix.mul_apply, uMatrix, ← Finset.mul_sum, table_col_sum, hc]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem scaled_balance (c : α → K) (ell : K) (hc : ∑ a, c a = 0) :
    ∑ a, ell*c a = 0 := by
  rw [← Finset.mul_sum, hc, mul_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem scaled_square_sum (c : α → K) (ell : K) :
    (∑ a, (ell*c a)^2) = ell^2 * ∑ a, (c a)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq α] in
theorem balancedGram_table (c : α → K) (ell : K) (X : Matrix ι ι K)
    (hc : ∑ a, c a = 0) :
    balancedGram c ell X * table (ι:=ι) (fun a => ell*c a) =
      (ell^2 * ∑ a, c a ^ 2) • (table (fun a => ell*c a) * X) := by
  rw [balancedGram_matrix, Matrix.add_mul, table_uniform_zero _ (scaled_balance c ell hc), zero_add,
    Matrix.mul_assoc (table _) X, Matrix.mul_assoc (table _) _ (table _),
    Matrix.mul_assoc X, table_gram, scaled_square_sum]
  simp [Matrix.mul_smul]

omit [DecidableEq α] in
theorem balancedGram_eigen (c : α → K) (ell : K) (X : Matrix ι ι K)
    (hc : ∑ a, c a = 0) (x : ι → K) (r : K) (hx : X *ᵥ x = r • x) :
    balancedGram c ell X *ᵥ (table (fun a => ell*c a) *ᵥ x) =
      ((ell^2 * ∑ a, c a ^ 2)*r) • (table (fun a => ell*c a) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, balancedGram_table c ell X hc, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, smul_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] [DecidableEq α] in
theorem table_mulVec_at (c : α → K) (x : ι → K) (v : ι × α) :
    (table c *ᵥ x) v = c v.2 * x v.1 := by
  simp [Matrix.mulVec, dotProduct, table, ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] [DecidableEq α] in
theorem table_mulVec_inj (c : α → K) (a₀ : α) (ha : c a₀ ≠ 0)
    (x y : ι → K) (h : table c *ᵥ x = table c *ᵥ y) : x = y := by
  ext i
  have hh := congrFun h (i,a₀)
  rw [table_mulVec_at,table_mulVec_at] at hh
  exact mul_left_cancel₀ ha hh

omit [DecidableEq α] in
theorem balancedGram_zero_perp (c : α → K) (ell : K) (X : Matrix ι ι K)
    (x : ι × α → K) (hu : ∑ v, x v = 0)
    (ht : (table (ι:=ι) (fun a => ell*c a)).transpose *ᵥ x = 0) :
    balancedGram c ell X *ᵥ x = 0 := by
  rw [balancedGram_matrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ht]
  simp only [Matrix.mulVec_zero, add_zero]
  ext v
  simp [Matrix.mulVec, dotProduct, uMatrix, ← Finset.mul_sum, hu]

/-- Actual forward–reverse kernel generated from a centered Gram factor. -/
def transition (c : α → K) (ell : K) (V : ι → (ι × α) → K) :
    Matrix (ι × α) (ι × α) K :=
  fun v w => uMatrix _ v w + ell*c v.2*V v.1 w

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem transition_rows (c : α → K) (ell : K) (V : ι → (ι × α) → K)
    (hs : ∀ i, ∑ w, V i w = 0) (hD : (Fintype.card (ι × α) : K) ≠ 0) :
    RowsOne (transition c ell V) := by
  intro v
  simp [transition, Finset.sum_add_distrib, ← Finset.mul_sum, uMatrix_rows hD v, hs]

omit [DecidableEq ι] [DecidableEq α] in
theorem transition_cols (c : α → K) (ell : K) (V : ι → (ι × α) → K)
    (hc : ∑ a, c a = 0) (hD : (Fintype.card (ι × α) : K) ≠ 0) :
    RowsOne (transition c ell V).transpose := by
  intro w
  simp only [Matrix.transpose_apply,transition,Finset.sum_add_distrib]
  have hu : ∑ v : ι × α, uMatrix (K:=K) (ι × α) v w = 1 := uMatrix_rows hD w
  rw [hu, Fintype.sum_prod_type]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero,zero_mul]

omit [DecidableEq ι] [DecidableEq α] in
theorem transition_gram (c : α → K) (ell : K) (V : ι → (ι × α) → K)
    (hs : ∀ i, ∑ w, V i w = 0) (_hD : (Fintype.card (ι × α) : K) ≠ 0) :
    transition c ell V * (transition c ell V).transpose =
      balancedGram c ell (PositiveCollisionGram.gram V) := by
  ext v w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, transition, balancedGram,
    PositiveCollisionGram.gram, dotProduct, uMatrix]
  rw [Finset.sum_congr rfl (fun k _ => show
    (1/(Fintype.card (ι × α):K)+ell*c v.2*V v.1 k) *
      (1/(Fintype.card (ι × α):K)+ell*c w.2*V w.1 k) =
    (1/(Fintype.card (ι × α):K))^2 +
      (1/(Fintype.card (ι × α):K)*ell*c w.2)*V w.1 k +
      (1/(Fintype.card (ι × α):K)*ell*c v.2)*V v.1 k +
      (ell^2*c v.2*c w.2)*(V v.1 k*V w.1 k) by ring)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero,add_zero]
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [_hD]

omit [DecidableEq ι] [DecidableEq α] in
theorem transition_positive (c : α → K) (ell : K) (V : ι → (ι × α) → K)
    (hU : ∀ i, V i ⬝ᵥ V i = 1) (hsmall : ∀ a, |ell*c a| < 1/(Fintype.card (ι × α):K)) :
    ∀ v w, 0 < transition c ell V v w := by
  intro v w
  have hb := PositiveCollisionGram.unit_coord _ (hU v.1) w
  have ha : |V v.1 w| ≤ 1 := abs_le.mpr hb
  have hc := mul_le_mul_of_nonneg_left ha (abs_nonneg (ell*c v.2))
  rw [mul_one, ← abs_mul] at hc
  have h := (abs_lt.mp (lt_of_le_of_lt hc (hsmall v.2))).1
  unfold transition uMatrix
  linarith

omit [DecidableEq ι] [DecidableEq α] in
/-- A supplied Gram factor and a perpendicular unit axis give an exact
doubly stochastic forward–reverse realization over the same ordered field. -/
theorem balanced_transition_factor (c : α → K) (ell m : K)
    (X : Matrix ι ι K) (V : ι → (ι × α) → K) (x : ι × α → K)
    (hx : x ⬝ᵥ x = 1) (horth : ∀ i, x ⬝ᵥ V i = 0)
    (hV : PositiveCollisionGram.gram V = X) (hdiag : ∀ i, X i i = 1)
    (hm : 0 < m) (hD : (Fintype.card (ι × α):K) = m^2)
    (hc : ∑ a, c a = 0)
    (hsmall : ∀ a, |ell*c a| < 1/(Fintype.card (ι × α):K)) :
    ∃ Q : Matrix (ι × α) (ι × α) K,
      RowsOne Q ∧ RowsOne Q.transpose ∧ (∀ v w, 0 < Q v w) ∧
        Q * Q.transpose = balancedGram c ell X := by
  let w : ι × α → K := PositiveCollisionGram.uniformAxis m
  have hw : w ⬝ᵥ w = 1 := PositiveCollisionGram.uniformAxis_unit m hm.ne' hD
  let V' := fun i => PositiveCollisionGram.rotate x w (V i)
  have hV' : PositiveCollisionGram.gram V' = X :=
    (PositiveCollisionGram.gram_rotate x w V).trans hV
  have hsum : ∀ i, ∑ j, V' i j = 0 := by
    intro i
    apply PositiveCollisionGram.uniformAxis_orth_sum m hm.ne'
    change w ⬝ᵥ PositiveCollisionGram.rotate x w (V i) = 0
    have h := PositiveCollisionGram.rotate_dot x w x (V i)
    rw [PositiveCollisionGram.rotate_axis x w hx hw] at h
    exact h.trans (horth i)
  have hunit : ∀ i, V' i ⬝ᵥ V' i = 1 := by
    intro i
    change PositiveCollisionGram.gram V' i i = 1
    rw [hV', hdiag]
  have hDN : (Fintype.card (ι × α):K) ≠ 0 := by rw [hD]; positivity
  refine ⟨transition c ell V', transition_rows c ell V' hsum hDN,
    transition_cols c ell V' hc hDN, transition_positive c ell V' hunit hsmall, ?_⟩
  rw [transition_gram c ell V' hsum hDN, hV']



omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem normalizedCenter_balancedGram (c : α → K) (ell : K) (X : Matrix ι ι K)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (v w : ι × α) :
    normalizedCenter c ell (balancedGram c ell X) v w = X v.1 w.1 := by
  apply normalizedCenter_observed c ell (balancedGram c ell X) he hc
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] [DecidableEq α] in
theorem recover_balancedGram (c : α → K) (ell : K) (X : Matrix ι ι K)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (a₀ : α) :
    recover (normalizedCenter c ell (balancedGram c ell X)) a₀ = X := by
  ext i j
  exact normalizedCenter_balancedGram c ell X he hc (i,a₀) (j,a₀)

omit [DecidableEq ι] [DecidableEq α] in
theorem balanced_mask_iff (c : α → K) (ell : K) (X Y : Matrix ι ι K)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (mask : ι → ι → Prop)
    (port₁ port₂ : ι → ι → α) :
    (∀ i j, mask i j →
      balancedGram c ell X (i,port₁ i j) (j,port₂ i j) =
        balancedGram c ell Y (i,port₁ i j) (j,port₂ i j)) ↔
      ∀ i j, mask i j → X i j = Y i j := by
  constructor
  · intro h i j hij
    have hh := h i j hij
    simp only [balancedGram, add_right_inj] at hh
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) (hc _)) (hc _)) hh
  · intro h i j hij
    simp [balancedGram,h i j hij]

def augmentedTable (c : α → K) (m : K) : Matrix (ι × α) (Fin 1 ⊕ ι) K :=
  fun v => Sum.elim (fun _ => 1/m) (table c v)

def augDiag (c : α → K) : (Fin 1 ⊕ ι) → K :=
  Sum.elim (fun _ => 1) (fun _ => ∑ a, c a ^ 2)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α] in
theorem augTable_gram (c : α → K) (m : K) (hm : m ≠ 0)
    (hD : (Fintype.card (ι × α):K) = m^2) (hc : ∑ a, c a = 0) :
    (augmentedTable (ι:=ι) c m).transpose * augmentedTable c m =
      diagonal (augDiag (ι:=ι) c) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : i=j := Subsingleton.elim _ _
      subst j
      simp only [Fintype.card_prod, Nat.cast_mul] at hD
      simp [Matrix.mul_apply, Matrix.transpose_apply, augmentedTable, augDiag,
        Finset.sum_const, nsmul_eq_mul, hD]
      field_simp
    | inr j =>
      simp [Matrix.mul_apply, Matrix.transpose_apply, augmentedTable,
        ← Finset.mul_sum, table_col_sum, hc]
  | inr i =>
    cases j with
    | inl j =>
      simp [Matrix.mul_apply, Matrix.transpose_apply, augmentedTable,
        ← Finset.sum_mul, table_col_sum, hc]
    | inr j =>
      have h := congrArg (fun M : Matrix ι ι K => M i j) (table_gram (ι:=ι) c)
      simpa [Matrix.mul_apply, Matrix.transpose_apply, augmentedTable, augDiag,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

def augmentedLeft (c : α → K) (m : K) : Matrix (Fin 1 ⊕ ι) (ι × α) K :=
  diagonal (fun j => (augDiag (ι:=ι) c j)⁻¹) * (augmentedTable c m).transpose

omit [DecidableEq α] in
theorem augmentedLeft_inverse (c : α → K) (m : K) (hm : m ≠ 0)
    (hD : (Fintype.card (ι × α):K) = m^2) (hc : ∑ a, c a = 0)
    (hq : ∑ a, c a ^ 2 ≠ 0) :
    augmentedLeft (ι:=ι) c m * augmentedTable (ι:=ι) c m = (1 : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K) := by
  rw [augmentedLeft, Matrix.mul_assoc, augTable_gram c m hm hD hc, Matrix.diagonal_mul_diagonal]
  ext i j
  have hd : augDiag (ι:=ι) c i ≠ 0 := by
    cases i with
    | inl i => simp [augDiag]
    | inr i => exact hq
  by_cases h : i=j
  · subst j
    simp [hd]
  · simp [h]

omit [DecidableEq α] in
theorem augmentedTable_push (c : α → K) (m : K) (hm : m ≠ 0)
    (hD : (Fintype.card (ι × α):K) = m^2) (X : Matrix ι ι K) :
    PositiveCollisionGram.pushGram (augmentedTable c m) (RationalGramAnchor.separated X) =
      uMatrix _ + table c * X * (table c).transpose := by
  ext v w
  simp only [Fintype.card_prod, Nat.cast_mul] at hD
  simp [PositiveCollisionGram.pushGram, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, augmentedTable, RationalGramAnchor.separated, uMatrix,hD]
  field_simp

omit [DecidableEq α] in
theorem balanced_rank (c : α → K) (ell m : K) (X : Matrix ι ι K) (hm : m ≠ 0)
    (hD : (Fintype.card (ι × α):K) = m^2) (hc : ∑ a, c a = 0)
    (he : ell ≠ 0) (hq : ∑ a, c a ^ 2 ≠ 0) :
    (balancedGram c ell X).rank = 1 + X.rank := by
  let d := fun a => ell*c a
  have hd : ∑ a, d a = 0 := scaled_balance c ell hc
  have hdq : ∑ a, d a ^ 2 ≠ 0 := by
    change ∑ a, (ell*c a)^2 ≠ 0
    rw [scaled_square_sum]
    exact mul_ne_zero (pow_ne_zero _ he) hq
  have hl := augmentedLeft_inverse (ι:=ι) d m hm hD hd hdq
  have hh := PositiveCollisionGram.pushGram_rank _ _ hl (RationalGramAnchor.separated X)
  rw [augmentedTable_push d m hm hD, RationalGramAnchor.separated_rank] at hh
  rw [balancedGram_matrix]
  exact hh



/-- Exact literal balanced mask (all diagonal, internal group edges, and
one specified port pair for each original observed entry). -/
def BalancedAgrees (c : α → K) (ell : K) (A : Matrix (ι × α) (ι × α) K)
    (M : Matrix ι ι K) (E : α → α → Prop) (mask : ι → ι → Prop)
    (port₁ port₂ : ι → ι → α) : Prop :=
  (∀ v, A v v = uMatrix _ v v + ell^2*c v.2*c v.2) ∧
  (∀ i a b, E a b → A (i,a) (i,b) = uMatrix _ (i,a) (i,b) + ell^2*c a*c b) ∧
  ∀ i j, mask i j → A (i,port₁ i j) (j,port₂ i j) =
      balancedGram c ell M (i,port₁ i j) (j,port₂ i j)

theorem balanced_completion_iff
    (c : α → ℝ) (ell : ℝ) (A : Matrix (ι × α) (ι × α) ℝ)
    (M : Matrix ι ι ℝ) (E : α → α → Prop) (mask : ι → ι → Prop)
    (port₁ port₂ : ι → ι → α)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (hb : ∑ a, c a = 0)
    (hD : (Fintype.card (ι × α):ℝ) ≠ 0) (a₀ : α)
    (hconn : ∀ a, Relation.ReflTransGen E a a₀) :
    (A.PosSemidef ∧ RowsOne A ∧ BalancedAgrees c ell A M E mask port₁ port₂) ↔
    ∃ X : Matrix ι ι ℝ, X.PosSemidef ∧ (∀ i, X i i = 1) ∧
      (∀ i j, mask i j → X i j = M i j) ∧ A = balancedGram c ell X := by
  constructor
  · rintro ⟨hA, hr, hd, hed, hm⟩
    obtain ⟨hp, hd', heq⟩ := balanced_full_recover c ell A he hc hA hr hD hd E hed a₀ hconn
    let X := recover (normalizedCenter c ell A) a₀
    refine ⟨X,hp,hd',?_,heq⟩
    apply (balanced_mask_iff c ell X M he hc mask port₁ port₂).mp
    rw [← heq]
    exact hm
  · rintro ⟨X,hp,hd,hm,hA⟩
    rw [hA]
    refine ⟨balancedGram_psd c ell X hp, balancedGram_rows c ell X hb hD, ?_, ?_, ?_⟩
    · intro v
      simp [balancedGram,hd]
    · intro i a b _
      simp [balancedGram,hd]
    · exact (balanced_mask_iff c ell X M he hc mask port₁ port₂).mpr hm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rows_mulVec_one {β : Type*} [Fintype β] (A : Matrix β β K)
    (hr : RowsOne A) : A *ᵥ (1 : β → K) = 1 := by
  ext i
  simpa [Matrix.mulVec,dotProduct] using hr i

theorem root_centered_rows {β : Type*} [Fintype β] (S A : Matrix β β K)
    (hs : S.IsSymm) (he : S*S=A-uMatrix β)
    (hr : RowsOne A) (hD : (Fintype.card β:K) ≠ 0) :
    S *ᵥ (1 : β → K) = 0 := by
  have hzero : (S*S) *ᵥ (1 : β → K) = 0 := by
    rw [he, Matrix.sub_mulVec, rows_mulVec_one A hr,
      rows_mulVec_one _ (uMatrix_rows hD), sub_self]
  apply PositiveCollisionGram.dot_self_eq_zero
  have h := Matrix.dotProduct_transpose_mulVec S (1:β→K) (S *ᵥ (1:β→K))
  rw [hs.eq, Matrix.mulVec_mulVec, hzero, dotProduct_zero] at h
  exact h.symm

theorem root_entry_bound {β : Type*} [Fintype β] (S : Matrix β β K) (hs : S.IsSymm)
    (b : β → K) (hb : ∀ i, (S*S) i i = (b i)^2) (v w : β) :
    |S v w| ≤ |b v| := by
  apply sq_le_sq.mp
  have he : (S*S) v v = ∑ i, (S v i)^2 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs.apply v i,pow_two]
  have hh := Finset.single_le_sum (f := fun i => (S v i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ w)
  rwa [← he, hb] at hh

theorem root_positive {β : Type*} [Fintype β] (S : Matrix β β K) (hs : S.IsSymm)
    (b : β → K) (hb : ∀ i, (S*S) i i = (b i)^2)
    (hsmall : ∀ i, |b i| < 1/(Fintype.card β:K)) :
    ∀ v w, 0 < (uMatrix (K:=K) β + S : Matrix β β K) v w := by
  intro v w
  have h := (abs_lt.mp (lt_of_le_of_lt (root_entry_bound S hs b hb v w) (hsmall v))).1
  simp only [Matrix.add_apply,uMatrix]
  linarith

/-- For an actual symmetric centered square root, positivity and both
stochastic sums are automatic under the uniform bound. Existence of the
PSD square root itself is the separate spectral-theorem input. -/
theorem root_markov (β : Type*) [Fintype β] (S A : Matrix β β K)
    (hs : S.IsSymm) (he : S*S=A-uMatrix β) (hr : RowsOne A)
    (hD : (Fintype.card β:K) ≠ 0)
    (b : β → K) (hb : ∀ i, (S*S) i i = (b i)^2)
    (hsmall : ∀ i, |b i| < 1/(Fintype.card β:K)) :
    let P := uMatrix β + S
    P.IsSymm ∧ RowsOne P ∧ RowsOne P.transpose ∧
      (∀ v w, 0 < P v w) ∧ P*P=A := by
  let U : Matrix β β K := uMatrix β
  have hz := root_centered_rows S A hs he hr hD
  have hrow : ∀ v, ∑ w, S v w = 0 := by
    intro v
    simpa [Matrix.mulVec,dotProduct] using congrFun hz v
  have hcol : ∀ w, ∑ v, S v w = 0 := by
    intro w
    simpa [hs.apply w] using hrow w
  have hSU : S*U=0 := by
    ext i j
    simp [U, Matrix.mul_apply,uMatrix,← Finset.sum_mul,hrow]
  have hUS : U*S=0 := by
    ext i j
    simp [U, Matrix.mul_apply,uMatrix,← Finset.mul_sum,hcol]
  have hUU : U*U=U := right_uMatrix U (uMatrix_rows hD)
  have hP : (U+S).IsSymm := by
    change (U+S).transpose = U+S
    rw [Matrix.transpose_add, uMatrix_symmetric, hs.eq]
  have hrP : RowsOne (U+S) := by
    intro v
    have hu : RowsOne U := uMatrix_rows hD
    simp only [Matrix.add_apply,Finset.sum_add_distrib,hu v,hrow,add_zero]
  refine ⟨hP,hrP,by rwa [hP.eq],root_positive S hs b hb hsmall,?_⟩
  change (U+S)*(U+S)=A
  simp only [Matrix.add_mul,Matrix.mul_add,hUU,hUS,hSU,he,add_zero,zero_add]
  change U+(A-U)=A
  abel

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem stochastic_power_mix {β : Type*} [Fintype β] [DecidableEq β]
    (B : Matrix β β K) (eta : K) (hB : RowsOne B) (hBt : RowsOne B.transpose)
    (hD : (Fintype.card β:K) ≠ 0) (n : ℕ) :
    ((1-eta) • uMatrix β + eta • B)^n =
      uMatrix β + eta^n • (B^n-uMatrix β) := by
  let U : Matrix β β K := uMatrix β
  let A : Matrix β β K := (1-eta) • U+eta • B
  have hBU : B*U=U := right_uMatrix B hB
  have hUB : U*B=U := left_uMatrix B hBt
  have hUU : U*U=U := right_uMatrix U (uMatrix_rows hD)
  have hpow : ∀ k : ℕ, B^k*U=U := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc,hBU,ih]
  change A^n=U+eta^n • (B^n-U)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [A,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      hUU,hUB,hpow,sub_self,smul_zero,add_zero,pow_succ]
    module



omit [DecidableEq α] in
/-- A finite Gram factor fits into the remaining dimensions of a square
alphabet; the actual separated-block factor supplies the unit axis. -/
theorem balanced_transition_from_factor (c : α → K) (ell m : K)
    (X : Matrix ι ι K) (k : ℕ) (hf : PositiveCollisionGram.GramFactor X k)
    (hdiag : ∀ i, X i i = 1) (hcard : Fintype.card (ι × α) = k+1)
    (hm : 0 < m) (hD : (Fintype.card (ι × α):K) = m^2)
    (hc : ∑ a, c a = 0)
    (hsmall : ∀ a, |ell*c a| < 1/(Fintype.card (ι × α):K)) :
    ∃ Q : Matrix (ι × α) (ι × α) K,
      RowsOne Q ∧ RowsOne Q.transpose ∧ (∀ v w, 0 < Q v w) ∧
        Q * Q.transpose = balancedGram c ell X := by
  obtain ⟨W,hW⟩ := (PositiveCollisionGram.separated_factor_iff X k).mpr hf
  let e : (ι × α) ≃ Fin (k+1) := (Fintype.equivFin _).trans (finCongr hcard)
  let x := W (Sum.inl 0) ∘ e
  let V := fun i => W (Sum.inr i) ∘ e
  have hx : x ⬝ᵥ x = 1 := by
    change (W (Sum.inl 0) ∘ e) ⬝ᵥ (W (Sum.inl 0) ∘ e) = 1
    rw [comp_equiv_dotProduct_comp_equiv]
    change PositiveCollisionGram.gram W (Sum.inl 0) (Sum.inl 0) = 1
    rw [hW]
    simp [RationalGramAnchor.separated]
  have ho : ∀ i, x ⬝ᵥ V i = 0 := by
    intro i
    change (W (Sum.inl 0) ∘ e) ⬝ᵥ (W (Sum.inr i) ∘ e) = 0
    rw [comp_equiv_dotProduct_comp_equiv]
    change PositiveCollisionGram.gram W (Sum.inl 0) (Sum.inr i) = 0
    rw [hW]
    rfl
  have hV : PositiveCollisionGram.gram V = X := by
    ext i j
    change (W (Sum.inr i) ∘ e) ⬝ᵥ (W (Sum.inr j) ∘ e) = X i j
    rw [comp_equiv_dotProduct_comp_equiv]
    change PositiveCollisionGram.gram W (Sum.inr i) (Sum.inr j) = X i j
    rw [hW]
    rfl
  exact balanced_transition_factor c ell m X V x hx ho hV hdiag hm hD hc hsmall



omit [DecidableEq ι] [DecidableEq α] in
theorem balancedGram_realCast (c : α → ℚ) (ell : ℚ) (X : Matrix ι ι ℚ) :
    RationalGramAnchor.realCast (balancedGram c ell X) =
      balancedGram (fun a => (c a : ℝ)) (ell : ℝ) (RationalGramAnchor.realCast X) := by
  ext v w
  simp [RationalGramAnchor.realCast,balancedGram,uMatrix]

omit [DecidableEq α] in
theorem rational_balanced_psd (c : α → ℚ) (ell : ℚ) (X : Matrix ι ι ℚ)
    (hX : (RationalGramAnchor.realCast X).PosSemidef) :
    (RationalGramAnchor.realCast (balancedGram c ell X)).PosSemidef := by
  rw [balancedGram_realCast]
  exact balancedGram_psd _ _ _ hX

theorem root_markov_psd {β : Type*} [Fintype β] (S A : Matrix β β ℝ)
    (hS : S.PosSemidef) (he : S*S=A-uMatrix β) (hr : RowsOne A)
    (hD : (Fintype.card β:ℝ) ≠ 0)
    (b : β → ℝ) (hb : ∀ i, (S*S) i i = (b i)^2)
    (hsmall : ∀ i, |b i| < 1/(Fintype.card β:ℝ)) :
    let P := uMatrix β + S
    P.PosSemidef ∧ P.IsSymm ∧ RowsOne P ∧ RowsOne P.transpose ∧
      (∀ v w, 0 < P v w) ∧ P*P=A := by
  exact ⟨(uMatrix_psd _).add hS,
    root_markov β S A (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian) he hr hD b hb hsmall⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rows_mul {β : Type*} [Fintype β] (A B : Matrix β β K)
    (hA : RowsOne A) (hB : RowsOne B) : RowsOne (A*B) := by
  intro i
  have h : (A*B) *ᵥ (1 : β→K) = 1 := by
    rw [← Matrix.mulVec_mulVec,rows_mulVec_one B hB,rows_mulVec_one A hA]
  simpa [Matrix.mulVec,dotProduct] using congrFun h i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rows_pow {β : Type*} [Fintype β] [DecidableEq β] (B : Matrix β β K)
    (hB : RowsOne B) (n : ℕ) : RowsOne (B^n) := by
  induction n with
  | zero => intro i; simp [Matrix.one_apply]
  | succ n ih => rw [pow_succ]; exact rows_mul _ _ ih hB

theorem nonneg_pow {β : Type*} [Fintype β] [DecidableEq β] (B : Matrix β β K)
    (hB : ∀ i j, 0 ≤ B i j) (n : ℕ) : ∀ i j, 0 ≤ (B^n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> positivity
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hB k j))

/-- Exact row-L1 mixing bound (twice total variation) for a common uniform
reset. Derived from the kernel power identity, not a floating eigenvalue. -/
theorem stochastic_power_l1_bound {β : Type*} [Fintype β] [DecidableEq β]
    (B : Matrix β β K) (eta : K) (he : 0 ≤ eta)
    (hB : RowsOne B) (hBt : RowsOne B.transpose) (hnB : ∀ i j, 0 ≤ B i j)
    (hD : (Fintype.card β:K) ≠ 0) (n : ℕ) (i : β) :
    ∑ j, |(((1-eta) • uMatrix (K:=K) β + eta • B : Matrix β β K)^n) i j - uMatrix (K:=K) β i j| ≤ 2 * eta^n := by
  let U : Matrix β β K := uMatrix β
  rw [stochastic_power_mix B eta hB hBt hD n]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg he n)]
  rw [← Finset.mul_sum]
  have h : (∑ j, |(B^n) i j-U i j|) ≤ 2 := by
    calc
      _ ≤ ∑ j, ((B^n) i j+U i j) := by
        apply Finset.sum_le_sum
        intro j _
        have hx := nonneg_pow B hnB n i j
        have hy : 0 ≤ U i j := by unfold U uMatrix; positivity
        apply abs_le.mpr
        constructor <;> linarith
      _ = 2 := by
        rw [Finset.sum_add_distrib, rows_pow B hB n i, uMatrix_rows hD i]
        norm_num
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (pow_nonneg he n)



#print axioms table_col_sum
#print axioms table_gram
#print axioms table_transpose_ones
#print axioms uMatrix_rows
#print axioms uMatrix_symmetric
#print axioms right_uMatrix
#print axioms left_uMatrix
#print axioms uMatrix_psd
#print axioms center_psd
#print axioms balancedGram_matrix
#print axioms balancedGram_psd
#print axioms balancedGram_rows
#print axioms normalizedCenter_entry
#print axioms normalizedCenter_psd
#print axioms normalizedCenter_restore
#print axioms normalizedCenter_observed
#print axioms unit_columns
#print axioms connected_columns
#print axioms recover_psd
#print axioms connected_recover
#print axioms balanced_full_recover
#print axioms table_uniform_zero
#print axioms scaled_balance
#print axioms scaled_square_sum
#print axioms balancedGram_table
#print axioms balancedGram_eigen
#print axioms table_mulVec_at
#print axioms table_mulVec_inj
#print axioms balancedGram_zero_perp
#print axioms transition_rows
#print axioms transition_cols
#print axioms transition_gram
#print axioms transition_positive
#print axioms balanced_transition_factor
#print axioms normalizedCenter_balancedGram
#print axioms recover_balancedGram
#print axioms balanced_mask_iff
#print axioms augTable_gram
#print axioms augmentedLeft_inverse
#print axioms augmentedTable_push
#print axioms balanced_rank
#print axioms balanced_completion_iff
#print axioms rows_mulVec_one
#print axioms root_centered_rows
#print axioms root_entry_bound
#print axioms root_positive
#print axioms root_markov
#print axioms stochastic_power_mix
#print axioms balanced_transition_from_factor
#print axioms balancedGram_realCast
#print axioms rational_balanced_psd
#print axioms root_markov_psd
#print axioms rows_mul
#print axioms rows_pow
#print axioms nonneg_pow
#print axioms stochastic_power_l1_bound

end D5.S3.QuadraticForms.BalancedMarkovGram
