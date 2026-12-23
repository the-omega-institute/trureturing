/- GID: D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/RationalCompressionDilation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gram-defect completion, exact real rank, and a sharp rational family. -/

import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
For a symmetric compression over an ordered field, the block idempotence
equation is equivalent to a Gram factorization of its defect. Over the reals,
the rank of the positive defect gives the exact auxiliary dimension. A rational
diagonal family reaches the sharp lower bound of the defect rank plus three.
-/






open Matrix
open scoped Matrix MatrixOrder BigOperators

namespace RationalCompressionDilation

private def unitAxis (n : ℕ) : Fin (n + 1) → ℚ := Pi.single 0 1

private def reflection {n : ℕ} (u x : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  x - ((2 * (u ⬝ᵥ x)) / (u ⬝ᵥ u)) • u

private theorem reflection_dot {n : ℕ} (u x y : Fin (n + 1) → ℚ)
    (hu : u ⬝ᵥ u ≠ 0) :
    reflection u x ⬝ᵥ reflection u y = x ⬝ᵥ y := by
  simp only [reflection, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, show x ⬝ᵥ u = u ⬝ᵥ x from dotProduct_comm x u]
  field_simp
  ring

private theorem axis_dot {n : ℕ} (x : Fin (n + 1) → ℚ) :
    x ⬝ᵥ unitAxis n = x 0 := by simp [unitAxis]

private theorem align_first {n : ℕ} (v : Fin (n + 1) → ℚ) (hv : v ⬝ᵥ v = 1) :
    ∃ f : (Fin (n + 1) → ℚ) → (Fin (n + 1) → ℚ),
      f v = unitAxis n ∧ ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y := by
  by_cases e : v = unitAxis n
  · exact ⟨id, e, fun _ _ => rfl⟩
  let u := v - unitAxis n
  have hne : u ⬝ᵥ u ≠ 0 := fun hz => e (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz))
  refine ⟨reflection u, ?_, fun x y => reflection_dot u x y hne⟩
  have hself : unitAxis n ⬝ᵥ unitAxis n = 1 := by rw [axis_dot]; simp [unitAxis]
  have he : unitAxis n ⬝ᵥ v = v 0 := by rw [dotProduct_comm, axis_dot]
  have huv : u ⬝ᵥ v = 1 - v 0 := by rw [show u = v - unitAxis n from rfl, sub_dotProduct, hv, he]
  have huu : u ⬝ᵥ u = 2 * (1 - v 0) := by
    rw [show u = v - unitAxis n from rfl]
    simp only [sub_dotProduct, dotProduct_sub, axis_dot, hv, he, hself]
    ring
  unfold reflection
  rw [show 2 * (u ⬝ᵥ v) / (u ⬝ᵥ u) = 1 by rw [huv, ← huu, div_self hne]]
  rw [one_smul]
  change v - (v - unitAxis n) = unitAxis n
  exact sub_sub_cancel _ _

private theorem last_row_overflow
    (noThree : ¬ ∃ x y z : ℚ, x^2 + y^2 + z^2 = 7)
    {n : ℕ} (x : Fin n → ℚ) (hx : x ⬝ᵥ x = 7) : 4 ≤ n := by
  by_contra! hn
  interval_cases n
  · simp [dotProduct] at hx
  · exact noThree ⟨x 0, 0, 0, by simpa [dotProduct, pow_two] using hx⟩
  · exact noThree ⟨x 0, x 1, 0, by simpa [dotProduct, Fin.sum_univ_two, pow_two] using hx⟩
  · exact noThree ⟨x 0, x 1, x 2, by simpa [dotProduct, Fin.sum_univ_three, pow_two] using hx⟩

/-- A rational orthogonal frame of m unit rows and a final squared length seven
requires at least m+4 coordinates. -/
private theorem lower_bound
    (noThree : ¬ ∃ x y z : ℚ, x^2 + y^2 + z^2 = 7)
    (m n : ℕ) (rows : Fin (m + 1) → Fin n → ℚ)
    (hnorm : ∀ i, rows i ⬝ᵥ rows i = if i = Fin.last m then 7 else 1)
    (horth : ∀ i j, i ≠ j → rows i ⬝ᵥ rows j = 0) : m + 4 ≤ n := by
  induction m generalizing n with
  | zero =>
      exact last_row_overflow noThree (rows (Fin.last 0)) (by simp [hnorm])
  | succ m ih =>
      cases n with
      | zero =>
          have h := hnorm (Fin.last (m + 1))
          simp [dotProduct] at h
      | succ n =>
          have first_norm : rows 0 ⬝ᵥ rows 0 = 1 := by
            have ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
              intro h
              have he := congrArg Fin.val h
              simp at he
            simpa [ne] using hnorm 0
          obtain ⟨f, hf, hdot⟩ := align_first (rows 0) first_norm
          have zero_head (i : Fin (m + 1)) : f (rows i.succ) 0 = 0 := by
            rw [← axis_dot (f (rows i.succ)), ← hf, hdot]
            exact horth i.succ 0 (Fin.succ_ne_zero i)
          let tail : Fin (m + 1) → Fin n → ℚ := fun i j => f (rows i.succ) j.succ
          have tails_dot (i j : Fin (m + 1)) :
              tail i ⬝ᵥ tail j = rows i.succ ⬝ᵥ rows j.succ := by
            rw [← hdot]
            simp [tail, dotProduct, Fin.sum_univ_succ, zero_head]
          have ht : m + 4 ≤ n := ih n tail (fun i => by
            rw [tails_dot, hnorm]
            simp [← Fin.succ_last]
          ) (fun i j h => (tails_dot i j).trans
            (horth i.succ j.succ (fun e => h (Fin.succ_injective _ e))))
          omega


private theorem no_three_sq_seven : ¬ ∃ x y z : ℚ, x^2 + y^2 + z^2 = 7 := by
  intro h
  have e := (D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff 7).mp h
  exact e ⟨0, 0, by decide⟩

/-- The diagonal defect of the rank-`m+1` rational compression with eigenvalues
`1/2, …, 1/2, 1/8` requires at least `m+4` rational Gram columns. -/
private theorem diagonal_defect_lower_bound (m n : ℕ) (B : Matrix (Fin (m + 1)) (Fin n) ℚ)
    (hB : B * B.transpose =
      Matrix.diagonal (fun i => if i = Fin.last m then 7 / 64 else 1 / 4)) :
    m + 4 ≤ n := by
  let scale (i : Fin (m + 1)) : ℚ := if i = Fin.last m then 8 else 2
  let rows (i : Fin (m + 1)) : Fin n → ℚ := scale i • B i
  have row_dot (i j : Fin (m + 1)) :
      B i ⬝ᵥ B j = if i = j then if i = Fin.last m then 7 / 64 else 1 / 4 else 0 := by
    have e := congrFun (congrFun hB i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.diagonal_apply] using e
  apply lower_bound no_three_sq_seven m n rows
  · intro i
    by_cases e : i = Fin.last m <;>
      norm_num [rows, scale, smul_dotProduct, dotProduct_smul, smul_eq_mul, row_dot, e]
  · intro i j h
    simp [rows, smul_dotProduct, dotProduct_smul, smul_eq_mul, row_dot, h]

private def sharpRows (m : ℕ) (i : Fin (m + 1)) : Fin m ⊕ Fin 4 → ℚ :=
  Fin.lastCases
    (Sum.elim 0 (fun j => if j = 0 then 1 / 4 else 1 / 8))
    (fun k => Sum.elim (Pi.single k (1 / 2)) 0) i

private theorem sharpRows_dot (m : ℕ) (i j : Fin (m + 1)) :
    sharpRows m i ⬝ᵥ sharpRows m j =
      if i = j then if i = Fin.last m then 7 / 64 else 1 / 4 else 0 := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · norm_num [sharpRows, sumElim_dotProduct_sumElim, dotProduct, Fin.sum_univ_succ]
    · simp [sharpRows, Ne.symm (Fin.castSucc_ne_last b)]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [sharpRows, Fin.castSucc_ne_last]
    · by_cases h : a = b <;>
        norm_num [sharpRows, Fin.castSucc_ne_last, h]

/-- The sharp diagonal defect admits a Gram factor with exactly `m+4` columns. -/
private theorem diagonal_defect_attained (m : ℕ) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 4)) ℚ,
      B * B.transpose =
        Matrix.diagonal (fun i => if i = Fin.last m then 7 / 64 else 1 / 4) := by
  let e : Fin m ⊕ Fin 4 ≃ Fin (m + 4) := finSumFinEquiv
  refine ⟨fun i => sharpRows m i ∘ e.symm, ?_⟩
  ext i j
  change (sharpRows m i ∘ e.symm) ⬝ᵥ (sharpRows m j ∘ e.symm) = _
  rw [comp_equiv_symm_dotProduct, Function.comp_def]
  simp [sharpRows_dot, Matrix.diagonal_apply]


/-- The rational diagonal compression with `m` eigenvalues `1/2` and a last
eigenvalue `1/8`. -/
def sharpCompression (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.diagonal (fun i => if i = Fin.last m then 1 / 8 else 1 / 2)

private theorem sharpCompression_defect (m : ℕ) :
    sharpCompression m * (1 - sharpCompression m) =
      Matrix.diagonal (fun i => if i = Fin.last m then 7 / 64 else 1 / 4) := by
  let a (i : Fin (m + 1)) : ℚ := if i = Fin.last m then 1 / 8 else 1 / 2
  change Matrix.diagonal a * (1 - Matrix.diagonal a) = _
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub (fun _ => 1) a,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = Fin.last m <;> norm_num [a, h]

private theorem dotProduct_extend_zero {ι κ K : Type*}
    [Fintype ι] [Fintype κ] [Semiring K]
    (e : ι ↪ κ) (x y : ι → K) :
    Function.extend e x 0 ⬝ᵥ Function.extend e y 0 = x ⬝ᵥ y := by
  classical
  let term (k : κ) := Function.extend e x 0 k * Function.extend e y 0 k
  change (∑ k, term k) = ∑ i, x i * y i
  calc
    (∑ k, term k) = ∑ k ∈ Finset.univ.map e, term k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have outside : ¬ ∃ a, e a = k := fun ⟨a, ha⟩ =>
        hk (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [term, Function.extend_apply' _ _ _ outside]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change Function.extend e x 0 (e i) * Function.extend e y 0 (e i) = _
      rw [e.injective.extend_apply, e.injective.extend_apply]

/-- A rational Gram factor of the sharp compression defect exists exactly when
there are at least `m+4` auxiliary coordinates. -/
private theorem sharpCompression_gram_iff (m n : ℕ) :
    (∃ B : Matrix (Fin (m + 1)) (Fin n) ℚ,
      B * B.transpose = sharpCompression m * (1 - sharpCompression m)) ↔ m + 4 ≤ n := by
  rw [sharpCompression_defect]
  constructor
  · rintro ⟨B, hB⟩
    exact diagonal_defect_lower_bound m n B hB
  · intro hn
    obtain ⟨B, hB⟩ := diagonal_defect_attained m
    let e : Fin (m + 4) ↪ Fin n := Fin.castLEEmb hn
    refine ⟨fun i => Function.extend e (B i) 0, ?_⟩
    ext i j
    have h := congrFun (congrFun hB i) j
    change Function.extend e (B i) 0 ⬝ᵥ Function.extend e (B j) 0 = _
    rw [dotProduct_extend_zero e]
    exact h

section

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq m] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem selfAdjoint (A : Matrix m m K) (hA : A.transpose = A) (x y : m → K) :
    x ⬝ᵥ (A.mulVecLin y) = (A.mulVecLin x) ⬝ᵥ y := by
  change _ ⬝ᵥ (_ *ᵥ _) = (_ *ᵥ _) ⬝ᵥ _
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [DecidableEq m] in
private theorem range_ker_disjoint (A : Matrix m m K) (hA : A.transpose = A) :
    Disjoint (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin) := by
  rw [Submodule.disjoint_def]
  intro x hx hker
  obtain ⟨y, rfl⟩ := hx
  rw [LinearMap.mem_ker] at hker
  apply dotProduct_self_eq_zero.mp
  rw [← selfAdjoint A hA, hker, dotProduct_zero]

omit [DecidableEq m] in
private theorem range_ker_complement (A : Matrix m m K) (hA : A.transpose = A) :
    IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin) := by
  have h := range_ker_disjoint A hA
  refine ⟨h, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have dimension := A.mulVecLin.finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin)
  rw [h.eq_bot, finrank_bot, add_zero, dimension] at e
  exact e


omit [DecidableEq m] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_zero_of_range_ker (A : Matrix m m K) (hA : A.transpose = A)
    {x y : m → K} (hx : x ∈ LinearMap.range A.mulVecLin) (hy : y ∈ LinearMap.ker A.mulVecLin) :
    x ⬝ᵥ y = 0 := by
  obtain ⟨z, rfl⟩ := hx
  rw [LinearMap.mem_ker] at hy
  rw [← selfAdjoint A hA, hy, dotProduct_zero]

/-- A symmetric matrix over an ordered field has a symmetric commuting reflexive inverse. -/
private theorem exists_reflexive_inverse (A : Matrix m m K) (hA : A.transpose = A) :
    ∃ C : Matrix m m K, C.transpose = C ∧ A * C = C * A ∧
      A * C * A = A ∧ C * A * C = C := by
  let f := A.mulVecLin
  let U := LinearMap.range f
  let V := LinearMap.ker f
  have h : IsCompl U V := range_ker_complement A hA
  let cut := U.projectionOnto V h
  let project := U.projection V h
  let restricted : U →ₗ[K] U :=
    (f.comp U.subtype).codRestrict U (fun u => ⟨u, rfl⟩)
  have inj : Function.Injective restricted := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    apply Subtype.ext
    have z : (u : m → K) ∈ V := by
      apply LinearMap.mem_ker.mpr
      exact congrArg Subtype.val hu
    exact Submodule.disjoint_def.mp h.disjoint (u : m → K) u.property z
  let inv := LinearEquiv.ofInjectiveEndo restricted inj
  let c : (m → K) →ₗ[K] (m → K) :=
    U.subtype.comp (inv.symm.toLinearMap.comp cut)
  have hcRange (x : m → K) : c x ∈ U := SetLike.coe_mem _
  have f_project (x : m → K) : f (project x) = f x := by
    have hz := LinearMap.mem_ker.mp (Submodule.sub_projection_mem h x)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have fc (x : m → K) : f (c x) = project x := by
    change (inv (inv.symm (cut x))).val = (cut x).val
    rw [LinearEquiv.apply_symm_apply]
  have cf (x : m → K) : c (f x) = project x := by
    have hcut : cut (f x) = inv (cut x) := by
      apply Subtype.ext
      change ((cut (f x) : U) : m → K) = f (project x)
      rw [Submodule.coe_projectionOnto_apply, f_project]
      exact Submodule.projection_apply_of_mem_left h ⟨x, rfl⟩
    change (inv.symm (cut (f x))).val = (cut x).val
    rw [hcut, LinearEquiv.symm_apply_apply]
  have cSym (x y : m → K) : c x ⬝ᵥ y = x ⬝ᵥ c y := by
    have hy : c x ⬝ᵥ (y - project y) = 0 :=
      dot_zero_of_range_ker A hA (hcRange x) (Submodule.sub_projection_mem h y)
    have hx : c y ⬝ᵥ (x - project x) = 0 :=
      dot_zero_of_range_ker A hA (hcRange y) (Submodule.sub_projection_mem h x)
    rw [dotProduct_sub, sub_eq_zero] at hx hy
    calc
      c x ⬝ᵥ y = c x ⬝ᵥ project y := hy
      _ = (project x) ⬝ᵥ c y := by
        rw [← fc y, ← fc x]
        exact selfAdjoint A hA _ _
      _ = x ⬝ᵥ c y := by rw [dotProduct_comm (project x), ← hx, dotProduct_comm]
  let C := c.toMatrix'
  have matC : C.mulVecLin = c := Matrix.toLin'_toMatrix' c
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · ext i j
    have eq := cSym (Pi.single j 1) (Pi.single i 1)
    rw [← matC] at eq
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      dotProduct_single_one, single_dotProduct] using eq.symm
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (A * C).mulVecLin x = (C * A).mulVecLin x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, matC]
    exact (fc x).trans (cf x).symm
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (A * C * A).mulVecLin x = f x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, matC]
    exact (congrArg f (cf x)).trans (f_project x)
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (C * A * C).mulVecLin x = C.mulVecLin x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, matC]
    exact (cf (c x)).trans (Submodule.projection_apply_of_mem_left h (hcRange x))

omit [Fintype m] [DecidableEq m] in
private theorem gram_zero {B : Matrix m n K} (h : B * B.transpose = 0) : B = 0 := by
  ext i j
  have dot : B i ⬝ᵥ B i = 0 := by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun h i) i
  exact congrFun (dotProduct_self_eq_zero.mp dot) j

private theorem block_completion (A C : Matrix m m K) (B : Matrix m n K)
    (hA : A.transpose = A) (hC : C.transpose = C) (hcomm : A * C = C * A)
    (haca : A * C * A = A) (hcac : C * A * C = C)
    (hB : B * B.transpose = A - A * A) :
    let D := B.transpose * C * B
    let R := Matrix.fromBlocks A B B.transpose D
    R.transpose = R ∧ R * R = R := by
  dsimp only
  let D := B.transpose * C * B
  let F := (1 - A * C)
  have hfA : F * A = 0 := by simp [F, sub_mul, haca]
  have hfB : F * B = 0 := by
    apply gram_zero
    calc
      (F * B) * (F * B).transpose = (F * (B * B.transpose)) * F.transpose := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hB, mul_sub, ← Matrix.mul_assoc F A, hfA, zero_mul, sub_zero, zero_mul]
  have hab : A * C * B = B := by
    simp only [F, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hfB
    exact hfB.symm
  have mC : C * (A - A * A) * C = C - C * A := by
    rw [mul_sub, sub_mul, hcac, ← Matrix.mul_assoc C A A, Matrix.mul_assoc (C * A) A C,
      hcomm, ← Matrix.mul_assoc, hcac]
  have htop : A * B + B * D = B := by
    calc
      A * B + B * D = A * B + ((B * B.transpose) * C) * B := by
        simp only [D, Matrix.mul_assoc]
      _ = A * B + ((1 - A) * (A * C)) * B := by
        rw [hB]
        congr 2
        noncomm_ring
      _ = B := by
        rw [Matrix.mul_assoc (1-A), hab, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hd : D.transpose = D := by
    simp only [D, transpose_mul, transpose_transpose, hC, Matrix.mul_assoc]
  have hbottom : B.transpose * A + D * B.transpose = B.transpose := by
    have e := congrArg Matrix.transpose htop
    simpa only [transpose_add, transpose_mul, hA, hd] using e
  have hdd : B.transpose * B + D * D = D := by
    calc
      B.transpose * B + D * D
          = B.transpose * B + (B.transpose * (C * (B * B.transpose) * C)) * B := by
            simp only [D, Matrix.mul_assoc]
      _ = D := by
        rw [hB, mC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc B.transpose (C * A),
          ← hcomm, hab, add_sub_cancel]
  change (Matrix.fromBlocks A B B.transpose D).transpose = _ ∧
    Matrix.fromBlocks A B B.transpose D * Matrix.fromBlocks A B B.transpose D = _
  constructor
  · rw [fromBlocks_transpose, hA, transpose_transpose, hd]
  · rw [fromBlocks_multiply, htop, hbottom, hdd, hB, add_sub_cancel]

private theorem compression_gram_iff_of_inverse (A C : Matrix m m K)
    (hA : A.transpose = A) (hC : C.transpose = C) (hcomm : A * C = C * A)
    (haca : A * C * A = A) (hcac : C * A * C = C) :
    (∃ R : Matrix (m ⊕ n) (m ⊕ n) K,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = A) ↔
    ∃ B : Matrix m n K, B * B.transpose = A * (1 - A) := by
  constructor
  · rintro ⟨R, hs, hid, htop⟩
    let B := R.toBlocks₁₂
    refine ⟨B, ?_⟩
    have low : R.toBlocks₂₁ = B.transpose := by
      ext i j
      exact (congrFun (congrFun hs (Sum.inr i)) (Sum.inl j)).symm
    have hreassemble : Matrix.fromBlocks A B B.transpose R.toBlocks₂₂ = R := by
      rw [← htop, ← low, fromBlocks_toBlocks]
    have eq := congrArg (Matrix.toBlocks₁₁ (n := m) (l := m)) hid
    nth_rw 1 [← hreassemble] at eq
    rw [show R = Matrix.fromBlocks A B B.transpose R.toBlocks₂₂ from hreassemble.symm,
      fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at eq
    rw [mul_sub, mul_one]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact eq)
  · rintro ⟨B, hB⟩
    have hGram : B * B.transpose = A - A * A := by rwa [mul_sub, mul_one] at hB
    have e := block_completion A C B hA hC hcomm haca hcac hGram
    exact ⟨_, e.1, e.2, toBlocks_fromBlocks₁₁ _ _ _ _⟩

/-- A symmetric compression admits an orthogonal projection extension exactly
when its defect has a Gram factor with the prescribed auxiliary index type. -/
theorem compression_gram_iff (A : Matrix m m K) (hA : A.transpose = A) :
    (∃ R : Matrix (m ⊕ n) (m ⊕ n) K,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = A) ↔
    ∃ B : Matrix m n K, B * B.transpose = A * (1 - A) := by
  obtain ⟨C, hC, hcomm, haca, hcac⟩ := exists_reflexive_inverse A hA
  exact compression_gram_iff_of_inverse A C hA hC hcomm haca hcac

end

theorem sharp_projection_dimension (m n : ℕ) :
    (∃ R : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℚ,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = sharpCompression m) ↔ m + 4 ≤ n := by
  have symmetric (m : ℕ) : (sharpCompression m).transpose = sharpCompression m :=
    diagonal_transpose _
  exact (compression_gram_iff (n := Fin n) _ (symmetric m)).trans
    (sharpCompression_gram_iff m n)


private theorem spectralGram {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosSemidef) :
    ∃ B : Matrix m {i // hH.1.eigenvalues i ≠ 0} ℝ, B * B.transpose = H := by
  classical
  let eig := hH.1.eigenvalues
  let U : Matrix m m ℝ := hH.1.eigenvectorUnitary
  let J := {i // eig i ≠ 0}
  let B : Matrix m J ℝ := fun i k => U i k * Real.sqrt (eig k)
  refine ⟨B, ?_⟩
  have spectral : H = U * diagonal eig * U.transpose := by
    conv_lhs => rw [hH.1.spectral_theorem]
    simp [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Eq.trans ?_ spectral.symm
  ext i j
  rw [mul_apply, mul_apply]
  simp only [transpose_apply, B, mul_diagonal]
  have heq (k : J) :
      U i k * Real.sqrt (eig k) * (U j k * Real.sqrt (eig k)) =
        U i k * eig k * U j k := by
    have sq := Real.mul_self_sqrt (hH.eigenvalues_nonneg k)
    calc
      _ = U i k * (Real.sqrt (eig k) * Real.sqrt (eig k)) * U j k := by ring
      _ = _ := by rw [sq]
  let f (k : m) := U i k * eig k * U j k
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => heq k)) ?_
  change (∑ k : J, f k) = ∑ k : m, f k
  have h := Fintype.sum_subtype_add_sum_subtype (fun k => eig k ≠ 0) f
  have z : (∑ k : {i // ¬ eig i ≠ 0}, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [f, not_ne_iff.mp k.property]
  rw [z, add_zero] at h
  exact h

private theorem exists_real_gram_iff {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosSemidef) (n : ℕ) :
    (∃ B : Matrix m (Fin n) ℝ, B * B.transpose = H) ↔ H.rank ≤ n := by
  constructor
  · rintro ⟨B, rfl⟩
    rw [rank_self_mul_transpose]
    simpa only [Fintype.card_fin] using rank_le_card_width B
  · intro h
    obtain ⟨B, hB⟩ := spectralGram hH
    rw [hH.1.rank_eq_card_non_zero_eigs] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card {i // hH.1.eigenvalues i ≠ 0} ≤ Fintype.card (Fin n) by simpa only [Fintype.card_fin] using h)
    refine ⟨fun i => Function.extend e (B i) 0, ?_⟩
    ext i j
    have target := congrFun (congrFun hB i) j
    change Function.extend e (B i) 0 ⬝ᵥ Function.extend e (B j) 0 = _
    change B i ⬝ᵥ B j = _ at target
    exact (dotProduct_extend_zero e _ _).trans target


private theorem contraction_defect_psd {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 1) :
    (A * (1 - A)).PosSemidef :=
  (Commute.mul_nonneg h₀ (sub_nonneg.mpr h₁)
    ((Commute.one_right A).sub_right (Commute.refl A))).posSemidef


/-- Over the reals the rank of the defect is the exact auxiliary dimension
threshold for extending a symmetric positive contraction to a projection. -/
theorem real_projection_dimension {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (h₀ : 0 ≤ A) (h₁ : A ≤ 1) (n : ℕ) :
    (∃ R : Matrix (m ⊕ Fin n) (m ⊕ Fin n) ℝ,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = A) ↔
    (A * (1 - A)).rank ≤ n := by
  have hA : A.transpose = A := by
    have adjoint := (Matrix.nonneg_iff_posSemidef.mp h₀).1
    exact (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans adjoint
  exact (compression_gram_iff A hA).trans
    (exists_real_gram_iff (contraction_defect_psd h₀ h₁) n)


end RationalCompressionDilation
