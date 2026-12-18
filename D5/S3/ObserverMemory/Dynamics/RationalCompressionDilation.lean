/- GID: D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/RationalCompressionDilation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gram-factor projection completion and a sharp rational auxiliary dimension. -/


import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational projection completions and a sharp auxiliary-dimension family. -/



open Matrix
open scoped Matrix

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
    rw [show Function.extend e (B i) 0 ⬝ᵥ Function.extend e (B j) 0 = B i ⬝ᵥ B j by
      rw [dotProduct, dotProduct]
      let term (k : Fin n) := Function.extend e (B i) 0 k * Function.extend e (B j) 0 k
      change (∑ k, term k) = _
      calc
        (∑ k, term k) = ∑ k ∈ Finset.univ.map e, term k := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          have notHit : ¬ ∃ a, e a = k := fun ⟨a, ha⟩ =>
            hk (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
          simp [term, Function.extend_apply' _ _ _ notHit]
        _ = _ := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro k _
          change Function.extend e (B i) 0 (e k) * Function.extend e (B j) 0 (e k) = _
          rw [e.injective.extend_apply, e.injective.extend_apply]]
    exact h

namespace Completion

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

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

theorem compression_gram_iff (A C : Matrix m m K)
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

end Completion

theorem sharp_projection_dimension (m n : ℕ) :
    (∃ R : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℚ,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = sharpCompression m) ↔ m + 4 ≤ n := by
  let a (i : Fin (m + 1)) : ℚ := if i = Fin.last m then 1 / 8 else 1 / 2
  let c (i : Fin (m + 1)) : ℚ := (a i)⁻¹
  change (∃ R : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℚ,
    R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = diagonal a) ↔ _
  have ha : (diagonal a).transpose = diagonal a := diagonal_transpose a
  have hc : (diagonal c).transpose = diagonal c := diagonal_transpose c
  have hac : diagonal a * diagonal c = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = Fin.last m <;> norm_num [a,c,h]
  have hca : diagonal c * diagonal a = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = Fin.last m <;> norm_num [a,c,h]
  have equivalence := Completion.compression_gram_iff (n := Fin n)
    (diagonal a) (diagonal c) ha hc (hac.trans hca.symm)
    (by rw [hac, one_mul]) (by rw [hca, one_mul])
  exact equivalence.trans (sharpCompression_gram_iff m n)

end RationalCompressionDilation
