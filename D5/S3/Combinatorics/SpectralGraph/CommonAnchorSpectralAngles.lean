/- GID: D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact spectral angles for directed cycles with common-anchor edges. -/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Common-anchor spectral angles

Take a directed cycle with additional returns to its initial vertex, as in
Michel, O’Donncha and Basu, arXiv:2612.12926v1, Theorem 4.2. Each return,
including the optional loop at the initial vertex, has its own cycle product
in the characteristic polynomial. These products may be prescribed
independently subject to nonvanishing on every required edge.

The exact-support criterion answers the common-anchor case of the question
in §6. At six vertices the exact and permissive angle sets differ even when
the two deficits meet the permissive threshold in Proposition 4.6.
-/

open Finset

public section

namespace D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

private def band {R : Type*} [Zero R] {n : ℕ} (d w v : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j =>
  if j = 0 then v i else if i = j then d i else if i.val + 1 = j.val then w i else 0

private theorem det_band {R : Type*} [CommRing R] {n : ℕ} (d w v : Fin (n + 1) → R) :
    (band d w v).det =
      ∑ j, v j * ∏ k, (if k < j then -w k else if j < k then d k else 1) := by
  induction n with
  | zero => simp [band, Matrix.det_fin_one]
  | succ n ih =>
    have htri : ((band d w v).submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
        ∏ i : Fin (n + 1), d i.succ := by
      rw [Matrix.det_of_isUpperTriangular]
      · apply prod_congr rfl
        intro i _
        simp [band]
      · intro i j hij
        have h1 : i.succ ≠ j.succ := by
          intro he
          exact (ne_of_lt (show j < i from hij)) (Fin.succ_injective _ he).symm
        have h2 : (i : ℕ) + 1 ≠ (j : ℕ) := by
          have hijv : j.val < i.val := hij
          omega
        simp [band, h1, h2]
    have hsub : (band d w v).submatrix Fin.succ (1 : Fin (n + 2)).succAbove =
        band (d ∘ Fin.succ) (w ∘ Fin.succ) (v ∘ Fin.succ) := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [band, Fin.succAbove_of_castSucc_lt, Fin.lt_def]
      · have h := Fin.succAbove_of_le_castSucc (1 : Fin (n + 2)) k.succ
          (by simp [Fin.le_def])
        simp [h, band]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hz (j : Fin n) : band d w v 0 j.succ.succ = 0 := by
      simp [band, Fin.ext_iff]
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, pow_zero, one_mul,
      Fin.val_zero, Fin.val_succ, pow_one]
    simp only [Fin.succ_zero_eq_one, zero_add, pow_one, zero_mul, sum_const_zero, add_zero]
    rw [htri, hsub, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : band d w v 0 0 = v 0 := by simp [band]
    have h1 : band d w v 0 1 = w 0 := by simp [band]
    rw [h0, h1]
    have hp : (∏ k : Fin (n + 2), (if k < 0 then -w k else if 0 < k then d k else 1)) =
        ∏ i : Fin (n + 1), d i.succ := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hp]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Fin.prod_univ_succ]
    simp
    ring

/-- Return weights occupy row zero. Shift weights occupy the first subdiagonal. -/
def anchorMatrix {R : Type*} [Zero R] {n : ℕ} (w v : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j =>
  if i = 0 then v j else if j.val + 1 = i.val then w j else 0

private def cycleWeight {R : Type*} [CommMonoid R] {n : ℕ} (w v : Fin (n + 1) → R)
    (j : Fin (n + 1)) : R :=
  v j * ∏ k, (if k < j then w k else 1)

/-- The determinant of the native matrix separates the products of the common-anchor cycles. -/
theorem det_anchor {R : Type*} [CommRing R] {n : ℕ}
    (w v : Fin (n + 1) → R) (z : R) :
    (Matrix.scalar (Fin (n + 1)) z - anchorMatrix w v).det =
      z ^ (n + 1) - ∑ j : Fin (n + 1),
        (v j * ∏ k : Fin (n + 1), (if k < j then w k else 1)) * z ^ (n - j.val) := by
  change _ = z ^ (n + 1) - ∑ j, cycleWeight w v j * z ^ (n - j.val)
  rw [← Matrix.det_transpose]
  have hscalar : (Matrix.scalar (Fin (n + 1)) z).transpose = Matrix.scalar (Fin (n + 1)) z :=
    Matrix.diagonal_transpose _
  rw [Matrix.transpose_sub, hscalar]
  have hm : Matrix.scalar (Fin (n + 1)) z - (anchorMatrix w v).transpose =
      band (fun _ => z) (fun i => -w i) (fun i => (if i = 0 then z else 0) - v i) := by
    ext i j
    by_cases hj : j = 0
    · subst j
      simp [Matrix.scalar, Matrix.diagonal, Matrix.transpose_apply, anchorMatrix, band]
    · by_cases hij : i = j
      · subst j
        simp [Matrix.scalar, Matrix.diagonal, Matrix.transpose_apply, anchorMatrix, band, hj]
      · simp [Matrix.scalar, Matrix.diagonal, Matrix.transpose_apply, anchorMatrix, band, hj, hij]
        split <;> simp_all
  rw [hm, det_band]
  simp only [neg_neg, sub_mul, sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · rw [Fin.prod_univ_succ]
      simp [pow_succ, mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [cycleWeight, mul_assoc]
    congr 1
    have hz : z ^ (n - j.val) = ∏ k : Fin (n + 1), (if j < k then z else 1) := by
      rw [← Finset.prod_filter]
      have hfilter : (univ.filter fun k : Fin (n + 1) => j < k) = Ioi j := by ext; simp
      rw [hfilter, prod_const, Fin.card_Ioi, Nat.add_sub_cancel]
    rw [hz, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases h : k < j
    · simp [h, not_lt_of_ge h.le]
    · simp [h]

private noncomputable def dot {ι : Type*} [Fintype ι] (u x : ι → ℝ) : ℝ := ∑ i, u i * x i

private theorem dot_line {ι : Type*} [Fintype ι] (u x y : ι → ℝ) (t : ℝ) :
    dot u (fun i => x i + t * (y i - x i)) = dot u x + t * (dot u y - dot u x) := by
  unfold dot
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

-- Each affine form excludes at most one parameter on a line on which it varies.
-- Interpolation preserves the sine equation and gives at most one forbidden
-- parameter for each affine form that varies along the line.
private theorem avoid_affine {ι J : Type*} [Fintype ι] [Fintype J] (s : ι → ℝ) (S : ℝ)
    (u : J → ι → ℝ) (U : J → ℝ) (hne : ∃ x, dot s x = -S)
    (hproper : ∀ j, ∃ x, dot s x = -S ∧ U j + dot (u j) x ≠ 0) :
    ∃ x, dot s x = -S ∧ ∀ j, U j + dot (u j) x ≠ 0 := by
  classical
  suffices h : ∀ T : Finset J, ∃ x, dot s x = -S ∧ ∀ j ∈ T, U j + dot (u j) x ≠ 0 by
    simpa using h univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨x, hx, hxT⟩ := ih
    obtain ⟨y, hy, hyj⟩ := hproper j
    let a (k : J) := U k + dot (u k) x
    let b (k : J) := U k + dot (u k) y - a k
    have hnon (k : J) (hk : k ∈ insert j T) : a k ≠ 0 ∨ b k ≠ 0 := by
      rcases mem_insert.mp hk with rfl | hk
      · by_cases h : a k = 0
        · exact Or.inr (by simpa [b, h] using hyj)
        · exact Or.inl h
      · exact Or.inl (hxT k hk)
    let bad : Finset ℝ := (insert j T).image fun k => -a k / b k
    let candidates : Finset ℝ := (Finset.range (bad.card + 1)).image fun k : ℕ => (k : ℝ)
    have hcard : bad.card < candidates.card := by
      unfold candidates
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨fun i => x i + t * (y i - x i), ?_, ?_⟩
    · rw [dot_line, hx, hy, sub_self, mul_zero, add_zero]
    · intro k hk hz
      have hz' : a k + t * b k = 0 := by
        rw [dot_line] at hz
        dsimp [a, b]
        linarith
      by_cases hb : b k = 0
      · exact ((hnon k hk).resolve_right (fun h => h hb)) (by simpa [hb] using hz')
      · have ht' : t = -a k / b k := (eq_div_iff hb).2 (by linarith)
        exact ht (Finset.mem_image.mpr ⟨k, hk, ht'.symm⟩)

private theorem dot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (j : ι) (r : ℝ) :
    dot u (Pi.single j r) = u j * r := by
  unfold dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem dot_add {ι : Type*} [Fintype ι] (u x y : ι → ℝ) :
    dot u (fun i => x i + y i) = dot u x + dot u y := by
  simp only [dot, mul_add, sum_add_distrib]

private theorem affine_identically_zero {ι : Type*} [Fintype ι] (s c : ι → ℝ) (S C : ℝ)
    (p : ι) (hp : s p ≠ 0) :
    (∀ x, dot s x = -S → C + dot c x = 0) ↔
      ∃ k : ℝ, (∀ j, c j = k * s j) ∧ C = k * S := by
  classical
  constructor
  · intro h
    let x : ι → ℝ := Pi.single p (-S / s p)
    have hx : dot s x = -S := by
      rw [dot_single]
      field_simp
    have hxc := h x hx
    rw [dot_single] at hxc
    refine ⟨c p / s p, ?_, ?_⟩
    · intro j
      let y := fun i => (Pi.single j (1 : ℝ) : ι → ℝ) i + (Pi.single p (-s j / s p) : ι → ℝ) i
      have hy : dot s y = 0 := by
        rw [dot_add, dot_single, dot_single]
        field_simp
        ring
      have hxy := h (fun i => x i + y i) (by rw [dot_add, hx, hy, add_zero])
      rw [dot_add, dot_add, dot_single, dot_single, dot_single] at hxy
      field_simp at hxy hxc ⊢
      nlinarith
    · field_simp at hxc ⊢
      nlinarith
  · rintro ⟨k, hc, rfl⟩ x hx
    have hd : dot c x = k * dot s x := by
      simp only [dot, hc, mul_assoc, mul_sum]
    rw [hd, hx]
    ring

private def oneActive {ι : Type*} (s : ι → ℝ) (S : ℝ) : Prop :=
  S = 0 ∧ ∃ p, s p ≠ 0 ∧ ∀ j, j ≠ p → s j = 0

private def proportional {ι : Type*} (s c : ι → ℝ) (S C : ℝ) : Prop :=
  ∃ k : ℝ, (∀ j, c j = k * s j) ∧ C = k * S

private theorem scalar_nonzero_sine {ι : Type*} [Fintype ι] (s c : ι → ℝ) (S C : ℝ)
    (p : ι) (hp : s p ≠ 0) :
    (∃ x : ι → ℝ, (∀ j, x j ≠ 0) ∧ dot s x = -S ∧ C + dot c x ≠ 0) ↔
      ¬oneActive s S ∧ ¬proportional s c S C := by
  classical
  have hcoordinate (j : ι) (x : ι → ℝ) : dot (Pi.single j (1 : ℝ)) x = x j := by
    unfold dot
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have heq (j : ι) :
      (∀ x, dot s x = -S → x j = 0) ↔
        S = 0 ∧ (s j ≠ 0 ∧ ∀ i, i ≠ j → s i = 0) := by
    have hform : (∀ x, dot s x = -S → 0 + dot (Pi.single j (1 : ℝ)) x = 0) =
        (∀ x, dot s x = -S → x j = 0) := by simp only [zero_add, hcoordinate]
    rw [← hform]
    rw [affine_identically_zero s _ S 0 p hp]
    constructor
    · rintro ⟨k, hk, hS⟩
      have hkj : 1 = k * s j := by simpa using hk j
      have hkn : k ≠ 0 := by intro h; simp [h] at hkj
      have hsj : s j ≠ 0 := by intro h; simp [h] at hkj
      refine ⟨(mul_eq_zero.mp hS.symm).resolve_left hkn, hsj, ?_⟩
      intro i hi
      have := hk i
      simp [Pi.single_eq_of_ne hi] at this
      exact this.resolve_left hkn
    · rintro ⟨rfl, hsj, hrest⟩
      refine ⟨(s j)⁻¹, ?_, by simp⟩
      intro i
      by_cases hi : i = j
      · subst i
        simp [hsj]
      · simp [Pi.single_eq_of_ne hi, hrest i hi]
  constructor
  · rintro ⟨x, hx, hs, hc⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hS, j, hj, hrest⟩
      exact hx j ((heq j).2 ⟨hS, hj, hrest⟩ x hs)
    · intro h
      exact hc ((affine_identically_zero s c S C p hp).2 h x hs)
  · rintro ⟨hcoord, hprop⟩
    let u : Option ι → ι → ℝ := fun j => j.elim c (fun i => Pi.single i 1)
    let U : Option ι → ℝ := fun j => j.elim C (fun _ => 0)
    have hproper (j : Option ι) : ∃ x, dot s x = -S ∧ U j + dot (u j) x ≠ 0 := by
      cases j with
      | none =>
        by_contra! h
        exact hprop ((affine_identically_zero s c S C p hp).1 h)
      | some j =>
        simp only [U, u, Option.elim_some, zero_add, hcoordinate]
        by_contra! h
        obtain ⟨hS, hj, hrest⟩ := (heq j).1 h
        exact hcoord ⟨hS, j, hj, hrest⟩
    obtain ⟨x, hx, hall⟩ := avoid_affine s S u U (hproper none |>.imp fun _ h => h.1) hproper
    refine ⟨x, fun j => ?_, hx, hall none⟩
    simpa [U, u, hcoordinate] using hall (some j)

private theorem scalar_zero_sines {ι : Type*} [Fintype ι] (s c : ι → ℝ) (S C : ℝ)
    (hs : ∀ j, s j = 0) (hC : S = 0 → C ≠ 0) :
    (∃ x : ι → ℝ, (∀ j, x j ≠ 0) ∧ dot s x = -S ∧ C + dot c x ≠ 0) ↔ S = 0 := by
  have hzero (x : ι → ℝ) : dot s x = 0 := by simp [dot, hs]
  constructor
  · rintro ⟨x, _, hx, _⟩
    simpa [hzero] using hx.symm
  · intro hS
    let K := ∑ j, c j
    have hK (t : ℝ) : dot c (fun _ => t) = K * t := by simp [dot, K, sum_mul]
    by_cases h : C + K = 0
    · refine ⟨fun _ => 2, fun _ => by norm_num, by simp [hzero, hS], ?_⟩
      rw [hK]
      intro hz
      exact hC hS (by linarith)
    · exact ⟨fun _ => 1, fun _ => one_ne_zero, by simp [hzero, hS], by simpa [hK] using h⟩

/-- Allowed arcs of the spanning cycle and the additional returns indexed by `T`.
The additional return from vertex zero is a self-loop. -/
def AllowedArc {n : ℕ} (T : Finset (Fin (n + 1))) (src dst : Fin (n + 1)) : Prop :=
  src.val + 1 = dst.val ∨ (dst = 0 ∧ (src = Fin.last n ∨ src ∈ T))

/-- The arc from source to destination carries the native entry `A dst src`. -/
def ExactSupport {n : ℕ} (T : Finset (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ dst src, A dst src ≠ 0 ↔ AllowedArc T src dst

private theorem support_data {n : ℕ} (T : Finset (Fin (n + 1))) (w v : Fin (n + 1) → ℝ)
    (hw : ∀ j, w j ≠ 0) (hv : ∀ j, v j ≠ 0 ↔ j ∈ insert (Fin.last n) T) :
    ExactSupport T (anchorMatrix w v) := by
  intro dst src
  by_cases hd : dst = 0
  · subst dst
    simp [AllowedArc, anchorMatrix, hv]
  · simp [AllowedArc, anchorMatrix, hd, hw]

private theorem represent_exact {n : ℕ} {T : Finset (Fin (n + 1))}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : ExactSupport T A) :
    ∃ w v : Fin (n + 1) → ℝ, (∀ j, w j ≠ 0) ∧
        (∀ j, v j ≠ 0 ↔ j ∈ insert (Fin.last n) T) ∧ A = anchorMatrix w v := by
  let w (j : Fin (n + 1)) : ℝ := if hj : j.val < n then A ⟨j.val + 1, by omega⟩ j else 1
  let v (j : Fin (n + 1)) : ℝ := A 0 j
  refine ⟨w, v, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < n
    · rw [show w j = A ⟨j.val + 1, by omega⟩ j by simp [w, hj]]
      exact (h _ _).2 (Or.inl rfl)
    · simp [w, hj]
  · intro j
    simpa [AllowedArc, v] using h 0 j
  · ext dst src
    by_cases hd : dst = 0
    · subst dst
      simp [anchorMatrix, v]
    · by_cases hs : src.val + 1 = dst.val
      · have hb : src.val < n := by have := dst.isLt; omega
        simp [anchorMatrix, hd, hs, w, hb]
      · have hzero : A dst src = 0 := by
          by_contra ha
          simpa [AllowedArc, hd, hs] using (h dst src).1 ha
        simp [anchorMatrix, hd, hs, hzero]

private theorem cycleWeight_support {n : ℕ} (w v : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hw : ∀ i, w i ≠ 0) : cycleWeight w v j ≠ 0 ↔ v j ≠ 0 := by
  have hp : (∏ k : Fin (n + 1), if k < j then w k else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by intro k _; split <;> simp [hw])
  simp [cycleWeight, hp]

private theorem anchor_spectrum {n : ℕ} (w v : Fin (n + 1) → ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((anchorMatrix w v).map (fun x => (x : ℂ))) ↔
      z ^ (n + 1) - ∑ j, ((cycleWeight w v j : ℝ) : ℂ) * z ^ (n - j.val) = 0 := by
  have hm : (anchorMatrix w v).map (fun x => (x : ℂ)) =
      anchorMatrix (fun i => (w i : ℂ)) (fun i => (v i : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, anchorMatrix]
    split <;> (try split) <;> simp
  rw [hm, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly, det_anchor]
  change (z ^ (n + 1) -
    ∑ j, cycleWeight (fun i => (w i : ℂ)) (fun i => (v i : ℂ)) j * z ^ (n - j.val)) = 0 ↔ _
  have hcoef (j : Fin (n + 1)) : cycleWeight (fun i => (w i : ℂ)) (fun i => (v i : ℂ)) j =
      ((cycleWeight w v j : ℝ) : ℂ) := by
    rw [cycleWeight, cycleWeight, Complex.ofReal_mul]
    congr 1
    rw [show (↑(∏ k : Fin (n + 1), if k < j then w k else 1) : ℂ) =
        ∏ k : Fin (n + 1), (↑(if k < j then w k else 1) : ℂ) by exact map_prod Complex.ofRealHom _ _]
    apply prod_congr rfl
    intro k _
    split <;> simp
  simp only [hcoef]

private theorem sum_branches {n : ℕ} (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T)
    (f : Fin (n + 1) → ℂ) (hz : ∀ j, j ∉ insert (Fin.last n) T → f j = 0) :
    (∑ j, f j) = f (Fin.last n) + ∑ j : T, f j := by
  classical
  rw [← sum_subset (subset_univ (insert (Fin.last n) T)) (fun j _ => hz j), sum_insert hT]
  congr 1
  exact (Finset.sum_attach T f).symm

-- Coefficients a and b are the negatives of the corresponding cycle products.
private theorem exact_matrix_iff_coefficients {n : ℕ} (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T)
    (z : ℂ) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ExactSupport T A ∧
        z ∈ spectrum ℂ (A.map (fun r => (r : ℂ)))) ↔
      ∃ (a : T → ℝ) (b : ℝ), (∀ j, a j ≠ 0) ∧ b ≠ 0 ∧
        z ^ (n + 1) + (∑ j : T, (a j : ℂ) * z ^ (n - j.val.val)) + (b : ℂ) = 0 := by
  classical
  constructor
  · rintro ⟨A, hA, hz⟩
    obtain ⟨w, v, hw, hv, rfl⟩ := represent_exact hA
    rw [anchor_spectrum] at hz
    have hf (j : Fin (n + 1)) (hj : j ∉ insert (Fin.last n) T) :
        ((cycleWeight w v j : ℝ) : ℂ) * z ^ (n - j.val) = 0 := by
      have hv' : v j = 0 := by by_contra h; exact hj ((hv j).1 h)
      simp [cycleWeight, hv']
    rw [sum_branches T hT _ hf] at hz
    refine ⟨fun j => -cycleWeight w v j, -cycleWeight w v (Fin.last n), ?_, ?_, ?_⟩
    · intro j
      exact neg_ne_zero.mpr ((cycleWeight_support w v j hw).2 ((hv j).2 (mem_insert_of_mem j.2)))
    · exact neg_ne_zero.mpr ((cycleWeight_support w v _ hw).2 ((hv _).2 (mem_insert_self _ _)))
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hz
      simp only [Complex.ofReal_neg, neg_mul, sum_neg_distrib]
      rw [← hz]
      ring
  · rintro ⟨a, b, ha, hb, hz⟩
    let v (j : Fin (n + 1)) : ℝ := if h : j ∈ T then -a ⟨j, h⟩ else if j = Fin.last n then -b else 0
    let w : Fin (n + 1) → ℝ := fun _ => 1
    have hv (j : Fin (n + 1)) : v j ≠ 0 ↔ j ∈ insert (Fin.last n) T := by
      by_cases hj : j ∈ T
      · simp [v, hj, ha]
      · by_cases he : j = Fin.last n <;> simp [v, hj, he, hb, hT]
    refine ⟨anchorMatrix w v, support_data T w v (fun _ => one_ne_zero) hv, ?_⟩
    rw [anchor_spectrum]
    have hc (j : Fin (n + 1)) : cycleWeight w v j = v j := by simp [cycleWeight, w]
    simp only [hc]
    have hf (j : Fin (n + 1)) (hj : j ∉ insert (Fin.last n) T) :
        (v j : ℂ) * z ^ (n - j.val) = 0 := by
      have hv' : v j = 0 := by by_contra h; exact hj ((hv j).1 h)
      simp [hv']
    rw [sum_branches T hT _ hf]
    have hlast : v (Fin.last n) = -b := by simp [v, hT]
    simp only [hlast, Fin.val_last, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_neg]
    have ha' (j : T) : (v j : ℂ) = -(a j : ℂ) := by simp [v, j.2]
    simp only [ha', neg_mul, sum_neg_distrib]
    rw [← hz]
    ring

private noncomputable def unitRay (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem unitRay_pow (θ : ℝ) (q : ℕ) :
    unitRay θ ^ q = unitRay ((q : ℝ) * θ) := by
  unfold unitRay
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

private theorem ray_equations {ι : Type*} [Fintype ι] (N : ℕ) (q : ι → ℕ)
    (θ : ℝ) (a : ι → ℝ) (b : ℝ) :
    unitRay θ ^ N + (∑ j, (a j : ℂ) * unitRay θ ^ (q j)) + (b : ℂ) = 0 ↔
      dot (fun j => Real.sin ((q j : ℝ) * θ)) a = -Real.sin ((N : ℝ) * θ) ∧
      b = -(Real.cos ((N : ℝ) * θ) + dot (fun j => Real.cos ((q j : ℝ) * θ)) a) := by
  classical
  have hRe : (∑ j, (a j : ℂ) * unitRay θ ^ (q j)).re =
      dot (fun j => Real.cos ((q j : ℝ) * θ)) a := by
    rw [← Complex.coe_reAddGroupHom, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [unitRay_pow]
    simp only [Complex.coe_reAddGroupHom, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, unitRay, Complex.exp_ofReal_mul_I_re]
    exact mul_comm _ _
  have hIm : (∑ j, (a j : ℂ) * unitRay θ ^ (q j)).im =
      dot (fun j => Real.sin ((q j : ℝ) * θ)) a := by
    rw [← Complex.coe_imAddGroupHom, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [unitRay_pow]
    simp only [Complex.coe_imAddGroupHom, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, unitRay, Complex.exp_ofReal_mul_I_im]
    exact mul_comm _ _
  have hNRe : (unitRay θ ^ N).re = Real.cos ((N : ℝ) * θ) := by
    rw [unitRay_pow]
    exact Complex.exp_ofReal_mul_I_re _
  have hNIm : (unitRay θ ^ N).im = Real.sin ((N : ℝ) * θ) := by
    rw [unitRay_pow]
    exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, hRe, hIm, add_zero, hNRe, hNIm]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨him, hre⟩
    exact ⟨by linarith, by linarith⟩

private theorem support_smul_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ) (hr : r ≠ 0) :
    ExactSupport T (r • A) ↔ ExactSupport T A := by
  simp [ExactSupport, Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hr]

private theorem scaled_spectrum {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : ℝ) (hr : r ≠ 0) (z : ℂ) :
    (r : ℂ) * z ∈ spectrum ℂ ((r • A).map (fun t => (t : ℂ))) ↔
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ))) := by
  let u := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)
  have hmat : u • (A.map (fun t => (t : ℂ))) = (r • A).map (fun t => (t : ℂ)) := by
    ext i j
    simp [u, Units.smul_def, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simpa only [hmat, Units.smul_def, Units.val_mk0, smul_eq_mul, u] using
    (spectrum.smul_mem_smul_iff (r := u) (s := z) (a := A.map (fun t => (t : ℂ))))

private theorem exact_radius_iff_unit {n : ℕ} (T : Finset (Fin (n + 1))) (z : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ExactSupport T A ∧
      (r : ℂ) * z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) ↔
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ExactSupport T A ∧
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) := by
  constructor
  · rintro ⟨A, hA, hz⟩
    refine ⟨r⁻¹ • A, (support_smul_iff T A r⁻¹ (inv_ne_zero hr)).2 hA, ?_⟩
    apply (scaled_spectrum (r⁻¹ • A) r hr z).1
    simpa [smul_smul, mul_inv_cancel₀ hr] using hz
  · rintro ⟨A, hA, hz⟩
    exact ⟨r • A, (support_smul_iff T A r hr).2 hA, (scaled_spectrum A r hr z).2 hz⟩

/-- Exact support characterises the eigenvalue at any fixed nonzero radius.
The paper’s spectral-angle range is `0 < θ < π` with positive radius. -/
theorem exact_spectral_angle {n : ℕ} (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T)
    (θ r : ℝ) (hr : r ≠ 0) :
    let s : T → ℝ := fun j => Real.sin (((n - j.val.val : ℕ) : ℝ) * θ)
    let c : T → ℝ := fun j => Real.cos (((n - j.val.val : ℕ) : ℝ) * θ)
    let S := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
    let C := Real.cos (((n + 1 : ℕ) : ℝ) * θ)
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ExactSupport T A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
        spectrum ℂ (A.map (fun x => (x : ℂ)))) ↔
        ((∀ j, s j = 0) ∧ S = 0) ∨
          ((∃ j, s j ≠ 0) ∧
            ¬(S = 0 ∧ ∃ p, s p ≠ 0 ∧ ∀ j, j ≠ p → s j = 0) ∧
            ¬(∃ k : ℝ, (∀ j, c j = k * s j) ∧ C = k * S)) := by
  classical
  dsimp only
  let s : T → ℝ := fun j => Real.sin (((n - j.val.val : ℕ) : ℝ) * θ)
  let c : T → ℝ := fun j => Real.cos (((n - j.val.val : ℕ) : ℝ) * θ)
  let S := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  let C := Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  change _ ↔ ((∀ j, s j = 0) ∧ S = 0) ∨
          ((∃ j, s j ≠ 0) ∧ ¬oneActive s S ∧ ¬proportional s c S C)
  change (∃ A, ExactSupport T A ∧
    (r : ℂ) * unitRay θ ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) ↔ _
  rw [exact_radius_iff_unit T (unitRay θ) r hr, exact_matrix_iff_coefficients T hT]
  have hscalar :
      (∃ (a : T → ℝ) (b : ℝ), (∀ j, a j ≠ 0) ∧ b ≠ 0 ∧
        unitRay θ ^ (n + 1) + (∑ j : T, (a j : ℂ) * unitRay θ ^ (n - j.val.val)) + (b : ℂ) = 0) ↔
        ∃ a : T → ℝ, (∀ j, a j ≠ 0) ∧ dot s a = -S ∧ C + dot c a ≠ 0 := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      obtain ⟨hs, hc⟩ := (ray_equations (n + 1) (fun j : T => n - j.val.val) θ a b).1 h
      exact ⟨a, ha, hs, fun hz => hb (by rw [hc]; change -(C + dot c a) = 0; simp [hz])⟩
    · rintro ⟨a, ha, hs, hc⟩
      refine ⟨a,-(C + dot c a), ha, neg_ne_zero.mpr hc, ?_⟩
      exact (ray_equations (n + 1) (fun j : T => n - j.val.val) θ a _).2 ⟨hs, rfl⟩
  rw [hscalar]
  by_cases h : ∃ p, s p ≠ 0
  · obtain ⟨p, hp⟩ := h
    have hs : ¬ ∀ j, s j = 0 := fun h0 => hp (h0 p)
    rw [scalar_nonzero_sine s c S C p hp]
    constructor
    · intro hgood
      exact Or.inr ⟨⟨p, hp⟩, hgood⟩
    · rintro (⟨hall, _⟩ | ⟨_, hgood⟩)
      · exact (hs hall).elim
      · exact hgood
  · have hs : ∀ j, s j = 0 := by simpa using h
    have hC : S = 0 → C ≠ 0 := by
      intro hS hC
      have hid : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      simp [hS, hC] at hid
    rw [scalar_zero_sines s c S C hs hC]
    constructor
    · intro hS
      exact Or.inl ⟨hs, hS⟩
    · rintro (⟨_, hS⟩ | ⟨hn, _⟩)
      · exact hS
      · exact (h hn).elim

private theorem six_spectrum (w v : Fin 6 → ℝ) (z : ℂ) (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) :
    z ∈ spectrum ℂ ((anchorMatrix w v).map (fun x => (x : ℂ))) ↔
      z ^ 6 - ((cycleWeight w v 3 : ℝ) : ℂ) * z ^ 2 -
        ((cycleWeight w v 4 : ℝ) : ℂ) * z - ((cycleWeight w v 5 : ℝ) : ℂ) = 0 := by
  rw [anchor_spectrum]
  have hsum (f : Fin 6 → ℂ) :
      (∑ j, f j) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl
  rw [hsum]
  have hzero (j : Fin 6) (hj : v j = 0) : cycleWeight w v j = 0 := by
    simp [cycleWeight, hj]
  simp only [hzero 0 h0, hzero 1 h1, hzero 2 h2, Complex.ofReal_zero, zero_mul, zero_add]
  change (z ^ 6 - (_ * z ^ 2 + (_ * z ^ 1 + _ * z ^ 0)) = 0) ↔ _
  simp only [pow_one, pow_zero, mul_one]
  ring_nf

/-- The six-cycle with the additional returns from vertices three and four attains
the angle π/2 with permissive support. Every exact weighting excludes the entire
nonzero imaginary axis, although the deficits satisfy the permissive threshold. -/
theorem six_cycle_support_contrast :
    let T : Finset (Fin 6) := {3, 4}
    (∃ A : Matrix (Fin 6) (Fin 6) ℝ,
      (∀ dst src, A dst src ≠ 0 → AllowedArc T src dst) ∧
      Complex.I ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) ∧
    (∀ A : Matrix (Fin 6) (Fin 6) ℝ, ExactSupport T A → ∀ r : ℝ, r ≠ 0 →
      (r : ℂ) * Complex.I ∉ spectrum ℂ (A.map (fun x => (x : ℂ)))) ∧
    (Nat.gcd 1 2 ∣ 6 ∧ (∀ k : ℕ, 0 < k → k < 4 → k ∣ 6) ∧ ¬ (4 ∣ 6) ∧
      (6 - 1) / 4 < (2 : ℕ)) := by
  dsimp only
  have h6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  refine ⟨?_, ?_, by decide, ?_, by decide, by decide⟩
  · let v : Fin 6 → ℝ := ![0, 0, 0, 2, 0, 1]
    refine ⟨anchorMatrix (fun _ => 1) v, ?_, ?_⟩
    · intro dst src
      fin_cases dst <;> fin_cases src <;> norm_num [anchorMatrix, v, AllowedArc, Fin.ext_iff]
    · rw [six_spectrum _ _ _ rfl rfl rfl, h6, Complex.I_sq]
      norm_num [cycleWeight, v]
  · intro A hA r hr hs
    obtain ⟨w, v, hw, hv, rfl⟩ := represent_exact hA
    have hzero (j : Fin 6) (hj : j ∉ insert (Fin.last 5) ({3, 4} : Finset (Fin 6))) :
        v j = 0 := not_not.mp (mt (hv j).mp hj)
    have h4 : cycleWeight w v 4 ≠ 0 :=
      (cycleWeight_support w v 4 hw).2 ((hv 4).2 (by decide))
    have hz := (six_spectrum w v _ (hzero 0 (by decide)) (hzero 1 (by decide))
      (hzero 2 (by decide))).1 hs
    have him := congrArg Complex.im hz
    rw [mul_pow, mul_pow, h6, Complex.I_sq] at him
    have hproduct : cycleWeight w v 4 * r = 0 := by
      simpa [Complex.sub_im, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul] using him
    exact (mul_ne_zero h4 hr) hproduct
  · intro k hk hlt
    interval_cases k <;> decide

end D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
