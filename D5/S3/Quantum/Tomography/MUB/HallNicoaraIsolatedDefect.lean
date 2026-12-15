/- GID: D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect
   mirror-E: none(waiver:exact-kernel-verified-isolation-proof)
   anchors: []
   utility: none
   digest: A thirteen-by-thirteen dephased complex Hadamard matrix is isolated and has positive defect. -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Hall and Nicoară’s order-thirteen example, arXiv:2611.20136v2, Theorem 1.1.
The witness and tangent use equations (4.1) and (4.2). The isolation proof
takes a limit of normalized chords and verifies a linear combination of the
row equations that survives at second order. -/

open scoped BigOperators Matrix

namespace HallNicoaraIsolatedDefect

private def IsDephased {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  (∀ i j, Complex.normSq (H i j) = 1) ∧
  (∀ i j,
    Finset.univ.sum (fun k : Fin (n + 1) => H i k * star (H j k)) =
      (if i = j then (n : ℂ) + 1 else 0)) ∧
  (∀ j, H 0 j = 1) ∧
  (∀ i, H i 0 = 1)

private def HasPositiveDefect {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ R : Fin (n + 1) → Fin (n + 1) → ℝ,
    (∃ i j, R i j ≠ 0) ∧
    (∀ j, R 0 j = 0) ∧
    (∀ i, R i 0 = 0) ∧
    ∀ i j, i < j →
      Finset.univ.sum (fun k : Fin (n + 1) =>
        H i k * star (H j k) * ((R i k : ℂ) - (R j k : ℂ))) = 0

private def IsIsolated {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ K : Fin (n + 1) → Fin (n + 1) → ℂ,
      IsDephased K →
      (∀ i j, Complex.normSq (K i j - H i j) < ε) →
      K = H

def claim : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Fin (n + 1) → ℂ),
    IsDephased H ∧
    HasPositiveDefect H ∧
    IsIsolated H

namespace GaussianDeterminant

variable {F : Type*} [Field F]

private def tail {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ

private theorem det_tail {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (pivot : A 0 0 ≠ 0) : A.det = A 0 0 * (tail A).det := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have eleft (i : Fin 1) : e (Sum.inl i) = 0 := by
    apply Fin.ext
    simp [e]
  have eright (i : Fin n) : e (Sum.inr i) = i.succ := by
    apply Fin.ext
    simp [e]
  let B : Matrix (Fin 1) (Fin 1) F := fun _ _ => A 0 0
  let C : Matrix (Fin 1) (Fin n) F := fun _ j => A 0 j.succ
  let D : Matrix (Fin n) (Fin 1) F := fun i _ => A i.succ 0
  let E : Matrix (Fin n) (Fin n) F := fun i j => A i.succ j.succ
  let BInv : Matrix (Fin 1) (Fin 1) F := fun _ _ => (A 0 0)⁻¹
  let instanceB : Invertible B := by
    refine ⟨BInv, ?_, ?_⟩
    · ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact inv_mul_cancel₀ pivot
    · ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact mul_inv_cancel₀ pivot
  let _ := instanceB
  have blocks : A.submatrix e e = Matrix.fromBlocks B C D E := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix, eleft, eright] <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e A, blocks, Matrix.det_fromBlocks₁₁,
    Matrix.det_fin_one]
  have tail_eq : E - D * ⅟B * C = tail A := by
    change E - D * BInv * C = tail A
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_one]
    rfl
  rw [tail_eq]

private def listOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : List (List F) :=
  List.ofFn fun i => List.ofFn (A i)

variable [DecidableEq F]

private def reduceRows (pivot : List F) (rows : List (List F)) : List (List F) :=
  match pivot with
  | [] => []
  | a :: head =>
    let inverse := a⁻¹
    rows.map fun row =>
      match row with
      | [] => []
      | r :: entries =>
        if r = 0 then entries else
          let coefficient := r * inverse
          List.zipWith (fun x y => if y = 0 then x else x - coefficient * y) entries head

private theorem zipOfFn {β γ δ : Type*} {n : ℕ} (f : β → γ → δ)
    (A : Fin n → β) (B : Fin n → γ) :
    List.zipWith f (List.ofFn A) (List.ofFn B) = List.ofFn (fun i => f (A i) (B i)) := by
  induction n with
  | zero => simp
  | succ n IH => simp [List.ofFn_succ, IH]

private theorem reduceRows_mat {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    reduceRows (List.ofFn (A 0)) (List.ofFn (fun i : Fin n => List.ofFn (A i.succ))) =
      listOfMatrix (tail A) := by
  simp only [List.ofFn_succ, reduceRows, List.map_ofFn, listOfMatrix]
  apply congrArg (fun f : Fin n → List F => List.ofFn f)
  funext i
  by_cases hi : A i.succ 0 = 0
  · simp [hi]
    funext j
    simp [tail, hi]
  · simp [hi, zipOfFn]
    funext j
    by_cases hj : A 0 j.succ = 0 <;> simp [hj, tail]

private def listPivots [Inhabited F] : ℕ → List (List F) → List F
  | 0, _ => []
  | _+1, [] => []
  | n+1, r :: rows => r.head! :: listPivots n (reduceRows r rows)

private def pivots [Inhabited F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) : List F :=
  listPivots n (listOfMatrix A)

private theorem pivots_succ {n : ℕ} [Inhabited F] (A : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    pivots (n+1) A = A 0 0 :: pivots n (tail A) := by
  unfold pivots
  rw [listOfMatrix, List.ofFn_succ, listPivots, reduceRows_mat]
  simp [List.ofFn_succ]

private theorem det_ne_zero_of_pivots [Inhabited F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (hp : ∀ p ∈ pivots n A, p ≠ 0) : A.det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n IH =>
    rw [pivots_succ] at hp
    have pivot : A 0 0 ≠ 0 := hp _ (by simp)
    rw [det_tail A pivot]
    exact mul_ne_zero pivot (IH (tail A) (fun p h => hp p (List.mem_cons_of_mem _ h)))

end GaussianDeterminant

open Filter Topology

namespace HadamardIsolation

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Fin (n+1) → Fin (n+1) → ℂ

/-- Normalize the entrywise chords of a sequence of distinct nearby matrices.
This uses compactness and makes no regularity assumption on the approach. -/
private theorem approachFromNonisolated (H : Mat n) (hH : IsDephased H)
    (nonisolated : ¬ IsIsolated H) :
    ∃ (K : ℕ → Mat n) (t : ℕ → ℝ) (z : ℕ → Mat n) (lim : Mat n),
      (∀ m, IsDephased (K m)) ∧
      (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 lim) ∧ ‖lim‖ = 1 ∧
      (∀ m i j, K m i j = H i j * (1 + (t m : ℂ) * z m i j)) ∧
      (∀ m j, z m 0 j = 0) ∧ (∀ m i, z m i 0 = 0) := by
  classical
  have nearby (m : ℕ) : ∃ K : Mat n, IsDephased K ∧ K ≠ H ∧
      ∀ i j, Complex.normSq (K i j - H i j) < (1 / ((m : ℝ) + 1)) ^ 2 := by
    have h := nonisolated
    unfold IsIsolated at h
    push Not at h
    obtain ⟨K, hK, close, ne⟩ := h ((1 / ((m : ℝ) + 1)) ^ 2) (by positivity)
    exact ⟨K, hK, ne, close⟩
  choose K hK hne hclose using nearby
  let chord (m : ℕ) : Mat n := fun i j => (K m i j - H i j) * star (H i j)
  have norm_H (i j) : ‖H i j‖ = 1 := by
    have hi := hH.1 i j
    rw [← Complex.sq_norm] at hi
    nlinarith [norm_nonneg (H i j)]
  have unit_H (i j) : H i j * star (H i j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hH.1 i j, Complex.ofReal_one]
  have chord_eq (m i j) : H i j * chord m i j = K m i j - H i j := by
    unfold chord
    calc
      _ = (H i j * star (H i j)) * (K m i j - H i j) := by ring
      _ = _ := by rw [unit_H, one_mul]
  let t (m : ℕ) : ℝ := ‖chord m‖
  have tpos m : 0 < t m := by
    refine norm_pos_iff.mpr ?_
    intro hz
    apply hne m
    funext i j
    apply sub_eq_zero.mp
    rw [← chord_eq, hz]
    simp
  have t_bound m : t m ≤ 1 / ((m : ℝ) + 1) := by
    have rhs_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hpointwise (i j) : ‖chord m i j‖ ≤ 1 / ((m : ℝ) + 1) := by
      have close := hclose m i j
      rw [← Complex.sq_norm] at close
      have bound : ‖K m i j - H i j‖ ≤ 1 / ((m : ℝ) + 1) := by
        nlinarith [norm_nonneg (K m i j - H i j)]
      simpa [chord, norm_mul, norm_star, norm_H] using bound
    exact (pi_norm_le_iff_of_nonneg rhs_pos.le).2 fun i =>
      (pi_norm_le_iff_of_nonneg rhs_pos.le).2 (hpointwise i)
  have tzero : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun m => (tpos m).le) t_bound tendsto_one_div_add_atTop_nhds_zero_nat
  let z (m : ℕ) : Mat n := (t m)⁻¹ • chord m
  have zunit m : ‖z m‖ = 1 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (tpos m)]
    change (t m)⁻¹ * t m = 1
    exact inv_mul_cancel₀ (tpos m).ne'
  obtain ⟨lim, hlim, subseq, increasing, hz⟩ :=
    (isCompact_sphere (0 : Mat n) 1).tendsto_subseq
      (x := z) (fun m => by simpa [Metric.mem_sphere, dist_zero_right] using zunit m)
  refine ⟨K ∘ subseq, t ∘ subseq, z ∘ subseq, lim, fun m => hK _, fun m => tpos _,
    tzero.comp increasing.tendsto_atTop, hz, ?_, ?_, ?_, ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using hlim
  · intro m i j
    let k := subseq m
    change K k i j = H i j * (1 + (t k : ℂ) * z k i j)
    have recover : (t k : ℂ) * z k i j = chord k i j := by
      change (t k : ℂ) * ((((t k)⁻¹ : ℝ) : ℂ) * chord k i j) = _
      rw [← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (tpos k).ne', Complex.ofReal_one, one_mul]
    rw [recover, mul_add, mul_one, chord_eq]
    ring
  · intro m j
    change ((t (subseq m))⁻¹ : ℝ) • chord (subseq m) 0 j = 0
    simp [chord, (hK (subseq m)).2.2.1, hH.2.2.1]
  · intro m i
    change ((t (subseq m))⁻¹ : ℝ) • chord (subseq m) i 0 = 0
    simp [chord, (hK (subseq m)).2.2.2, hH.2.2.2]

private abbrev RealMat (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ

private def firstOrder (H : Mat n) (R : RealMat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) * ((R i k : ℂ) - (R j k : ℂ))

private def secondOrder (H : Mat n) (R : RealMat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) * (((R i k - R j k)^2 : ℝ) : ℂ)

private noncomputable def remainder (H z : Mat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) *
    (z i k * star (z j k) - (((Complex.normSq (z i k) + Complex.normSq (z j k))/2 : ℝ) : ℂ))

private theorem entryEquation {h k z : ℂ} {t : ℝ} (tpos : 0 < t)
    (hnorm : Complex.normSq h = 1) (knorm : Complex.normSq k = 1)
    (relation : k = h * (1 + (t : ℂ) * z)) :
    2 * z.re + t * Complex.normSq z = 0 := by
  rw [relation, Complex.normSq_mul, hnorm, one_mul] at knorm
  have expand : Complex.normSq (1 + (t : ℂ) * z) =
      1 + t * (2 * z.re + t * Complex.normSq z) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [expand] at knorm
  have zeroProduct : t * (2 * z.re + t * Complex.normSq z) = 0 := by linarith
  exact (mul_eq_zero.mp zeroProduct).resolve_left tpos.ne'

private theorem conjugateChord (t : ℝ) (z : ℂ) :
    star (1 + (t : ℂ) * z) = 1 + (t : ℂ) * star z := by
  simp [star_add, star_mul, Complex.conj_ofReal, mul_comm]

private theorem rawRowEquation (H K z : Mat n) (t : ℝ) (tpos : 0 < t)
    (hH : IsDephased H) (hK : IsDephased K)
    (relation : ∀ i j, K i j = H i j * (1 + (t : ℂ) * z i j)) (i j : Fin (n+1)) :
    (∑ k, H i k * star (H j k) *
      (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) = 0 := by
  have scalar (k : Fin (n+1)) :
      K i k * star (K j k) =
        H i k * star (H j k) + (t : ℂ) *
          (H i k * star (H j k) *
            (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) := by
    rw [relation i k, relation j k, star_mul, conjugateChord]
    ring
  have he := hK.2.1 i j
  simp_rw [scalar] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hH.2.1 i j] at he
  have prod : (t : ℂ) * (∑ k, H i k * star (H j k) *
      (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp prod).resolve_left (by exact_mod_cast tpos.ne')

private theorem phaseDecomposition {a b : ℂ} {t : ℝ}
    (ha : 2 * a.re + t * Complex.normSq a = 0)
    (hb : 2 * b.re + t * Complex.normSq b = 0) :
    a + star b =
      Complex.I * ((a.im : ℂ) - (b.im : ℂ)) -
        (t : ℂ) * (((Complex.normSq a + Complex.normSq b) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] <;>
    linarith only [ha,hb]

private theorem chordConstraint (H K z : Mat n) (t : ℝ) (tpos : 0 < t)
    (hH : IsDephased H) (hK : IsDephased K)
    (relation : ∀ i j, K i j = H i j * (1 + (t : ℂ) * z i j)) (i j : Fin (n+1)) :
    Complex.I * firstOrder H (fun r c => (z r c).im) i j +
      (t : ℂ) * remainder H z i j = 0 := by
  have entry (r c : Fin (n+1)) := entryEquation tpos (hH.1 r c) (hK.1 r c) (relation r c)
  rw [firstOrder, remainder, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have row := rawRowEquation H K z t tpos hH hK relation i j
  convert row using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [phaseDecomposition (entry i k) (entry j k)]
  ring

private theorem remainderImaginary (H : Mat n) (R : RealMat n) :
    remainder H (fun i k => (R i k : ℂ) * Complex.I) =
      (-1/2 : ℝ) • secondOrder H R := by
  have coefficient (a b : ℝ) :
      ((a : ℂ) * Complex.I) * star ((b : ℂ) * Complex.I) -
          (((Complex.normSq ((a : ℂ) * Complex.I) +
             Complex.normSq ((b : ℂ) * Complex.I)) / 2 : ℝ) : ℂ) =
        (-1/2 : ℂ) * (((a-b)^2 : ℝ) : ℂ) := by
    have halfCast : ((-1/2 : ℝ) : ℂ) = (-1/2 : ℂ) := by norm_num
    rw [← halfCast, ← Complex.ofReal_mul]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re]
      ring
    · rw [Complex.ofReal_im]
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_im]
  funext i j
  simp only [remainder, secondOrder, Pi.smul_apply, Complex.real_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coefficient]
  push_cast
  ring

/-- A real linear combination that kills the first variation must also kill
the quadratic variation on at least one nonzero tangent of a non-isolated point. -/
private theorem tangentWithVanishingObstruction (H : Mat n) (hH : IsDephased H)
    (nonisolated : ¬ IsIsolated H) (weight : Mat n →L[ℝ] ℝ)
    (kills : ∀ R : RealMat n, (∀ k, R 0 k = 0) → (∀ r, R r 0 = 0) →
      weight (fun i j => Complex.I * firstOrder H R i j) = 0) :
    ∃ R : RealMat n, R ≠ 0 ∧ (∀ k, R 0 k = 0) ∧ (∀ r, R r 0 = 0) ∧
      firstOrder H R = 0 ∧ weight (secondOrder H R) = 0 := by
  obtain ⟨K, t, z, lim, hK, tpos, ht, hz, hn, recover, zrow, zcol⟩ :=
    approachFromNonisolated H hH nonisolated
  let R : RealMat n := fun i j => (lim i j).im
  have pairLimit : Tendsto (fun m => (t m, z m)) atTop (𝓝 (0, lim)) := ht.prodMk_nhds hz
  have limReal (i j : Fin (n+1)) : (lim i j).re = 0 := by
    let f (p : ℝ × Mat n) : ℝ := 2 * (p.2 i j).re + p.1 * Complex.normSq (p.2 i j)
    have fcont : Continuous f := by unfold f; fun_prop
    have hl := fcont.continuousAt.tendsto.comp pairLimit
    have hseq : (fun m => f (t m, z m)) = fun _ : ℕ => 0 := by
      funext m
      exact entryEquation (tpos m) (hH.1 i j) ((hK m).1 i j) (recover m i j)
    change Tendsto (fun m => f (t m, z m)) atTop (𝓝 (f (0, lim))) at hl
    rw [hseq] at hl
    have heq := tendsto_nhds_unique hl tendsto_const_nhds
    dsimp [f] at heq
    linarith
  have limComplex : lim = fun i j => (R i j : ℂ) * Complex.I := by
    funext i j
    apply Complex.ext <;>
      simp [R, limReal, Complex.mul_re, Complex.mul_im]
  have Rne : R ≠ 0 := by
    intro h
    have zeroLim : lim = 0 := by
      rw [limComplex, h]
      funext i j
      simp
    simp [zeroLim] at hn
  have limitEntry (i j : Fin (n+1)) :
      Tendsto (fun m => z m i j) atTop (𝓝 (lim i j)) := by
    have hcont : Continuous (fun M : Mat n => M i j) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hz
  have Rrow j : R 0 j = 0 := by
    have hc := limitEntry 0 j
    simp only [zrow] at hc
    have e := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0 : ℂ)))
    simp [R,e]
  have Rcol i : R i 0 = 0 := by
    have hc := limitEntry i 0
    simp only [zcol] at hc
    have e := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0 : ℂ)))
    simp [R,e]
  let phases (M : Mat n) : RealMat n := fun i j => (M i j).im
  let linear (M : Mat n) : Mat n := fun i j => Complex.I * firstOrder H (phases M) i j
  have hrow (m : ℕ) : linear (z m) + t m • remainder H (z m) = 0 := by
    funext i j
    simp only [linear, phases, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
    exact chordConstraint H (K m) (z m) (t m) (tpos m) hH (hK m) (recover m) i j
  have continuation : Continuous (fun p : ℝ × Mat n =>
      linear p.2 + p.1 • remainder H p.2) := by
    unfold linear phases firstOrder remainder
    fun_prop
  have linearZero : linear lim = 0 := by
    have hf := continuation.continuousAt.tendsto.comp pairLimit
    change Tendsto (fun m => linear (z m) + t m • remainder H (z m)) atTop
      (𝓝 (linear lim + (0 : ℝ) • remainder H lim)) at hf
    simp only [hrow] at hf
    simpa using tendsto_nhds_unique hf tendsto_const_nhds
  have tangentZero : firstOrder H R = 0 := by
    funext i j
    have eq := congrFun (congrFun linearZero i) j
    exact (mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero
  have remainderZero m : weight (remainder H (z m)) = 0 := by
    have hc := congrArg weight (hrow m)
    have killed : weight (linear (z m)) = 0 := by
      exact kills (phases (z m)) (fun j => by simp [phases, zrow])
        (fun i => by simp [phases, zcol])
    simp only [map_add, map_smul, map_zero, killed, zero_add, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (tpos m).ne'
  have remainderCont : Continuous (fun M => weight (remainder H M)) := by
    unfold remainder
    fun_prop
  have remLim : weight (remainder H lim) = 0 := by
    have h := remainderCont.continuousAt.tendsto.comp hz
    change Tendsto (fun m => weight (remainder H (z m))) atTop
      (𝓝 (weight (remainder H lim))) at h
    simp only [remainderZero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  rw [limComplex, remainderImaginary, map_smul, smul_eq_mul] at remLim
  have obstruction := (mul_eq_zero.mp remLim).resolve_left (by norm_num)
  exact ⟨R,Rne,Rrow,Rcol,tangentZero,obstruction⟩

end HadamardIsolation

open HadamardIsolation

/-- Exponent matrix from Hall and Nicoară, arXiv:2611.20136v2, equation (4.1). -/
private def exponentMatrix : Fin 13 → Fin 13 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 4],
    ![0, 0, 0, 1, 3, 4, 4, 5, 1, 4, 2, 2, 3],
    ![0, 0, 2, 4, 4, 1, 3, 4, 3, 0, 1, 5, 2],
    ![0, 0, 3, 3, 2, 0, 2, 5, 5, 2, 4, 2, 5],
    ![0, 2, 3, 0, 3, 5, 0, 3, 1, 2, 5, 5, 3],
    ![0, 2, 5, 3, 5, 4, 2, 2, 5, 0, 0, 2, 3],
    ![0, 2, 5, 4, 1, 0, 5, 3, 3, 4, 3, 1, 1],
    ![0, 3, 1, 3, 5, 3, 1, 5, 0, 3, 3, 5, 1],
    ![0, 3, 4, 0, 2, 4, 2, 0, 3, 0, 2, 4, 0],
    ![0, 4, 1, 4, 3, 3, 5, 1, 3, 2, 0, 1, 5],
    ![0, 4, 3, 1, 5, 2, 4, 3, 1, 0, 4, 2, 0],
    ![0, 4, 3, 2, 1, 1, 5, 1, 5, 4, 1, 4, 3]]

/-- Integral dephased tangent from Hall and Nicoară, equation (4.2). -/
private def tangent : Fin 13 → Fin 13 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, -1, -1, -1, 2, -4, -1, -4, 2, 2, -4, -1],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, 1, 4, 1, 1, -2, 1, -4, -1, 1, -2, 1],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, -2, -2, -2, -4, -1, -2, -2, -2],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, 1, -5, -2, -4, -1, 1, -5, -2],
    ![0, -4, -4, -4, -4, -4, -4, -4, -8, -4, -4, -4, -4],
    ![0, 2, -1, -1, -1, 2, -4, -1, -4, -2, 2, -4, -1],
    ![0, -1, -2, -2, -2, 1, -5, -2, -4, -1, 1, -5, -2],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, -2, -2, -2, -4, -1, -2, -2, -2]]

private abbrev Eisenstein := QuadraticAlgebra ℤ (-1) 1

private local instance : DecidableEq Eisenstein := fun x y =>
  decidable_of_iff (x.re = y.re ∧ x.im = y.im)
    ⟨fun h => QuadraticAlgebra.ext h.1 h.2,
      fun h => ⟨congrArg QuadraticAlgebra.re h, congrArg QuadraticAlgebra.im h⟩⟩

private def omega : Eisenstein := ⟨0, 1⟩

private def exactMatrix (i j : Fin 13) : Eisenstein :=
  omega ^ exponentMatrix i j

set_option maxHeartbeats 10000000 in
private theorem unitEntry :
    ∀ i j : Fin 13, exactMatrix i j * star (exactMatrix i j) = 1 := by decide

set_option maxHeartbeats 10000000 in
private theorem rowGram :
    ∀ i j : Fin 13, (∑ k : Fin 13, exactMatrix i k * star (exactMatrix j k)) =
      if i = j then (13 : Eisenstein) else 0 := by decide

private theorem dephasedExact :
    (∀ j : Fin 13, exactMatrix 0 j = 1) ∧ (∀ i : Fin 13, exactMatrix i 0 = 1) := by decide

private theorem dephasedTangent :
    (∀ j : Fin 13, tangent 0 j = 0) ∧ (∀ i : Fin 13, tangent i 0 = 0) := by decide

set_option maxHeartbeats 10000000 in
private theorem tangentIdentities :
    ∀ i j : Fin 13, (∑ k : Fin 13, exactMatrix i k * star (exactMatrix j k) *
      ((tangent i k : Eisenstein) - (tangent j k : Eisenstein))) = 0 := by decide

private noncomputable def complexOmega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private theorem complexOmegaSquare : complexOmega * complexOmega = -1 + complexOmega := by
  apply Complex.ext <;> norm_num [complexOmega, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

private noncomputable def embedding : Eisenstein →+* ℂ :=
  (QuadraticAlgebra.lift
    (a := (-1 : ℤ)) (b := (1 : ℤ))
    ⟨complexOmega, by simpa using complexOmegaSquare⟩).toRingHom

private theorem embedding_apply (z : Eisenstein) :
    embedding z = (z.re : ℂ) + (z.im : ℂ) * complexOmega := by
  simp [embedding, QuadraticAlgebra.lift, zsmul_eq_mul]

private theorem embedding_star (z : Eisenstein) : embedding (star z) = star (embedding z) := by
  rw [embedding_apply, embedding_apply, QuadraticAlgebra.star_mk]
  apply Complex.ext <;>
    simp [complexOmega, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private noncomputable def matrix (i j : Fin 13) : ℂ :=
  embedding (exactMatrix i j)

private theorem matrixDephased : IsDephased (n := 12) matrix := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg embedding (unitEntry i j)
    rw [map_mul, map_one, embedding_star, Complex.star_def, Complex.mul_conj] at h
    simpa [matrix] using congrArg Complex.re h
  · intro i j
    have h := congrArg embedding (rowGram i j)
    rw [map_sum] at h
    simp_rw [map_mul, embedding_star] at h
    by_cases eq : i = j <;>
      simpa [eq, matrix, map_ofNat, show (12 : ℂ) + 1 = 13 by norm_num] using h
  · intro j
    simp [matrix, dephasedExact.1]
  · intro i
    simp [matrix, dephasedExact.2]

private theorem positiveDefect : HasPositiveDefect (n := 12) matrix := by
  refine ⟨fun i j => (tangent i j : ℝ), ⟨1, 1, ?_⟩, ?_, ?_, ?_⟩
  · have h : tangent 1 1 = -2 := by decide
    norm_num [h]
  · intro j
    simp [dephasedTangent.1]
  · intro i
    simp [dephasedTangent.2]
  · intro i j _
    have h := congrArg embedding (tangentIdentities i j)
    rw [map_sum, map_zero] at h
    simpa [matrix, embedding_star] using h

/-- Integer coefficients of the real linear combination of row equations. -/
private def exactWeight : Fin 13 → Fin 13 → Eisenstein :=
  ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨12, 0⟩, ⟨30, -18⟩, ⟨12, -6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, -6⟩, ⟨6, -6⟩, ⟨0, 18⟩, ⟨6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, -6⟩, ⟨6, 12⟩, ⟨0, 0⟩, ⟨6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, 0⟩, ⟨-6, -12⟩, ⟨0, 12⟩, ⟨0, -12⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨-4, 0⟩, ⟨-8, 0⟩, ⟨-6, 6⟩, ⟨-12, 0⟩, ⟨0, -6⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨-6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨8, 0⟩, ⟨22, 0⟩, ⟨-12, -6⟩, ⟨12, 18⟩, ⟨18, -12⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨-6, -12⟩, ⟨-8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, 0⟩, ⟨-18, 12⟩, ⟨12, -12⟩, ⟨0, -12⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨24, 0⟩, ⟨-6, 0⟩, ⟨-6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 6⟩, ⟨-18, 6⟩, ⟨0, 0⟩, ⟨6, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨18, -18⟩, ⟨0, 12⟩, ⟨0, -6⟩, ⟨0, 6⟩, ⟨12, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]]

private def exactWeightedEntry (i j k : Fin 13) : Eisenstein :=
  exactWeight i j * (exactMatrix i k * star (exactMatrix j k))

private def exactLinearCoefficient (r k : Fin 13) : Eisenstein :=
  (∑ j : Fin 13, exactWeightedEntry r j k) -
    ∑ i : Fin 13, exactWeightedEntry i r k

set_option maxHeartbeats 20000000 in
private theorem zeroImaginaryCoefficient :
    ∀ r k : Fin 13, r ≠ 0 → k ≠ 0 → (exactLinearCoefficient r k).im = 0 := by decide

private def exactWeightedQuadratic : Eisenstein :=
  ∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13,
    exactWeightedEntry i j k * (((tangent i k - tangent j k)^2 : ℤ) : Eisenstein)

set_option maxHeartbeats 20000000 in
private theorem exactQuadraticCoefficient :
    2 * exactWeightedQuadratic.re + exactWeightedQuadratic.im = -8736 := by decide

private noncomputable def weightedSum (Z : Mat 12) : ℂ :=
  ∑ i : Fin 13, ∑ j : Fin 13, embedding (exactWeight i j) * Z i j

private noncomputable def witnessWeight : Mat 12 →L[ℝ] ℝ where
  toFun Z := (weightedSum Z).re
  map_add' X Y := by
    simp [weightedSum, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
  map_smul' t Z := by
    change (weightedSum (t • Z)).re = t * (weightedSum Z).re
    have factored : weightedSum (t • Z) = (t : ℂ) * weightedSum Z := by
      simp only [weightedSum, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [factored]
    simp [Complex.mul_re]
  cont := by unfold weightedSum; fun_prop

private theorem weightOnSecondOrder :
    witnessWeight (secondOrder matrix (fun i j => (tangent i j : ℝ))) = -4368 := by
  change (weightedSum (secondOrder matrix (fun i j => (tangent i j : ℝ)))).re = _
  have exactValue :
      weightedSum (secondOrder matrix (fun i j => (tangent i j : ℝ))) =
        embedding exactWeightedQuadratic := by
    simp only [weightedSum, secondOrder, exactWeightedQuadratic, exactWeightedEntry, matrix,
      map_sum, map_mul, map_sub, map_pow, embedding_star, map_intCast, Int.cast_pow, Int.cast_sub,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  rw [exactValue, embedding_apply]
  simp [complexOmega, Complex.add_re, Complex.mul_re]
  have h : (2 : ℝ) * (exactWeightedQuadratic.re : ℝ) +
      (exactWeightedQuadratic.im : ℝ) = -8736 := by
    exact_mod_cast exactQuadraticCoefficient
  linarith

set_option maxHeartbeats 2000000 in
private theorem firstOrderExchange (R : RealMat 12) :
    weightedSum (firstOrder matrix R) =
      ∑ r : Fin 13, ∑ k : Fin 13, embedding (exactLinearCoefficient r k) * (R r k : ℂ) := by
  let c (i j k : Fin 13) := embedding (exactWeightedEntry i j k)
  have hLeft (i j : Fin 13) :
      embedding (exactWeight i j) * firstOrder matrix R i j =
        ∑ k : Fin 13, c i j k * ((R i k : ℂ) - R j k) := by
    simp only [firstOrder, c, exactWeightedEntry, matrix, map_mul, embedding_star,
      Finset.mul_sum, mul_assoc]
  have hRight (r k : Fin 13) :
      embedding (exactLinearCoefficient r k) * (R r k : ℂ) =
        (∑ j : Fin 13, c r j k * (R r k : ℂ)) -
          ∑ i : Fin 13, c i r k * (R r k : ℂ) := by
    simp only [exactLinearCoefficient, c, map_sub, map_sum, sub_mul, Finset.sum_mul]
  unfold weightedSum
  simp_rw [hLeft, hRight, mul_sub, Finset.sum_sub_distrib]
  have forward :
      (∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13, c i j k * (R i k : ℂ)) =
        ∑ i : Fin 13, ∑ k : Fin 13, ∑ j : Fin 13, c i j k * (R i k : ℂ) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have backward :
      (∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13, c i j k * (R j k : ℂ)) =
        ∑ j : Fin 13, ∑ k : Fin 13, ∑ i : Fin 13, c i j k * (R j k : ℂ) := by
    calc
      _ = ∑ j : Fin 13, ∑ i : Fin 13, ∑ k : Fin 13, c i j k * (R j k : ℂ) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  exact congrArg₂ (· - ·) forward backward

private theorem firstOrderMulI (R : RealMat 12) :
    weightedSum (fun i j => Complex.I * firstOrder matrix R i j) =
      Complex.I * weightedSum (firstOrder matrix R) := by
  simp only [weightedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem witnessWeightKillsFirstOrder (R : RealMat 12)
    (rowZero : ∀ j, R 0 j = 0) (columnZero : ∀ i, R i 0 = 0) :
    witnessWeight (fun i j => Complex.I * firstOrder matrix R i j) = 0 := by
  change (weightedSum (fun i j => Complex.I * firstOrder matrix R i j)).re = 0
  rw [firstOrderMulI, firstOrderExchange, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hz (r k : Fin 13) :
      (Complex.I * (embedding (exactLinearCoefficient r k) * (R r k : ℂ))).re = 0 := by
    by_cases hr : r = 0
    · subst r
      simp [rowZero]
    by_cases hk : k = 0
    · subst k
      simp [columnZero]
    have h := zeroImaginaryCoefficient r k hr hk
    simp [Complex.mul_re, Complex.mul_im, embedding_apply, h]
  change Complex.reCLM (∑ r : Fin 13, ∑ k : Fin 13,
    Complex.I * (embedding (exactLinearCoefficient r k) * (R r k : ℂ))) = 0
  simp_rw [map_sum]
  simp [hz]

private def coefficient (i j k : Fin 13) (imaginary : Bool) : ℤ :=
  let z := exactMatrix i k * star (exactMatrix j k)
  if imaginary then z.im else 2*z.re + z.im

private theorem tangentEquation (S : RealMat 12) (h : firstOrder matrix S = 0)
    (i j : Fin 13) (imaginary : Bool) :
    (∑ k : Fin 13, (coefficient i j k imaginary : ℝ) * (S i k - S j k)) = 0 := by
  let z (k : Fin 13) := exactMatrix i k * star (exactMatrix j k)
  have he : (∑ k : Fin 13, embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))) = 0 := by
    simpa [firstOrder, z, matrix, embedding_star] using congrFun (congrFun h i) j
  cases imaginary with
  | false =>
    have he' := congrArg Complex.reCLM he
    have result : (∑ k : Fin 13, ((coefficient i j k false : ℝ) / 2) * (S i k - S j k)) = 0 := by
      simp only [map_sum, map_zero] at he'
      change (∑ k, (embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))).re) = 0 at he'
      convert he' using 1
      apply Finset.sum_congr rfl
      intro k _
      simp [coefficient, z, embedding_apply, complexOmega, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.sub_im, Int.cast_add, Int.cast_mul]
      ring_nf
      simp
    have hh := congrArg (fun r : ℝ => 2*r) result
    simp only [Finset.mul_sum, mul_zero] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  | true =>
    have he' := congrArg Complex.imCLM he
    have result : (∑ k : Fin 13, (Real.sqrt 3 / 2) *
        ((coefficient i j k true : ℝ) * (S i k - S j k))) = 0 := by
      simp only [map_sum, map_zero] at he'
      change (∑ k, (embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))).im) = 0 at he'
      convert he' using 1
      apply Finset.sum_congr rfl
      intro k _
      simp [coefficient, z, embedding_apply, complexOmega, Complex.mul_im, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [← Finset.mul_sum] at result
    exact (mul_eq_zero.mp result).resolve_left (by positivity)

private def coefficientRows : Array (Fin 13 × Fin 13 × Bool) := #[
  (1, 0, false), (3, 1, false), (2, 1, false), (2, 1, true), (1, 0, true), (3, 1, true), (4, 1, false),
  (4, 1, true), (5, 1, false), (5, 1, true), (6, 1, false), (6, 1, true), (4, 2, false), (2, 0, false),
  (4, 2, true), (2, 0, true), (5, 2, false), (5, 2, true), (3, 2, false), (3, 2, true), (6, 2, false),
  (6, 2, true), (7, 1, false), (7, 1, true), (3, 0, false), (5, 3, false), (5, 3, true), (4, 3, false),
  (4, 3, true), (6, 3, false), (6, 3, true), (3, 0, true), (7, 2, false), (7, 2, true), (7, 3, false),
  (7, 3, true), (5, 4, true), (6, 4, false), (6, 4, true), (4, 0, true), (4, 0, false), (5, 4, false),
  (7, 4, false), (7, 4, true), (8, 1, false), (8, 1, true), (8, 2, false), (8, 2, true), (5, 0, false),
  (5, 0, true), (7, 5, false), (7, 5, true), (6, 5, false), (6, 5, true), (8, 3, false), (8, 3, true),
  (8, 4, false), (8, 4, true), (8, 5, false), (8, 5, true), (7, 6, false), (6, 0, false), (7, 6, true),
  (6, 0, true), (9, 1, false), (9, 1, true), (8, 6, false), (8, 6, true), (9, 2, false), (9, 2, true),
  (9, 3, false), (9, 3, true), (7, 0, true), (8, 7, true), (7, 0, false), (9, 4, false), (9, 4, true),
  (9, 5, false), (8, 7, false), (9, 5, true), (9, 6, true), (9, 6, false), (9, 7, false), (9, 7, true),
  (8, 0, false), (8, 0, true), (9, 8, false), (10, 1, false), (9, 8, true), (10, 1, true), (10, 2, false),
  (10, 2, true), (10, 3, false), (10, 3, true), (10, 4, false), (10, 4, true), (9, 0, false), (9, 0, true),
  (10, 5, false), (10, 5, true), (10, 6, false), (10, 6, true), (10, 7, false), (10, 7, true), (10, 8, false),
  (10, 8, true), (10, 9, false), (10, 9, true), (10, 0, false), (11, 1, false), (11, 1, true), (10, 0, true),
  (11, 2, false), (11, 2, true), (11, 3, false), (11, 3, true), (11, 4, false), (11, 4, true), (11, 5, false),
  (11, 5, true), (11, 0, true), (11, 0, false), (11, 6, false), (11, 6, true), (11, 7, false), (11, 7, true),
  (11, 8, false), (11, 8, true), (11, 9, false), (11, 9, true), (11, 10, false), (12, 1, false), (12, 0, true),
  (12, 0, false), (12, 2, false), (12, 2, true), (12, 1, true), (12, 3, false), (12, 3, true), (12, 4, false),
  (12, 4, true), (12, 5, false), (12, 5, true)]

private def indexRow (column : Fin 143) : Fin 13 := Fin.ofNat 13 (column.val / 12 + 1)
private def indexColumn (column : Fin 143) : Fin 13 := Fin.ofNat 13 (column.val % 12 + 1)

private def minor : Matrix (Fin 143) (Fin 143) ℤ := fun row col =>
  let (i, k, imaginary) := coefficientRows[row.val]!
  let r := indexRow col
  coefficient i k (indexColumn col) imaginary *
    ((if i = r then 1 else 0) - if k = r then 1 else 0)

private def coreOrder : Fin 12 × Fin 12 ≃ Fin 144 := finProdFinEquiv

private theorem indexRowAgree (j : Fin 143) :
    indexRow j = (coreOrder.symm j.castSucc).1.succ := by
  apply Fin.ext
  change (j.val / 12 + 1) % 13 = j.val / 12 + 1
  have h := j.isLt
  omega

private theorem indexColumnAgree (j : Fin 143) :
    indexColumn j = (coreOrder.symm j.castSucc).2.succ := by
  apply Fin.ext
  change (j.val % 12 + 1) % 13 = j.val % 12 + 1
  omega

private theorem sumCore (f : Fin 13 → Fin 13 → ℝ) (lastZero : f 12 12 = 0) :
    (∑ c : Fin 143, f (indexRow c) (indexColumn c)) =
      ∑ r : Fin 12, ∑ c : Fin 12, f r.succ c.succ := by
  let g (k : Fin 144) := f (coreOrder.symm k).1.succ (coreOrder.symm k).2.succ
  have gLast : g (Fin.last 143) = 0 := by
    change f 12 12 = _
    exact lastZero
  calc
    _ = ∑ k : Fin 143, g k.castSucc := by simp [g,indexRowAgree,indexColumnAgree]
    _ = ∑ k : Fin 144, g k := by
      have h := Fin.sum_univ_castSucc g
      rw [gLast, add_zero] at h
      exact h.symm
    _ = ∑ rc : Fin 12 × Fin 12, f rc.1.succ rc.2.succ := by
      have h := Equiv.sum_comp coreOrder g
      rw [← h]
      simp [g]
    _ = _ := Fintype.sum_prod_type _

private theorem selectCoreRow (S : RealMat 12) (k : Fin 13) (i : Fin 13)
    (rowZero : ∀ c, S 0 c = 0) :
    (∑ r : Fin 12, (if i = r.succ then (1 : ℝ) else 0) * S r.succ k) = S i k := by
  have zeroTerm : (if i = 0 then (1 : ℝ) else 0) * S 0 k = 0 := by simp [rowZero]
  have fullSum : (∑ r : Fin 13, (if i = r then (1 : ℝ) else 0) * S r k) = S i k := by
    classical
    simp [ite_mul]
  rw [Fin.sum_univ_succ, zeroTerm, zero_add] at fullSum
  exact fullSum

private theorem coreEquation (S : RealMat 12) (i k : Fin 13) (imaginary : Bool)
    (rowZero : ∀ c, S 0 c = 0) (colZero : ∀ r, S r 0 = 0) :
    (∑ r : Fin 12, ∑ j : Fin 12, (coefficient i k j.succ imaginary : ℝ) *
          ((if i = r.succ then 1 else 0) - (if k = r.succ then 1 else 0)) * S r.succ j.succ) =
      ∑ j : Fin 13, (coefficient i k j imaginary : ℝ) * (S i j - S k j) := by
  rw [Finset.sum_comm, Fin.sum_univ_succ
    (fun j : Fin 13 => (coefficient i k j imaginary : ℝ) * (S i j - S k j))]
  simp only [colZero, sub_self, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_assoc, sub_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, selectCoreRow S j.succ i rowZero,
    selectCoreRow S j.succ k rowZero]

private theorem tangentWithLastZero (nonzeroDet : (minor.map (Int.castRingHom ℝ)).det ≠ 0) (S : RealMat 12) (linearity : firstOrder matrix S = 0)
    (rowZero : ∀ c, S 0 c = 0) (colZero : ∀ r, S r 0 = 0) (lastZero : S 12 12 = 0) :
    S = 0 := by
  let v (j : Fin 143) := S (indexRow j) (indexColumn j)
  have kernel : (minor.map (Int.castRingHom ℝ)) *ᵥ v = 0 := by
    funext row
    let i := (coefficientRows[row.val]!).1
    let k := (coefficientRows[row.val]!).2.1
    let b := (coefficientRows[row.val]!).2.2
    let f (r j : Fin 13) :=
       (coefficient i k j b : ℝ) * ((if i = r then 1 else 0) - if k = r then 1 else 0) * S r j
    have fLast : f 12 12 = 0 := by simp [f,lastZero]
    change (∑ j : Fin 143, ((minor row j : ℤ) : ℝ) * v j) = _
    have hh (j : Fin 143) : ((minor row j : ℤ) : ℝ) * v j =
        f (indexRow j) (indexColumn j) := by
      simp [minor, v, f, i, k, b, Int.cast_mul, Int.cast_sub]
    simp_rw [hh]
    rw [sumCore f fLast]
    simpa [f, coreEquation S i k b rowZero colZero] using tangentEquation S linearity i k b
  have vzero : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero nonzeroDet kernel
  funext i j
  by_cases iZero : i = 0
  · subst i
    exact rowZero j
  by_cases jZero : j = 0
  · subst j
    exact colZero i
  let r : Fin 12 := i.pred iZero
  let c : Fin 12 := j.pred jZero
  let k : Fin 144 := coreOrder (r,c)
  have ri : (coreOrder.symm k).1.succ = i := by simp [k,r]
  have cj : (coreOrder.symm k).2.succ = j := by simp [k,c]
  by_cases last : k = Fin.last 143
  · rw [last] at ri cj
    have hi : i = 12 := ri.symm
    have hj : j = 12 := cj.symm
    simpa [hi,hj] using lastZero
  · let w := k.castPred last
    have w_eq : w.castSucc = k := Fin.castSucc_castPred _ _
    have hi : indexRow w = i := by rw [indexRowAgree, w_eq, ri]
    have hj : indexColumn w = j := by rw [indexColumnAgree, w_eq, cj]
    simpa [v, hi, hj] using congrFun vzero w

private local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def minorMod : Matrix (Fin 143) (Fin 143) (ZMod 101) :=
  minor.map (Int.castRingHom (ZMod 101))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
private theorem pivotsNonzero :
    (GaussianDeterminant.pivots 143 minorMod).all (· != 0) = true := by decide +kernel

private theorem minorDeterminantNonzero : minor.det ≠ 0 := by
  have hmod : minorMod.det ≠ 0 := by
    apply GaussianDeterminant.det_ne_zero_of_pivots
    intro p hp hz
    subst p
    have h := List.all_eq_true.mp pivotsNonzero 0 hp
    simp at h
  intro h
  apply hmod
  change ((Int.castRingHom (ZMod 101)).mapMatrix minor).det = _
  rw [← RingHom.map_det, h, map_zero]

private theorem minorDeterminantNonzeroReal :
    (minor.map (Int.castRingHom ℝ)).det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix minor).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr minorDeterminantNonzero

private def realTangent : RealMat 12 := fun i j => (tangent i j : ℝ)

private theorem realTangentFirstOrder : firstOrder matrix realTangent = 0 := by
  funext i j
  have h := congrArg embedding (tangentIdentities i j)
  rw [map_sum, map_zero] at h
  simpa [firstOrder, realTangent, matrix, embedding_star] using h

private theorem realTangentLast : realTangent 12 12 = -2 := by
  have h : tangent 12 12 = -2 := by decide
  simp [realTangent,h]

private theorem tangentSpan (detNonzero : (minor.map (Int.castRingHom ℝ)).det ≠ 0)
    (S : RealMat 12) (hs : firstOrder matrix S = 0)
    (rowZero : ∀ k, S 0 k = 0) (colZero : ∀ r, S r 0 = 0) :
    ∃ c : ℝ, S = c • realTangent := by
  let c : ℝ := S 12 12 / (-2)
  let T : RealMat 12 := S - c • realTangent
  have Trow j : T 0 j = 0 := by simp [T,realTangent,rowZero,dephasedTangent.1]
  have Tcol i : T i 0 = 0 := by simp [T,realTangent,colZero,dephasedTangent.2]
  have Tlast : T 12 12 = 0 := by simp [T,c,realTangentLast]; ring
  have firstOrderT :
      firstOrder matrix T = firstOrder matrix S - c • firstOrder matrix realTangent := by
    funext i j
    simp only [firstOrder, T, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hz : firstOrder matrix T = 0 := by simp [firstOrderT,hs,realTangentFirstOrder]
  have Tzero := tangentWithLastZero detNonzero T hz Trow Tcol Tlast
  exact ⟨c, sub_eq_zero.mp Tzero⟩

private theorem secondOrderScale (c : ℝ) (S : RealMat 12) :
    secondOrder matrix (c • S) = (c^2) • secondOrder matrix S := by
  funext i j
  simp only [secondOrder, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem isolated_of_det (detNonzero : (minor.map (Int.castRingHom ℝ)).det ≠ 0) :
    IsIsolated (n := 12) matrix := by
  by_contra h
  obtain ⟨R,Rne,Rrow,Rcol,RL,RQ⟩ :=
    tangentWithVanishingObstruction matrix matrixDephased h witnessWeight witnessWeightKillsFirstOrder
  obtain ⟨c,rc⟩ := tangentSpan detNonzero R RL Rrow Rcol
  have cne : c ≠ 0 := by
    intro hzero
    apply Rne
    simp [rc,hzero]
  rw [rc, secondOrderScale, map_smul, smul_eq_mul] at RQ
  have Rtte : witnessWeight (secondOrder matrix realTangent) = -4368 := weightOnSecondOrder
  rw [Rtte] at RQ
  exact (mul_ne_zero (pow_ne_zero 2 cne) (by norm_num)) RQ

theorem result : claim :=
  ⟨12, matrix, matrixDephased, positiveDefect, isolated_of_det minorDeterminantNonzeroReal⟩

end HallNicoaraIsolatedDefect