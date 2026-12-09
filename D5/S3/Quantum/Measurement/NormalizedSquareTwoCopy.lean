import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

set_option autoImplicit false

/-! Exact conditional preparation of the normalized retained square of a real
rebit from two independent copies. -/

namespace D5.S3.Quantum.Measurement.NormalizedSquareTwoCopy

/-- A computational basis label of the rebit. -/
abbrev Bit := Fin 2
/-- A computational basis label of the two-copy input. -/
abbrev Pair := Bit × Bit
/-- A one-rebit complex matrix in the fixed computational basis. -/
abbrev State := Matrix Bit Bit ℂ

/-- The real symmetric, trace-one two-by-two parameterization. -/
def rebit (p z : ℝ) : State :=
  !![(p : ℂ), (z : ℂ); (z : ℂ), (1 - (p : ℂ))]

/-- The unnormalized square after multiplying the off-diagonal entry by `c`. -/
def square (c p z : ℝ) : State := rebit p (c * z) * rebit p (c * z)

/-- The two independently prepared copies of the same rebit. -/
def input (p z : ℝ) : Matrix Pair Pair ℂ := rebit p z ⊗ₖ rebit p z

open D5.S3.Quantum.Foundation.FiniteKrausChannel
local notation "op" => fun K X => PhyslibLeaf.MatrixMap.of_kraus K K X

variable {κ : Type*} [Fintype κ]

/-- The accepted Kraus output is a strictly positive scalar multiple of the retained square. -/
def Matches (K : κ → Matrix Bit Pair ℂ) (c p z : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ op K (input p z) = (s : ℂ) • square c p z

private theorem act_entry (K : κ → Matrix Bit Pair ℂ) (X : Matrix Pair Pair ℂ) (i j : Bit) :
    op K X i j = ∑ k, ∑ b, ∑ a, K k i a * X a b * star (K k j b) := by
  simp only [PhyslibLeaf.MatrixMap.of_kraus, LinearMap.sum_apply, Matrix.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]

private def weight (K : κ → Matrix Bit Pair ℂ) (i : Bit) (w : Pair) : ℝ :=
  ∑ k, Complex.normSq (K k i w)

private theorem weight_nonneg (K : κ → Matrix Bit Pair ℂ) (i : Bit) (w : Pair) :
    0 ≤ weight K i w := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem kill_of_weight (K : κ → Matrix Bit Pair ℂ) (i : Bit) (w : Pair)
    (h : weight K i w + weight K i (w.2,w.1) = 0) (k : κ) : K k i w = 0 := by
  have hw : weight K i w = 0 := by
    linarith only [h, weight_nonneg K i w, weight_nonneg K i (w.2,w.1)]
  have hnorm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg (K k i w))).mp hw k (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp hnorm

private def diag (p : ℝ) : Bit → ℝ := ![p, 1 - p]

private theorem diag_input (p : ℝ) :
    input p 0 = Matrix.diagonal (fun w : Pair => ((diag p w.1 * diag p w.2 : ℝ) : ℂ)) := by
  ext ⟨a,b⟩ ⟨d,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    simp [input, rebit, diag, Matrix.diagonal, Prod.mk.injEq]

private theorem output_diag (K : κ → Matrix Bit Pair ℂ) (p : ℝ) (i : Bit) :
    (op K (input p 0) i i).re =
      p ^ 2 * weight K i (0,0) +
      p * (1-p) * (weight K i (0,1) + weight K i (1,0)) +
      (1-p) ^ 2 * weight K i (1,1) := by
  have aux (k : κ) (w : Pair) :
      (K k i w * ((diag p w.1 * diag p w.2 : ℝ) : ℂ) * star (K k i w)).re =
        (diag p w.1 * diag p w.2) * Complex.normSq (K k i w) := by
    rw [mul_comm (K k i w), mul_assoc, Complex.star_def, Complex.mul_conj]
    simp
  rw [diag_input, act_entry]
  have hsum (k : κ) (b : Pair) :
      (∑ a, K k i a * Matrix.diagonal
          (fun w : Pair => ((diag p w.1 * diag p w.2 : ℝ) : ℂ)) a b * star (K k i b)) =
        K k i b * ((diag p b.1 * diag p b.2 : ℝ) : ℂ) * star (K k i b) := by
    rw [Finset.sum_eq_single b]
    · rw [Matrix.diagonal_apply_eq]
    · intro a _ ha
      simp [Matrix.diagonal_apply_ne _ ha]
    · simp
  let R : ℂ →+ ℝ := ⟨⟨Complex.re, rfl⟩, fun _ _ => rfl⟩
  simp_rw [hsum]
  change R (∑ k, ∑ b : Pair, K k i b * ((diag p b.1 * diag p b.2 : ℝ) : ℂ) *
    star (K k i b)) = _
  simp_rw [map_sum]
  change (∑ k, ∑ b : Pair, (K k i b * ((diag p b.1 * diag p b.2 : ℝ) : ℂ) *
    star (K k i b)).re) = _
  simp_rw [aux]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ w : Pair, diag p w.1 * diag p w.2 * weight K i w) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, diag, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem match_diag (K : κ → Matrix Bit Pair ℂ) (c p : ℝ)
    (h : Matches K c p 0) :
    (op K (input p 0) 0 0).re * (1-p)^2 =
      (op K (input p 0) 1 1).re * p^2 := by
  obtain ⟨s, _, h⟩ := h
  rw [h]
  simp [square, rebit, Matrix.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.sub_re]
  ring

private theorem match_coherence (K : κ → Matrix Bit Pair ℂ) (c p z : ℝ)
    (h : Matches K c p z) :
    ∃ s : ℝ, 0 < s ∧ (op K (input p z) 0 1).re = s * (c*z) := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s, hs, ?_⟩
  rw [he]
  simp [square, rebit, Matrix.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring_nf
  simp

private theorem equal_after_kill (K : κ → Matrix Bit Pair ℂ)
    (h01 : ∀ k i, K k i (0,1) = 0) (h10 : ∀ k i, K k i (1,0) = 0) (p z : ℝ) :
    op K (input p z) = op K (input p (-z)) := by
  ext i j
  rw [act_entry, act_entry]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, h01, h10, input, rebit]

/-- All seven tests already rule out a nonzero retention coefficient for any fixed
finite accepted Kraus family. -/
theorem no_go_of_seven_matches (K : κ → Matrix Bit Pair ℂ) (c : ℝ)
    (h0 : Matches K c 0 0) (h1 : Matches K c 1 0)
    (hthird : Matches K c (1/3) 0) (hhalf : Matches K c (1/2) 0)
    (htwo : Matches K c (2/3) 0)
    (hplus : Matches K c (1/2) (1/4)) (hminus : Matches K c (1/2) (-1/4)) :
    c = 0 := by
  have hp0 := match_diag K c 0 h0
  have hp1 := match_diag K c 1 h1
  simp only [output_diag] at hp0 hp1
  have hb : weight K 0 (1,1) = 0 := by simpa using hp0
  have ha : weight K 1 (0,0) = 0 := by simpa using hp1.symm
  have e₁ := match_diag K c (1/3) hthird
  have e₂ := match_diag K c (1/2) hhalf
  have e₃ := match_diag K c (2/3) htwo
  simp only [output_diag, hb, ha, mul_zero, zero_add, add_zero] at e₁ e₂ e₃
  ring_nf at e₁ e₂ e₃
  have z₀ : weight K 0 (0,1) + weight K 0 (1,0) = 0 := by linarith only [e₁, e₂, e₃]
  have z₁ : weight K 1 (0,1) + weight K 1 (1,0) = 0 := by linarith only [e₁, e₂, e₃]
  have hz (i : Bit) : weight K i (0,1) + weight K i (1,0) = 0 := by
    fin_cases i
    · exact z₀
    · exact z₁
  have h01 (k : κ) (i : Bit) : K k i (0,1) = 0 := kill_of_weight K i (0,1) (hz i) k
  have h10 (k : κ) (i : Bit) : K k i (1,0) = 0 :=
    kill_of_weight K i (1,0) (by simpa only [add_comm] using hz i) k
  have he := equal_after_kill K h01 h10 (1/2) (1/4)
  obtain ⟨s, hs, hps⟩ := match_coherence K c (1/2) (1/4) hplus
  obtain ⟨t, ht, hpt⟩ := match_coherence K c (1/2) (-1/4) hminus
  rw [he, show -(1/4 : ℝ) = -1/4 by ring, hpt] at hps
  have h : (s+t) * c = 0 := by linear_combination -4 * hps
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (by positivity))

/-- A designated accepted branch has a positive success probability and returns
the normalized retained square upon conditioning. -/
def Conditioned (K : κ → Matrix Bit Pair ℂ) (c p z : ℝ) : Prop :=
  let A := op K (input p z)
  let M := square c p z
  0 < A.trace.re ∧ ((A.trace.re : ℂ)⁻¹ • A = M.trace⁻¹ • M)

private def squareTrace (c p z : ℝ) : ℝ := p^2 + (1 - p)^2 + 2 * (c * z)^2

private theorem square_trace (c p z : ℝ) : (square c p z).trace = (squareTrace c p z : ℂ) := by
  apply Complex.ext <;>
    simp [squareTrace, square, rebit, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, pow_two]
  all_goals ring

private theorem square_trace_pos (c p z : ℝ) : 0 < squareTrace c p z := by
  unfold squareTrace
  nlinarith [sq_nonneg (p - 1/2), sq_nonneg (c*z)]

/-- A conditioned output matches the target exactly when the unnormalized output is a positive multiple of its square. -/
theorem conditioned_iff_matches (K : κ → Matrix Bit Pair ℂ) (c p z : ℝ) :
    Conditioned K c p z ↔ Matches K c p z := by
  let A := op K (input p z)
  let M := square c p z
  let d := squareTrace c p z
  have hd : 0 < d := square_trace_pos c p z
  have htrace : M.trace = (d : ℂ) := square_trace c p z
  change (0 < A.trace.re ∧ ((A.trace.re : ℂ)⁻¹ • A = M.trace⁻¹ • M)) ↔
    ∃ s : ℝ, 0 < s ∧ A = (s : ℂ) • M
  rw [htrace]
  constructor
  · rintro ⟨hA, cond⟩
    refine ⟨A.trace.re / d, div_pos hA hd, ?_⟩
    have hne : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hA
    have h := congrArg (fun X : State => (A.trace.re : ℂ) • X) cond
    simpa only [smul_smul, mul_inv_cancel₀ hne, one_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
      div_eq_mul_inv] using h
  · rintro ⟨s, hs, he⟩
    have hA : A.trace.re = s * d := by
      rw [he, Matrix.trace_smul, smul_eq_mul, htrace]
      simp
    refine ⟨by rw [hA]; positivity, ?_⟩
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
    have hcoeff : ((↑(s*d) : ℂ)⁻¹ * (s : ℂ)) = (d : ℂ)⁻¹ := by
      push_cast
      field_simp
    rw [hA, he, smul_smul, hcoeff]

/-- The two accepted operators respectively read labels 00 and 11 and return
the matching one-copy basis state. -/
def collision (k : Bit) : Matrix Bit Pair ℂ := Matrix.single k (k,k) 1

/-- The effect of the collision branch is the projection onto the equal-label inputs. -/
theorem collision_trace_nonincreasing :
    ((1 : Matrix Pair Pair ℂ) - ∑ k : Bit, (collision k)ᴴ * collision k).PosSemidef := by
  have hmat : ((1 : Matrix Pair Pair ℂ) - ∑ k : Bit, (collision k)ᴴ * collision k) =
      Matrix.diagonal (fun w : Pair => if w.1 = w.2 then (0 : ℂ) else 1) := by
    ext ⟨a,b⟩ ⟨d,e⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
      simp [collision, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
        Fin.sum_univ_two, Matrix.diagonal, Prod.mk.injEq]
  rw [hmat]
  exact Matrix.PosSemidef.diagonal (fun w => by split <;> simp)

/-- The collision branch is the completely positive map of the two matching-label Kraus operators. -/
theorem collision_completely_positive :
    (PhyslibLeaf.MatrixMap.of_kraus collision collision).IsCompletelyPositive :=
  PhyslibLeaf.MatrixMap.of_kraus_isCompletelyPositive collision

/-- For every rebit input the collision branch returns the unnormalized square at retention zero. -/
theorem collision_action (p z : ℝ) : op collision (input p z) = square 0 p z := by
  ext i j
  rw [act_entry]
  fin_cases i <;> fin_cases j <;>
    simp [collision, Matrix.single, Fintype.sum_prod_type, Fin.sum_univ_two, input, square, rebit]

/-- Conditioning the collision branch implements the normalized square at retention zero. -/
theorem collision_realizes_zero (p z : ℝ) : Conditioned collision 0 p z := by
  apply (conditioned_iff_matches collision 0 p z).mpr
  exact ⟨1, by norm_num, by simpa using collision_action p z⟩

/-- The probability of equal computational labels is the sum of squared diagonal weights. -/
theorem collision_probability (p z : ℝ) : (op collision (input p z)).trace.re = p^2 + (1-p)^2 := by
  rw [collision_action, square_trace]
  rw [Complex.ofReal_re]
  norm_num [squareTrace]

private theorem rebit_diag_positive (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (rebit p 0).PosSemidef := by
  have he : rebit p 0 = Matrix.diagonal (fun i : Bit => (diag p i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rebit, Matrix.diagonal, diag]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · change 0 ≤ (p : ℂ)
    exact_mod_cast hp
  · change 0 ≤ ((1-p : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr hq

private theorem rebit_coherent_positive (z : ℝ) (hl : -(1/2) ≤ z) (hr : z ≤ 1/2) :
    (rebit (1/2) z).PosSemidef := by
  let u : Bit → ℂ := ![1,1]
  let v : Bit → ℂ := ![1,-1]
  let a : ℝ := (1/2+z)/2
  let b : ℝ := (1/2-z)/2
  have he : rebit (1/2) z = a • Matrix.vecMulVec u (star u) +
      b • Matrix.vecMulVec v (star v) := by
    ext i j
    change rebit (1/2) z i j = (a : ℂ) * (u i * star (u j)) +
      (b : ℂ) * (v i * star (v j))
    fin_cases i <;> fin_cases j <;>
      simp [rebit, a, b, u, v] <;> ring
  rw [he]
  exact ((Matrix.posSemidef_vecMulVec_self_star u).smul (by dsimp [a]; linarith)).add
    ((Matrix.posSemidef_vecMulVec_self_star v).smul (by dsimp [b]; linarith))

/-- A single trace-nonincreasing accepted operation implements the normalized retained
square on every real rebit state exactly at zero retention. The parameterization
`rebit p z` has trace one, and positivity selects the physical inputs. -/
theorem physical_two_copy_iff (c : ℝ) :
    (∃ (m : ℕ) (K : Fin m → Matrix Bit Pair ℂ),
      ((1 : Matrix Pair Pair ℂ) - ∑ k, (K k)ᴴ * K k).PosSemidef ∧
        ∀ p z, (rebit p z).PosSemidef → Conditioned K c p z) ↔ c = 0 := by
  constructor
  · rintro ⟨m, K, _, h⟩
    have hm (p z : ℝ) (hp : (rebit p z).PosSemidef) : Matches K c p z :=
      (conditioned_iff_matches K c p z).mp (h p z hp)
    exact no_go_of_seven_matches K c
      (hm 0 0 (rebit_diag_positive _ (by norm_num) (by norm_num)))
      (hm 1 0 (rebit_diag_positive _ (by norm_num) (by norm_num)))
      (hm (1/3) 0 (rebit_diag_positive _ (by norm_num) (by norm_num)))
      (hm (1/2) 0 (rebit_diag_positive _ (by norm_num) (by norm_num)))
      (hm (2/3) 0 (rebit_diag_positive _ (by norm_num) (by norm_num)))
      (hm (1/2) (1/4) (rebit_coherent_positive _ (by norm_num) (by norm_num)))
      (hm (1/2) (-1/4) (rebit_coherent_positive _ (by norm_num) (by norm_num)))
  · rintro rfl
    exact ⟨2, collision, collision_trace_nonincreasing, fun p z _ => collision_realizes_zero p z⟩

end D5.S3.Quantum.Measurement.NormalizedSquareTwoCopy
