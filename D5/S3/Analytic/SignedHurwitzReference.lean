/- GID: D5/S3/Analytic/SignedHurwitzReference
   generality: G
   mirror-B: D5/B/S3/Analytic/SignedHurwitzReference
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: prove the sharp signed Hurwitz reference margin -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.SignedHurwitzReference

abbrev V := Fin 4 → ℝ

noncomputable def normSq (w : V) : ℝ := ∑ i, w i ^ 2

noncomputable def gramMap (w : V) : V :=
  ![w 0 + w 1, w 0 - w 1, w 2 + w 3, w 2 - w 3]

/-- Root readings on all signed coordinate pairs, with the common denominator cleared. -/
def HasMargin (w : V) (m : ℝ) : Prop := ∀ i j : Fin 4, i ≠ j →
  2*m ≤ |gramMap w i + gramMap w j| ∧ 2*m ≤ |gramMap w i - gramMap w j|

noncomputable def K (d : ℝ) := (1+d)/2

theorem antipodal_probability (d : ℝ) : K d - K (-d) = d := by unfold K; ring

theorem gram_scaling (w : V) : normSq (gramMap w) = 2*normSq w := by
  simp [normSq,gramMap,Fin.sum_univ_succ]
  ring

theorem chamber_bound (a b c d g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hab : a + g ≤ b) (hbc : b + g ≤ c) (hcd : c + g ≤ d) :
    14*g^2 ≤ a^2+b^2+c^2+d^2 := by
  have h₁ : g ≤ b := by linarith
  have h₂ : 2*g ≤ c := by linarith
  have h₃ : 3*g ≤ d := by linarith
  nlinarith [sq_nonneg a, sq_le_sq' (by linarith : -b ≤ g) h₁,
    sq_le_sq' (by linarith : -c ≤ 2*g) h₂, sq_le_sq' (by linarith : -d ≤ 3*g) h₃]

private theorem ordered_gap (a b g : ℝ) (h : |a| ≤ |b|)
    (hp : g ≤ |b + a|) (hn : g ≤ |b - a|) : |a| + g ≤ |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b-a)] at hn
    linarith
  · rw [abs_of_nonneg ha,abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonpos (by linarith : b+a ≤ 0)] at hp
    linarith
  · rw [abs_of_nonpos ha,abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b+a)] at hp
    linarith
  · rw [abs_of_nonpos ha,abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at hn
    linarith

theorem signed_bound (w : V) (m : ℝ) (hm : 0 ≤ m) (hw : HasMargin w m) :
    28*m^2 ≤ normSq w := by
  let f : Fin 4 → ℝ := fun i => |gramMap w i|
  let σ := Tuple.sort f
  have sorted : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have gap {i j : Fin 4} (hij : i < j) : f (σ i)+2*m ≤ f (σ j) := by
    have hi := hw (σ j) (σ i) (fun e => hij.ne (σ.injective e.symm))
    exact ordered_gap _ _ _ (sorted hij.le) hi.1 hi.2
  have h := chamber_bound (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (2*m)
    (abs_nonneg _) (by linarith) (gap (by decide)) (gap (by decide)) (gap (by decide))
  have perm : (∑ i, f (σ i)^2) = normSq (gramMap w) := by
    calc
      _ = ∑ i, f i^2 := Equiv.sum_comp σ (fun i => f i ^ 2)
      _ = _ := by simp [f,normSq]
  simp [Fin.sum_univ_succ] at perm
  nlinarith [gram_scaling w]

noncomputable def reference (s : ℝ) : V := ![5*s,s,s,s]

theorem reference_norm (s : ℝ) : normSq (reference s) = 28*s^2 := by
  simp [normSq,reference,Fin.sum_univ_succ]
  ring

private theorem root_coeff (i j : Fin 4) (h : i ≠ j) :
    2 ≤ |gramMap (reference 1) i + gramMap (reference 1) j| ∧
    2 ≤ |gramMap (reference 1) i - gramMap (reference 1) j| := by
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | norm_num [gramMap, reference, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]

theorem reference_margin (s : ℝ) (hs : 0 ≤ s) : HasMargin (reference s) s := by
  have scale (i : Fin 4) : gramMap (reference s) i = gramMap (reference 1) i * s := by
    fin_cases i <;> simp [gramMap, reference, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  intro i j hij
  rw [scale i,scale j,← add_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hs]
  exact ⟨mul_le_mul_of_nonneg_right (root_coeff i j hij).1 hs,
    mul_le_mul_of_nonneg_right (root_coeff i j hij).2 hs⟩

theorem optimal_reference : normSq (reference (1/Real.sqrt 28)) = 1 ∧
    HasMargin (reference (1/Real.sqrt 28)) (1/Real.sqrt 28) := by
  constructor
  · rw [reference_norm,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  · exact reference_margin _ (by positivity)

theorem unit_margin_le (w : V) (m : ℝ) (hm : 0 ≤ m) (hw : HasMargin w m)
    (hn : normSq w = 1) : m ≤ 1/Real.sqrt 28 := by
  have h := signed_bound w m hm hw
  have h₀ := (optimal_reference).1
  rw [reference_norm] at h₀
  rw [hn] at h
  have ht : 0 ≤ 1 / Real.sqrt 28 := by positivity
  nlinarith [sq_nonneg (m - 1 / Real.sqrt 28)]

theorem chamber_equality (a b c d g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hab : a + g ≤ b) (hbc : b + g ≤ c) (hcd : c + g ≤ d)
    (he : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 14 * g ^ 2) :
    a = 0 ∧ b = g ∧ c = 2*g ∧ d = 3*g := by
  have hb : g ≤ b := by linarith
  have hc : 2*g ≤ c := by linarith
  have hd : 3*g ≤ d := by linarith
  have sb := sq_le_sq' (by linarith : -b ≤ g) hb
  have sc := sq_le_sq' (by linarith : -c ≤ 2*g) hc
  have sd := sq_le_sq' (by linarith : -d ≤ 3*g) hd
  have sa := sq_nonneg a
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (b-g)]
  · nlinarith [sq_nonneg (c-2*g)]
  · nlinarith [sq_nonneg (d-3*g)]

/-- The 24 doubled Hurwitz units, the eight axial units followed by the sixteen half-units. -/
def doubledOutput : Fin 24 → Fin 4 → ℤ :=
  ![![2, 0, 0, 0],
    ![-2, 0, 0, 0],
    ![0, 2, 0, 0],
    ![0, -2, 0, 0],
    ![0, 0, 2, 0],
    ![0, 0, -2, 0],
    ![0, 0, 0, 2],
    ![0, 0, 0, -2],
    ![1, 1, 1, 1],
    ![1, 1, 1, -1],
    ![1, 1, -1, 1],
    ![1, 1, -1, -1],
    ![1, -1, 1, 1],
    ![1, -1, 1, -1],
    ![1, -1, -1, 1],
    ![1, -1, -1, -1],
    ![-1, 1, 1, 1],
    ![-1, 1, 1, -1],
    ![-1, 1, -1, 1],
    ![-1, 1, -1, -1],
    ![-1, -1, 1, 1],
    ![-1, -1, 1, -1],
    ![-1, -1, -1, 1],
    ![-1, -1, -1, -1]]

private def sign (s : Bool) : ℤ := if s then 1 else -1

/-- The doubled unit obtained from a signed two-coordinate root by the symmetric Gram map. -/
private def rootOutput (i j : Fin 4) (s t : Bool) : Fin 4 → ℤ :=
  let v (k : Fin 4) := (if k=i then sign s else 0)+(if k=j then sign s*sign t else 0)
  ![v 0+v 1,v 0-v 1,v 2+v 3,v 2-v 3]

private theorem output_roots : ∀ k : Fin 24, ∃ i j : Fin 4, i≠j ∧
    ∃ s t : Bool, doubledOutput k = rootOutput i j s t := by decide +kernel

private theorem roots_output : ∀ i j : Fin 4, i≠j → ∀ s t : Bool,
    ∃ k : Fin 24, doubledOutput k = rootOutput i j s t := by decide +kernel

/-- Signed overlap against the actual unit represented by its doubled integer coordinates. -/
noncomputable def overlap (w : V) (u : Fin 4 → ℤ) : ℝ :=
  (∑ k, w k*(u k : ℝ))/2

private theorem pair_reading (w : V) (i j : Fin 4) (s t : Bool) :
    2*overlap w (rootOutput i j s t) =
      (sign s : ℝ)*(gramMap w i+(sign t : ℝ)*gramMap w j) := by
  fin_cases i <;> fin_cases j <;>
    simp [overlap,rootOutput,gramMap,Fin.sum_univ_succ,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem pair_abs (w : V) (i j : Fin 4) (s t : Bool) :
    2*|overlap w (rootOutput i j s t)| =
      if t then |gramMap w i+gramMap w j| else |gramMap w i-gramMap w j| := by
  have hs : |(sign s : ℝ)| = 1 := by cases s <;> norm_num [sign]
  calc
    _ = |2 * overlap w (rootOutput i j s t)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = |(sign s : ℝ)| * |gramMap w i+(sign t : ℝ)*gramMap w j| := by rw [pair_reading,abs_mul]
    _ = _ := by rw [hs,one_mul]; cases t <;> simp [sign,sub_eq_add_neg]

/-- The root margin is exactly a probability-gap bound on all 24 identity-input outputs. -/
theorem atlas_margin (w : V) (m : ℝ) : HasMargin w m ↔ ∀ k : Fin 24,
    m ≤ |K (overlap w (doubledOutput k))-K (-overlap w (doubledOutput k))| := by
  simp only [antipodal_probability]
  constructor
  · intro hw k
    obtain ⟨i,j,hij,s,t,hk⟩ := output_roots k
    rw [hk]
    have h := pair_abs w i j s t
    obtain ⟨h₁,h₂⟩ := hw i j hij
    cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at h <;> linarith
  · intro hw i j hij
    have bound (t : Bool) : 2*m ≤
        (if t then |gramMap w i+gramMap w j| else |gramMap w i-gramMap w j|) := by
      obtain ⟨k,hk⟩ := roots_output i j hij true t
      have h := hw k
      rw [hk] at h
      rw [← pair_abs w i j true t]
      linarith
    exact ⟨bound true,bound false⟩

/-- Any reading inside the open half-margin is uniquely closer to its generating sign. -/
theorem decode_inside (w : V) (m z : ℝ) (hw : HasMargin w m) (k : Fin 24)
    (hz : |z - K (overlap w (doubledOutput k))| < m / 2) :
    |z-K (overlap w (doubledOutput k))| < |z-K (-overlap w (doubledOutput k))| := by
  let d := overlap w (doubledOutput k)
  have h := (atlas_margin w m).mp hw k
  have ht := abs_sub_le (K d) z (K (-d))
  rw [abs_sub_comm (K d) z] at ht
  change m ≤ |K d-K (-d)| at h
  change |z-K d| < m/2 at hz
  change |z-K d| < |z-K (-d)|
  linarith

/-- At the optimal reference the two predictions for the second axial unit tie at the boundary. -/
theorem optimal_midpoint :
    let r := 1/Real.sqrt 28
    let d := overlap (reference r) (doubledOutput 2)
    |(1:ℝ)/2-K d|=r/2 ∧ |(1:ℝ)/2-K (-d)|=r/2 := by
  let r := 1/Real.sqrt 28
  have h : overlap (reference r) (doubledOutput 2) = r := by
    simp [overlap,reference,doubledOutput,Fin.sum_univ_succ,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail]
  change |1/2-K (overlap (reference r) (doubledOutput 2))|=r/2 ∧
    |1/2-K (-overlap (reference r) (doubledOutput 2))|=r/2
  rw [h]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h₁ : 1/2-K r = -(r/2) := by unfold K; ring
  have h₂ : 1/2-K (-r) = r/2 := by unfold K; ring
  rw [h₁,h₂,abs_neg,abs_of_nonneg (by linarith : 0 ≤ r/2)]
  exact ⟨rfl,rfl⟩

/-- The sharp uniform gap, stated directly for the signed probabilities on identity outputs. -/
theorem sharp_atlas_gap :
    let gap (w : V) (k : Fin 24) :=
      |K (overlap w (doubledOutput k))-K (-overlap w (doubledOutput k))|
    let r := 1/Real.sqrt 28
    (∀ w m, normSq w=1 → 0 ≤ m → (∀ k, m ≤ gap w k) → m ≤ r) ∧
      (normSq (reference r)=1 ∧ ∀ k, r ≤ gap (reference r) k) := by
  dsimp only
  refine ⟨fun w m hn hm ha => unit_margin_le w m hm ((atlas_margin w m).mpr ha) hn,?_,?_⟩
  · exact optimal_reference.1
  · exact (atlas_margin _ _).mp optimal_reference.2

end D5.S3.Analytic.SignedHurwitzReference
