/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SignMean
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform sign averages, covariance, and fourth moment lower bounds. -/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SimpleGraph.LpHullGap

open Finset
open scoped BigOperators

/-- A Boolean coordinate interpreted as a real sign. -/
def cubeSign (b : Bool) : ℝ := if b then 1 else -1

/-- The signed linear functional associated with a vertex of the cube. -/
def signDot {d : ℕ} (η : Fin d → Bool) (x : Fin d → ℝ) : ℝ :=
  ∑ i, cubeSign (η i) * x i

/-- Uniform first absolute moment over the sign cube. -/
noncomputable def signMean {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ η : Fin d → Bool, |signDot η x|) / (2 : ℝ) ^ d

/-- The central binomial expression for the mean length of a simple random walk. -/
noncomputable def signConstant (d : ℕ) : ℝ :=
  (d : ℝ) * (2 : ℝ) ^ (1 - (d : ℤ)) * (Nat.choose (d - 1) ((d - 1) / 2) : ℝ)

/-- Uniform averaging over the finite sign cube. -/
noncomputable def cubeMean {d : ℕ} (f : (Fin d → Bool) → ℝ) : ℝ :=
  (∑ η, f η) / (2 : ℝ) ^ d

@[simp] theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

@[simp] theorem cubeMean_const {d : ℕ} (a : ℝ) :
    cubeMean (fun _ : Fin d → Bool => a) = a := by
  simp [cubeMean]

theorem cubeMean_add {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    cubeMean (fun η => f η + g η) = cubeMean f + cubeMean g := by
  simp [cubeMean, sum_add_distrib, add_div]

theorem cubeMean_mul {d : ℕ} (a : ℝ) (f : (Fin d → Bool) → ℝ) :
    cubeMean (fun η => a * f η) = a * cubeMean f := by
  simp [cubeMean, ← mul_sum, mul_div_assoc]

theorem cubeMean_nonneg {d : ℕ} {f : (Fin d → Bool) → ℝ} (hf : ∀ η, 0 ≤ f η) :
    0 ≤ cubeMean f := div_nonneg (sum_nonneg fun η _ => hf η) (by positivity)

theorem cubeMean_mono {d : ℕ} {f g : (Fin d → Bool) → ℝ} (h : ∀ η, f η ≤ g η) :
    cubeMean f ≤ cubeMean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun η _ => h η) (by positivity)

private theorem cube_sum_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    (∑ η, f η) = ∑ η : Fin d → Bool, (f (Fin.cons false η) + f (Fin.cons true η)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ η : Fin d → Bool, f (Fin.cons b η)) = _
  simp only [Fintype.sum_bool, sum_add_distrib]
  rw [add_comm]

theorem cubeMean_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    cubeMean f = cubeMean (fun η => (f (Fin.cons false η) + f (Fin.cons true η)) / 2) := by
  change (∑ η, f η) / (2 : ℝ) ^ (d + 1) =
    (∑ η : Fin d → Bool, (f (Fin.cons false η) + f (Fin.cons true η)) / 2) / (2 : ℝ) ^ d
  rw [cube_sum_cons f, ← sum_div, pow_succ]
  ring

@[simp] theorem signDot_cons {d : ℕ} (b : Bool) (η : Fin d → Bool)
    (a : ℝ) (x : Fin d → ℝ) :
    signDot (Fin.cons b η) (Fin.cons a x) = cubeSign b * a + signDot η x := by
  simp [signDot, Fin.sum_univ_succ]

/-- The exact second and fourth moments of a Rademacher linear combination. -/
theorem signDot_even_moments {d : ℕ} (x : Fin d → ℝ) :
    cubeMean (fun η => signDot η x ^ 2) = ∑ i, x i ^ 2 ∧
    cubeMean (fun η => signDot η x ^ 4) =
      3 * (∑ i, x i ^ 2) ^ 2 - 2 * ∑ i, x i ^ 4 := by
  induction d with
  | zero => simp [cubeMean, signDot]
  | succ d ih =>
    obtain ⟨h2, h4⟩ := ih (Fin.tail x)
    rw [← Fin.cons_self_tail x]
    constructor
    · rw [cubeMean_cons]
      simp only [signDot_cons, cubeSign, Bool.false_eq_true, ite_false, ite_true]
      have he (z a : ℝ) : ((-1 * a + z) ^ 2 + (1 * a + z) ^ 2) / 2 = a ^ 2 + z ^ 2 := by ring
      simp_rw [he]
      rw [cubeMean_add, cubeMean_const, h2]
      simp [Fin.sum_univ_succ, Fin.tail]
    · rw [cubeMean_cons]
      simp only [signDot_cons, cubeSign, Bool.false_eq_true, ite_false, ite_true]
      have he (z a : ℝ) : ((-1 * a + z) ^ 4 + (1 * a + z) ^ 4) / 2 =
          a ^ 4 + (6 * a ^ 2) * z ^ 2 + z ^ 4 := by ring
      simp_rw [he]
      rw [cubeMean_add, cubeMean_add, cubeMean_const, cubeMean_mul, h2, h4]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring

/-- Cauchy--Schwarz in the uniform sign probability space. -/
theorem cubeMean_cauchy {d : ℕ} (r f g : (Fin d → Bool) → ℝ)
    (hf : ∀ η, 0 ≤ f η) (hg : ∀ η, 0 ≤ g η)
    (h : ∀ η, r η ^ 2 ≤ f η * g η) :
    cubeMean r ^ 2 ≤ cubeMean f * cubeMean g := by
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin d → Bool))
    (fun η _ => hf η) (fun η _ => hg η) (fun η _ => h η)
  unfold cubeMean
  calc
    ((∑ η, r η) / (2 : ℝ) ^ d) ^ 2 = (∑ η, r η) ^ 2 / ((2 : ℝ) ^ d) ^ 2 := div_pow ..
    _ ≤ ((∑ η, f η) * ∑ η, g η) / ((2 : ℝ) ^ d) ^ 2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

/-- The fourth moment is strictly below the Gaussian value by the diagonal correction. -/
theorem signDot_fourth_moment_bound {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    cubeMean (fun η => signDot η x ^ 4) ≤
      (3 - 2 / (d : ℝ)) * (∑ i, x i ^ 2) ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun i => x i ^ 2)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  simp only [← pow_mul] at hc
  rw [(signDot_even_moments x).2]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc' : (∑ i, x i ^ 2) ^ 2 / (d : ℝ) ≤ ∑ i, x i ^ 4 := by
    apply (div_le_iff₀ hd').mpr
    nlinarith [hc]
  calc
    _ ≤ 3 * (∑ i, x i ^ 2) ^ 2 - 2 * ((∑ i, x i ^ 2) ^ 2 / (d : ℝ)) := by linarith [hc']
    _ = _ := by ring

/-- The first absolute sign moment controls the Euclidean norm with the finite-dimensional
fourth-moment improvement of the constant. -/
theorem signMean_fourth_moment_lower {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) / Real.sqrt (3 - 2 / (d : ℝ)) ≤ signMean x := by
  let q : ℝ := ∑ i, x i ^ 2
  let a : ℝ := signMean x
  let b : ℝ := cubeMean (fun η => |signDot η x| ^ 3)
  let c : ℝ := 3 - 2 / (d : ℝ)
  have hq : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg _
  have ha : 0 ≤ a := cubeMean_nonneg (fun η => abs_nonneg _)
  have hb : 0 ≤ b := cubeMean_nonneg (fun η => by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := by
    have : 2 / (d : ℝ) ≤ 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < d)).mpr (by linarith)
    dsimp [c]; linarith
  have h1 : q ^ 2 ≤ a * b := by
    have := cubeMean_cauchy (fun η => signDot η x ^ 2) (fun η => |signDot η x|)
      (fun η => |signDot η x| ^ 3) (fun η => abs_nonneg _) (fun η => by positivity)
      (fun η => by
        calc
          (signDot η x ^ 2) ^ 2 = (|signDot η x| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |signDot η x| * |signDot η x| ^ 3 := by ring
          _ ≤ _ := le_rfl)
    rw [(signDot_even_moments x).1] at this
    simpa only [q, a, b, signMean, cubeMean] using this
  have h2 : b ^ 2 ≤ q * (cubeMean (fun η => signDot η x ^ 4)) := by
    have := cubeMean_cauchy (fun η => |signDot η x| ^ 3) (fun η => signDot η x ^ 2)
      (fun η => signDot η x ^ 4) (fun η => sq_nonneg _) (fun η => by positivity)
      (fun η => by
        calc
          (|signDot η x| ^ 3) ^ 2 = (|signDot η x| ^ 2) ^ 3 := by ring
          _ = signDot η x ^ 2 * signDot η x ^ 4 := by rw [sq_abs]; ring
          _ ≤ _ := le_rfl)
    simpa only [(signDot_even_moments x).1] using this
  have h4 : cubeMean (fun η => signDot η x ^ 4) ≤ c * q ^ 2 :=
    signDot_fourth_moment_bound hd x
  have hbound : q ≤ a ^ 2 * c := by
    by_cases hq0 : q = 0
    · rw [hq0]; positivity
    have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have h3 : b ^ 2 ≤ c * q ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h4 hq]
    have h5 : q ^ 4 ≤ (a * b) ^ 2 := by nlinarith [sq_nonneg (a * b - q ^ 2)]
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
    have h7 : q ^ 3 * q ≤ q ^ 3 * (a ^ 2 * c) := by nlinarith [h5, h6]
    exact (mul_le_mul_iff_right₀ (pow_pos hqpos 3)).mp h7
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hc)).mpr
  have hs : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
  have ht : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  have hp : 0 ≤ a * Real.sqrt c := mul_nonneg ha (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt q - a * Real.sqrt c)]

theorem cubeMean_sum {d : ℕ} {I : Type*} [Fintype I]
    (f : I → (Fin d → Bool) → ℝ) :
    cubeMean (fun η => ∑ i, f i η) = ∑ i, cubeMean (f i) := by
  unfold cubeMean
  rw [sum_comm, sum_div]

theorem cubeMean_equiv {d : ℕ} (e : (Fin d → Bool) ≃ (Fin d → Bool))
    (f : (Fin d → Bool) → ℝ) : cubeMean (fun η => f (e η)) = cubeMean f := by
  unfold cubeMean
  rw [e.sum_comp]

/-- The correlation matrix of uniform cube signs is the identity matrix. -/
theorem cubeSign_correlation {d : ℕ} (i j : Fin d) :
    cubeMean (fun η => cubeSign (η i) * cubeSign (η j)) = if i = j then 1 else 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · have he (η : Fin (d + 1) → Bool) :
            cubeSign (η 0) * cubeSign (η 0) = 1 := by simpa only [← sq] using cubeSign_sq (η 0)
        simp only [he, cubeMean_const, ite_true]
      · rw [cubeMean_cons]
        change cubeMean (fun η : Fin d → Bool =>
          (-1 * cubeSign (η j) + 1 * cubeSign (η j)) / 2) =
            if (0 : Fin (d + 1)) = j.succ then 1 else 0
        have he (t : ℝ) : (-1 * t + 1 * t) / 2 = 0 := by ring
        simp only [he, cubeMean_const, Ne.symm (Fin.succ_ne_zero j), ite_false]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [cubeMean_cons]
        simp only [Fin.cons_zero, Fin.cons_succ, cubeSign, Bool.false_eq_true, ite_false, ite_true]
        have he (t : ℝ) : (t * -1 + t * 1) / 2 = 0 := by ring
        simp only [he, cubeMean_const, Fin.succ_ne_zero, ite_false]
      · rw [cubeMean_cons]
        simp only [Fin.cons_succ, add_self_div_two]
        simpa only [Fin.succ_inj] using ih i j

/-- Cube averaging is invariant under a permutation of coordinates. -/
theorem signMean_permute {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    signMean (fun i => x (σ i)) = signMean x := by
  let e : (Fin d → Bool) ≃ (Fin d → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  have he (η : Fin d → Bool) :
      signDot η (fun i => x (σ i)) = signDot (e η) x := by
    unfold signDot
    rw [← Equiv.sum_comp σ (fun i => cubeSign (e η i) * x i)]
    simp [e, Equiv.arrowCongr]
  change cubeMean (fun η => |signDot η (fun i => x (σ i))|) =
    cubeMean (fun η => |signDot η x|)
  simp_rw [he]
  exact cubeMean_equiv e (fun η => |signDot η x|)

/-- Finite cyclic averaging gives the uniform-vector lower bound on the simplex. -/
theorem signMean_simplex_uniform_lower {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 1) :
    signMean (fun _ : Fin d => 1) / (d : ℝ) ≤ signMean x := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hshift (i : Fin d) : ∑ k : Fin d, x (i + k) = 1 := by
    simpa only [Equiv.coe_addLeft, hx] using Equiv.sum_comp (Equiv.addLeft i) x
  have hid (η : Fin d → Bool) :
      (∑ k : Fin d, signDot η (fun i => x (i + k))) = signDot η (fun _ => 1) := by
    calc
      _ = ∑ i : Fin d, cubeSign (η i) * ∑ k : Fin d, x (i + k) := by
        simp only [signDot, mul_sum]
        rw [sum_comm]
      _ = _ := by simp only [hshift, signDot, mul_one]
  have hpoint (η : Fin d → Bool) :
      |signDot η (fun _ => 1)| ≤ ∑ k : Fin d, |signDot η (fun i => x (i + k))| := by
    rw [← hid η]
    exact abs_sum_le_sum_abs _ _
  have havg := cubeMean_mono hpoint
  rw [cubeMean_sum] at havg
  have hperm (k : Fin d) :
      cubeMean (fun η => |signDot η (fun i => x (i + k))|) = signMean x := by
    exact signMean_permute (Equiv.addRight k) x
  simp_rw [hperm] at havg
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at havg
  apply (div_le_iff₀ hd').mpr
  exact havg.trans_eq (mul_comm _ _)

/-- The signed first moment vanishes. -/
theorem signDot_first_moment {d : ℕ} (x : Fin d → ℝ) :
    cubeMean (fun η => signDot η x) = 0 := by
  induction d with
  | zero => simp [signDot, cubeMean]
  | succ d ih =>
    rw [← Fin.cons_self_tail x, cubeMean_cons]
    simp only [signDot_cons, cubeSign, Bool.false_eq_true, ite_false, ite_true]
    have he (a z : ℝ) : ((-1 * a + z) + (1 * a + z)) / 2 = z := by ring
    simp only [he]
    exact ih (Fin.tail x)

private def cubeSubsetEquiv (d : ℕ) : (Fin d → Bool) ≃ Finset (Fin d) where
  toFun η := univ.filter fun i => η i
  invFun s i := decide (i ∈ s)
  left_inv η := by funext i; simp
  right_inv s := by ext i; simp

private theorem signDot_subset (d : ℕ) (s : Finset (Fin d)) :
    signDot ((cubeSubsetEquiv d).symm s) (fun _ => 1) = 2 * (s.card : ℝ) - d := by
  change (∑ i : Fin d, (if decide (i ∈ s) then (1 : ℝ) else -1) * 1) = _
  simp only [Bool.decide_iff, mul_one]
  have he (i : Fin d) : (if i ∈ s then (1 : ℝ) else -1) =
      2 * (if i ∈ s then 1 else 0) - 1 := by split_ifs <;> norm_num
  simp_rw [he]
  simp [sum_sub_distrib, mul_comm]

/-- The complete binomial law of the signed sum of the all-ones vector. -/
theorem signDot_ones_binomial (d : ℕ) (f : ℝ → ℝ) :
    (∑ η : Fin d → Bool, f (signDot η (fun _ => 1))) =
      ∑ k ∈ range (d + 1), (d.choose k : ℝ) * f (2 * (k : ℝ) - d) := by
  classical
  rw [← Equiv.sum_comp (cubeSubsetEquiv d).symm]
  simp_rw [signDot_subset]
  simpa only [card_univ, Fintype.card_fin, powerset_univ, nsmul_eq_mul] using
    (sum_powerset_apply_card (fun k => f (2 * (k : ℝ) - d))
      (x := (univ : Finset (Fin d))))

private theorem choose_signed_prefix (n m : ℕ) :
    (∑ k ∈ range (m + 1), ((n + 1).choose k : ℝ) * ((n + 1 : ℕ) - 2 * (k : ℝ))) =
      (n + 1 : ℕ) * (n.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hp := Nat.choose_succ_succ n m
    have hm := Nat.add_one_mul_choose_eq n m
    have hp' : ((n + 1).choose (m + 1) : ℝ) = (n.choose m : ℝ) + n.choose (m + 1) := by
      exact_mod_cast hp
    have hm' : ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) =
        ((n + 1).choose (m + 1) : ℝ) * (m + 1 : ℕ) := by exact_mod_cast hm
    push_cast
    push_cast at hm'
    nlinarith [hp', hm']

private theorem choose_abs_sum (n : ℕ) :
    (∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) *
      |2 * (k : ℝ) - (n + 1 : ℕ)|) =
      2 * (n + 1 : ℕ) * (n.choose (n / 2) : ℝ) := by
  let m := n / 2
  have hm : m + 1 ≤ n + 2 := by dsimp [m]; omega
  have hz : (∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) *
      (2 * (k : ℝ) - (n + 1 : ℕ))) = 0 := by
    rw [← signDot_ones_binomial (n + 1) (fun t => t)]
    have h := signDot_first_moment (fun _ : Fin (n + 1) => (1 : ℝ))
    change (∑ η : Fin (n + 1) → Bool, signDot η (fun _ => 1)) / (2 : ℝ) ^ (n + 1) = 0 at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have he (k : ℕ) :
      |2 * (k : ℝ) - (n + 1 : ℕ)| =
        2 * (if k < m + 1 then ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ) else 0) +
          (2 * (k : ℝ) - (n + 1 : ℕ)) := by
    split_ifs with hk
    · have hk' : 2 * k ≤ n := by dsimp [m] at hk; omega
      have hk'' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk'
      rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast
      ring
    · have hk' : n + 1 ≤ 2 * k := by dsimp [m] at hk; omega
      have hk'' : ((n + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk'
      rw [abs_of_nonneg (by linarith)]
      ring
  have hw (k : ℕ) :
      ((n + 1).choose k : ℝ) * |2 * (k : ℝ) - (n + 1 : ℕ)| =
        2 * (if k < m + 1 then ((n + 1).choose k : ℝ) *
          (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) else 0) +
          ((n + 1).choose k : ℝ) * (2 * (k : ℝ) - (n + 1 : ℕ)) := by
    rw [he]
    split_ifs <;> ring
  simp_rw [hw]
  rw [sum_add_distrib, hz, add_zero, ← mul_sum]
  have hfilter : (∑ k ∈ range (n + 2), if k < m + 1 then
      ((n + 1).choose k : ℝ) * (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) else 0) =
      ∑ k ∈ range (m + 1), ((n + 1).choose k : ℝ) *
        (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hfilter, choose_signed_prefix]
  dsimp [m]
  ring

/-- The exact central-binomial formula holds in every positive dimension. -/
theorem signMean_ones_eq_signConstant {d : ℕ} (hd : 0 < d) :
    signMean (fun _ : Fin d => 1) = signConstant d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  unfold signMean
  rw [signDot_ones_binomial (n + 1) abs, choose_abs_sum]
  unfold signConstant
  simp only [Nat.succ_sub_one]
  have hexp : (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]
  rw [pow_succ]
  field_simp

/-- The canonical lower bound for a vector whose coordinates sum to one. -/
theorem signMean_simplex_lower {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 1) :
    signConstant d / (d : ℝ) ≤ signMean x := by
  simpa only [signMean_ones_eq_signConstant hd] using signMean_simplex_uniform_lower hd x hx

/-- Adding an independent sign cannot lower the absolute mean. -/
theorem signMean_cons_lower {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    signMean x ≤ signMean (Fin.cons a x) := by
  change cubeMean (fun η => |signDot η x|) ≤ cubeMean (fun η => |signDot η (Fin.cons a x)|)
  rw [cubeMean_cons]
  apply cubeMean_mono
  intro η
  simp only [signDot_cons, cubeSign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul]
  have h := abs_add_le (-a + signDot η x) (a + signDot η x)
  rw [show (-a + signDot η x) + (a + signDot η x) = 2 * signDot η x by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- The central-binomial sign constant is nondecreasing. -/
theorem signConstant_mono : Monotone signConstant := by
  apply monotone_nat_of_le_succ
  intro d
  by_cases hd : d = 0
  · subst d
    norm_num [signConstant]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [← signMean_ones_eq_signConstant hd',
    ← signMean_ones_eq_signConstant (Nat.succ_pos d)]
  convert signMean_cons_lower (d := d) 1 (fun _ => 1) using 1
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Homogeneity of the absolute sign mean. -/
theorem signMean_mul {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    signMean (fun i => a * x i) = |a| * signMean x := by
  have he (η : Fin d → Bool) : signDot η (fun i => a * x i) = a * signDot η x := by
    simp only [signDot, mul_sum]
    congr 1
    funext i
    ring
  change cubeMean (fun η => |signDot η (fun i => a * x i)|) =
    |a| * cubeMean (fun η => |signDot η x|)
  simp_rw [he, abs_mul]
  exact cubeMean_mul _ _

/-- Changing the signs of individual coefficients preserves the absolute mean. -/
theorem signMean_cubeSign_mul {d : ℕ} (ξ : Fin d → Bool) (x : Fin d → ℝ) :
    signMean (fun i => cubeSign (ξ i) * x i) = signMean x := by
  let flip (η : Fin d → Bool) (i : Fin d) : Bool := if ξ i then η i else !(η i)
  have hflip : Function.Involutive flip := by
    intro η
    funext i
    dsimp [flip]
    cases ξ i <;> simp
  let e : (Fin d → Bool) ≃ (Fin d → Bool) := ⟨flip, flip, hflip, hflip⟩
  have he (η : Fin d → Bool) :
      signDot η (fun i => cubeSign (ξ i) * x i) = signDot (e η) x := by
    unfold signDot
    apply sum_congr rfl
    intro i _
    change cubeSign (η i) * (cubeSign (ξ i) * x i) =
      cubeSign (if ξ i then η i else !(η i)) * x i
    cases ξ i <;> cases η i <;> norm_num [cubeSign]
  change cubeMean (fun η => |signDot η (fun i => cubeSign (ξ i) * x i)|) =
    cubeMean (fun η => |signDot η x|)
  simp_rw [he]
  exact cubeMean_equiv e (fun η => |signDot η x|)

/-- The sign mean depends only on coefficient magnitudes. -/
theorem signMean_abs {d : ℕ} (x : Fin d → ℝ) :
    signMean (fun i => |x i|) = signMean x := by
  have he : (fun i => cubeSign (decide (0 ≤ x i)) * x i) = fun i => |x i| := by
    funext i
    by_cases h : 0 ≤ x i
    · simp [cubeSign, h, abs_of_nonneg h]
    · simp [cubeSign, h, abs_of_neg (lt_of_not_ge h)]
  rw [← he]
  exact signMean_cubeSign_mul _ _

/-- The covariance identity reconstructs every coordinate from signed evaluations. -/
theorem cubeMean_signDot_coordinate {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    cubeMean (fun η => cubeSign (η i) * signDot η x) = x i := by
  simp only [signDot, mul_sum]
  rw [cubeMean_sum]
  have he (j : Fin d) :
      cubeMean (fun η => cubeSign (η i) * (cubeSign (η j) * x j)) =
        x j * (if i = j then 1 else 0) := by
    simp_rw [show ∀ η : Fin d → Bool,
      cubeSign (η i) * (cubeSign (η j) * x j) =
        x j * (cubeSign (η i) * cubeSign (η j)) by intro η; ring]
    rw [cubeMean_mul, cubeSign_correlation]
  simp_rw [he]
  simp

/-- Every sign vector has absolute mean exactly equal to the central-binomial constant. -/
theorem signMean_cubeSign {d : ℕ} (hd : 0 < d) (ξ : Fin d → Bool) :
    signMean (fun i => cubeSign (ξ i)) = signConstant d := by
  simpa only [mul_one] using
    (signMean_cubeSign_mul ξ (fun _ => (1 : ℝ))).trans (signMean_ones_eq_signConstant hd)

/-- The simplex lower bound extends to all real coefficients by sign changes and homogeneity. -/
theorem signMean_l1_lower {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (signConstant d / (d : ℝ)) * (∑ i, |x i|) ≤ signMean x := by
  let s : ℝ := ∑ i, |x i|
  have hs : 0 ≤ s := sum_nonneg fun i _ => abs_nonneg _
  by_cases hs0 : s = 0
  · change (signConstant d / (d : ℝ)) * s ≤ _
    rw [hs0, mul_zero]
    exact cubeMean_nonneg (fun η => abs_nonneg _)
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hy : ∑ i, s⁻¹ * |x i| = 1 := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ hs0
  have h := signMean_simplex_lower hd (fun i => s⁻¹ * |x i|) hy
  rw [signMean_mul, abs_of_pos (inv_pos.mpr hspos), signMean_abs] at h
  change (signConstant d / (d : ℝ)) * s ≤ _
  calc
    _ = s * (signConstant d / (d : ℝ)) := mul_comm _ _
    _ ≤ s * (s⁻¹ * signMean x) := mul_le_mul_of_nonneg_left h hs
    _ = signMean x := by rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]

end SimpleGraph.LpHullGap
