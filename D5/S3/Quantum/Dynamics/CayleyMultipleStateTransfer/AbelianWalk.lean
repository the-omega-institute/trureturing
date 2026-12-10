/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-block Walsh calculation gives an order-three column translation. -/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The abelian Cayley walk of issue 42644

The four binary Walsh sums restrict the skew generator to two ternary shifts each.
The exponential identity for a cubic translation follows by splitting the real
exponential series into its sine and cosine series. Matrices act on columns.
-/

set_option autoImplicit false


noncomputable section

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Abelian

open scoped Matrix.Norms.Operator Nat
open NormedSpace

section Exponential

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem exp_intertwine {p x y : R} (h : p * x = y * p) :
    p * exp x = exp y * p := by
  have hp : SemiconjBy p x y := h
  refine ((exp_series_hasSum_exp' (𝕂 := ℝ) x).mul_left p).unique ?_
  convert (exp_series_hasSum_exp' (𝕂 := ℝ) y).mul_right p using 1
  funext n
  rw [mul_smul_comm, smul_mul_assoc, (hp.pow_right n).eq]

private theorem exp_rotation (p u : R) (hup : u * p = 0)
    (hu2 : u ^ 2 = -(1 - p)) (x : ℝ) :
    exp (x • u) = p + Real.cos x • (1 - p) + Real.sin x • u := by
  let e : R := 1 - p
  have hp : exp (x • u) * p = p := by
    simpa using (exp_intertwine (p := p) (x := 0) (y := x • u)
      (by rw [mul_zero, smul_mul_assoc, hup, smul_zero])).symm
  have hue : u * e = u := by simp [e, mul_sub, hup]
  have hsq : u ^ 2 * e = -e := by
    rw [show u ^ 2 * e = u ^ 2 by rw [pow_two, mul_assoc, hue]]
    exact hu2
  have heven (n : ℕ) : u ^ (2 * n) * e = (-1 : ℝ) ^ n • e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, mul_assoc, hsq, mul_neg, ih, pow_succ, mul_smul]
      simp
  have hodd (n : ℕ) : u ^ (2 * n + 1) * e = (-1 : ℝ) ^ n • u := by
    rw [pow_succ', mul_assoc, heven, mul_smul_comm, hue]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (x • u)).mul_right e
  have he : exp (x • u) * e = Real.cos x • e + Real.sin x • u := by
    refine hs.unique (HasSum.even_add_odd ?_ ?_)
    · convert (Real.hasSum_cos x).smul_const e using 1
      funext n
      simp only [smul_pow, smul_mul_assoc, heven, smul_smul]
      congr 1
      ring
    · convert (Real.hasSum_sin x).smul_const u using 1
      funext n
      simp only [smul_pow, smul_mul_assoc, hodd, smul_smul]
      congr 1
      ring
  calc
    exp (x • u) = exp (x • u) * (p + e) := by simp [e]
    _ = p + Real.cos x • e + Real.sin x • u := by rw [mul_add, hp, he, add_assoc]

/-- The skew displacement of a cubic translation exponentiates to that translation. -/
private theorem exp_cube_translation (t : R) (ht : t ^ 3 = 1) :
    exp ((2 * Real.pi / (3 * Real.sqrt 3)) • (t - t ^ 2)) = t := by
  let p : R := (1 / 3 : ℝ) • (1 + t + t ^ 2)
  let u : R := (Real.sqrt 3)⁻¹ • (t - t ^ 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  have ht4 : t ^ 4 = t := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ht, one_mul]
  have hup : u * p = 0 := by
    dsimp [u, p]
    rw [smul_mul_assoc, mul_smul_comm]
    suffices (t - t ^ 2) * (1 + t + t ^ 2) = 0 by rw [this, smul_zero, smul_zero]
    calc
      _ = t - t ^ 4 := by noncomm_ring
      _ = 0 := by rw [ht4, sub_self]
  have hu2 : u ^ 2 = -(1 - p) := by
    have hv : (t - t ^ 2) ^ 2 = t ^ 2 - 1 - 1 + t := by
      calc
        _ = t ^ 2 - t ^ 3 - t ^ 3 + t ^ 4 := by noncomm_ring
        _ = _ := by rw [ht, ht4]
    have hc : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by rw [inv_pow, h3, one_div]
    dsimp [p, u]
    rw [smul_pow, hc, hv]
    module
  have hs : (2 * Real.pi / (3 * Real.sqrt 3)) • (t - t ^ 2) = (2 * Real.pi / 3) • u := by
    dsimp [u]
    rw [smul_smul]
    congr 1
    ring
  have ha : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [hs, exp_rotation p u hup hu2, ha, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  dsimp [p, u]
  obtain hc : (Real.sqrt 3 / 2) * (Real.sqrt 3)⁻¹ = 1 / 2 := by field_simp
  rw [smul_smul, hc]
  module

end Exponential

open Matrix

abbrev H := ZMod 2 × ZMod 2
abbrev K := ZMod 3 × ZMod 3 × ZMod 3
abbrev D := H × K
abbrev M := Matrix D D ℝ

def b : K := (1, 0, 0)

def a (w : H) : K :=
  if w.1 = 0 then
    if w.2 = 0 then (0, 1, 0) else (0, 0, 1)
  else
    if w.2 = 0 then (0, 1, 1) else (0, 1, 2)

def ternary (w : H) (j : Bool) : K := if j then b - a w else a w

def dot (h w : H) : ZMod 2 := h.1 * w.1 + h.2 * w.2

def connection (i : H × H × Bool) : D :=
  (i.1, if dot i.1 i.2.1 = 0 then ternary i.2.1 i.2.2 else -ternary i.2.1 i.2.2)

def connections : Finset D := Finset.univ.image connection

private def walsh (h w : H) : ℤ := if dot h w = 0 then 1 else -1

private abbrev sign (h w : H) : ℝ := walsh h w

-- These tests distinguish the four projective directions and are invariant under sign.
private def directionIndex (p : ZMod 3 × ZMod 3) : H :=
  if p.1 = 0 then (0, 1)
  else if p.2 = 0 then (0, 0)
  else if p.2 = p.1 then (1, 0) else (1, 1)

private theorem directionIndex_neg (p : ZMod 3 × ZMod 3) :
    directionIndex (-p) = directionIndex p := by
  change (if -p.1 = 0 then _ else if -p.2 = 0 then _ else if -p.2 = -p.1 then _ else _) = _
  simp [directionIndex]

private theorem directionIndex_a (w : H) : directionIndex (a w).2 = w := by
  have one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
    apply (ZMod.val_eq_one (by decide) x).mp
    have hlt := x.val_lt
    have hne := (ZMod.val_ne_zero x).mpr hx
    omega
  by_cases h₁ : w.1 = 0 <;> by_cases h₂ : w.2 = 0 <;>
    apply Prod.ext <;>
    simp [a, directionIndex, h₁, h₂, one_of_ne_zero,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

private theorem a_first (w : H) : (a w).1 = 0 := by
  unfold a
  split <;> split <;> rfl

private theorem a_tail_ne_neg (w : H) : (a w).2 ≠ -(a w).2 := by
  unfold a
  split <;> split <;> decide

-- The binary component gives h, the projective direction gives w, and zero
-- versus nonzero in the first ternary coordinate distinguishes the two choices.
private def connectionIndex (d : D) : H × H × Bool :=
  (d.1, directionIndex d.2.2, decide (d.2.1 ≠ 0))

private theorem connectionIndex_neg (d : D) : connectionIndex (-d) = connectionIndex d := by
  rcases d with ⟨⟨h₁, h₂⟩, x, p⟩
  change ((-h₁, -h₂), directionIndex (-p), decide (-x ≠ 0)) = _
  simp [connectionIndex, directionIndex_neg]

private theorem connectionIndex_connection (i : H × H × Bool) :
    connectionIndex (connection i) = i := by
  rcases i with ⟨h, w, j⟩
  have ht : (b - a w).2 = -(a w).2 := zero_sub _
  have hf : (b - a w).1 = 1 := by
    change 1 - (a w).1 = 1
    rw [a_first, sub_zero]
  have haneg : (-(a w)).1 = 0 := by
    change -(a w).1 = _
    rw [a_first, neg_zero]
  cases j <;> by_cases hs : dot h w = 0 <;>
    simp [connection, connectionIndex, ternary, hs, a_first, ht, hf, haneg,
      directionIndex_neg, directionIndex_a]
  simp [show b.2 = 0 by rfl, show b.1 = 1 by rfl, directionIndex_a]

theorem connection_injective : Function.Injective connection :=
  (show Function.LeftInverse connectionIndex connection from connectionIndex_connection).injective

private theorem connection_no_reverse (i j : H × H × Bool) :
    -connection i ≠ connection j := by
  intro he
  have hij := congrArg connectionIndex he
  rw [connectionIndex_neg, connectionIndex_connection, connectionIndex_connection] at hij
  subst j
  rcases i with ⟨h, w, j⟩
  have ht : (b - a w).2 = -(a w).2 := zero_sub _
  have hs : (connection (h, w, j)).2.2 = (a w).2 ∨
      (connection (h, w, j)).2.2 = -(a w).2 := by
    cases j <;> by_cases hh : dot h w = 0 <;> simp [connection, ternary, hh, ht]
    simp [show b.2 = 0 by rfl]
  have he' : -(connection (h, w, j)).2.2 = (connection (h, w, j)).2.2 :=
    congrArg (fun d : D => d.2.2) he
  rcases hs with hs | hs <;> rw [hs] at he'
  · exact a_tail_ne_neg w he'.symm
  · rw [neg_neg] at he'
    exact a_tail_ne_neg w he'

theorem connections_card : connections.card = 32 := by
  rw [connections, Finset.card_image_of_injective _ connection_injective]
  decide

theorem connections_oriented : (0 : D) ∉ connections ∧
    ∀ d ∈ connections, -d ∉ connections := by
  have h (d : D) (hd : d ∈ connections) : -d ∉ connections := by
    intro hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn
    exact connection_no_reverse i j hj.symm
  exact ⟨fun hz => h 0 hz (by simpa using hz), h⟩

private def basis₂₁ : D := ((1, 0), (0, 0, 0))
private def basis₂₂ : D := ((0, 1), (0, 0, 0))
private def basis₃₁ : D := (0, (1, 0, 0))
private def basis₃₂ : D := (0, (0, 1, 0))
private def basis₃₃ : D := (0, (0, 0, 1))

private theorem coordinate_decomposition (d : D) :
    d.1.1.val • basis₂₁ + d.1.2.val • basis₂₂ + d.2.1.val • basis₃₁ +
      d.2.2.1.val • basis₃₂ + d.2.2.2.val • basis₃₃ = d := by
  revert d
  decide +kernel

/-- The connections generate the entire additive group. -/
theorem connections_generate : AddSubgroup.closure (↑connections : Set D) = ⊤ := by
  let S := AddSubgroup.closure (↑connections : Set D)
  have h (i : H × H × Bool) : connection i ∈ S :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h₃₂ : basis₃₂ ∈ S := by
    have he : connection ((0, 0), (0, 0), false) = basis₃₂ := by decide +kernel
    rw [← he]
    exact h _
  have h₃₃ : basis₃₃ ∈ S := by
    have he : connection ((0, 0), (0, 1), false) = basis₃₃ := by decide +kernel
    rw [← he]
    exact h _
  have h₃₁ : basis₃₁ ∈ S := by
    have he : connection ((0, 0), (0, 0), true) + basis₃₂ = basis₃₁ := by decide +kernel
    rw [← he]
    exact S.add_mem (h _) h₃₂
  have h₂₁ : basis₂₁ ∈ S := by
    have he : connection ((1, 0), (0, 0), false) - basis₃₂ = basis₂₁ := by decide +kernel
    rw [← he]
    exact S.sub_mem (h _) h₃₂
  have h₂₂ : basis₂₂ ∈ S := by
    have he : connection ((0, 1), (0, 0), false) - basis₃₂ = basis₂₂ := by decide +kernel
    rw [← he]
    exact S.sub_mem (h _) h₃₂
  apply top_unique
  intro d _
  rw [← coordinate_decomposition d]
  exact S.add_mem
    (S.add_mem
      (S.add_mem (S.add_mem (S.nsmul_mem h₂₁ _) (S.nsmul_mem h₂₂ _))
        (S.nsmul_mem h₃₁ _))
      (S.nsmul_mem h₃₂ _))
    (S.nsmul_mem h₃₃ _)

private theorem binary_self_neg (h : H) : -h = h := by
  revert h
  decide +kernel

private theorem ternary_exponent (k : K) : 3 • k = 0 := by
  revert k
  decide +kernel

private theorem walsh_add (g h w : H) : sign (g + h) w = sign g w * sign h w := by
  have hz : ∀ g h w : H, walsh (g + h) w = walsh g w * walsh h w := by
    decide +kernel
  exact_mod_cast hz g h w

private theorem walsh_orthogonal (v w : H) :
    ∑ h : H, sign h v * sign h w = if v = w then 4 else 0 := by
  have hz : ∀ v w : H, (∑ h : H, walsh h v * walsh h w) = if v = w then 4 else 0 := by
    decide +kernel
  have hz := hz v w
  by_cases h : v = w
  · rw [ite_eq_left h] at hz ⊢
    exact_mod_cast hz
  · rw [ite_eq_right h] at hz ⊢
    exact_mod_cast hz

private theorem walsh_total (h : H) :
    ∑ w : H, sign h w = if h = 0 then 4 else 0 := by
  have hz : ∀ h : H, (∑ w : H, walsh h w) = if h = 0 then 4 else 0 := by
    decide +kernel
  by_cases he : h = 0
  · have hz := hz h
    rw [ite_eq_left he] at hz ⊢
    exact_mod_cast hz
  · have hz := hz h
    rw [ite_eq_right he] at hz ⊢
    exact_mod_cast hz

/-- The permutation matrix sends the column basis vector at `u` to that at `u + d`. -/
def translate (d : D) : M := Matrix.of fun v u => if u + d = v then 1 else 0

@[simp] private theorem translate_zero : translate 0 = 1 := by
  ext v u
  simp [translate, Matrix.one_apply, eq_comm]

@[simp] private theorem translate_mul (d e : D) :
    translate d * translate e = translate (d + e) := by
  ext v u
  simp [translate, Matrix.mul_apply, mul_ite, add_left_comm, add_comm]

private theorem translate_commute (d e : D) : Commute (translate d) (translate e) := by
  change translate d * translate e = translate e * translate d
  simp [add_comm]

@[simp] private theorem translate_pow (d : D) (n : ℕ) : translate d ^ n = translate (n • d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, translate_mul, succ_nsmul, add_comm]

/-- Actual real skew adjacency, indexed by target vertex then source vertex. -/
def skewAdj : M := Matrix.of fun v u =>
  (if v - u ∈ connections then 1 else 0) - (if u - v ∈ connections then 1 else 0)

private theorem translate_sum_apply (s : Finset D) (v u : D) :
    (∑ d ∈ s, translate d) v u = if v - u ∈ s then 1 else 0 := by
  have hd (d : D) : u + d = v ↔ d = v - u := by
    rw [eq_sub_iff_add_eq, add_comm u]
  simp only [translate, Matrix.sum_apply, Matrix.of_apply, hd]
  rw [Finset.sum_ite_eq']

private theorem translate_neg_sum_apply (s : Finset D) (v u : D) :
    (∑ d ∈ s, translate (-d)) v u = if u - v ∈ s then 1 else 0 := by
  have hd (d : D) : u + -d = v ↔ d = u - v := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm v, eq_comm]
  simp only [translate, Matrix.sum_apply, Matrix.of_apply, hd]
  rw [Finset.sum_ite_eq']

theorem skewAdj_eq_sum :
    skewAdj = ∑ i : H × H × Bool, (translate (connection i) - translate (-connection i)) := by
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_image (f := translate) (connection_injective.injOn),
    ← Finset.sum_image (f := fun d => translate (-d)) (connection_injective.injOn)]
  ext v u
  rw [Matrix.sub_apply, translate_sum_apply, translate_neg_sum_apply]
  rfl

private def ternaryShift (k : K) : M := translate (0, k)

private def binaryShift (h : H) : M := translate (h, 0)

private def skewShift (k : K) : M := ternaryShift k - ternaryShift (-k)

private def pairSkew (w : H) : M := skewShift (a w) + skewShift (b - a w)

private def walshSum (w : H) : M := ∑ h : H, sign h w • binaryShift h

private theorem term_eq (h w : H) (j : Bool) :
    translate (connection (h, w, j)) - translate (-connection (h, w, j)) =
      sign h w • (binaryShift h * skewShift (ternary w j)) := by
  simp only [connection, binaryShift, skewShift, ternaryShift, mul_sub,
    translate_mul, Prod.mk_add_mk, add_zero, zero_add, Prod.neg_mk, binary_self_neg]
  by_cases hs : dot h w = 0 <;> simp [sign, walsh, hs, neg_sub]

private theorem skewAdj_walsh : skewAdj = ∑ w : H, walshSum w * pairSkew w := by
  let term (h w : H) (j : Bool) : M :=
    translate (connection (h, w, j)) - translate (-connection (h, w, j))
  calc
    skewAdj = ∑ h : H, ∑ w : H, ∑ j : Bool, term h w j := by
      simp only [skewAdj_eq_sum, Fintype.sum_prod_type, term]
    _ = ∑ w : H, ∑ h : H, ∑ j : Bool, term h w j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [walshSum, Finset.sum_mul, Fintype.sum_bool,
        term, term_eq, ← smul_mul_assoc, ← mul_add]
      simp [ternary, pairSkew, add_comm]

private theorem walsh_binary (v h : H) :
    walshSum v * binaryShift h = sign h v • walshSum v := by
  simp only [walshSum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
    binaryShift, translate_mul, Prod.mk_add_mk, add_zero]
  calc
    _ = ∑ g : H, sign h v • (sign (g + h) v • translate (g + h, (0 : K))) := by
      apply Finset.sum_congr rfl
      intro g _
      have hs : sign h v * sign h v = 1 := by
        by_cases hh : dot h v = 0 <;> simp [sign, walsh, hh]
      rw [walsh_add, smul_smul, mul_left_comm, hs, mul_one]
    _ = _ := Equiv.sum_comp (Equiv.addRight h)
      (fun g : H => sign h v • (sign g v • translate (g, (0 : K))))

private theorem walsh_mul (v w : H) :
    walshSum v * walshSum w = (if v = w then (4 : ℝ) else 0) • walshSum v := by
  change walshSum v * (∑ h : H, sign h w • binaryShift h) =
    (if v = w then (4 : ℝ) else 0) • walshSum v
  simp only [Finset.mul_sum, mul_smul_comm, walsh_binary, smul_smul]
  rw [← Finset.sum_smul, ← walsh_orthogonal v w]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem walsh_sum : ∑ w : H, walshSum w = (4 : ℝ) • (1 : M) := by
  simp only [walshSum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, walsh_total, ite_smul, zero_smul]
  simp [binaryShift, show translate ((0, 0) : D) = 1 from translate_zero]

private theorem walsh_pair_commute (v w : H) : Commute (walshSum v) (pairSkew w) := by
  apply Commute.sum_left
  intro h _
  apply Commute.smul_left
  apply Commute.add_right <;>
    exact (translate_commute _ _).sub_right (translate_commute _ _)

private theorem walsh_skew (v : H) :
    walshSum v * skewAdj = ((4 : ℝ) • pairSkew v) * walshSum v := by
  rw [skewAdj_walsh, Finset.mul_sum]
  simp_rw [← mul_assoc, walsh_mul, smul_mul_assoc, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [(walsh_pair_commute v v).eq]

private def tau : ℝ := Real.pi / (6 * Real.sqrt 3)

theorem transfer_time_pos : 0 < Real.pi / (6 * Real.sqrt 3) := by positivity

private theorem two_ternary (k : K) : 2 • k = -k := by
  revert k
  decide +kernel

private theorem skewShift_exp (k : K) :
    exp ((4 * tau) • skewShift k) = ternaryShift k := by
  have h3 : ternaryShift k ^ 3 = 1 := by
    rw [ternaryShift, translate_pow]
    change translate (0, 3 • k) = 1
    rw [ternary_exponent]
    exact translate_zero
  have hn : ternaryShift k ^ 2 = ternaryShift (-k) := by
    rw [ternaryShift, translate_pow]
    change translate (0, 2 • k) = translate (0, -k)
    rw [two_ternary]
  rw [skewShift, ← hn, show 4 * tau = 2 * Real.pi / (3 * Real.sqrt 3) by unfold tau; ring]
  exact exp_cube_translation _ h3

private theorem pairSkew_exp (w : H) :
    exp (tau • ((4 : ℝ) • pairSkew w)) = translate (0, b) := by
  rw [smul_smul, mul_comm tau, pairSkew, smul_add,
    Matrix.exp_add_of_commute, skewShift_exp, skewShift_exp]
  · rw [ternaryShift, ternaryShift, translate_mul]
    congr 1
    change (0, a w + (b - a w)) = ((0, b) : D)
    rw [show a w + (b - a w) = b by abel]
  · apply Commute.smul_left
    apply Commute.smul_right
    apply Commute.sub_left <;>
      exact (translate_commute _ _).sub_right (translate_commute _ _)

/-- The 108-vertex abelian skew walk is forward translation by `(0,b)` at the specified time. -/
private theorem skew_walk_exp :
    exp ((Real.pi / (6 * Real.sqrt 3)) • skewAdj) = translate (0, b) := by
  change exp (tau • skewAdj) = translate (0, b)
  have h (v : H) : walshSum v * exp (tau • skewAdj) = translate (0, b) * walshSum v := by
    rw [← pairSkew_exp v]
    apply exp_intertwine
    rw [mul_smul_comm, smul_mul_assoc, walsh_skew]
  have hs : (∑ v : H, walshSum v * exp (tau • skewAdj)) =
      ∑ v : H, translate (0, b) * walshSum v := Finset.sum_congr rfl fun v _ => h v
  rw [← Finset.sum_mul, ← Finset.mul_sum, walsh_sum, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one] at hs
  exact smul_right_injective M (by norm_num : (4 : ℝ) ≠ 0) hs

/-- Jiang–Liu–Wang's row-source adjacency for the arcs `u → u+d`. -/
def paperSkewAdj : M := Matrix.of fun u v =>
  (if v - u ∈ connections then 1 else 0) - (if u - v ∈ connections then 1 else 0)

theorem paperSkewAdj_transpose : paperSkewAdj = skewAdj.transpose := rfl

theorem translate_transpose (d : D) : (translate d).transpose = translate (-d) := by
  ext v u
  have h : v + d = u ↔ u + -d = v := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact eq_comm
  simp only [Matrix.transpose_apply, translate, Matrix.of_apply, h]

/-- The paper's row-source adjacency yields the inverse shift on column vectors. -/
theorem paper_skew_walk_exp :
    exp ((Real.pi / (6 * Real.sqrt 3)) • paperSkewAdj) = translate (0, -b) := by
  rw [paperSkewAdj_transpose, ← Matrix.transpose_smul, Matrix.exp_transpose, skew_walk_exp,
    translate_transpose]
  change translate ((-(0 : H), -b) : D) = _
  rw [neg_zero]

/-- The shift used in the transfer has order three. -/
theorem b_shift_order : addOrderOf ((0, b) : D) = 3 := by
  exact addOrderOf_eq_prime (by decide +kernel) (by decide +kernel)

end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Abelian
