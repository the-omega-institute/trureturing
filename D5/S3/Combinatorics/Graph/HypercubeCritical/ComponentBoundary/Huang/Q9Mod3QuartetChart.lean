/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Signed Q9 boundary equations in characteristic three admit a 35-coordinate quartet chart. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9IntegerBallObstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!

The coefficient conventions below are exactly those of Q9IntegerBallObstruction
and Q9IntegerBallOrbit. The affine mod-three quartet chart has 35 independent coordinates indexed by
triples of axes 2 through 8.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9Mod3QuartetChart

open Q9IntegerBallObstruction
open scoped BigOperators

abbrev R := ZMod 3
abbrev Word := Mask → R

/-- A single signed source coefficient. A zero coefficient makes its source
irrelevant. This permits small, decidable certificates for local CAR identities. -/
abbrev Term := R × Mask

def evalTerm (t : Term) (f : Word) : R := t.1 * f t.2

def composeTerm (t : Term) (s : Mask → Term) : Term :=
  (t.1 * (s t.2).1, (s t.2).2)

@[simp] theorem eval_composeTerm (t : Term) (s : Mask → Term) (f : Word) :
    evalTerm (composeTerm t s) f = t.1 * evalTerm (s t.2) f := by
  simp only [evalTerm, composeTerm, mul_assoc]

def termLinear (t : Mask → Term) : Word →ₗ[R] Word where
  toFun f m := evalTerm (t m) f
  map_add' f g := by funext m; exact mul_add _ _ _
  map_smul' c f := by
    funext m
    change (t m).1 * (c * f (t m).2) = c * ((t m).1 * f (t m).2)
    exact mul_left_comm _ _ _

def upTerm (a : Fin 9) (m : Mask) : Term :=
  (if m.val.testBit a.val then (prefixSign m.val a.val : R) else 0, eraseAxis m a)

def downTerm (a : Fin 9) (m : Mask) : Term :=
  (if m.val.testBit a.val then 0 else (prefixSign m.val a.val : R), addAxis m a)

/-- Exterior multiplication by the indicated axis, in the existing mask basis. -/
def E (a : Fin 9) : Word →ₗ[R] Word := termLinear (upTerm a)

/-- Contraction by the indicated coordinate functional. -/
def I (a : Fin 9) : Word →ₗ[R] Word := termLinear (downTerm a)

@[simp] theorem E_apply (a : Fin 9) (f : Word) (m : Mask) :
    E a f m = evalTerm (upTerm a m) f := rfl

@[simp] theorem I_apply (a : Fin 9) (f : Word) (m : Mask) :
    I a f m = evalTerm (downTerm a m) f := rfl

/-- Wedge with the sum of all nine axes. -/
def U : Word →ₗ[R] Word := ∑ a : Fin 9, E a

/-- Contraction by the functional taking value one on every axis. -/
def D : Word →ₗ[R] Word := ∑ a : Fin 9, I a

def h0 : Word →ₗ[R] Word := I 0
def v1 : Word →ₗ[R] Word := E 1

def HasRank (k : ℕ) (f : Word) : Prop := ∀ m, rank m ≠ k → f m = 0

/-- The 35 free cubic words on axes 2,...,8. -/
def Free (m : Mask) : Prop :=
  rank m = 3 ∧ m.val.testBit 0 = false ∧ m.val.testBit 1 = false

instance (m : Mask) : Decidable (Free m) := inferInstanceAs (Decidable
  (rank m = 3 ∧ m.val.testBit 0 = false ∧ m.val.testBit 1 = false))

abbrev FreeMask := {m : Mask // Free m}
abbrev Parameters := FreeMask → R

/-- Extend a free cubic word by zero to the full exterior coefficient space. -/
def seed : Parameters →ₗ[R] Word where
  toFun x m := if hm : Free m then x ⟨m, hm⟩ else 0
  map_add' x y := by funext m; dsimp; split <;> rfl
  map_smul' c x := by funext m; dsimp; split <;> simp

/-- The chart reads the actual quartet coefficients containing axis 0 and
excluding axis 1. The finite mask lemmas below certify their degree and count. -/
def chart : Word →ₗ[R] Parameters where
  toFun f t := f (addAxis t.val 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The promised homogeneous family U D v1 on free cubic words. -/
def homogeneous : Parameters →ₗ[R] Word := U.comp (D.comp (v1.comp seed))

def particular (P : Word) : Word := U (v1 P)

/-! Small, kernel-decidable certificates for signed local incidences.
These quantify over axes and masks, never over the space of all words. -/

private abbrev Cancels (s t : Term) : Prop :=
  (s.1 = 0 ∧ t.1 = 0) ∨ (s.2 = t.2 ∧ s.1 + t.1 = 0)

private abbrev EvaluatesToId (s t : Term) (m : Mask) : Prop :=
  (s.1 = 1 ∧ s.2 = m ∧ t.1 = 0) ∨ (s.1 = 0 ∧ t.1 = 1 ∧ t.2 = m)

private theorem eval_cancels {s t : Term} (h : Cancels s t) (f : Word) :
    evalTerm s f + evalTerm t f = 0 := by
  rcases h with ⟨hs, ht⟩ | ⟨hm, hc⟩
  · simp [evalTerm, hs, ht]
  · simp only [evalTerm, hm, ← add_mul, hc, zero_mul]

private theorem eval_id {s t : Term} {m : Mask} (h : EvaluatesToId s t m)
    (f : Word) : evalTerm s f + evalTerm t f = f m := by
  rcases h with ⟨hs, hm, ht⟩ | ⟨hs, ht, hm⟩ <;> simp [evalTerm, hs, ht, hm]

set_option maxRecDepth 4096 in
-- Closed signed incidence checks across the nine axes and 512 masks.
set_option maxHeartbeats 8000000 in
private theorem ee_geometry (a b : Fin 9) : ∀ m : Mask,
    Cancels (composeTerm (upTerm a m) (upTerm b))
      (composeTerm (upTerm b m) (upTerm a)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
-- Closed signed incidence checks across the nine axes and 512 masks.
set_option maxHeartbeats 8000000 in
private theorem ii_geometry (a b : Fin 9) : ∀ m : Mask,
    Cancels (composeTerm (downTerm a m) (downTerm b))
      (composeTerm (downTerm b m) (downTerm a)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 4096 in
-- Closed signed incidence checks across the nine axes and 512 masks.
set_option maxHeartbeats 8000000 in
private theorem ie_geometry (a b : Fin 9) : ∀ m : Mask,
    if a = b then
      EvaluatesToId (composeTerm (downTerm a m) (upTerm b))
        (composeTerm (upTerm b m) (downTerm a)) m
    else
      Cancels (composeTerm (downTerm a m) (upTerm b))
        (composeTerm (upTerm b m) (downTerm a)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem ee (a b : Fin 9) (f : Word) : E a (E b f) + E b (E a f) = 0 := by
  funext m
  simpa only [Pi.add_apply, Pi.zero_apply, E_apply, evalTerm, composeTerm, mul_assoc]
    using eval_cancels (ee_geometry a b m) f

theorem ii (a b : Fin 9) (f : Word) : I a (I b f) + I b (I a f) = 0 := by
  funext m
  simpa only [Pi.add_apply, Pi.zero_apply, I_apply, evalTerm, composeTerm, mul_assoc]
    using eval_cancels (ii_geometry a b m) f

theorem ie (a b : Fin 9) (f : Word) :
    I a (E b f) + E b (I a f) = if a = b then f else 0 := by
  funext m
  have hg := ie_geometry a b m
  by_cases hab : a = b
  · simp only [hab, ite_true] at hg ⊢
    simpa only [Pi.add_apply, I_apply, E_apply, evalTerm, composeTerm, mul_assoc]
      using eval_id hg f
  · simp only [hab, ite_false] at hg ⊢
    simpa only [Pi.add_apply, Pi.zero_apply, I_apply, E_apply, evalTerm,
      composeTerm, mul_assoc] using eval_cancels hg f

private theorem sum_pairs (A B : Fin 9 → Word →ₗ[R] Word) (f : Word) :
    (∑ a, A a) ((∑ b, B b) f) + (∑ b, B b) ((∑ a, A a) f) =
      ∑ a, ∑ b, (A a (B b f) + B b (A a f)) := by
  simp only [LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun b a => A a (B b f))]

private theorem add_self_zero3 : ∀ x : R, x + x = 0 → x = 0 := by decide

theorem U_U (f : Word) : U (U f) = 0 := by
  have hh : U (U f) + U (U f) = 0 := by
    calc
      _ = ∑ a, ∑ b, (E a (E b f) + E b (E a f)) := sum_pairs E E f
      _ = 0 := by simp only [ee, Finset.sum_const_zero]
  funext m
  exact add_self_zero3 _ (congrFun hh m)

theorem D_D (f : Word) : D (D f) = 0 := by
  have hh : D (D f) + D (D f) = 0 := by
    calc
      _ = ∑ a, ∑ b, (I a (I b f) + I b (I a f)) := sum_pairs I I f
      _ = 0 := by simp only [ii, Finset.sum_const_zero]
  funext m
  exact add_self_zero3 _ (congrFun hh m)

/-- Nine axes is zero in the coefficient field; this is the special Q9 step. -/
theorem D_U (f : Word) : D (U f) + U (D f) = 0 := by
  calc
    _ = ∑ a, ∑ b, (I a (E b f) + E b (I a f)) := sum_pairs I E f
    _ = ∑ a : Fin 9, ∑ b : Fin 9, (if a = b then f else 0) := by simp_rw [ie]
    _ = 0 := by
      funext m
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      change (9 : ℕ) • f m = 0
      rw [nsmul_eq_mul, show ((9 : ℕ) : R) = 0 by decide, zero_mul]

theorem h0_U (f : Word) : h0 (U f) + U (h0 f) = f := by
  calc
    _ = ∑ b : Fin 9, (I 0 (E b f) + E b (I 0 f)) := by
      simp only [h0, U, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = f := by simp_rw [ie]; simp

theorem D_h0 (f : Word) : D (h0 f) + h0 (D f) = 0 := by
  calc
    _ = ∑ a : Fin 9, (I a (I 0 f) + I 0 (I a f)) := by
      simp only [h0, D, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = 0 := by simp only [ii, Finset.sum_const_zero]

theorem D_v1 (f : Word) : D (v1 f) + v1 (D f) = f := by
  calc
    _ = ∑ a : Fin 9, (I a (E 1 f) + E 1 (I a f)) := by
      simp only [v1, D, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = f := by simp_rw [ie]; simp

theorem h0_v1 (f : Word) : h0 (v1 f) + v1 (h0 f) = 0 := by
  simpa [h0, v1] using ie 0 1 f

/-- Every jointly closed word has a primitive obtained by contracting axis 0. -/
theorem q9_normal_form {K : Word} (hU : U K = 0) (hD : D K = 0) :
    K = U (D (v1 (h0 K))) := by
  have hk : U (h0 K) = K := by simpa [hU] using h0_U K
  have hm : D (h0 K) = 0 := by simpa [hD] using D_h0 K
  have hv : D (v1 (h0 K)) = h0 K := by simpa [hm] using D_v1 (h0 K)
  rw [hv, hk]

theorem particular_boundary {P : Word} (hP : D P = 0) :
    D (particular P) = -U P ∧ U (particular P) = 0 := by
  have hv : D (v1 P) = P := by simpa [hP] using D_v1 P
  refine ⟨?_, U_U (v1 P)⟩
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [particular, hv] using D_U (v1 P))

theorem homogeneous_boundary (x : Parameters) :
    U (homogeneous x) = 0 ∧ D (homogeneous x) = 0 := by
  simp only [homogeneous, LinearMap.comp_apply]
  refine ⟨U_U _, ?_⟩
  simpa only [D_D, map_zero, add_zero] using D_U (D (v1 (seed x)))

set_option maxRecDepth 4096 in
-- Check insertion and deletion ranks on the nine-axis masks.
set_option maxHeartbeats 4000000 in
private theorem rank_geometry (a : Fin 9) : ∀ m : Mask,
    (m.val.testBit a.val = true → rank m = rank (eraseAxis m a) + 1) ∧
    (m.val.testBit a.val = false → rank (addAxis m a) = rank m + 1) := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 4096 in
-- Closed rank and coordinate checks across the finite mask space.
set_option maxHeartbeats 2000000 in
private theorem axis_geometry : ∀ m : Mask,
    (m.val.testBit 0 = false → (addAxis m 0).val.testBit 0 = true) ∧
    (m.val.testBit 1 = true → (eraseAxis m 1).val.testBit 1 = false) := by
  decide +kernel

set_option maxRecDepth 4096 in
-- Closed rank and coordinate checks across the finite mask space.
set_option maxHeartbeats 2000000 in
theorem free_chart_geometry : ∀ m : Mask, Free m →
    rank (addAxis m 0) = 4 ∧
      (addAxis m 0).val.testBit 0 = true ∧
      (addAxis m 0).val.testBit 1 = false ∧
      eraseAxis (addAxis m 0) 0 = m := by
  decide +kernel

def IsChartQuartet (m : Mask) : Prop :=
  rank m = 4 ∧ m.val.testBit 0 = true ∧ m.val.testBit 1 = false

instance (m : Mask) : Decidable (IsChartQuartet m) := inferInstanceAs (Decidable
  (rank m = 4 ∧ m.val.testBit 0 = true ∧ m.val.testBit 1 = false))

abbrev ChartQuartet := {m : Mask // IsChartQuartet m}

set_option maxRecDepth 4096 in
-- Closed rank and coordinate checks across the finite mask space.
set_option maxHeartbeats 2000000 in
theorem chart_free_geometry : ∀ m : Mask, IsChartQuartet m →
    Free (eraseAxis m 0) ∧ addAxis (eraseAxis m 0) 0 = m := by
  decide +kernel

/-- Thus the parameter labels are exactly the advertised quartet masks. -/
def chartMaskEquiv : FreeMask ≃ ChartQuartet where
  toFun t := ⟨addAxis t.val 0,
    (free_chart_geometry t.val t.property).1,
    (free_chart_geometry t.val t.property).2.1,
    (free_chart_geometry t.val t.property).2.2.1⟩
  invFun q := ⟨eraseAxis q.val 0, (chart_free_geometry q.val q.property).1⟩
  left_inv t := Subtype.ext (free_chart_geometry t.val t.property).2.2.2
  right_inv q := Subtype.ext (chart_free_geometry q.val q.property).2

set_option maxRecDepth 4096 in
-- Closed rank and coordinate checks across the finite mask space.
set_option maxHeartbeats 2000000 in
theorem freeMask_card : Fintype.card FreeMask = 35 := by decide +kernel

theorem chartQuartet_card : Fintype.card ChartQuartet = 35 := by
  rw [← Fintype.card_congr chartMaskEquiv, freeMask_card]

theorem hasRank_add {k : ℕ} {f g : Word} (hf : HasRank k f) (hg : HasRank k g) :
    HasRank k (f + g) := by
  intro m hm
  change f m + g m = 0
  rw [hf m hm, hg m hm, zero_add]

theorem hasRank_sub {k : ℕ} {f g : Word} (hf : HasRank k f) (hg : HasRank k g) :
    HasRank k (f - g) := by
  intro m hm
  change f m - g m = 0
  rw [hf m hm, hg m hm, sub_self]

theorem E_hasRank (a : Fin 9) {k : ℕ} {f : Word} (hf : HasRank k f) :
    HasRank (k + 1) (E a f) := by
  intro m hm
  cases hb : m.val.testBit a.val with
  | false => simp [E_apply, evalTerm, upTerm, hb]
  | true =>
    have he := (rank_geometry a m).1 hb
    have hn : rank (eraseAxis m a) ≠ k := by omega
    simp [E_apply, evalTerm, upTerm, hb, hf _ hn]

theorem I_hasRank (a : Fin 9) {k : ℕ} {f : Word} (hf : HasRank (k + 1) f) :
    HasRank k (I a f) := by
  intro m hm
  cases hb : m.val.testBit a.val with
  | true => simp [I_apply, evalTerm, downTerm, hb]
  | false =>
    have he := (rank_geometry a m).2 hb
    have hn : rank (addAxis m a) ≠ k + 1 := by omega
    simp [I_apply, evalTerm, downTerm, hb, hf _ hn]

theorem U_hasRank {k : ℕ} {f : Word} (hf : HasRank k f) :
    HasRank (k + 1) (U f) := by
  intro m hm
  change ((∑ a : Fin 9, E a) f) m = 0
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => E_hasRank a hf m hm)

theorem D_hasRank {k : ℕ} {f : Word} (hf : HasRank (k + 1) f) :
    HasRank k (D f) := by
  intro m hm
  change ((∑ a : Fin 9, I a) f) m = 0
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => I_hasRank a hf m hm)

theorem seed_hasRank (x : Parameters) : HasRank 3 (seed x) := by
  intro m hm
  simp [seed, Free, hm]

theorem homogeneous_hasRank (x : Parameters) : HasRank 4 (homogeneous x) :=
  U_hasRank (D_hasRank (E_hasRank 1 (seed_hasRank x)))

theorem particular_hasRank {P : Word} (hP : HasRank 2 P) :
    HasRank 4 (particular P) := U_hasRank (E_hasRank 1 hP)

theorem h0_apply_absent (f : Word) (m : Mask) (hm : m.val.testBit 0 = false) :
    h0 f m = f (addAxis m 0) := by
  simp [h0, I_apply, evalTerm, downTerm, hm, prefixSign]

theorem h0_apply_occupied (f : Word) (m : Mask) (hm : m.val.testBit 0 = true) :
    h0 f m = 0 := by
  simp [h0, I_apply, evalTerm, downTerm, hm]

theorem v1_apply_absent (f : Word) (m : Mask) (hm : m.val.testBit 1 = false) :
    v1 f m = 0 := by
  simp [v1, E_apply, evalTerm, upTerm, hm]

theorem chart_eq_h0 (f : Word) (t : FreeMask) : chart f t = h0 f t.val :=
  (h0_apply_absent f t.val t.property.2.1).symm

theorem h0_seed (x : Parameters) : h0 (seed x) = 0 := by
  funext m
  cases hb : m.val.testBit 0 with
  | true => exact h0_apply_occupied _ _ hb
  | false =>
    rw [h0_apply_absent _ _ hb]
    have hn : ¬ Free (addAxis m 0) := by
      intro h
      have hh := (axis_geometry m).1 hb
      rw [h.2.1] at hh
      contradiction
    simp [seed, hn]

theorem h0_homogeneous (x : Parameters) :
    h0 (homogeneous x) = D (v1 (seed x)) := by
  have hv : h0 (v1 (seed x)) = 0 := by
    simpa [h0_seed x] using h0_v1 (seed x)
  have hm : h0 (D (v1 (seed x))) = 0 := by
    simpa [hv] using D_h0 (v1 (seed x))
  simpa only [homogeneous, LinearMap.comp_apply, hm, map_zero, add_zero]
    using h0_U (D (v1 (seed x)))

/-- Each homogeneous generator has its prescribed actual quartet coefficients.
This is the independence half of the chart, with no rank computation hidden. -/
theorem chart_homogeneous (x : Parameters) : chart (homogeneous x) = x := by
  funext t
  rw [chart_eq_h0, h0_homogeneous]
  have hv := congrFun (D_v1 (seed x)) t.val
  have hz := v1_apply_absent (D (seed x)) t.val t.property.2.2
  have hm : D (v1 (seed x)) t.val = seed x t.val := by
    simpa only [Pi.add_apply, hz, add_zero] using hv
  rw [hm]
  simp [seed, t.property]

/-- Keep precisely the 35 unmarked cubic coefficients. -/
def cut (f : Word) (m : Mask) : R := if Free m then f m else 0

theorem seed_chart (f : Word) : seed (chart f) = cut (h0 f) := by
  funext m
  by_cases hm : Free m
  · simp [seed, chart, cut, hm, h0_apply_absent f m hm.2.1]
  · simp [seed, cut, hm]

private theorem cut_h0_eq {K : Word} (hK : HasRank 4 K) (m : Mask)
    (hm1 : m.val.testBit 1 = false) : cut (h0 K) m = h0 K m := by
  by_cases hf : Free m
  · simp [cut, hf]
  · have hz : h0 K m = 0 := by
      by_cases hr : rank m = 3
      · have hb : m.val.testBit 0 = true := by
          cases hb : m.val.testBit 0 with
          | true => rfl
          | false => exact False.elim (hf ⟨hr, hb, hm1⟩)
        exact h0_apply_occupied K m hb
      · exact I_hasRank 0 hK m hr
    simp [cut, hf, hz]

theorem v1_cut_h0 {K : Word} (hK : HasRank 4 K) :
    v1 (cut (h0 K)) = v1 (h0 K) := by
  funext m
  cases hb : m.val.testBit 1 with
  | false => simp [v1, E_apply, evalTerm, upTerm, hb]
  | true =>
    change evalTerm (upTerm 1 m) (cut (h0 K)) = evalTerm (upTerm 1 m) (h0 K)
    simp only [evalTerm, upTerm, hb, ite_true]
    rw [cut_h0_eq hK _ ((axis_geometry m).2 hb)]

/-- Surjectivity: no additional homogeneous quartet solutions exist. -/
theorem homogeneous_chart {K : Word} (hK : HasRank 4 K)
    (hU : U K = 0) (hD : D K = 0) : homogeneous (chart K) = K := by
  change U (D (v1 (seed (chart K)))) = K
  rw [seed_chart, v1_cut_h0 hK]
  exact (q9_normal_form hU hD).symm

theorem homogeneous_injective : Function.Injective homogeneous := by
  intro x y h
  have hc := congrArg chart h
  simpa only [chart_homogeneous] using hc


/-- A cycle on pairs fixes an affine origin. Every rank-four solution has
exactly one free cubic word, whose coefficients are read directly from L. -/
theorem affineChart {P L : Word} (hp : HasRank 2 P) (hdp : D P = 0)
    (hl : HasRank 4 L) :
    (D L = -U P ∧ U L = 0) ↔
      L = particular P + homogeneous (chart (L - particular P)) := by
  have hpart := particular_boundary hdp
  constructor
  · rintro ⟨hD, hU⟩
    have hRank : HasRank 4 (L - particular P) := by
      intro mask hmask
      simp [hl mask hmask, particular_hasRank hp mask hmask]
    have hDU : U (L - particular P) = 0 := by simp [hU, hpart.2]
    have hDD : D (L - particular P) = 0 := by simp [hD, hpart.1]
    rw [homogeneous_chart hRank hDU hDD]
    abel
  · intro heq
    have hhom := homogeneous_boundary (chart (L - particular P))
    constructor
    · calc
        D L = D (particular P + homogeneous (chart (L - particular P))) := congrArg D heq
        _ = -U P := by simp only [map_add, hpart.1, hhom.2, add_zero]
    · calc
        U L = U (particular P + homogeneous (chart (L - particular P))) := congrArg U heq
        _ = 0 := by simp only [map_add, hpart.2, hhom.1, add_zero]


private theorem U_v1 (f : Word) : U (v1 f) + v1 (U f) = 0 := by
  calc
    _ = ∑ a : Fin 9, (E a (E 1 f) + E 1 (E a f)) := by
      simp only [v1, U, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = 0 := by simp only [ee, Finset.sum_const_zero]

/-- The particular solution is supported on masks containing axis 1. -/
theorem chart_particular (P : Word) : chart (particular P) = 0 := by
  funext t
  change U (v1 P) (addAxis t.val 0) = 0
  have hh := congrFun (U_v1 P) (addAxis t.val 0)
  have hz := v1_apply_absent (U P) (addAxis t.val 0)
    (free_chart_geometry t.val t.property).2.2.1
  simpa only [Pi.add_apply, Pi.zero_apply, hz, add_zero] using hh

/-- In the affine chart the parameters are the actual marked quartet entries. -/
theorem quartet_chart_iff {P L : Word} (hp : HasRank 2 P) (hdp : D P = 0)
    (hl : HasRank 4 L) :
    (D L = -U P ∧ U L = 0) ↔ L = particular P + homogeneous (chart L) := by
  simpa only [map_sub, chart_particular, sub_zero] using affineChart hp hdp hl

end Q9Mod3QuartetChart
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
