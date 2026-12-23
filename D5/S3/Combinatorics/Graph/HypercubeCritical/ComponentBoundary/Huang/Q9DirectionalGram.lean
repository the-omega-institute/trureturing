/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9DirectionalGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Directional contractions of a Q9 lift share their primitive pairing modulo three. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9Mod3QuartetChart
import Mathlib.Data.Nat.ModEq

/-! Coordinate contraction is adjoint to insertion for the coefficient pairing.
The signed mask operators then give directional Gram and seam identities. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9DirectionalGram

open Q9IntegerBallObstruction Q9Mod3QuartetChart
open scoped BigOperators

/-- The ordinary bilinear coefficient pairing over `ZMod 3`. -/
def pair (f g : Word) : R := ∑ m : Mask, f m * g m

theorem pair_comm (f g : Word) : pair f g = pair g f := by
  unfold pair
  apply Finset.sum_congr rfl
  intro m _
  exact mul_comm _ _

@[simp] theorem pair_zero_left (f : Word) : pair 0 f = 0 := by simp [pair]
@[simp] theorem pair_zero_right (f : Word) : pair f 0 = 0 := by simp [pair]

theorem pair_sub_left (f g h : Word) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (f g h : Word) : pair f (g - h) = pair f g - pair f h := by
  simp only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def toggle (a : Fin 9) (m : Mask) : Mask :=
  if m.val.testBit a.val then eraseAxis m a else addAxis m a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem toggle_geometry (a : Fin 9) : ∀ m : Mask,
    toggle a (toggle a m) = m ∧
    (toggle a m).val.testBit a.val = !(m.val.testBit a.val) ∧
    prefixSign (toggle a m).val a.val = prefixSign m.val a.val ∧
    (m.val.testBit a.val = false → eraseAxis (toggle a m) a = m) := by
  fin_cases a <;> decide +kernel

private def toggleEquiv (a : Fin 9) : Mask ≃ Mask where
  toFun := toggle a
  invFun := toggle a
  left_inv m := (toggle_geometry a m).1
  right_inv m := (toggle_geometry a m).1

/-- Axis contraction and insertion are transposes in the actual mask basis.
The finite certificate checks only the nine axis-specific mask permutations. -/
theorem pair_I_right (a : Fin 9) (f g : Word) :
    pair f (I a g) = pair (E a f) g := by
  unfold pair
  apply Fintype.sum_equiv (toggleEquiv a)
  intro m
  change f m * ((if m.val.testBit a.val then 0 else
      (prefixSign m.val a.val : R)) * g (addAxis m a)) =
    ((if (toggle a m).val.testBit a.val then
      (prefixSign (toggle a m).val a.val : R) else 0) *
      f (eraseAxis (toggle a m) a)) * g (toggle a m)
  have h := toggle_geometry a m
  cases hm : m.val.testBit a.val with
  | true =>
    have ht : (toggle a m).val.testBit a.val = false := by
      rw [h.2.1, hm]
      rfl
    simp only [hm, ht, ite_true, Bool.false_eq_true, ite_false, zero_mul, mul_zero]
  | false =>
    have ht : (toggle a m).val.testBit a.val = true := by
      rw [h.2.1, hm]
      rfl
    simp only [hm, ht, Bool.false_eq_true, ite_false, ite_true,
      h.2.2.1, h.2.2.2 hm]
    rw [show toggle a m = addAxis m a by
      simp only [toggle, hm, Bool.false_eq_true, ite_false]]
    ac_rfl

theorem pair_I_left (a : Fin 9) (f g : Word) :
    pair (I a f) g = pair f (E a g) := by
  calc
    _ = pair g (I a f) := pair_comm _ _
    _ = pair (E a g) f := pair_I_right a g f
    _ = _ := pair_comm _ _

/-- Wedge by the all-ones vector is adjoint to the actual lower boundary. -/
theorem pair_U_left (f g : Word) : pair (U f) g = pair f (D g) := by
  calc
    _ = ∑ a : Fin 9, pair (E a f) g := by
      simp only [pair, U, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ a : Fin 9, pair f (I a g) := by simp_rw [pair_I_right]
    _ = pair f (D g) := by
      simp only [pair, D, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm

theorem pair_D_left (f g : Word) : pair (D f) g = pair f (U g) := by
  calc
    _ = pair g (D f) := pair_comm _ _
    _ = pair (U g) f := (pair_U_left g f).symm
    _ = _ := pair_comm _ _

theorem pair_U_right_eq_zero {f : Word} (hf : D f = 0) (g : Word) :
    pair f (U g) = 0 := by
  rw [← pair_D_left, hf, pair_zero_left]

theorem pair_U_left_eq_zero (f : Word) {g : Word} (hg : D g = 0) :
    pair (U f) g = 0 := by
  rw [pair_U_left, hg, pair_zero_right]

/-- The coordinate homotopy, summed from the existing `ie` identities. -/
theorem I_U (a : Fin 9) (f : Word) : I a (U f) + U (I a f) = f := by
  calc
    _ = ∑ b : Fin 9, (I a (E b f) + E b (I a f)) := by
      simp only [U, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = f := by simp_rw [ie]; simp

theorem I_U_eq_sub (a : Fin 9) (f : Word) : I a (U f) = f - U (I a f) :=
  eq_sub_iff_add_eq.mpr (I_U a f)

/-- The lower boundary anticommutes with every coordinate contraction. -/
theorem D_I (a : Fin 9) (f : Word) : D (I a f) + I a (D f) = 0 := by
  calc
    _ = ∑ b : Fin 9, (I b (I a f) + I a (I b f)) := by
      simp only [D, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib]
    _ = 0 := by simp only [ii, Finset.sum_const_zero]

theorem D_I_eq_zero (a : Fin 9) {f : Word} (hf : D f = 0) : D (I a f) = 0 := by
  simpa only [hf, map_zero, add_zero] using D_I a f

theorem D_U_eq_zero {f : Word} (hf : D f = 0) : D (U f) = 0 := by
  simpa only [hf, map_zero, add_zero] using D_U f

/-- Every directional contraction of a lift induces the same pairing on cycles.
No rank hypothesis is needed for this bilinear identity. -/
theorem directional_gram_pair {T S : Word} (hT : D T = 0) (hS : D S = 0)
    (i j : Fin 9) : pair (I i (U T)) (I j (U S)) = pair T S := by
  have hi : D (I i (U T)) = 0 := D_I_eq_zero i (D_U_eq_zero hT)
  calc
    _ = pair (I i (U T)) (S - U (I j S)) := by rw [I_U_eq_sub j S]
    _ = pair (I i (U T)) S := by
      rw [pair_sub_right, pair_U_right_eq_zero hi, sub_zero]
    _ = pair (T - U (I i T)) S := by rw [I_U_eq_sub i T]
    _ = pair T S := by
      rw [pair_sub_left, pair_U_left_eq_zero _ hS, sub_zero]

/-- All entries of the contraction Gram matrix equal the primitive's norm. -/
theorem directional_gram {T : Word} (hT : D T = 0) (i j : Fin 9) :
    pair (I i (U T)) (I j (U T)) = pair T T :=
  directional_gram_pair hT hT i j

theorem U_I_of_U_eq_zero (a : Fin 9) {L : Word} (hL : U L = 0) :
    U (I a L) = L := by
  simpa only [hL, map_zero, zero_add] using I_U a L

/-- For a lower-closed T and upper-closed L, the directional seam pairing
is independent of the axis. No rank or lower-closedness of L is assumed. -/
theorem seam_constancy {T L : Word} (hT : D T = 0) (hL : U L = 0)
    (i j : Fin 9) : pair T (I i L) = pair T (I j L) := by
  calc
    _ = pair T (I i (U (I j L))) := by rw [U_I_of_U_eq_zero j hL]
    _ = pair T (I j L - U (I i (I j L))) := by rw [I_U_eq_sub i (I j L)]
    _ = pair T (I j L) := by
      rw [pair_sub_right, pair_U_right_eq_zero hT, sub_zero]

/-- The occupied coefficient masks using the specified axis. -/
def axisSupport (a : Fin 9) (f : Word) : Finset Mask :=
  Finset.univ.filter (fun m => m.val.testBit a.val = true ∧ f m ≠ 0)

private theorem E_I_apply (a : Fin 9) (f : Word) (m : Mask) :
    E a (I a f) m = if m.val.testBit a.val then f m else 0 := by
  cases hb : m.val.testBit a.val with
  | false => simp [E_apply, evalTerm, upTerm, hb]
  | true =>
    have hz : I a (E a f) m = 0 := by simp [I_apply, evalTerm, downTerm, hb]
    have h : I a (E a f) + E a (I a f) = f := by simpa using ie a a f
    simpa only [Pi.add_apply, hz, zero_add, hb, ite_true] using congrFun h m

-- Three scalar cases, not a check of the space of words.
private theorem ternary_square (z : R) : z * z = if z = 0 then 0 else 1 := by
  fin_cases z <;> decide +kernel

theorem contraction_norm_eq_axisSupport_card (a : Fin 9) (f : Word) :
    pair (I a f) (I a f) = ((axisSupport a f).card : R) := by
  calc
    _ = pair f (E a (I a f)) := pair_I_left a f (I a f)
    _ = ∑ m : Mask, if m.val.testBit a.val = true ∧ f m ≠ 0 then (1 : R) else 0 := by
      unfold pair
      apply Finset.sum_congr rfl
      intro m _
      rw [E_I_apply]
      cases hb : m.val.testBit a.val with
      | false => simp
      | true =>
        by_cases hf : f m = 0
        · simp [hf]
        · simp [hf, ternary_square]
    _ = ∑ m ∈ axisSupport a f, (1 : R) := by rw [axisSupport, Finset.sum_filter]
    _ = ((axisSupport a f).card : R) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every axis incidence count has the primitive's norm as its residue.
If T has rank three, these are precisely the occupied quartet incidences. -/
theorem incidence_residue {T : Word} (hT : D T = 0) (a : Fin 9) :
    ((axisSupport a (U T)).card : R) = pair T T := by
  rw [← contraction_norm_eq_axisSupport_card a (U T), directional_gram hT a a]

private theorem I_ne_zero {f : Word} (a : Fin 9) (m : Mask) (h : I a f m ≠ 0) :
    m.val.testBit a.val = false ∧ f (addAxis m a) ≠ 0 := by
  cases hb : m.val.testBit a.val with
  | true => simp [I_apply, evalTerm, downTerm, hb] at h
  | false =>
    refine ⟨rfl, ?_⟩
    intro hf
    apply h
    simp [I_apply, evalTerm, downTerm, hb, hf]

-- Only the 9 x 9 axis powers are compared; no mask-pair enumeration.
private theorem axis_pow_mod_injective :
    Function.Injective (fun a : Fin 9 => 2 ^ a.val % 512) := by
  decide +kernel

private theorem addAxis_axis_injective (m : Mask) : Function.Injective (addAxis m) := by
  intro i j h
  apply axis_pow_mod_injective
  have hm : Nat.ModEq 512 (m.val + 2 ^ i.val) (m.val + 2 ^ j.val) :=
    congrArg Fin.val h
  exact Nat.ModEq.add_left_cancel' m.val hm

/-- A nonzero Gram entry supplies two occupied quartet neighbors of one
actual triple, with precisely the chosen distinct axes adjoined. -/
theorem support_exchange {T : Word} (hRank : HasRank 3 T) (hT : D T = 0)
    (hNorm : pair T T ≠ 0) (i j : Fin 9) (hij : i ≠ j) :
    ∃ m : Mask, rank m = 3 ∧
      m.val.testBit i.val = false ∧ m.val.testBit j.val = false ∧
      rank (addAxis m i) = 4 ∧ rank (addAxis m j) = 4 ∧
      addAxis m i ≠ addAxis m j ∧
      U T (addAxis m i) ≠ 0 ∧ U T (addAxis m j) ≠ 0 := by
  have hn : (∑ m : Mask, I i (U T) m * I j (U T) m) ≠ 0 := by
    change pair (I i (U T)) (I j (U T)) ≠ 0
    rw [directional_gram hT i j]
    exact hNorm
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hi : I i (U T) m ≠ 0 := by
    intro hz
    exact hm (by rw [hz, zero_mul])
  have hj : I j (U T) m ≠ 0 := by
    intro hz
    exact hm (by rw [hz, mul_zero])
  obtain ⟨hbi, hqi⟩ := I_ne_zero i m hi
  obtain ⟨hbj, hqj⟩ := I_ne_zero j m hj
  have hRI : HasRank 3 (I i (U T)) := I_hasRank i (U_hasRank hRank)
  have hRU : HasRank 4 (U T) := U_hasRank hRank
  have hr : rank m = 3 := by
    by_contra hr
    exact hi (hRI m hr)
  have hri : rank (addAxis m i) = 4 := by
    by_contra hr
    exact hqi (hRU _ hr)
  have hrj : rank (addAxis m j) = 4 := by
    by_contra hr
    exact hqj (hRU _ hr)
  exact ⟨m, hr, hbi, hbj, hri, hrj,
    fun h => hij (addAxis_axis_injective m h), hqi, hqj⟩

end Q9DirectionalGram
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
