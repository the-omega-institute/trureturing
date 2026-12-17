/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean step sets for the parity blocks of a graph with sparse Fourier support. -/

module

public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! On each parity the Boolean cross block can use one of the two kernels. -/

@[expose] public section

open Finset

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

/-- Parity of a half-index when the half-order is even. -/
def indexParity (r : ℕ) : ZMod (2 ^ (r + 1)) →+* ZMod 2 :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left _ _) _

private theorem sum_difference_coordinates {r : ℕ} (d s : ZMod (2 ^ (r + 1))) :
    (∃ u v, u - v = d ∧ u + v = s) ↔ indexParity r d = indexParity r s := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  constructor
  · rintro ⟨u, v, rfl, rfl⟩
    rw [map_sub, map_add, sub_eq_add_neg, hneg]
  · intro h
    have hzero : indexParity r (d + s) = 0 := by
      rw [map_add, h]
      exact neg_eq_iff_add_eq_zero.mp (hneg _)
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (d + s)
    have hadvd : 2 ∣ a := (ZMod.natCast_eq_zero_iff a 2).mp (by
      rwa [← map_natCast (indexParity r), ha])
    obtain ⟨b, hb⟩ := hadvd
    refine ⟨(b : ZMod (2 ^ (r + 1))), b - d, by ring, ?_⟩
    have hmul : (2 : ZMod (2 ^ (r + 1))) * b = d + s := by
      rw [← ha, hb, Nat.cast_mul, Nat.cast_two]
    linear_combination hmul

private theorem boolean_rectangle {a b c d : ℝ} (hab : a ≠ b)
    (hac : a + c = 0 ∨ a + c = 1) (hbc : b + c = 0 ∨ b + c = 1)
    (had : a + d = 0 ∨ a + d = 1) (hbd : b + d = 0 ∨ b + d = 1) : c = d := by
  rcases lt_or_gt_of_ne hab with hab | hab <;>
    rcases hac with hac | hac <;> rcases hbc with hbc | hbc <;>
    rcases had with had | had <;> rcases hbd with hbd | hbd <;> linarith

/-- The rational zero-one indicator of a finite step set. -/
def stepIndicator {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι) : ℚ :=
  if x ∈ S then 1 else 0

private theorem bool_eq_stepIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℚ) [DecidablePred fun x ↦ f x = 1] (x : ι) (h : f x = 0 ∨ f x = 1) :
    f x = stepIndicator (univ.filter (fun t ↦ f t = 1)) x := by
  rcases h with h | h <;> simp [stepIndicator, h]

private theorem bool_cross_steps {r : ℕ}
    (C : ZMod (2 ^ (r + 1)) → ZMod (2 ^ (r + 1)) → ℚ)
    (hC : ∀ u v, C u v = 0 ∨ C u v = 1)
    (f g : ZMod (2 ^ (r + 1)) → ℝ)
    (hfg : ∀ u v, (C u v : ℝ) = f (u - v) + g (u + v)) :
    ∃ X Y : Finset (ZMod (2 ^ (r + 1))),
      (∀ x ∈ X, ∀ y ∈ Y, indexParity r x ≠ indexParity r y) ∧
      ∀ u v, C u v = stepIndicator X (u - v) + stepIndicator Y (u + v) := by
  classical
  let π := indexParity r
  let anchor (p : ZMod 2) : ZMod (2 ^ (r + 1)) := p.val
  have hanchor (p : ZMod 2) : π (anchor p) = p := by
    simp only [π, anchor, map_natCast, ZMod.natCast_zmod_val]
  have hbool (d s : ZMod (2 ^ (r + 1))) (h : π d = π s) :
      f d + g s = 0 ∨ f d + g s = 1 := by
    obtain ⟨u, v, hu, hv⟩ := (sum_difference_coordinates d s).mpr h
    rw [← hu, ← hv, ← hfg u v]
    rcases hC u v with h | h <;> simp [h]
  let varies (p : ZMod 2) := ∃ d d', π d = p ∧ π d' = p ∧ f d ≠ f d'
  let X := univ.filter (fun d ↦ varies (π d) ∧ f d + g (anchor (π d)) = 1)
  let Y := univ.filter (fun s ↦ ¬varies (π s) ∧ f (anchor (π s)) + g s = 1)
  refine ⟨X, Y, ?_, ?_⟩
  · intro x hx y hy h
    exact (mem_filter.mp hy).2.1 (h ▸ (mem_filter.mp hx).2.1)
  · intro u v
    let d := u - v
    let s := u + v
    have hpar : π d = π s := (sum_difference_coordinates d s).1 ⟨u, v, rfl, rfl⟩
    have hval := hfg u v
    change (C u v : ℝ) = f d + g s at hval
    change C u v = stepIndicator X d + stepIndicator Y s
    by_cases hv : varies (π d)
    · have hg : g s = g (anchor (π d)) := by
        obtain ⟨a, b, ha, hb, hne⟩ := hv
        exact boolean_rectangle hne (hbool a s (ha.trans hpar)) (hbool b s (hb.trans hpar))
          (hbool a _ (ha.trans (hanchor _).symm)) (hbool b _ (hb.trans (hanchor _).symm))
      have hv' : varies (π s) := hpar ▸ hv
      have hfx : f d + g (anchor (π d)) = (C u v : ℝ) := by rw [← hg, ← hval]
      rcases hC u v with hc | hc <;> simp [stepIndicator, X, Y, hv, hv', hfx, hc]
    · have hf : f d = f (anchor (π s)) := by
        by_contra! hne
        exact hv ⟨d, anchor (π s), rfl, (hanchor _).trans hpar.symm, hne⟩
      have hv' : ¬varies (π s) := hpar ▸ hv
      have hfy : f (anchor (π s)) + g s = (C u v : ℝ) := by rw [← hf, ← hval]
      rcases hC u v with hc | hc <;> simp [stepIndicator, X, Y, hv, hv', hfy, hc]

/-- The two symmetric same-parity step sets exclude zero. The cross block
uses only one of its difference and sum step sets on each parity. -/
structure ParityStepSets (r : ℕ) (A : Matrix (ZMod (2 ^ (r + 2))) (ZMod (2 ^ (r + 2))) ℚ) where
  U : Finset (ZMod (2 ^ (r + 1)))
  V : Finset (ZMod (2 ^ (r + 1)))
  X : Finset (ZMod (2 ^ (r + 1)))
  Y : Finset (ZMod (2 ^ (r + 1)))
  zero_not_mem_U : 0 ∉ U
  zero_not_mem_V : 0 ∉ V
  neg_mem_U : ∀ t, -t ∈ U ↔ t ∈ U
  neg_mem_V : ∀ t, -t ∈ V ↔ t ∈ V
  cross_parity : ∀ x ∈ X, ∀ y ∈ Y, indexParity r x ≠ indexParity r y
  even_even : ∀ u v, A (evenVertex (r + 1) u) (evenVertex (r + 1) v) =
    stepIndicator U (u - v)
  odd_odd : ∀ u v, A (evenVertex (r + 1) u + 1) (evenVertex (r + 1) v + 1) =
    stepIndicator V (u - v)
  even_odd : ∀ u v, A (evenVertex (r + 1) u) (evenVertex (r + 1) v + 1) =
    stepIndicator X (u - v) + stepIndicator Y (u + v)
  odd_even : ∀ u v, A (evenVertex (r + 1) u + 1) (evenVertex (r + 1) v) =
    stepIndicator X (v - u) + stepIndicator Y (v + u)

/-- A nonzero Boolean symmetric matrix with zero diagonal and sparse Fourier
columns has the parity step sets in the power-of-two classification. -/
theorem exists_parity_step_sets {r : ℕ}
    (A : Matrix (ZMod (2 ^ (r + 2))) (ZMod (2 ^ (r + 2))) ℚ)
    (hA : A.IsSymm) (hdiag : ∀ x, A x x = 0) (hBool : ∀ x y, A x y = 0 ∨ A x y = 1)
    (h00 : fourierMatrix A 0 0 ≠ 0) (hs : SparseColumns (fourierMatrix A)) :
    Nonempty (ParityStepSets r A) := by
  classical
  let E := evenVertex (r + 1)
  have hsym (x y) : A x y = A y x := (congrFun (congrFun hA x) y).symm
  obtain ⟨hSame, X, Y, hCross⟩ := fourier_parity_blocks A hA hdiag h00 hs
  have hsteps (e : ZMod (2 ^ (r + 2))) :
      ∃ U : Finset (ZMod (2 ^ (r + 1))), 0 ∉ U ∧ (∀ t, -t ∈ U ↔ t ∈ U) ∧
        ∀ u v, A (E u + e) (E v + e) = stepIndicator U (u - v) := by
    obtain ⟨F, hF⟩ := hSame e
    change ∀ u v, (A (E u + e) (E v + e) : ℂ) = F (u - v) at hF
    let f (t : ZMod (2 ^ (r + 1))) := A (E t + e) (E 0 + e)
    have hF' (t) : (f t : ℂ) = F t := by simpa only [sub_zero] using hF t 0
    have heq (u v) : A (E u + e) (E v + e) = f (u - v) := by
      exact_mod_cast (hF u v).trans (hF' (u - v)).symm
    let U := univ.filter (fun t ↦ f t = 1)
    refine ⟨U, ?_, ?_, fun u v ↦ (heq u v).trans
      (bool_eq_stepIndicator f _ (hBool _ _))⟩
    · simp [U, f, hdiag]
    · intro t
      simp only [U, mem_filter, mem_univ, true_and]
      have h := heq 0 t
      rw [zero_sub, hsym (E 0 + e) (E t + e)] at h
      rw [← h]
  obtain ⟨U, hU0, hUne, hU⟩ := hsteps 0
  obtain ⟨V, hV0, hVne, hV⟩ := hsteps 1
  let C (u v : ZMod (2 ^ (r + 1))) := A (E u) (E v + 1)
  have hreal (u v) : (C u v : ℝ) = (X (u - v)).re + (Y (u + v)).re := by
    simpa only [C, Complex.ratCast_re, Complex.add_re] using
      congrArg Complex.re (hCross u v)
  obtain ⟨X', Y', hpar, hXY⟩ := bool_cross_steps C (fun _ _ ↦ hBool _ _) (fun t ↦ (X t).re) (fun t ↦ (Y t).re) hreal
  exact ⟨⟨U, V, X', Y', hU0, hV0, hUne, hVne, hpar,
    by simpa only [add_zero] using hU, hV, hXY,
    fun u v ↦ (hsym _ _).trans (hXY v u)⟩⟩

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
