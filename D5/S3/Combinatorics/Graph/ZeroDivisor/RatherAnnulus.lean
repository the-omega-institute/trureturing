/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus
   mirror-E: none(waiver:unbounded-prime-power-graph-family)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: The nonexceptional complex roots of the native graph polynomial lie in Rather’s strict annulus. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.Rather.PrimePowerGraph
import D5.S3.Combinatorics.Graph.ZeroDivisor.Rather.OuterRadius

/-!
The nonexceptional complex roots of the native graph polynomial lie in Rather’s strict annulus.
admission_basis: open-problem-resolution (#45083, Remark 3.6, annular clause)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open D5.S3.Combinatorics.Graph.ZeroDivisor
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

namespace RatherAnnulus

/-- Evaluate the independence polynomial on all vertices of the native graph. -/
noncomputable def graphEval (p q h : ℕ) [NeZero (p ^ h * q)] (x : ℂ) : ℂ := by
  classical
  letI : Fintype (Support.Vertex (ZMod (p ^ h * q))) := Fintype.ofFinite _
  exact Polynomial.eval₂ (Int.castRingHom ℂ) x
    (independencePolynomial (Support.graph (ZMod (p ^ h * q))) univ)

private theorem low_layers (h : ℕ) (hh : 3 ≤ h) :
    (range h).filter (fun j => 2 * j < h) = range (start h) := by
  ext j
  simp only [mem_filter, mem_range]
  unfold start k
  omega

private theorem high_layers (h : ℕ) (hh : 3 ≤ h) :
    (range h).filter (fun j => h ≤ 2 * j) = Ico (start h) h := by
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  unfold start k
  omega

private theorem layer_size (p h j : ℕ) :
    (p - 1) * p ^ (h - j - 1) = b p h j := by
  unfold b
  rw [show h - j - 1 = h - 1 - j by omega]

/-- Complex evaluation of the exact independence polynomial on the full vertex set. -/
private theorem graph_sparse_identity (p q h : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : 3 ≤ h) :
    letI : NeZero (p ^ h * q) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    ∀ x : ℂ, graphEval p q h x = shifted p q h (1 + x) := by
  intro x
  classical
  unfold graphEval
  have hPolynomial := @RatherCRT.independencePolynomial_primePower_mul_prime
    p q h ⟨hp⟩ ⟨hq⟩ hpq.ne (by omega)
  change Polynomial.eval₂RingHom (Int.castRingHom ℂ) x _ = _
  have hEval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x) hPolynomial
  refine Eq.trans ?_ (hEval.trans ?_)
  · -- The two modules use different Fintype instances to form the full vertex set.
    congr 2
    ext v
    simp
  have hEvalX : Polynomial.eval₂RingHom (Int.castRingHom ℂ) x
      (Polynomial.X : Polynomial ℤ) = x := by
    change Polynomial.eval₂ (Int.castRingHom ℂ) x Polynomial.X = x
    simp
  simp only [map_add, map_sum, map_pow, map_sub, map_mul, map_one, map_natCast, hEvalX]
  rw [low_layers h hh, high_layers h hh]
  unfold shifted
  rw [Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · apply sum_congr rfl
    intro j hj
    have hjLow : 2 * j < h := by
      have := mem_range.mp hj
      unfold start k at this
      omega
    rw [layer_size, min_eq_left (show j ≤ h - j by omega)]
    simp only [f, t, u, Nat.add_comm]
  · apply sum_congr rfl
    intro j hj
    have hjHigh : h ≤ 2 * j := by
      have := (mem_Ico.mp hj).1
      unfold start k at this
      omega
    have hjRange := (mem_Ico.mp hj).2
    rw [layer_size, min_eq_right (show h - j ≤ j by omega),
      show h - (h - j) = j by omega]
    simp only [l, t, u, Nat.add_comm, add_sub_cancel_left]
    ring

/-- Every root other than -1 lies in the open annulus of Remark 3.6. -/
theorem independence_roots_annulus
    (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hh : 3 ≤ h) :
    letI : NeZero (p ^ h * q) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    ∀ x : ℂ, x ≠ -1 → graphEval p q h x = 0 →
      (1 / 2 : ℝ) < ‖1 + x‖ ∧ ‖1 + x‖ < 2 := by
  intro x hx hroot
  have hshift : shifted p q h (1 + x) = 0 :=
    (graph_sparse_identity p q h hp hq hpq hh x).symm.trans hroot
  have hy : 1 + x ≠ 0 := by
    intro hz
    exact hx (eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hz))
  exact ⟨lt_of_not_ge (fun hsmall => shifted_nonzero_inner hp.two_le hpq hh hy hsmall hshift),
    lt_of_not_ge (fun hlarge => shifted_nonzero_outer hp hq hpq hh hlarge hshift)⟩

end RatherAnnulus
