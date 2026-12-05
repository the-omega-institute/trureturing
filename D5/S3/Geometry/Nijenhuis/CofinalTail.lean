/- GID: D5/S3/Geometry/Nijenhuis/CofinalTail
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/CofinalTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cofinal approach to zero for a scalar path with no critical point near zero. -/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Cofinal visits of a scalar path yield convergence when its derivative stays nonzero near zero. -/

open Set Filter
open scoped Topology

namespace D5.S3.Geometry.Nijenhuis.CofinalTail

/-- Cofinal visits to arbitrarily small absolute values are a witnessed tail limit
if the continuous nonzero readout has nonzero derivative in a fixed strip. -/
theorem witnessed_tail_of_cofinal {I : Set ℝ} (hI : Convex ℝ I)
    {y : ℝ → ℝ} (hy : ContinuousOn y I) (hyn : ∀ t ∈ I, y t ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hdy : ∀ t ∈ I, |y t| < δ → ∃ v ≠ (0 : ℝ), HasDerivAt y v t)
    (hvisit : ∀ ε > 0, ∀ s ∈ I, ∃ t ∈ I, s ≤ t ∧ |y t| < ε)
    (hne : I.Nonempty) :
    ∀ ε > 0, ∃ u ∈ I, ∀ t ∈ I, u ≤ t → |y t| < ε := by
  obtain ⟨s, hs⟩ := hne
  intro ε hε
  let e := min ε (min δ |y s|)
  have he : 0 < e := lt_min hε (lt_min hδ (abs_pos.mpr (hyn s hs)))
  have hes : e ≤ |y s| := (min_le_right _ _).trans (min_le_right _ _)
  have hed : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨u, hu, hsu, huy⟩ := hvisit e he s hs
  refine ⟨u, hu, ?_⟩
  intro t ht hut
  suffices h : |y t| < e by exact h.trans_le (min_le_left _ _)
  by_contra! ht'
  have hst := hsu.trans hut
  have hsub := hI.ordConnected.out hs ht
  have hcu : u ∈ Icc s t := ⟨hsu, hut⟩
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, hcu⟩
    ((hy.pow 2).mono hsub)
  have hvu : |y v| ≤ |y u| := sq_le_sq.mp (hmin hcu)
  have hve : |y v| < e := hvu.trans_lt huy
  have hvst : v ∈ Ioo s t := by
    refine ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩
    · intro h
      subst s
      exact (not_lt_of_ge hes) hve
    · intro h
      subst t
      exact (not_lt_of_ge ht') hve
  have hloc : IsLocalMin (fun t => y t ^ 2) v :=
    hmin.isLocalMin (mem_of_superset (Ioo_mem_nhds hvst.1 hvst.2) Ioo_subset_Icc_self)
  obtain ⟨d, hdn, hd⟩ := hdy v (hsub hv) (hve.trans_le hed)
  have hzero := hloc.hasDerivAt_eq_zero (hd.pow 2)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (hyn v (hsub hv))) hdn) hzero

end D5.S3.Geometry.Nijenhuis.CofinalTail
