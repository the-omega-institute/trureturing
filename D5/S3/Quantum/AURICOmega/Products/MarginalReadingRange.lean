/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingRange
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The values of a marginal reading of N >= 1 cells fill the interval [m, 1]. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReading

/-! The exact set of values of a marginal reading.

For at least one cell, a marginal reading `κ` reads every configuration against itself as `1`,
and its two-point Gram form bounds every value by `1`. Its least value is the least flip value
`m`, the minimum of `κ 1 (signFlip A)` over all flip sets `A`. Every value between `m` and `1`
is attained: the configuration space of pairs is connected, because the unit quaternions form a
path-connected space, and the reading is continuous, because it is a finite sum of products of
continuous single-cell readings. The intermediate value theorem therefore fills the interval
between the value `m` and the value `1`, and the set of values is the closed interval from `m`
to `1`.

The hypothesis of at least one cell is necessary. For no cells, the marginal condition is empty
and a marginal reading is any nonnegative constant `c`; its set of values is `{c}`, which differs
from the interval from `c` to `1` for every `c ≠ 1`. In that case both ends of the set of values
coincide with the constant. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading

/-- For at least one cell, the values of a marginal reading are exactly the closed interval
from its least flip value to one. -/
theorem IsMarginalReading.range_eq_Icc {N : ℕ} (hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}
    (hκ : IsMarginalReading κ) :
    (Set.range fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) => κ p.1 p.2) =
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty
        fun A : Finset (Fin N) => κ 1 (signFlip A)) 1 := by
  have hself : ∀ x : Fin N → unitary ℍ[ℝ], κ x x = 1 := by
    intro x
    have h := hκ.marginal_update ⟨0, hN⟩ x (x ⟨0, hN⟩) (x ⟨0, hN⟩)
    rw [Function.update_eq_self] at h
    rw [h, quaternionModel.kappa_self]
  have hsymm : ∀ x y : Fin N → unitary ℍ[ℝ], κ y x = κ x y := by
    intro x y
    rw [hκ.eq_sum_flip y x, hκ.eq_sum_flip x y]
    simp only [quaternionModel.kappa_symm (y _) (x _)]
  have hle : ∀ x y : Fin N → unitary ℍ[ℝ], κ x y ≤ 1 := by
    intro x y
    have h := hκ.gram 2 ![x, y] ![1, -1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hself, hself, hsymm x y] at h
    linarith
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨hκ.isLeast.2 ⟨(x, y), rfl⟩, hle x y⟩
  obtain ⟨A₀, -, hA₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun A : Finset (Fin N) => κ 1 (signFlip A)
  have hcont : Continuous fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) =>
      κ p.1 p.2 := by
    have e : (fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) => κ p.1 p.2) =
        fun p => ∑ A : Finset (Fin N), κ 1 (signFlip A) * ∏ a, if a ∈ A then
          1 - quaternionModel.kappa (p.1 a) (p.2 a) else quaternionModel.kappa (p.1 a) (p.2 a) :=
      funext fun p => hκ.eq_sum_flip p.1 p.2
    rw [e]
    refine continuous_finsetSum _ fun A _ => continuous_const.mul ?_
    refine continuous_finsetProd _ fun a _ => ?_
    have hp : Continuous fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) =>
        (p.1 a, p.2 a) := by
      fun_prop
    have hk := continuous_kappa_quaternionModel.comp hp
    split_ifs
    · exact continuous_const.sub hk
    · exact hk
  have := pathConnectedSpace_unitary
  have h := intermediate_value_univ (1, signFlip A₀) (1, 1) hcont
  rwa [← hA₀, hself] at h

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange
