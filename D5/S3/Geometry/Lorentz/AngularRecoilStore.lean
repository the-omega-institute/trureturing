/- GID: D5/S3/Geometry/Lorentz/AngularRecoilStore
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/AngularRecoilStore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint axial recoil and quadratic rotor energy selection. -/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.AngularRecoilStore

/-- The outgoing charge is taken from the rotor. The store pays the change in
the rotor's quadratic energy. Two paths leave the same rotor and store
exactly when their charge difference and store offset satisfy the two
selection equations. -/
theorem matching_recoil_iff (n₁ n₂ e₁ e₂ m₁ m₂ : ℤ) :
    (n₁ - m₁ = n₂ - m₂ ∧ e₁ + n₁ * n₁ - (n₁ - m₁) * (n₁ - m₁) =
      e₂ + n₂ * n₂ - (n₂ - m₂) * (n₂ - m₂)) ↔
    (n₁ - n₂ = m₁ - m₂ ∧ e₂ - e₁ = (m₁ - m₂) * (n₁ + n₂)) := by
  constructor
  · rintro ⟨hrotor, hstore⟩
    have hcharge : n₁ - n₂ = m₁ - m₂ := by omega
    have hfinalEnergy : (n₁ - m₁) * (n₁ - m₁) = (n₂ - m₂) * (n₂ - m₂) := congrArg (fun n : ℤ => n * n) hrotor
    refine ⟨hcharge, ?_⟩
    calc
      e₂ - e₁ = n₁ * n₁ - n₂ * n₂ := by omega
      _ = (n₁ - n₂) * (n₁ + n₂) := by ring
      _ = (m₁ - m₂) * (n₁ + n₂) := by rw [hcharge]
  · rintro ⟨hcharge, hstore⟩
    have hrotor : n₁ - m₁ = n₂ - m₂ := by omega
    have hfinalEnergy : (n₁ - m₁) * (n₁ - m₁) = (n₂ - m₂) * (n₂ - m₂) := congrArg (fun n : ℤ => n * n) hrotor
    have hinitialEnergy : e₂ - e₁ = n₁ * n₁ - n₂ * n₂ := by
      rw [hstore, ← hcharge]
      ring
    exact ⟨hrotor, by omega⟩

end D5.S3.Geometry.Lorentz.AngularRecoilStore
