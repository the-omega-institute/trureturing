/- GID: D5/S3/Geometry/FiniteGeometry/ProjectiveDirectionFibers
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/ProjectiveDirectionFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The vector action and the exact fibers of finite field projective directions. -/

module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace ProjectiveDirectionFibers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem move_vector {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e v = w := by
  let a := LinearEquiv.toSpanNonzeroSingleton K V v hv
  let b := LinearEquiv.toSpanNonzeroSingleton K V w hw
  letI : FiniteDimensional K (K ∙ v) := FiniteDimensional.span_of_finite K (Set.finite_singleton v)
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  exact ⟨e, by simpa [a, b] using (he (a 1)).symm⟩

private noncomputable def fiberEquiv (p : ℙ K V) :
    Kˣ ≃ {v : {v : V // v ≠ 0} // Projectivization.mk K v.val v.property = p} :=
  Equiv.ofBijective (fun a => ⟨⟨a • p.rep, (smul_ne_zero_iff_ne a).2 p.rep_nonzero⟩, by
      rw [← Projectivization.mk_rep p]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨a, rfl⟩⟩) (by
    constructor
    · intro a b equality
      apply Units.ext
      exact smul_left_injective K p.rep_nonzero (congrArg (fun z => z.val.val) equality)
    · rintro ⟨⟨v, hv⟩, h⟩
      have h' : Projectivization.mk K v hv = Projectivization.mk K p.rep p.rep_nonzero :=
        h.trans p.mk_rep.symm
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h'
      exact ⟨a, Subtype.ext (Subtype.ext ha)⟩)

/-- Over a field of order four, the three-coordinate space has 21 directions with three
nonzero vectors in each. The general linear group acts transitively on nonzero vectors and
on directions, and has order 181440. -/
theorem rank_three_quaternary [Fintype K] (hk : Fintype.card K = 4) :
    Nat.card (Fin 3 → K) = 64 ∧
    Nat.card (ℙ K (Fin 3 → K)) = 21 ∧
    (∀ p : ℙ K (Fin 3 → K),
      Nat.card {v : {v : Fin 3 → K // v ≠ 0} //
        Projectivization.mk K v.val v.property = p} = 3) ∧
    (∀ {v w : Fin 3 → K}, v ≠ 0 → w ≠ 0 → ∃ e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K), e v = w) ∧
    (∀ p q : ℙ K (Fin 3 → K),
      ∃ g : LinearMap.GeneralLinearGroup K (Fin 3 → K), g • p = q) ∧
    Nat.card (Matrix.GL (Fin 3) K) = 181440 := by
  have hk' : Nat.card K = 4 := Nat.card_eq_fintype_card.trans hk
  have vectors : Nat.card (Fin 3 → K) = 64 := by simp [Nat.card_fun, hk']
  refine ⟨vectors, ?_, ?_, fun _ _ => move_vector, ?_, ?_⟩
  · simp [Projectivization.card'' K (Fin 3 → K), vectors, hk']
  · intro p
    rw [← Nat.card_congr (fiberEquiv p), Nat.card_units, hk']
  · intro p q
    obtain ⟨e, he⟩ := move_vector (K := K) p.rep_nonzero q.rep_nonzero
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, ?_⟩
    rw [← p.mk_rep, ← q.mk_rep, Projectivization.smul_mk]
    simp [he]
  · rw [Matrix.card_GL_field, hk]
    decide

end ProjectiveDirectionFibers
