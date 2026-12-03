/- GID: D5/S3/Zeros/Hecke/IndexTwoInduction
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/IndexTwoInduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual index-two induction retains its full coset square polynomial. -/

module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Tactic.FinCases

public section

namespace D5.S3.Zeros.Hecke.IndexTwoInduction

noncomputable section

open scoped Classical

variable {k G : Type*} [Group G] {H : Subgroup G}

section Coind

variable [CommSemiring k]

/-- The scalar action on the coefficient semiring associated with a unit-valued character. -/
def scalarCharacter (χ : H →* kˣ) : Representation k H k where
  toFun h := (χ h : k) • LinearMap.id
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_smul, mul_comm]

private theorem other_mem (hH : H.index = 2) {c g : G} (hc : c ∉ H) (hg : g ∉ H) :
    g * c⁻¹ ∈ H := by
  rw [H.mul_mem_iff_of_index_two hH]
  simpa using (iff_of_false hg (by simpa using hc))

private def extend (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* kˣ) (v : Fin 2 → k) : G → k := fun g =>
  if hg : g ∈ H then (χ ⟨g, hg⟩ : k) * v 0
  else (χ ⟨g * c⁻¹, other_mem hH hc hg⟩ : k) * v 1

private theorem extend_covariant (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* kˣ) (v : Fin 2 → k) (h : H) (g : G) :
    extend hH c hc χ v (h * g) = (χ h : k) * extend hH c hc χ v g := by
  classical
  by_cases hg : g ∈ H
  · have hhg : (h : G) * g ∈ H := H.mul_mem h.property hg
    have he : (⟨(h : G) * g, hhg⟩ : H) = h * ⟨g, hg⟩ := rfl
    simp only [extend, dif_pos hg, dif_pos hhg]
    rw [he, map_mul, Units.val_mul, mul_assoc]
  · have hhg : (h : G) * g ∉ H := by
      simpa only [H.mul_mem_cancel_left h.property] using hg
    have he : (⟨(h : G) * g * c⁻¹, other_mem hH hc hhg⟩ : H) =
        h * ⟨g * c⁻¹, other_mem hH hc hg⟩ := Subtype.ext (mul_assoc _ _ _)
    simp only [extend, dif_neg hg, dif_neg hhg]
    rw [he, map_mul, Units.val_mul, mul_assoc]

/-- Evaluation at the two right-coset representatives reconstructs every coinduced vector. -/
def coindCoordinates (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* kˣ) :
    Representation.coindV H.subtype (scalarCharacter χ) ≃ₗ[k] (Fin 2 → k) where
  toFun f := ![f.1 1, f.1 c]
  invFun v := ⟨extend hH c hc χ v, by
    intro h g
    exact extend_covariant hH c hc χ v h g⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    by_cases hg : g ∈ H
    · have hf := f.property ⟨g, hg⟩ 1
      simpa [extend, hg, scalarCharacter] using hf.symm
    · have hf := f.property ⟨g * c⁻¹, other_mem hH hc hg⟩ c
      simpa [extend, hg, scalarCharacter] using hf.symm
  right_inv v := by
    funext i
    fin_cases i <;> simp [extend, hc]
    all_goals change (χ 1 : k) * _ = _
    all_goals simp
  map_add' f g := by ext i; fin_cases i <;> rfl
  map_smul' a f := by ext i; fin_cases i <;> rfl

private theorem coind_coordinates_action (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* kˣ) (f : Representation.coindV H.subtype (scalarCharacter χ)) :
    coindCoordinates hH c hc χ ((Representation.coind H.subtype (scalarCharacter χ)) c f) =
      (!![0, 1; (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k), 0]).mulVec
        (coindCoordinates hH c hc χ f) := by
  have hf := f.property ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ 1
  funext i
  fin_cases i
  · simp [coindCoordinates, Representation.coind, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change f.1 (1 * c) = f.1 c
    simp
  · change f.1 (c * c) =
      (!![0, 1; (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k), 0]).mulVec
        ![f.1 1, f.1 c] 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, scalarCharacter, pow_two] using hf

end Coind

section Induced

variable [CommRing k]

/-- Actual induction has two-coset coordinates, using the canonical induction/coinduction map. -/
def inducedCoordinates (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* kˣ) :
    Representation.IndV H.subtype (scalarCharacter χ) ≃ₗ[k] (Fin 2 → k) := by
  classical
  letI : H.FiniteIndex := H.finiteIndex_iff.mpr (by omega)
  exact (Representation.equivOfIso (Rep.indCoindIso (Rep.of (scalarCharacter χ)))).toLinearEquiv.trans
    (coindCoordinates hH c hc χ)

private theorem induced_coordinates_action (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* kˣ) (v : Representation.IndV H.subtype (scalarCharacter χ)) :
    inducedCoordinates hH c hc χ ((Representation.ind H.subtype (scalarCharacter χ)) c v) =
      (!![0, 1; (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k), 0]).mulVec
        (inducedCoordinates hH c hc χ v) := by
  classical
  letI : H.FiniteIndex := H.finiteIndex_iff.mpr (by omega)
  let e := Representation.equivOfIso (Rep.indCoindIso (Rep.of (scalarCharacter χ)))
  change coindCoordinates hH c hc χ (e ((Representation.ind H.subtype (scalarCharacter χ)) c v)) = _
  have he : e ((Representation.ind H.subtype (scalarCharacter χ)) c v) =
      (Representation.coind H.subtype (scalarCharacter χ)) c (e v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap c v
  rw [he]
  exact coind_coordinates_action hH c hc χ (e v)

/-- A nontrivial coset has the full square-parameter polynomial on actual induction. -/
theorem induced_coset_charpoly (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* kˣ) :
    let e := inducedCoordinates hH c hc χ
    letI := Module.Free.of_equiv e.symm
    letI := Module.Finite.equiv e.symm
    ((Representation.ind H.subtype (scalarCharacter χ)) c).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k) := by
  classical
  dsimp only
  let e := inducedCoordinates hH c hc χ
  letI := Module.Free.of_equiv e.symm
  letI := Module.Finite.equiv e.symm
  have he : e.conj ((Representation.ind H.subtype (scalarCharacter χ)) c) =
      (!![0, 1; (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k), 0]).toLin' := by
    apply LinearMap.ext
    intro v
    change e ((Representation.ind H.subtype (scalarCharacter χ)) c (e.symm v)) = _
    rw [induced_coordinates_action, e.apply_symm_apply]
    rfl
  rw [← e.charpoly_conj, he, Matrix.charpoly_toLin']
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, pow_two]

end Induced

end
end D5.S3.Zeros.Hecke.IndexTwoInduction
