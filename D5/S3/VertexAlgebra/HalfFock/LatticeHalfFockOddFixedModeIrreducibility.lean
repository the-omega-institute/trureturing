import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockGroundChargeIrreducibility
import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOddCyclicExtraction
import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOrthogonalChargeAction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Irreducibility of the actual negative-parity twisted module under fixed-sector modes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOddFixedModeIrreducibility

open LatticeGeneratingFieldLocality
open LatticeAllStateField (occurrences occurrences_product)
open LatticeHalfFock (tensorCurrent tensorEnd current_negative)
open LatticeHalfFockChargedTensorCoefficients (ActualGround ActualTensor groundAction groundRank)
open LatticeHalfFockParityField (fixedParitySlice paritySpace)
open LatticeHalfFockOddCyclicExtraction
open LatticeHalfFockOrthogonalChargeAction (groundAction_mem_of_fixedParitySlice_stable)
open LatticeHalfFockGroundChargeIrreducibility (groundAction_stable_eq_bot_or_eq_top)
open ActualTensorGroundIntersection (coordinates partialEnd)
open LatticeInvolution (FixedCarrier)
open LatticeTwistedGroundRealization (Half)
open MvPolynomial
open scoped BigOperators TensorProduct VertexOperator

noncomputable section

private def create (D : LatticeData) (hu : IsUnit D.G.det) (a : Index D) :
    Module.End ℂ (ActualTensor D hu) :=
  tensorEnd D (ActualGround D hu) (LinearMap.mulLeft ℂ (X a))

private theorem create_eq_current (D : LatticeData) (hu : IsUnit D.G.det) (a : Index D) :
    create D hu a = tensorCurrent D (ActualGround D hu) a.1 (-(a.2 : ℤ) - 1) := by
  rcases a with ⟨i, j⟩
  simp only [create, tensorCurrent, current_negative]

private theorem create_tmul (D : LatticeData) (hu : IsUnit D.G.det)
    (a : Index D) (p : Oscillator D) (g : ActualGround D hu) :
    create D hu a (p ⊗ₜ[ℂ] g) = ((X a : Oscillator D) * p) ⊗ₜ[ℂ] g := by
  simp only [create, tensorEnd, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.id_apply]

private theorem partialEnd_tmul (D : LatticeData) (hu : IsUnit D.G.det)
    (a : Index D) (p : Oscillator D) (g : ActualGround D hu) :
    partialEnd D hu a (p ⊗ₜ[ℂ] g) = (pderiv a p) ⊗ₜ[ℂ] g := by
  simp only [partialEnd, tensorEnd, TensorProduct.map_tmul, Derivation.coeFn_coe,
    LinearMap.id_apply]

/-- One Gram pairing leaves a nonzero complex polarization in rank at least two. -/
private theorem exists_orthogonal_color (D : LatticeData) (hrank : 2 ≤ D.rank)
    (charge : Charge D) :
    ∃ c : Fin D.rank → ℂ,
      (∑ i, c i * (bilinear D charge (unitCharge D i) : ℂ)) = 0 ∧
        ∃ i, c i ≠ 0 := by
  classical
  let pair : (Fin D.rank → ℂ) →ₗ[ℂ] ℂ :=
    (dotProductBilin ℂ ℂ).flip (fun i => (bilinear D charge (unitCharge D i) : ℂ))
  have hdim : Module.finrank ℂ ℂ < Module.finrank ℂ (Fin D.rank → ℂ) := by
    rw [Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
    omega
  have hker : LinearMap.ker pair ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨c, hc, hc₀⟩ := (LinearMap.ker pair).ne_bot_iff.mp hker
  refine ⟨c, ?_, ?_⟩
  · change pair c = 0 at hc
    exact hc
  · by_contra! hz
    exact hc₀ (funext hz)

/-- The partial at one color reads its coefficient in the one-oscillator sum. -/
private theorem pderiv_color_sum (D : LatticeData) (j : ℕ) (c : Fin D.rank → ℂ)
    (i : Fin D.rank) :
    pderiv (i, j) (∑ k, c k • (X (k, j) : Oscillator D)) =
      c i • (1 : Oscillator D) := by
  classical
  change (pderiv (i, j)).toLinearMap (∑ k, c k • (X (k, j) : Oscillator D)) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_smul, Derivation.coeFn_coe, pderiv_X_self]
  · intro k _ hk
    have hindex : (k, j) ≠ (i, j) := fun h => hk (congrArg Prod.fst h)
    simp only [map_smul, Derivation.coeFn_coe, pderiv_X_of_ne hindex, smul_zero]

/-- Pair the letters of the occurrence list until the last variable supplies
the one-oscillator seed. -/
private theorem odd_monomial_tmul_mem (D : LatticeData) (hu : IsUnit D.G.det)
    (T : Submodule ℂ (ActualTensor D hu))
    (hpair : ∀ a b : Index D, ∀ t ∈ T, create D hu a (create D hu b t) ∈ T)
    (g : ActualGround D hu) (hvariable : ∀ a : Index D, (X a ⊗ₜ[ℂ] g) ∈ T)
    (d : Index D →₀ ℕ) (hd : Odd d.degree) :
    ((monomial d 1 : Oscillator D) ⊗ₜ[ℂ] g) ∈ T := by
  have hword (w : List (Index D)) (hw : Odd w.length) :
      ((w.map (fun a => (X a : Oscillator D))).prod ⊗ₜ[ℂ] g) ∈ T := by
    induction w using List.twoStepInduction with
    | nil =>
      simp only [List.length_nil, Nat.odd_iff] at hw
      omega
    | singleton a =>
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        using hvariable a
    | cons_cons a b w ih _ =>
      have hw' : Odd w.length := by
        rw [List.length_cons, List.length_cons, Nat.odd_iff] at hw
        rw [Nat.odd_iff]
        omega
      simpa only [create_tmul, List.map_cons, List.prod_cons] using hpair a b _ (ih hw')
  rw [← occurrences_product D d]
  exact hword _ (by rwa [occurrences_length])

set_option maxHeartbeats 1000000 in
-- Elaborating the tensor-coordinate and polynomial expansions needs a larger local budget.
/-- For rank at least two the native fixed-sector integer modes act
irreducibly on the actual negative-parity twisted module. -/
theorem fixedParitySlice_odd_irreducible (D : LatticeData) (hu : IsUnit D.G.det)
    (hrank : 2 ≤ D.rank)
    (S : Submodule ℂ (paritySpace D hu (-1)))
    (stable : ∀ (a : FixedCarrier D) (n : ℤ), ∀ x ∈ S,
      ((fixedParitySlice D hu (-1) a)[[n]]) x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  let T := S.map (paritySpace D hu (-1)).subtype
  obtain ⟨a₀, g₀, x₀, hg₀, _, hx₀, hval₀⟩ :=
    nonzero_fixedParitySlice_stable_submodule_contains_one_oscillator ⟨D, hu⟩ S hS stable
  let U : Submodule ℂ (ActualGround D hu) :=
    T.comap (TensorProduct.mk ℂ (Oscillator D) (ActualGround D hu) (X a₀))
  have hseed : g₀ ∈ U := by
    change ((X a₀ : Oscillator D) ⊗ₜ[ℂ] g₀) ∈ T
    exact Submodule.mem_map.mpr ⟨x₀, hx₀, hval₀⟩

  have htransfer (b a : Index D) (t : ActualTensor D hu) (ht : t ∈ T) :
      create D hu b (partialEnd D hu a t) ∈ T := by
    rw [create_eq_current]
    exact fixedParitySlice_stable_current_partial_mem D hu S stable b.1 (-(b.2 : ℤ) - 1)
      a t ht
  have hcreations (a b : Index D) (t : ActualTensor D hu) (ht : t ∈ T) :
      create D hu a (create D hu b t) ∈ T := by
    rw [create_eq_current D hu a, create_eq_current D hu b]
    exact fixedParitySlice_stable_current_pair_mem D hu S stable a.1 b.1
      (-(a.2 : ℤ) - 1) (-(b.2 : ℤ) - 1) t ht
  have hvariable (g : ActualGround D hu) (hg : g ∈ U) (b : Index D) :
      ((X b : Oscillator D) ⊗ₜ[ℂ] g) ∈ T := by
    change ((X a₀ : Oscillator D) ⊗ₜ[ℂ] g) ∈ T at hg
    simpa only [partialEnd_tmul, pderiv_X_self, create_tmul, mul_one] using
      htransfer b a₀ _ hg

  have hground (charge : Charge D) (g : ActualGround D hu) (hg : g ∈ U) :
      groundAction D hu charge g ∈ U := by
    obtain ⟨c, hc, i, hi⟩ := exists_orthogonal_color D hrank charge
    let j := a₀.2
    let P : Oscillator D := ∑ k, c k • (X (k, j) : Oscillator D)
    have hP : (P ⊗ₜ[ℂ] g) ∈ T := by
      dsimp only [P]
      rw [TensorProduct.sum_tmul]
      apply T.sum_mem
      intro k _
      simpa only [TensorProduct.smul_tmul'] using T.smul_mem (c k) (hvariable g hg (k, j))
    obtain ⟨x, hx, hval⟩ := Submodule.mem_map.mp hP
    have hcharge : (P ⊗ₜ[ℂ] groundAction D hu charge g) ∈ T :=
      groundAction_mem_of_fixedParitySlice_stable D hu S stable charge j c hc g x hx hval
    have hscaled := htransfer a₀ (i, j) _ hcharge
    change ((X a₀ : Oscillator D) ⊗ₜ[ℂ] groundAction D hu charge g) ∈ T
    have hread :
        create D hu a₀ (partialEnd D hu (i, j) (P ⊗ₜ[ℂ] groundAction D hu charge g)) =
          c i • ((X a₀ : Oscillator D) ⊗ₜ[ℂ] groundAction D hu charge g) := by
      have hdP : pderiv (i, j) P = c i • (1 : Oscillator D) := pderiv_color_sum D j c i
      rw [partialEnd_tmul, hdP, create_tmul, mul_smul_comm, mul_one, ← TensorProduct.smul_tmul']
    rw [hread] at hscaled
    simpa only [smul_smul, inv_mul_cancel₀ hi, one_smul] using T.smul_mem (c i)⁻¹ hscaled

  have hU : U = ⊤ := by
    rcases groundAction_stable_eq_bot_or_eq_top D hu U hground with hbot | htop
    · exact (hg₀ (by simpa only [hbot, Submodule.mem_bot] using hseed)).elim
    · exact htop
  have hall (g : ActualGround D hu) : g ∈ U := by
    rw [hU]
    exact Submodule.mem_top
  have hmonomial (g : ActualGround D hu) (d : Index D →₀ ℕ) (hd : Odd d.degree) :
      ((monomial d 1 : Oscillator D) ⊗ₜ[ℂ] g) ∈ T :=
    odd_monomial_tmul_mem D hu T hcreations g (hvariable g (hall g)) d hd

  apply top_unique
  intro x _
  let t : ActualTensor D hu := x.val
  have ht : t ∈ paritySpace D hu (-1) := x.property
  have hdecompose :
      t = ∑ b : Half (groundRank D hu),
        coordinates D hu t b ⊗ₜ[ℂ] (Pi.single b (1 : ℂ) : ActualGround D hu) := by
    let q := coordinates D hu t
    calc
      t = (coordinates D hu).symm q := ((coordinates D hu).symm_apply_apply t).symm
      _ = (coordinates D hu).symm (∑ b, Pi.single b (q b)) :=
        congrArg (fun f => (coordinates D hu).symm f)
          (LinearMap.sum_single_apply (fun _ : Half (groundRank D hu) => Oscillator D) q).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ =>
          TensorProduct.piScalarRight_symm_single ℂ ℂ (Oscillator D)
            (Half (groundRank D hu)) (q b) b
  have hm : t ∈ T := by
    rw [hdecompose]
    apply T.sum_mem
    intro b _
    rw [MvPolynomial.as_sum (coordinates D hu t b), TensorProduct.sum_tmul]
    apply T.sum_mem
    intro d hd
    have hodd := odd_of_mem_coordinate_support D hu t ht b d hd
    have hterm := hmonomial (Pi.single b (1 : ℂ)) d hodd
    simpa only [TensorProduct.smul_tmul', smul_monomial, smul_eq_mul, mul_one] using
      T.smul_mem ((coordinates D hu t b).coeff d) hterm
  obtain ⟨y, hy, hyval⟩ := Submodule.mem_map.mp hm
  have hyx : y = x := Subtype.ext hyval
  exact hyx ▸ hy

#check fixedParitySlice_odd_irreducible
#print axioms fixedParitySlice_odd_irreducible
#print axioms fixedParitySlice_stable_current_pair_mem
#print axioms fixedParitySlice_stable_current_partial_mem
#print axioms groundAction_mem_of_fixedParitySlice_stable

end
end D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOddFixedModeIrreducibility
