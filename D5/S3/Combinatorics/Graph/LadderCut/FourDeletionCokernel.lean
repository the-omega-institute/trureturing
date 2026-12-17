/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integral four-deletion presentation from cocycle elimination. -/

module

public import D5.S3.Geometry.SimplicialPersistence.OrderedChains
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The integral four-deletion presentation

For the ordered chains of the cut complex, the filling condition on `B₂`
gives a cycle representative for every quotient class. The odd and even
cocycle elimination identities then give the respective linear equivalences
with the zero module and the integers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open D5.S3.Geometry.FiniteSimplicialSingularHomology

namespace BipartiteLadder.FourDeletionCokernel

variable {V : Type} [LinearOrder V]
variable (K : PreAbstractSimplicialComplex V)

/-- The ordered boundary from triangles to edges. -/
abbrev d₂ : orderedGroup K 2 →ₗ[ℤ] orderedGroup K 1 :=
  (orderedBoundary K 1).hom

/-- The ordered boundary from tetrahedra to triangles. -/
abbrev d₃ : orderedGroup K 3 →ₗ[ℤ] orderedGroup K 2 :=
  (orderedBoundary K 2).hom

-- Use the inherited integer actions of the kernel and quotient in their linear maps.
instance (priority := high) : Module ℤ (LinearMap.ker (d₂ K)) :=
  Submodule.module _

variable (B₂ : Submodule ℤ (orderedGroup K 2))

/-- The degree-two relations from the subcomplex and from tetrahedron boundaries. -/
abbrev relations : Submodule ℤ (orderedGroup K 2) :=
  B₂ ⊔ LinearMap.range (d₃ K)

/-- The integral quotient presented by the degree-two relations. -/
abbrev Cokernel := orderedGroup K 2 ⧸ relations K B₂

instance (priority := high) : Module ℤ (Cokernel K B₂) :=
  Submodule.Quotient.module (relations K B₂)

/-- The universal quotient-valued cochain. -/
abbrev q : orderedGroup K 2 →ₗ[ℤ] Cokernel K B₂ :=
  (relations K B₂).mkQ

/-- Restrict the quotient map to two-cycles. -/
def cyclesToCokernel : LinearMap.ker (d₂ K) →ₗ[ℤ] Cokernel K B₂ :=
  (q K B₂).comp (LinearMap.ker (d₂ K)).subtype

/-- A chain in `B₂` with the same boundary can be subtracted from any
representative to obtain a cycle in its class. -/
theorem cyclesToCokernel_surjective
    (hfill : ∀ c, ∃ b ∈ B₂, d₂ K b = d₂ K c) :
    Function.Surjective (cyclesToCokernel K B₂) := by
  intro x
  obtain ⟨c, rfl⟩ := (relations K B₂).mkQ_surjective x
  obtain ⟨b, hb, hbc⟩ := hfill c
  have hcycle : c - b ∈ LinearMap.ker (d₂ K) := by
    rw [LinearMap.mem_ker, map_sub, hbc, sub_self]
  have hqb : q K B₂ b = 0 :=
    (Submodule.Quotient.mk_eq_zero (relations K B₂)).mpr (Submodule.mem_sup_left hb)
  refine ⟨⟨c - b, hcycle⟩, ?_⟩
  change q K B₂ (c - b) = q K B₂ c
  rw [map_sub, hqb, sub_zero]

/-- In the odd case the universal cochain is an edge coboundary, so
every quotient class is zero. -/
def cokernelEquivZero
    (hfill : ∀ c, ∃ b ∈ B₂, d₂ K b = d₂ K c)
    (β : orderedGroup K 1 →ₗ[ℤ] Cokernel K B₂)
    (hfactor : q K B₂ = β.comp (d₂ K)) :
    Cokernel K B₂ ≃ₗ[ℤ] PUnit := by
  have hzero (x : Cokernel K B₂) : x = 0 := by
    obtain ⟨c, rfl⟩ := cyclesToCokernel_surjective K B₂ hfill x
    change q K B₂ c = 0
    have hc := LinearMap.mem_ker.mp c.property
    simpa only [LinearMap.comp_apply, hc, map_zero] using LinearMap.congr_fun hfactor c
  letI : Subsingleton (Cokernel K B₂) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact LinearEquiv.ofSubsingleton _ _

/-- In the even case the descended detector gives the forward map and
`m ↦ m • q(z)` gives its inverse. The residual coboundary vanishes
on every cycle, giving the inverse identity on the whole quotient. -/
def cokernelEquivInt
    (hfill : ∀ c, ∃ b ∈ B₂, d₂ K b = d₂ K c)
    (μ : orderedGroup K 2 →ₗ[ℤ] ℤ) (hμ : relations K B₂ ≤ LinearMap.ker μ)
    (z : LinearMap.ker (d₂ K)) (hz : μ z = 1)
    (β : orderedGroup K 1 →ₗ[ℤ] Cokernel K B₂)
    (hfactor : q K B₂ - (LinearMap.toSpanSingleton ℤ _ (q K B₂ z)).comp μ =
      β.comp (d₂ K)) :
    Cokernel K B₂ ≃ₗ[ℤ] ℤ := by
  let detect := (relations K B₂).liftQ μ hμ
  let generate := LinearMap.toSpanSingleton ℤ _ (q K B₂ z)
  refine LinearEquiv.ofLinearMap detect generate ?_ ?_
  · have hdetect : detect (q K B₂ z) = 1 := hz
    dsimp only [generate]
    rw [LinearMap.comp_toSpanSingleton, hdetect]
    apply LinearMap.ext
    intro m
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, LinearMap.id_apply]
  · apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := cyclesToCokernel_surjective K B₂ hfill x
    have hdetect : detect (cyclesToCokernel K B₂ c) = μ c := rfl
    rw [LinearMap.comp_apply, hdetect, LinearMap.id_apply]
    change generate (μ c) = q K B₂ c
    have hc := LinearMap.mem_ker.mp c.property
    have hresidual : q K B₂ c - generate (μ c) = 0 := by
      simpa only [LinearMap.sub_apply, LinearMap.comp_apply, hc, map_zero, generate] using
        LinearMap.congr_fun hfactor c
    exact (sub_eq_zero.mp hresidual).symm

end BipartiteLadder.FourDeletionCokernel
