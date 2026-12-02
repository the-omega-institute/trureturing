/- GID: D5/S3/Zeros/Hecke/SteinbergHomInertia
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/SteinbergHomInertia
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual inertia-fixed Steinberg Hom kernels retain both Frobenius blocks. -/

module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.Trace

/-! Actual common-inertia Hom spaces between length-two monodromy blocks. -/

public section

namespace D5.S3.Zeros.Hecke.SteinbergHomInertia

noncomputable section

open Representation

variable {k J U V : Type*} [Field k] [Monoid J]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  (ρ : Representation k J U) (σ : Representation k J V)

private def lowering (W : Type*) [AddCommGroup W] [Module k W] :
    Module.End k (W × W) := (LinearMap.inl k W W).comp (LinearMap.snd k W W)

/-- Inertia-equivariant maps on the full two-block spaces that commute with monodromy. -/
def homKernel : Submodule k (IntertwiningMap (ρ.prod ρ) (σ.prod σ)) where
  carrier := {T | (lowering V).comp T.toLinearMap = T.toLinearMap.comp (lowering U)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq, IntertwiningMap.add_toLinearMap,
      LinearMap.comp_add, LinearMap.add_comp]
    rw [hX, hY]
  smul_mem' := by
    intro a X hX
    simp only [Set.mem_ofPred_eq, IntertwiningMap.toLinearMap_smul,
      LinearMap.comp_smul, LinearMap.smul_comp]
    rw [hX]

private def leftBlock (T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)) : IntertwiningMap ρ σ :=
  (IntertwiningMap.fst k σ σ).comp (T.comp (IntertwiningMap.inl k ρ ρ))

private def rightBlock (T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)) : IntertwiningMap ρ σ :=
  (IntertwiningMap.fst k σ σ).comp (T.comp (IntertwiningMap.inr k ρ ρ))

private def assemble (a b : IntertwiningMap ρ σ) : homKernel ρ σ :=
  ⟨((a.comp (IntertwiningMap.fst k ρ ρ)) +
      b.comp (IntertwiningMap.snd k ρ ρ)).prod (a.comp (IntertwiningMap.snd k ρ ρ)), by
    ext p <;> simp [lowering, IntertwiningMap.comp, IntertwiningMap.prod]⟩

private theorem reconstruction (T : homKernel ρ σ) (x y : U) :
    (T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)) (x,y) =
      (leftBlock ρ σ T x + rightBlock ρ σ T y, leftBlock ρ σ T y) := by
  have h0 := congrArg (fun f : (U × U) →ₗ[k] V × V => (f (x,0)).1) T.property
  have h1 := congrArg (fun f : (U × U) →ₗ[k] V × V => (f (0,y)).1) T.property
  have hz : ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (x,0)).2 = 0 := by
    have hh : ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (x,0)).2 =
        ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (0 : U × U)).1 := h0
    simpa only [map_zero, Prod.fst_zero] using hh
  have he : ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (0,y)).2 =
      ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (y,0)).1 := h1
  have ha := (T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).map_add (x,0) (0,y)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at ha
  change (T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (x,y) = _
  rw [ha]
  apply Prod.ext
  · rfl
  · change ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (x,0)).2 +
        ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (0,y)).2 =
        ((T : IntertwiningMap (ρ.prod ρ) (σ.prod σ)).toLinearMap (y,0)).1
    rw [hz, he, zero_add]

/-- The actual monodromy kernel is two copies of the inertia-intertwiner space. -/
def blockEquiv : homKernel ρ σ ≃ₗ[k] (IntertwiningMap ρ σ × IntertwiningMap ρ σ) where
  toFun T := (leftBlock ρ σ T, rightBlock ρ σ T)
  invFun ab := assemble ρ σ ab.1 ab.2
  left_inv T := by
    apply Subtype.ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro p
    exact (reconstruction ρ σ T p.1 p.2).symm
  right_inv ab := by
    apply Prod.ext <;> apply IntertwiningMap.ext <;> ext x <;>
      simp [leftBlock, rightBlock, assemble, IntertwiningMap.comp,
        IntertwiningMap.prod, IntertwiningMap.inl, IntertwiningMap.inr]
  map_add' X Y := rfl
  map_smul' a X := rfl

variable (θ : J ≃* J) (A : U ≃ₗ[k] U) (B : Module.End k V)
  (hA : ∀ g x, A (ρ g x) = ρ (θ g) (A x))
  (hB : ∀ g y, B (σ g y) = σ (θ g) (B y))

include hA in
private theorem inverse_covariance (g : J) (x : U) :
    A.symm (ρ g x) = ρ (θ.symm g) (A.symm x) := by
  apply A.injective
  simpa using (hA (θ.symm g) (A.symm x)).symm

/-- Frobenius on the inertia intertwiners: target action and inverse source action. -/
def inertiaFrobenius : Module.End k (IntertwiningMap ρ σ) where
  toFun a :=
    { toLinearMap := B.comp (a.toLinearMap.comp A.symm.toLinearMap)
      isIntertwining' g := by
        ext x
        simp only [LinearMap.comp_apply]
        change B (a (A.symm (ρ g x))) = σ g (B (a (A.symm x)))
        rw [inverse_covariance ρ θ A hA, a.isIntertwining, hB]
        simp }
  map_add' X Y := by
    apply IntertwiningMap.ext
    simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a X := by
    apply IntertwiningMap.ext
    simp [LinearMap.smul_comp, LinearMap.comp_smul]

private def sourceDouble (c : kˣ) : (U × U) ≃ₗ[k] (U × U) :=
  LinearEquiv.ofLinearMap
    (A.toLinearMap.prodMap ((c : k) • A.toLinearMap))
    (A.symm.toLinearMap.prodMap (((c⁻¹ : kˣ) : k) • A.symm.toLinearMap))
    (by ext p <;> simp [smul_smul])
    (by ext p <;> simp [smul_smul])

private def targetDouble (c : kˣ) : Module.End k (V × V) :=
  B.prodMap ((c : k) • B)

include hA in
private theorem source_normalizes (c : kˣ) (g : J) (p : U × U) :
    sourceDouble A c ((ρ.prod ρ) g p) = (ρ.prod ρ) (θ g) (sourceDouble A c p) := by
  apply Prod.ext <;> simp [sourceDouble, hA]

include hB in
private theorem target_normalizes (c : kˣ) (g : J) (p : V × V) :
    targetDouble B c ((σ.prod σ) g p) = (σ.prod σ) (θ g) (targetDouble B c p) := by
  apply Prod.ext <;> simp [targetDouble, hB]

private def fullFrobenius (c : kˣ) :
    Module.End k (IntertwiningMap (ρ.prod ρ) (σ.prod σ)) :=
  inertiaFrobenius (ρ.prod ρ) (σ.prod σ) θ (sourceDouble A c) (targetDouble B c)
    (source_normalizes ρ θ A hA c) (target_normalizes σ θ B hB c)

private theorem full_assemble (c : kˣ) (a b : IntertwiningMap ρ σ) :
    fullFrobenius ρ σ θ A B hA hB c (assemble ρ σ a b) =
      (assemble ρ σ (inertiaFrobenius ρ σ θ A B hA hB a)
        (((c⁻¹ : kˣ) : k) • inertiaFrobenius ρ σ θ A B hA hB b) :
          IntertwiningMap (ρ.prod ρ) (σ.prod σ)) := by
  apply IntertwiningMap.ext
  ext p <;> simp [fullFrobenius, inertiaFrobenius, sourceDouble, targetDouble,
    assemble, IntertwiningMap.comp, IntertwiningMap.prod, smul_smul]

/-- Frobenius restricted to the actual common-inertia monodromy kernel. -/
def homFrobenius (c : kˣ) : Module.End k (homKernel ρ σ) :=
  (fullFrobenius ρ σ θ A B hA hB c).restrict (fun T hT => by
    let X : homKernel ρ σ := ⟨T,hT⟩
    have hx := (blockEquiv ρ σ).symm_apply_apply X
    have he := full_assemble ρ σ θ A B hA hB c
      ((blockEquiv ρ σ X).1) ((blockEquiv ρ σ X).2)
    change fullFrobenius ρ σ θ A B hA hB c T ∈ homKernel ρ σ
    rw [show T = (assemble ρ σ ((blockEquiv ρ σ X).1)
      ((blockEquiv ρ σ X).2) : IntertwiningMap (ρ.prod ρ) (σ.prod σ)) from
        (congrArg Subtype.val hx).symm, he]
    exact (assemble ρ σ _ _).property)

private theorem conjugacy (c : kˣ) :
    (blockEquiv ρ σ).conj (homFrobenius ρ σ θ A B hA hB c) =
      (inertiaFrobenius ρ σ θ A B hA hB).prodMap
        (((c⁻¹ : kˣ) : k) • inertiaFrobenius ρ σ θ A B hA hB) := by
  apply LinearMap.ext
  intro ab
  have h := full_assemble ρ σ θ A B hA hB c ab.1 ab.2
  have he : homFrobenius ρ σ θ A B hA hB c ((blockEquiv ρ σ).symm ab) =
      assemble ρ σ (inertiaFrobenius ρ σ θ A B hA hB ab.1)
        (((c⁻¹ : kˣ) : k) • inertiaFrobenius ρ σ θ A B hA hB ab.2) :=
    Subtype.ext h
  change blockEquiv ρ σ (homFrobenius ρ σ θ A B hA hB c
    ((blockEquiv ρ σ).symm ab)) = _
  rw [he]
  apply Prod.ext <;> apply IntertwiningMap.ext <;> ext x <;>
    simp [blockEquiv, leftBlock, rightBlock, assemble, IntertwiningMap.comp,
      IntertwiningMap.prod, IntertwiningMap.inl, IntertwiningMap.inr]

/-- Every Frobenius-power trace retains the second Steinberg block, including ramification. -/
theorem steinberg_hom_trace [FiniteDimensional k U] [FiniteDimensional k V]
    (c : kˣ) (n : ℕ) :
    LinearMap.trace k (homKernel ρ σ) ((homFrobenius ρ σ θ A B hA hB c)^n) =
      (1 + ((c⁻¹ : kˣ) : k)^n) *
        LinearMap.trace k (IntertwiningMap ρ σ)
          ((inertiaFrobenius ρ σ θ A B hA hB)^n) := by
  let H := inertiaFrobenius ρ σ θ A B hA hB
  have hp : (blockEquiv ρ σ).conj ((homFrobenius ρ σ θ A B hA hB c)^n) =
      (H^n).prodMap ((((c⁻¹ : kˣ) : k)^n) • H^n) := by
    change ((blockEquiv ρ σ).conjAlgEquiv k) ((homFrobenius ρ σ θ A B hA hB c)^n) = _
    rw [map_pow]
    change ((blockEquiv ρ σ).conj (homFrobenius ρ σ θ A B hA hB c))^n = _
    rw [conjugacy]
    change (LinearMap.prodMapRingHom k _ _ (H, ((c⁻¹ : kˣ) : k) • H))^n = _
    rw [← map_pow]
    simp [smul_pow]
  rw [← LinearMap.trace_conj' _ (blockEquiv ρ σ), hp, LinearMap.trace_prodMap',
    map_smul]
  simp only [smul_eq_mul, add_mul, one_mul, H]

end

end D5.S3.Zeros.Hecke.SteinbergHomInertia
