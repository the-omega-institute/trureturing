/- GID: D5/S3/Arith/CyclotomicFields/AdjacentAugmentationGluing
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/AdjacentAugmentationGluing
   mirror-E: none(waiver:adjacent-augmentation-gluing-model)
   anchors: []
   utility: none
   digest: Actual adjacent fixed-transfer and rotation-augmentation maps determine the sum quotient and exact norm-correction power tails. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.LinearAlgebra.Isomorphisms

namespace D5.S3.Arith.CyclotomicFields.AdjacentAugmentationGluing
open OrdinaryGoldenGenus

variable {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

private theorem potential_natural (S : A →ₗ[R] A) (T : B →ₗ[R] B)
    (q : A →ₗ[R] B) (hc : ∀ x,q (S x)=T (q x)) (n : ℕ) (x : A) :
    q (potential S.toAddMonoidHom n x)=potential T.toAddMonoidHom n (q x) := by
  have hp (m : ℕ) :
      q (power S.toAddMonoidHom m x)=power T.toAddMonoidHom m (q x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change q (S (power S.toAddMonoidHom m x))=T (power T.toAddMonoidHom m (q x))
      rw [hc,ih]
  have ht (m : ℕ) :
      q (trace S.toAddMonoidHom m x)=trace T.toAddMonoidHom m (q x) := by
    induction m with
    | zero => exact map_zero q
    | succ m ih =>
      change q (trace S.toAddMonoidHom m x+power S.toAddMonoidHom m x)=
        trace T.toAddMonoidHom m (q x)+power T.toAddMonoidHom m (q x)
      rw [map_add,ih,hp]
  induction n with
  | zero => exact map_zero q
  | succ n ih =>
    change q (potential S.toAddMonoidHom n x+trace S.toAddMonoidHom n x)=
      potential T.toAddMonoidHom n (q x)+trace T.toAddMonoidHom n (q x)
    rw [map_add,ih,ht]

/-- The two actual models of a relative augmentation are represented by
an injective relative inclusion i and a surjective quotient q through
which the rotation difference factors. The lower transfer j and norm
N are the literal adjacent maps. Without assuming that the upper
module splits, the fixed-transfer/relative intersection, the sum
quotient, and the whole-module trace correction are derived together.

The annihilator hypothesis in the final implication is the actual
primitive correction annihilator, not a scalar annihilator of the
upper module. The number-field supply of the two relative models and
of the correction's DVR Smith exponents is proved in the written
inert tower theorem, not in this additive module interface. -/
theorem adjacent_augmentation_gluing
    (σ : A →ₗ[R] A) (S : B →ₗ[R] B)
    (i : B →ₗ[R] A) (q : A →ₗ[R] B)
    (j : C →ₗ[R] A) (N : A →ₗ[R] C)
    (d : ℕ) (hi : Function.Injective i) (hq : Function.Surjective q)
    (hker : LinearMap.ker q = LinearMap.range j)
    (hδ : ∀ x : A,σ x-x=i (q x))
    (hσ : ∀ a : B,σ (i a)=i (S a))
    (htr : ∀ x : A,trace σ.toAddMonoidHom d x=j (N x))
    (hrel : ∀ a : B,trace S.toAddMonoidHom d a=0) :
    let D : B →ₗ[R] B := S-LinearMap.id
    let K := LinearMap.range D
    let J := LinearMap.range i ⊔ LinearMap.range j
    (∀ x : A,σ x=x ↔ x∈LinearMap.range j) ∧
    (∀ a : B,q (i a)=D a) ∧
    (∀ a : B,i a∈LinearMap.range j ↔ D a=0) ∧
    (∃ E : (A ⧸ J) ≃ₗ[R] (B ⧸ K),
      ∀ x : A,E (J.mkQ x)=K.mkQ (q x)) ∧
    (∀ a : B,D (-potential S.toAddMonoidHom d a)=d • a) ∧
    (∀ x : A,d • x-j (N x)=i (-potential S.toAddMonoidHom d (q x))) ∧
    (∀ x : A,
      (∃ y : A,x=d • y-j (N y)) ↔
      (∃ a : B,x=i (-potential S.toAddMonoidHom d a))) ∧
    (∀ k : ℕ,(∀ a : B,k • potential S.toAddMonoidHom d a=0) →
      ∀ x : A,(k*d) • x=k • j (N x)) := by
  let D : B →ₗ[R] B := S-LinearMap.id
  let K := LinearMap.range D
  let J := LinearMap.range i ⊔ LinearMap.range j
  have hK (x : A) : q x=0 ↔ x∈LinearMap.range j := by
    rw [←hker,LinearMap.mem_ker]
  have hqi (a : B) : q (i a)=D a := by
    apply hi
    change i (q (i a))=i (S a-a)
    rw [←hδ,hσ,map_sub]
  have hcomm (x : A) : q (σ x)=S (q x) := by
    have hh := congrArg q (hδ x)
    rw [map_sub,hqi] at hh
    change q (σ x)-q x=S (q x)-q x at hh
    calc
      _ = q (σ x)-q x+q x := by abel
      _ = S (q x)-q x+q x := by rw [hh]
      _ = _ := by abel
  have hfixed (x : A) : σ x=x ↔ x∈LinearMap.range j := by
    rw [←hK]
    constructor
    · intro h
      apply hi
      rw [←hδ,h,sub_self,map_zero]
    · intro h
      have hh := hδ x
      rw [h,map_zero] at hh
      exact sub_eq_zero.mp hh
  have hmeet (a : B) : i a∈LinearMap.range j ↔ D a=0 := by
    rw [←hK,hqi]
  have hsum (x : A) : x∈J ↔ q x∈K := by
    change x∈LinearMap.range i ⊔ LinearMap.range j ↔ q x∈LinearMap.range D
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a,rfl⟩ := hu
      have hv' : q v=0 := (hK v).mpr hv
      refine ⟨a,?_⟩
      rw [←he,map_add,hqi,hv',add_zero]
    · rintro ⟨a,ha⟩
      have hzero : q (x-i a)=0 := by rw [map_sub,hqi,ha,sub_self]
      exact Submodule.mem_sup.mpr
        ⟨i a,⟨a,rfl⟩,x-i a,(hK _).mp hzero,by abel⟩
  let F := K.mkQ.comp q
  have hJF : J=LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker]
    change x∈J ↔ K.mkQ (q x)=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hsum x
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨a,ha⟩ := K.mkQ_surjective y
    obtain ⟨x,rfl⟩ := hq a
    exact ⟨x,ha⟩
  let E := (Submodule.quotEquivOfEq J (LinearMap.ker F) hJF).trans
    (F.quotKerEquivOfSurjective hF)
  have hE (x : A) : E (J.mkQ x)=K.mkQ (q x) := by
    change F.quotKerEquivOfSurjective hF
      (Submodule.quotEquivOfEq J (LinearMap.ker F) hJF (Submodule.Quotient.mk x))=_
    rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  have hdivision (a : B) : D (-potential S.toAddMonoidHom d a)=d • a := by
    have hh := trace_zero_yields_modulus_difference S.toAddMonoidHom d a (hrel a)
    rw [natCast_zsmul] at hh
    exact hh
  have hcorrection (x : A) :
      d • x-j (N x)=i (-potential S.toAddMonoidHom d (q x)) := by
    have ht := trace_augmentation σ.toAddMonoidHom d x
    change trace σ.toAddMonoidHom d x=d • x+
      (σ (potential σ.toAddMonoidHom d x)-potential σ.toAddMonoidHom d x) at ht
    calc
      _ = d • x-(d • x+i (q (potential σ.toAddMonoidHom d x))) := by
        rw [←htr,ht,hδ]
      _ = -i (q (potential σ.toAddMonoidHom d x)) := by abel
      _ = _ := by rw [potential_natural σ S q hcomm d x,map_neg]
  have himage (x : A) :
      (∃ y : A,x=d • y-j (N y)) ↔
      (∃ a : B,x=i (-potential S.toAddMonoidHom d a)) := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨q y,hcorrection y⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨y,rfl⟩ := hq a
      exact ⟨y,(hcorrection y).symm⟩
  refine ⟨hfixed,hqi,hmeet,⟨E,hE⟩,hdivision,hcorrection,himage,?_⟩
  intro k hk x
  have hz : k • i (-potential S.toAddMonoidHom d (q x))=0 := by
    rw [←map_nsmul,smul_neg,hk,neg_zero,map_zero]
  have hh := congrArg (fun z : A => k • z) (hcorrection x)
  change k • (d • x-j (N x))=k • i (-potential S.toAddMonoidHom d (q x)) at hh
  rw [smul_sub,smul_smul,hz] at hh
  exact sub_eq_zero.mp hh

#print axioms adjacent_augmentation_gluing
end D5.S3.Arith.CyclotomicFields.AdjacentAugmentationGluing
