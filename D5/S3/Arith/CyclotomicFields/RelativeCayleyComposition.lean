/- GID: D5/S3/Arith/CyclotomicFields/RelativeCayleyComposition
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/RelativeCayleyComposition
   mirror-E: none(waiver:relative-reflection-lattice-composition)
   anchors: []
   utility: none
   digest: Exact relative Cayley composition kernels and faithful inclusion of the intermediate reflection lattice. -/
import D5.S3.Arith.CyclotomicFields.MarkedRelativeTailRigidity
import Mathlib.Tactic.Abel

namespace D5.S3.Arith.CyclotomicFields.RelativeCayleyComposition
open OrdinaryGoldenGenus

/-- In a torsion-free relative unit-lattice model, the intermediate
invariant lattice has no new Cayley relations upstairs. The explicit
even factor is specified by its cyclic trace equation; it factors the
higher Cayley operator through the lower one. Both the inclusion
kernel and the exact composition kernel are given by representatives.
The actual number-field unit lattices, group-ring factor evenness,
and their finite index and parity attachments remain written. -/
theorem relative_cayley_composition_kernel {A : Type*} [AddCommGroup A]
    (σ η : A ≃+ A) (τ Y Z F : A →+ A) (d n : ℕ)
    (hη : ∀ a, η a=power σ.toAddMonoidHom d a)
    (horder : ∀ a, power η.toAddMonoidHom n a=a)
    (hfree : Function.Injective (fun a : A=>n • a))
    (hconj : ∀ a, τ (σ a)=σ.symm (τ a))
    (hcayley : ∀ a, σ a-a=σ (Y a)+Y a)
    (hZ : ∀ a, η a-a=η (Z a)+Z a)
    (hplus : Function.Injective (fun a : A=>σ a+a))
    (hηplus : Function.Injective (fun a : A=>η a+a))
    (hF : ∀ a, η (F a)+F a=
      σ (trace σ.toAddMonoidHom d a)+trace σ.toAddMonoidHom d a)
    (hFτ : ∀ a, τ (F a)=F (τ a)) :
    (∀ a : A, Z a=Y (F a)) ∧
    (∀ a : A, η (Y a)=Y a ↔ η a=a) ∧
    (∀ x : A, η x=x → τ x= -x →
      ((∃ b a : A, σ b=b ∧ τ b= -b ∧ τ a=a ∧ x=b+Y a) ↔
       (∃ b a : A, σ b=b ∧ τ b= -b ∧ η a=a ∧ τ a=a ∧ x=b+Y a))) ∧
    (∀ a : A, τ a=a →
      ((∃ u z : A, η u=u ∧ τ u= -u ∧ τ z=z ∧ Y a=u+Z z) ↔
       (∃ v z : A, η v=v ∧ τ v=v ∧ τ z=z ∧ a=v+F z))) := by
  have hYσ (a : A) : Y (σ a)=σ (Y a) := by
    apply hplus
    have h := congrArg σ (hcayley a)
    rw [map_sub,map_add] at h
    exact (hcayley (σ a)).symm.trans h
  have hYpow (j : ℕ) (a : A) : Y (power σ.toAddMonoidHom j a)=
      power σ.toAddMonoidHom j (Y a) := by
    simpa only [orbitWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_zsmul,add_zero] using
      MarkedRelativeTailRigidity.orbit_intertwine σ.toAddMonoidHom Y hYσ a [(j,1)]
  have hYη (a : A) : Y (η a)=η (Y a) := by
    calc
      Y (η a)=Y (power σ.toAddMonoidHom d a) := congrArg Y (hη a)
      _=power σ.toAddMonoidHom d (Y a) := hYpow d a
      _=η (Y a) := (hη (Y a)).symm
  have hanti (a : A) : τ (Y a)= -Y (τ a) :=
    reflection_anticommutes_with_cayley σ τ Y hconj hcayley hplus a
  have hfactor (a : A) : Z a=Y (F a) := by
    apply hηplus
    change η (Z a)+Z a=η (Y (F a))+Y (F a)
    rw [←hZ,←hYη,←map_add,hF,map_add,hYσ,←hcayley]
    have h := trace_is_difference σ.toAddMonoidHom d a
    change σ (trace σ.toAddMonoidHom d a)-trace σ.toAddMonoidHom d a=
      power σ.toAddMonoidHom d a-a at h
    rw [h,←hη]
  have hfixed (a : A) (ha : σ a=a) : η a=a := by
    have hp (j : ℕ) : power σ.toAddMonoidHom j a=a := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change σ (power σ.toAddMonoidHom j a)=a
        rw [ih,ha]
    exact (hη a).trans (hp d)
  have hpre (a : A) : η (Y a)=Y a ↔ η a=a := by
    constructor
    · intro ha
      let b:=η a-a
      have hYb : Y b=0 := by
        change Y (η a-a)=0
        rw [map_sub,hYη,ha,sub_self]
      have hσb : σ b=b := by
        have h := hcayley b
        rw [hYb,map_zero,zero_add] at h
        exact sub_eq_zero.mp h
      have hηb : η b=b := hfixed b hσb
      have hb : η a=a+b := by dsimp [b]; abel
      have hp (j : ℕ) : power η.toAddMonoidHom j a=a+j • b := by
        induction j with
        | zero => simp [power]
        | succ j ih =>
          change η (power η.toAddMonoidHom j a)=a+(j+1) • b
          rw [ih,map_add,map_nsmul,hb,hηb,succ_nsmul]
          abel
      have hn := hp n
      rw [horder] at hn
      have hn0 : n • b=0 := by
        calc
          n • b=(a+n • b)-a := by abel
          _=0 := by rw [←hn,sub_self]
      have hb0 : b=0 := hfree (by simpa using hn0)
      exact sub_eq_zero.mp hb0
    · intro ha
      rw [←hYη,ha]
  refine ⟨hfactor,hpre,?_,?_⟩
  · intro x hx hτx
    constructor
    · rintro ⟨b,a,hb,hτb,hτa,hxY⟩
      have hηb := hfixed b hb
      have hηY : η (Y a)=Y a := by
        have h := hx
        rw [hxY,map_add,hηb] at h
        exact add_left_cancel h
      exact ⟨b,a,hb,hτb,(hpre a).mp hηY,hτa,hxY⟩
    · rintro ⟨b,a,hb,hτb,hηa,hτa,hxY⟩
      exact ⟨b,a,hb,hτb,hτa,hxY⟩
  · intro a hτa
    constructor
    · rintro ⟨u,z,hηu,hτu,hτz,he⟩
      let v:=a-F z
      have hYv : Y v=u := by
        change Y (a-F z)=u
        rw [map_sub,he,←hfactor]
        abel
      have hηY : η (Y v)=Y v := by rw [hYv,hηu]
      have hτv : τ v=v := by
        change τ (a-F z)=a-F z
        rw [map_sub,hτa,hFτ,hτz]
      refine ⟨v,z,(hpre v).mp hηY,hτv,hτz,?_⟩
      dsimp [v]
      abel
    · rintro ⟨v,z,hηv,hτv,hτz,ha⟩
      refine ⟨Y v,z,(hpre v).mpr hηv,by rw [hanti,hτv],hτz,?_⟩
      rw [ha,map_add,←hfactor]

#print axioms relative_cayley_composition_kernel
end D5.S3.Arith.CyclotomicFields.RelativeCayleyComposition
