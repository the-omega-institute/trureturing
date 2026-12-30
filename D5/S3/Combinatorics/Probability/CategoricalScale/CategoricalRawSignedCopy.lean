/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy
   mirror-E: none(waiver:general-signed-copy-lattice-determinants)
   anchors: []
   utility: none
   digest: Arbitrary rank raw lattice determinant transfer through exact signed copies and forced-zero coordinates. -/
import D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRawSignedCopy
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- Full intrinsic determinants are preserved by an exact signed-copy kernel,
for any raw integer observation matrix, in arbitrary dimension. -/
theorem raw_signed_copy_intrinsic {r s k Δ : ℕ}
    (R : Matrix (Fin r) I ℤ) (D : Matrix (Fin s) T ℤ)
    (hD : Function.Surjective D.mulVec) (hT : Fintype.card T=s+k)
    (π : I→T) (hπ : Function.Surjective π)
    (σ : I→ℤ) (hσ : ∀ i,(σ i).natAbs=1)
    (hker : ∀ z : I→ℤ,R *ᵥ z=0 ↔
      ∃ w : T→ℤ,D *ᵥ w=0 ∧ ∀ i,z i=σ i*w (π i))
    (hΔ : 0<Δ)
    (hcap : ∀ f : Fin s→T,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ)
    (hatt : ∃ f : Fin s→T,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ) :
    ∃ (a : ℕ) (e : Coord a k≃I) (A : Matrix (Fin a) (Coord a k) ℤ),
      Function.Surjective A.mulVec ∧
      (∀ z w : Coord a k→ℤ,A *ᵥ z=A *ᵥ w ↔ R *ᵥ (z∘e.symm)=R *ᵥ (w∘e.symm)) ∧
      (∀ f : Fin a→Coord a k,(Matrix.of (fun i j=>A i (f j)) : Matrix (Fin a) (Fin a) ℤ).det.natAbs≤Δ) ∧
      ∃ f : Fin a→Coord a k,(Matrix.of (fun i j=>A i (f j)) : Matrix (Fin a) (Fin a) ℤ).det.natAbs=Δ := by
  classical
  obtain ⟨a,k₀,E,B,hcard,hE,hB,hR⟩ := image_lattice_factorization R
  have hBR (z : I→ℤ) : B *ᵥ z=0 ↔ R *ᵥ z=0 := by
    rw [hR,←mulVec_mulVec]
    constructor
    · intro h; rw [h,mulVec_zero]
    · intro h; apply hE; simpa using h
  have hσ₀ (i : I) : σ i≠0 := by intro h; have H:=hσ i; simp [h] at H
  let L : D.mulVecLin.ker→ₗ[ℤ] B.mulVecLin.ker :=
    { toFun := fun w=>⟨fun i=>σ i*w.1 (π i),
        (hBR _).mpr ((hker _).mpr ⟨w.1,w.2,fun _=>rfl⟩)⟩
      map_add' := by intro x y; apply Subtype.ext; funext i; exact mul_add _ _ _
      map_smul' := by intro q x; apply Subtype.ext; funext i; change σ i*(q*x.1 (π i))=q*(σ i*x.1 (π i)); ring }
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext j
      obtain ⟨i,hi⟩:=hπ j
      have H := congrFun (congrArg Subtype.val h) i
      change σ i*x.1 (π i)=σ i*y.1 (π i) at H
      rw [hi] at H
      exact mul_left_cancel₀ (hσ₀ i) H
    · intro z
      obtain ⟨w,hw,he⟩ := (hker _).mp ((hBR _).mp z.2)
      exact ⟨⟨w,hw⟩,Subtype.ext (funext (fun i=>(he i).symm))⟩
  have hNullD : Module.finrank ℤ D.mulVecLin.ker=k := by
    have H := D.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hD,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,hT] at H
    omega
  have hNull : Module.finrank ℤ B.mulVecLin.ker=k := by
    rw [← (LinearEquiv.ofBijective L hL).finrank_eq,hNullD]
  have hI : Fintype.card I=a+k := by
    have H := B.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hB,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,hNull] at H
    exact H.symm
  let eA : Coord a k≃I := Fintype.equivOfCardEq (by simpa using hI.symm)
  let eD : Coord s k≃T := Fintype.equivOfCardEq (by simpa using hT.symm)
  let A : Matrix (Fin a) (Coord a k) ℤ := Matrix.of (fun i j=>B i (eA j))
  let C : Matrix (Fin s) (Coord s k) ℤ := Matrix.of (fun i j=>D i (eD j))
  have hA : Function.Surjective A.mulVec := by
    intro y; obtain ⟨z,hz⟩:=hB y; refine ⟨z∘eA,?_⟩
    funext i; rw [←congrFun hz i]; exact eA.sum_comp (fun j=>B i j*z j)
  have hC : Function.Surjective C.mulVec := by
    intro y; obtain ⟨z,hz⟩:=hD y; refine ⟨z∘eD,?_⟩
    funext i; rw [←congrFun hz i]; exact eD.sum_comp (fun j=>D i j*z j)
  have hAK (z : Coord a k→ℤ) : A *ᵥ z=B *ᵥ (z∘eA.symm) := by
    funext i
    calc
      _ = ∑ j,B i (eA j)*z (eA.symm (eA j)) := by simp [A,mulVec,dotProduct]
      _ = _ := eA.sum_comp (fun j=>B i j*z (eA.symm j))
  have hCK (z : Coord s k→ℤ) : C *ᵥ z=D *ᵥ (z∘eD.symm) := by
    funext i
    calc
      _ = ∑ j,D i (eD j)*z (eD.symm (eD j)) := by simp [C,mulVec,dotProduct]
      _ = _ := eD.sum_comp (fun j=>D i j*z (eD.symm j))
  let p : Coord a k→Coord s k := eD.symm∘π∘eA
  have hp : Function.Surjective p := eD.symm.surjective.comp (hπ.comp eA.surjective)
  let u : Coord a k→ℤ := σ∘eA
  have hu : ∀ i,(u i).natAbs=1 := fun i=>hσ _
  have hK (z : Coord a k→ℤ) : A *ᵥ z=0 ↔
      ∃ w : Coord s k→ℤ,C *ᵥ w=0 ∧ ∀ i,z i=u i*w (p i) := by
    rw [hAK,hBR,hker]
    constructor
    · rintro ⟨w,hw,he⟩
      refine ⟨w∘eD,?_,?_⟩
      · rw [hCK]; have H : (w∘eD)∘eD.symm=w := by funext i; simp
        rwa [H]
      · intro i; simpa [p,u] using he (eA i)
    · rintro ⟨w,hw,he⟩
      refine ⟨w∘eD.symm,by rwa [hCK] at hw,?_⟩
      intro i; simpa [p,u] using he (eA.symm i)
  have hCapC : ∀ f : Fin s→Coord s k,(Matrix.of (fun i j=>C i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ :=
    fun f=>hcap (eD∘f)
  have hAttC : ∃ f : Fin s→Coord s k,(Matrix.of (fun i j=>C i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ := by
    obtain ⟨f,hf⟩:=hatt; exact ⟨eD.symm∘f,by simpa [C] using hf⟩
  refine ⟨a,eA,A,hA,?_,
    signed_kernel_full_minor_cap_transfer A hA C hC p hp u hu hK Δ hCapC,
    signed_kernel_full_minor_attainment_transfer A hA C hC p hp u hu hK Δ hΔ hAttC⟩
  intro z w
  have H := hBR ((z-w)∘eA.symm)
  rw [←hAK,mulVec_sub,sub_eq_zero] at H
  change _ ↔ R *ᵥ ((z∘eA.symm)-(w∘eA.symm))=0 at H
  rwa [mulVec_sub,sub_eq_zero] at H

/-- The same transfer with explicit forced-zero coordinates added to
the source and copied into the raw support. Rank and nullity are
arbitrary; every forced-zero index is included in the copy map. -/
theorem signed_copy_zero_padded_raw_intrinsic {r s k Δ : ℕ}
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (R : Matrix (Fin r) I ℤ) (D : Matrix (Fin s) T ℤ)
    (hD : Function.Surjective D.mulVec) (hT : Fintype.card T=s+k)
    (π : I→T⊕Z) (hπ : Function.Surjective π)
    (σ : I→ℤ) (hσ : ∀ i,(σ i).natAbs=1)
    (hker : ∀ z : I→ℤ,R *ᵥ z=0 ↔
      ∃ w : T→ℤ,D *ᵥ w=0 ∧ ∀ i,z i=σ i*(Sum.elim w (fun _=>0)) (π i))
    (hΔ : 0<Δ)
    (hcap : ∀ f : Fin s→T,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ)
    (hatt : ∃ f : Fin s→T,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ) :
    ∃ (a : ℕ) (e : Coord a k≃I) (A : Matrix (Fin a) (Coord a k) ℤ),
      Function.Surjective A.mulVec ∧
      (∀ z w : Coord a k→ℤ,A *ᵥ z=A *ᵥ w ↔ R *ᵥ (z∘e.symm)=R *ᵥ (w∘e.symm)) ∧
      (∀ f : Fin a→Coord a k,(Matrix.of (fun i j=>A i (f j)) : Matrix (Fin a) (Fin a) ℤ).det.natAbs≤Δ) ∧
      ∃ f : Fin a→Coord a k,(Matrix.of (fun i j=>A i (f j)) : Matrix (Fin a) (Fin a) ℤ).det.natAbs=Δ := by
  classical
  let p := Fintype.card Z
  let P := zeroPad D p
  have hPcard : Fintype.card (ZeroColumns T p)=(s+p)+k := by
    rw [zeroColumns_card,hT]; omega
  let O := Set.range (zeroOldIndex T p)
  let eOld : T≃O := Equiv.ofInjective _ (zeroOldIndex_injective _ _)
  letI : Fintype O := Fintype.ofFinite _
  letI : Fintype (Oᶜ : Set (ZeroColumns T p)) := Fintype.ofFinite _
  have hO : Fintype.card O=s+k := by rw [←Fintype.card_congr eOld,hT]
  have HC := Fintype.card_congr (Equiv.Set.sumCompl O)
  have hOC : Fintype.card (Oᶜ : Set (ZeroColumns T p))=p := by
    rw [Fintype.card_sum,hO,hPcard] at HC
    omega
  let eZero : Z≃(Oᶜ : Set (ZeroColumns T p)) :=
    Fintype.equivOfCardEq (by change p=_; exact hOC.symm)
  let enc : T⊕Z≃ZeroColumns T p :=
    (eOld.sumCongr eZero).trans (Equiv.Set.sumCompl O)
  have heOld (j : T) : enc (Sum.inl j)=zeroOldIndex T p j := rfl
  have heZero (j : Z) : enc (Sum.inr j)∉O := (eZero j).2
  have hPadRepr (v : ZeroColumns T p→ℤ) :
      P *ᵥ v=0 ↔ ∃ w : T→ℤ,D *ᵥ w=0 ∧
        ∀ q,v (enc q)=(Sum.elim w (fun _=>0)) q := by
    rw [zero_pad_kernel_iff]
    constructor
    · rintro ⟨hv,hz⟩
      refine ⟨v∘zeroOldIndex T p,hv,?_⟩
      intro q; cases q with
      | inl j=>rw [heOld]; rfl
      | inr j=>exact hz _ (heZero j)
    · rintro ⟨w,hw,he⟩
      have H : v∘zeroOldIndex T p=w := by
        funext j; simpa only [heOld,Function.comp_apply,Sum.elim_inl] using he (Sum.inl j)
      refine ⟨by rw [H]; exact hw,?_⟩
      intro j hj
      let q := enc.symm j
      have Hq : enc q=j := enc.apply_symm_apply j
      have HH := he q
      rw [Hq] at HH
      cases hq : q with
      | inl i=>
        exfalso; apply hj
        exact ⟨i,by rw [←Hq,hq,heOld]⟩
      | inr i=>simpa [hq] using HH
  have hK (z : I→ℤ) : R *ᵥ z=0 ↔
      ∃ v : ZeroColumns T p→ℤ,P *ᵥ v=0 ∧ ∀ i,z i=σ i*v ((enc∘π) i) := by
    rw [hker]
    constructor
    · rintro ⟨w,hw,he⟩
      let v : ZeroColumns T p→ℤ := (Sum.elim w (fun _=>0))∘enc.symm
      refine ⟨v,(hPadRepr v).mpr ⟨w,hw,fun q=>by simp [v]⟩,?_⟩
      intro i; simpa [v] using he i
    · rintro ⟨v,hv,he⟩
      obtain ⟨w,hw,hh⟩ := (hPadRepr v).mp hv
      refine ⟨w,hw,?_⟩
      intro i; rw [he]; exact congrArg (fun x=>σ i*x) (hh (π i))
  exact raw_signed_copy_intrinsic R P (zero_pad_surjective D hD p) hPcard
    (enc∘π) (enc.surjective.comp hπ) σ hσ hK hΔ
    (zero_pad_full_minor_cap D Δ hcap p)
    (zero_pad_full_minor_attainment D Δ hatt p)

#print axioms raw_signed_copy_intrinsic
#print axioms signed_copy_zero_padded_raw_intrinsic
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRawSignedCopy
