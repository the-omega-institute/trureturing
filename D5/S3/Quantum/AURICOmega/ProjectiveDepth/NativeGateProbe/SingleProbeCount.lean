/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/SingleProbeCount
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact native projective output counts by common rotation group order. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeGroupOrder
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations (rightFrame)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame (outputLabel_projects)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.SingleProbeCount

private def rationalObservation (q : ℍ[ℚ]) (a : Address) : ProjectiveReadout ℚ :=
  rationalEndpoint (trigramAddress a) q

private def realObservation (q : ℍ[ℝ]) (a : Address) : ProjectiveReadout ℝ :=
  realEndpoint (trigramAddress a) q

private theorem representative_unit : projectiveHurwitz neutral = 1 := rfl

private theorem relative_label_present : ∀ x y : Fin 8,
    ∃ l : Side, sameProjectiveClass (star (trigram x) * trigram y) (projectiveHurwitz l) := by
  decide +kernel

private theorem trigram_relative_identity : ∀ x y : Fin 8,
    sameProjectiveClass (star (trigram x) * trigram y) 1 → x = y := by
  decide +kernel

private theorem sameClass_symm {a b : ℍ[ℚ]} (h : sameProjectiveClass a b) :
    sameProjectiveClass b a := by
  have hab : a = b ∨ a = -b := of_decide_eq_true h
  apply decide_eq_true
  exact (signSetoid ℚ).symm hab

private theorem sameClass_trans {a b c : ℍ[ℚ]} (h : sameProjectiveClass a b)
    (h' : sameProjectiveClass b c) : sameProjectiveClass a c := by
  have hab : a = b ∨ a = -b := of_decide_eq_true h
  have hbc : b = c ∨ b = -c := of_decide_eq_true h'
  apply decide_eq_true
  exact (signSetoid ℚ).trans hab hbc

private theorem physical_collision_match {q : ℍ[ℚ]} {a b : Address} {l r : Side}
    (hl : sameProjectiveClass (star (trigram a.1) * trigram b.1) (projectiveHurwitz l))
    (hr : sameProjectiveClass (star (trigram a.2) * trigram b.2) (projectiveHurwitz r)) :
    rationalObservation q a = rationalObservation q b ↔
      sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q) := by
  let L := star (trigram a.1) * trigram b.1
  let R := star (trigram a.2) * trigram b.2
  have H (e : rationalObservation q a = rationalObservation q b) :
      sameProjectiveClass (endpoint q a) (endpoint q b) := by
    apply decide_eq_true
    exact Quotient.exact e
  have hl' : sameProjectiveClass (L*q) (projectiveHurwitz l*q) := by
    simpa only [one_mul] using projective_mul_transport 1 q hl
  have hr' : sameProjectiveClass (q*R) (q*projectiveHurwitz r) := by
    simpa only [mul_one] using projective_mul_transport q 1 hr
  constructor
  · intro e
    have hh : sameProjectiveClass (q*R) (L*q) :=
      (probe_fiber_iff q (trigramAddress a) (trigramAddress b)).mp (H e)
    exact sameClass_trans (sameClass_symm hr') (sameClass_trans hh hl')
  · intro h
    have hh := sameClass_trans hr' (sameClass_trans h (sameClass_symm hl'))
    have e := (probe_fiber_iff q (trigramAddress a) (trigramAddress b)).mpr hh
    have hs : endpoint q a = endpoint q b ∨ endpoint q a = -endpoint q b := of_decide_eq_true e
    exact Quotient.sound (s := signSetoid ℚ) hs

private theorem rationalObservation_inj_of_commonGroup_one {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 1) : Function.Injective (rationalObservation q) := by
  intro a b hab
  obtain ⟨l,hl⟩ := relative_label_present a.1 b.1
  obtain ⟨r,hr⟩ := relative_label_present a.2 b.2
  have hm := (physical_collision_match hl hr).mp hab
  have mr : r ∈ commonGroup q := mem_filter.mpr ⟨mem_univ _,l,hm⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp hs
  have hneutral : neutral ∈ commonGroup q := common_identity_mem q
  have rr : r = neutral := by
    rw [hx,mem_singleton] at mr hneutral
    exact mr.trans hneutral.symm
  subst r
  rw [representative_unit, mul_one] at hm
  rw [representative_unit] at hr
  have hlpure : sameProjectiveClass (projectiveHurwitz l) 1 := by
    have h := projective_mul_transport 1 q⁻¹ (sameClass_symm hm)
    simpa only [one_mul, mul_assoc, mul_inv_cancel₀ hq, mul_one] using h
  exact Prod.ext (trigram_relative_identity a.1 b.1 (sameClass_trans hl hlpure))
    (trigram_relative_identity a.2 b.2 hr)

private theorem zero_right_matches {q : ℍ[ℚ]} (hq : q ≠ 0) {a b : Address} {l : Side}
    (hl : sameProjectiveClass (star (trigram a.1) * trigram b.1) (projectiveHurwitz l))
    (hr : sameProjectiveClass (star (trigram a.2) * trigram b.2) 1)
    (h : sameProjectiveClass q (projectiveHurwitz l*q)) : a = b := by
  have hc := projective_mul_transport 1 q⁻¹ (sameClass_symm h)
  have hl' : sameProjectiveClass (projectiveHurwitz l) 1 := by
    simpa only [one_mul,mul_assoc,mul_inv_cancel₀ hq,mul_one] using hc
  exact Prod.ext (trigram_relative_identity _ _ (sameClass_trans hl hl'))
    (trigram_relative_identity _ _ hr)

private theorem axis_label_cases : ∀ r : Side, rotationResidue r = 0 → r ≠ neutral →
    ∃ i : Fin 3, r = .inl i.succ := by decide +kernel

private theorem axis_right_shift : ∀ p : Fin 8 × Fin 3,
    ∃! w : Fin 8, sameProjectiveClass (star (trigram p.1) * trigram w)
      (projectiveHurwitz (.inl p.2.succ)) := by
  have hc : ∀ p : Fin 8 × Fin 3,
      (univ.filter (fun w : Fin 8 => sameProjectiveClass (star (trigram p.1) * trigram w)
        (projectiveHurwitz (.inl p.2.succ)))).card = 1 := by
    decide +kernel
  intro p
  simpa only [mem_filter,mem_univ,true_and] using card_eq_one_iff_existsUnique.mp (hc p)

private theorem axis_shift_moves : ∀ p : Fin 8 × Fin 3,
    ¬sameProjectiveClass (star (trigram p.1) * trigram p.1)
      (projectiveHurwitz (.inl p.2.succ)) := by decide +kernel

private theorem matched_left_unique {q : ℍ[ℚ]} (hq : q ≠ 0) {r l l' : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q))
    (h' : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l' * q)) : l = l' := by
  have label_unique : ∀ p : Side × Side,
      sameProjectiveClass (projectiveHurwitz p.1) (projectiveHurwitz p.2) →
        p.1 = p.2 := by decide +kernel
  apply label_unique (l,l')
  have hc := projective_mul_transport 1 q⁻¹ (sameClass_trans (sameClass_symm h) h')
  simpa only [one_mul,mul_assoc,mul_inv_cancel₀ hq,mul_one] using hc

/-- Every native address has a fiber of exactly two when the common rotations
consist of the identity and one half-turn. -/
private theorem common_two_fibers {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card = 2)
    (a : Address) :
    ∃ b : Address, a ≠ b ∧ ∀ p : Address, rationalObservation q a = rationalObservation q p ↔
      p = a ∨ p = b := by
  have hcard : ({neutral} : Finset Side).card < (commonGroup q).card := by simp [hs]
  obtain ⟨r,hr,hrn⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hrne : r ≠ neutral := by simpa only [mem_singleton] using hrn
  have heq : commonGroup q = {neutral,r} := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact common_identity_mem q
      · have h : j = r := mem_singleton.mp hj
        rwa [h]
    · simpa [card_insert_of_notMem,Ne.symm hrne] using hs.le
  have hz : rotationResidue r = 0 := commonGroup_small_residue hs.le hr
  obtain ⟨i,hi⟩ := axis_label_cases r hz hrne
  subst r
  obtain ⟨j,hmatch⟩ := common_axis_match hq hr
  obtain ⟨c,hc,hcu⟩ := axis_right_shift (a.1,j)
  obtain ⟨d,hd,hdu⟩ := axis_right_shift (a.2,i)
  let b : Address := (c,d)
  refine ⟨b, ?_, ?_⟩
  · intro ab
    have eq : a.2 = d := congrArg Prod.snd ab
    rw [← eq] at hd
    exact axis_shift_moves (a.2,i) hd
  · intro p
    constructor
    · intro h
      obtain ⟨l,hl⟩ := relative_label_present a.1 p.1
      obtain ⟨r,hr'⟩ := relative_label_present a.2 p.2
      have hm := (physical_collision_match hl hr').mp h
      have hrmem : r ∈ commonGroup q := mem_filter.mpr ⟨mem_univ _,l,hm⟩
      rw [heq] at hrmem
      rcases mem_insert.mp hrmem with hr₀ | hr₁
      · subst r
        rw [representative_unit] at hm hr'
        rw [mul_one] at hm
        exact Or.inl (zero_right_matches hq hl hr' hm).symm
      · have rid : r = (.inl i.succ : Side) := mem_singleton.mp hr₁
        subst r
        have lid : l = (.inl j.succ : Side) := matched_left_unique hq hm hmatch
        subst l
        exact Or.inr (Prod.ext (hcu _ hl) (hdu _ hr'))
    · rintro (rfl | rfl)
      · rfl
      · exact (physical_collision_match (q := q) (a := a) (b := b)
          (l := .inl j.succ) (r := .inl i.succ) hc hd).mpr hmatch

private theorem native_route_iff : ∀ q : Side,
    rotationResidue q ≠ 0 ↔ ∃ i : Fin 8, q = .inr i := by
  decide +kernel

private theorem pair_native_residue : ∀ r : Fin 8, rotationResidue (.inr r) ≠ 0 := by
  decide +kernel

private theorem trigramAddress_inj : Function.Injective trigramAddress := by
  intro a b h
  exact Prod.ext (Sum.inr_injective (congrArg Prod.fst h))
    (Sum.inr_injective (congrArg Prod.snd h))

private theorem residue_choice : ∀ r r' : ZMod 3, r ≠ 0 → r' ≠ 0 → r' ≠ r → r' = -r := by
  decide +kernel

private theorem alternate_left_nonzero : ∀ σ l r : ZMod 3,
    (σ = 1 ∨ σ = -1) → l ≠ 0 → r ≠ 0 →
      (l+σ*((-r)-r) ≠ 0 ↔ l = σ*r) := by
  decide +kernel

private theorem residue_neq_neg : ∀ r : ZMod 3, r ≠ 0 → -r ≠ r := by
  decide +kernel

private theorem observation_iff {q : ℍ[ℚ]} {a b : Address} :
    rationalObservation q a = rationalObservation q b ↔
      sameProjectiveClass (probeOutput q (trigramAddress a)) (probeOutput q (trigramAddress b)) := by
  constructor
  · intro h
    apply decide_eq_true
    exact Quotient.exact h
  · intro h
    have e : endpoint q a = endpoint q b ∨ endpoint q a = -endpoint q b := of_decide_eq_true h
    exact Quotient.sound (s := signSetoid ℚ) e

private theorem endpoint_refl (q : ℍ[ℚ]) (p : Side × Side) :
    sameProjectiveClass (probeOutput q p) (probeOutput q p) := by
  apply decide_eq_true
  exact Or.inl rfl

local instance : DecidableEq (ProjectiveReadout ℚ) := Classical.decEq _

/-- A common third-turn pairs an address precisely when its left residue equals
the oriented right residue. Every other native address forms a singleton. -/
private theorem common_three_fibers {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hc : (commonGroup q).card = 3) :
    ∃ σ : ZMod 3, (σ = 1 ∨ σ = -1) ∧ ∀ a : Address,
      ((Finset.univ : Finset Address).filter (fun b => rationalObservation q a =
        rationalObservation q b)).card =
        if rotationResidue (.inr a.1) = σ * rotationResidue (.inr a.2) then 2 else 1 := by
  obtain ⟨σ,hσ,ori,fibers⟩ := orderThree_probe_fiber_by_right_residue hq hc
  refine ⟨σ,hσ,?_⟩
  intro a
  let p := trigramAddress a
  let l := rotationResidue p.1
  let r := rotationResidue p.2
  have hl : l ≠ 0 := pair_native_residue a.1
  have hr : r ≠ 0 := pair_native_residue a.2
  obtain ⟨p0, hp0, hp0_unique⟩ := fibers p r
  obtain ⟨p1, hp1, hp1_unique⟩ := fibers p (-r)
  have hp0_eq : p0 = p := (hp0_unique p ⟨endpoint_refl q p, rfl⟩).symm
  have h₁ : rotationResidue p1.1 = l+σ*((-r)-r) := by
    rw [ori p p1 hp1.1, hp1.2]
  have hsub (b : Address) (h : rationalObservation q a = rationalObservation q b) :
      trigramAddress b = p ∨ trigramAddress b = p1 := by
    have hmatch := observation_iff.mp h
    by_cases htest : rotationResidue (.inr b.2) = r
    · have he := hp0_unique (trigramAddress b) ⟨hmatch,htest⟩
      exact Or.inl (he.trans hp0_eq)
    · exact Or.inr (hp1_unique (trigramAddress b)
        ⟨hmatch,residue_choice r _ hr (pair_native_residue b.2) htest⟩)
  change ((Finset.univ : Finset Address).filter _).card = if l = σ*r then 2 else 1
  by_cases hh : l = σ*r
  · rw [ite_eq_left hh]
    have hc₁ : rotationResidue p1.1 ≠ 0 := by
      rw [h₁]
      exact (alternate_left_nonzero σ l r hσ hl hr).mpr hh
    have hc₂ : rotationResidue p1.2 ≠ 0 := by rw [hp1.2]; exact neg_ne_zero.mpr hr
    obtain ⟨c,hc⟩ := (native_route_iff p1.1).mp hc₁
    obtain ⟨d,hd⟩ := (native_route_iff p1.2).mp hc₂
    let b : Address := (c,d)
    have hp1b : p1 = trigramAddress b := Prod.ext hc hd
    have hab : a ≠ b := by
      intro h
      have e := congrArg (fun x : Address => rotationResidue (.inr x.2)) h
      have eb : rotationResidue (.inr b.2) = -r := by
        change rotationResidue (.inr d) = -r
        rw [← hd,hp1.2]
      exact (residue_neq_neg r hr) ((e.trans eb).symm)
    have hfilter : ((Finset.univ : Finset Address).filter
        (fun b => rationalObservation q a = rationalObservation q b)) = {a,b} := by
      ext w
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_,h⟩
        rcases hsub w h with h' | h'
        · exact Or.inl (trigramAddress_inj h')
        · exact Or.inr (trigramAddress_inj (h'.trans hp1b))
      · rintro (rfl | rfl)
        · exact ⟨mem_univ _,rfl⟩
        · refine ⟨mem_univ _,observation_iff.mpr ?_⟩
          rw [← hp1b]
          exact hp1.1
    rw [hfilter,card_insert_of_notMem (by simpa only [mem_singleton] using hab),card_singleton]
  · rw [ite_eq_right hh]
    have hbad : rotationResidue p1.1 = 0 := by
      rw [h₁]
      exact not_ne_iff.mp ((alternate_left_nonzero σ l r hσ hl hr).not.mpr hh)
    have hfilter : ((Finset.univ : Finset Address).filter
        (fun b => rationalObservation q a = rationalObservation q b)) = {a} := by
      ext w
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_,hw⟩
        rcases hsub w hw with h | h
        · exact trigramAddress_inj h
        · have he := congrArg (fun x : Side × Side => rotationResidue x.1) h
          exact False.elim (pair_native_residue w.1 (he.trans hbad))
      · rintro rfl
        exact ⟨mem_univ _,rfl⟩
    rw [hfilter,card_singleton]

private theorem rightFrame_leftInverse (q : ℍ[ℚ]) (hq : q ≠ 0) :
    Function.LeftInverse (rightFrame q⁻¹) (rightFrame q) := by
  intro o
  refine Quotient.inductionOn o ?_
  intro w
  change signQuotient ((w*q)*q⁻¹) = signQuotient w
  rw [mul_assoc,mul_inv_cancel₀ hq,mul_one]

private theorem native_first_distinct :
    (univ.image (outputLabel neutral)).card = 12 := by decide +kernel

private theorem representations_injective : Function.Injective
    (fun h : Side => signQuotient (projectiveHurwitz h)) := by
  have unique : ∀ p : Side × Side,
      sameProjectiveClass (projectiveHurwitz p.1) (projectiveHurwitz p.2) → p.1 = p.2 := by
    decide +kernel
  intro a b h
  apply unique (a,b)
  apply decide_eq_true
  exact Quotient.exact h

private theorem preserves_native {f : Side ≃ Side}
    (preserves : ∀ n r, sideLawAfterMore n (f r) = sideLawAfterMore n r) (r : Fin 8) :
    ∃ s : Fin 8, f (.inr r) = .inr s := by
  have h : oneStepSideLaw (f (.inr r)) = oneStepSideLaw (.inr r) := preserves 0 _
  cases eq : f (.inr r) with
  | inl s => rw [eq] at h; norm_num [oneStepSideLaw] at h
  | inr s => exact ⟨s,rfl⟩

private def nativeRestriction {f : Side ≃ Side}
    (preserves : ∀ n r, sideLawAfterMore n (f r) = sideLawAfterMore n r) : Fin 8 ≃ Fin 8 := by
  let a (r : Fin 8) := Classical.choose (preserves_native preserves r)
  have ha (r : Fin 8) : f (.inr r) = .inr (a r) :=
    Classical.choose_spec (preserves_native preserves r)
  have hinj : Function.Injective a := by
    intro u v h
    apply Sum.inr_injective
    apply f.injective
    rw [ha u,ha v,h]
  exact Equiv.ofBijective a ⟨hinj,Finite.surjective_of_injective hinj⟩

private theorem nativeRestriction_matches {f : Side ≃ Side}
    (preserves : ∀ n r, sideLawAfterMore n (f r) = sideLawAfterMore n r) (r : Fin 8) :
    f (.inr r) = .inr (nativeRestriction preserves r) :=
  Classical.choose_spec (preserves_native preserves r)

/-- A normalizing preparation has the same twelve native address records as
the identity after an invertible frame change. -/
private theorem full_group_outputs {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hfull : (commonGroup q).card = 12) :
    (univ.image (rationalObservation q)).card = 12 := by
  obtain ⟨f,hf,frame⟩ := full_common_relabel hq hfull
  let changeAddress : Address ≃ Address := (Equiv.refl (Fin 8)).prodCongr (nativeRestriction hf)
  let out (a : Address) :=
    rightFrame q (signQuotient (projectiveHurwitz (outputLabel neutral a)))
  have hEq (a : Address) : rationalObservation q a = out (changeAddress a) := by
    have hf' := frame (trigramAddress a)
    change sameProjectiveClass (endpoint q a)
      (probeOutput 1 ((.inr a.1),f (.inr a.2)) * q) at hf'
    rw [nativeRestriction_matches hf a.2] at hf'
    have h : (trigramAddress (changeAddress a)) = (.inr a.1,.inr (nativeRestriction hf a.2)) := rfl
    have good : sameProjectiveClass (endpoint q a)
        (probeOutput 1 (trigramAddress (changeAddress a)) * q) := by
      rw [h]
      exact hf'
    have sign : endpoint q a = probeOutput 1 (trigramAddress (changeAddress a))*q ∨
        endpoint q a = -(probeOutput 1 (trigramAddress (changeAddress a))*q) :=
      of_decide_eq_true good
    refine (Quotient.sound (s := signSetoid ℚ) sign).trans ?_
    exact congrArg (rightFrame q) (outputLabel_projects neutral (changeAddress a))
  have himage : (univ.image (rationalObservation q)) = (univ.image out) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,_,e⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨changeAddress a, mem_univ _, (hEq a).symm.trans e⟩
    · intro hp
      obtain ⟨a,_,e⟩ := mem_image.mp hp
      obtain ⟨b,rfl⟩ := changeAddress.surjective a
      exact mem_image.mpr ⟨b, mem_univ _, (hEq b).trans e⟩
  rw [himage]
  change (univ.image ((rightFrame q ∘ fun h => signQuotient (projectiveHurwitz h)) ∘
    outputLabel neutral)).card = 12
  rw [← image_image]
  exact (card_image_of_injective _ ((rightFrame_leftInverse q hq).injective.comp
    representations_injective)).trans native_first_distinct


private theorem count_with_singletons_and_pairs {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (s : ℕ) (h : ∀ a : A, (univ.filter (fun a' => f a' = f a)).card ∈ ({1,2} : Set ℕ))
    (hs : (univ.filter (fun a => (univ.filter (fun a' => f a' = f a)).card = 1)).card = s) :
    2*(univ.image f).card = Fintype.card A+s := by
  classical
  let R := univ.image f
  let multiplicity (b : B) := (univ.filter (fun a => f a = b)).card
  let singletonAddresses : Finset A := univ.filter (fun a => multiplicity (f a) = 1)
  have hx (b : B) (hb : b ∈ R) : multiplicity b = 1 ∨ multiplicity b = 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    simpa [multiplicity] using h x
  have total := Finset.card_eq_sum_card_image f (univ : Finset A)
  change (univ : Finset A).card = ∑ b ∈ R, multiplicity b at total
  have hm : (univ.filter (fun a => multiplicity (f a) = 1)).card =
      ∑ b ∈ R, if multiplicity b = 1 then 1 else 0 := by
    have all (a : A) (ha : a ∈ singletonAddresses) : f a ∈ R := mem_image_of_mem f (mem_univ _)
    have disjointCounting := Finset.card_eq_sum_card_fiberwise all
    change (univ.filter (fun a => multiplicity (f a) = 1)).card = _
    rw [show (univ.filter (fun a => multiplicity (f a) = 1) : Finset A) = singletonAddresses from rfl,
      disjointCounting]
    apply Finset.sum_congr rfl
    intro b _
    have hfilter : (singletonAddresses.filter (fun a => f a = b)) =
        if multiplicity b = 1 then univ.filter (fun a => f a = b) else ∅ := by
      ext a
      by_cases hb : multiplicity b = 1
      · simp [singletonAddresses,hb]
        intro ea
        simpa [ea] using hb
      · simp [singletonAddresses,hb]
        intro ha ea
        exact hb (ea ▸ ha)
    rw [hfilter]
    split
    next hh => exact hh
    next => simp
  change singletonAddresses.card = s at hs
  change singletonAddresses.card = _ at hm
  rw [hs] at hm
  rw [← card_univ, total, hm, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ R, 2 := by change 2 * R.card = _; simp [Nat.mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rcases hx b hb with hcard | hcard <;> simp [hcard]

private theorem common_group_one_count {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 1) : (univ.image (rationalObservation q)).card = 64 := by
  rw [card_image_of_injective _ (rationalObservation_inj_of_commonGroup_one hq hs),
    card_univ, Fintype.card_prod]
  decide

private theorem common_group_two_count {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 2) : (univ.image (rationalObservation q)).card = 32 := by
  have fibers (a : Address) :
      (univ.filter (fun b => rationalObservation q b = rationalObservation q a)).card = 2 := by
    obtain ⟨b,hab,hwire⟩ := common_two_fibers hq hs a
    have e : (univ.filter (fun x => rationalObservation q x = rationalObservation q a)) = {a,b} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      rw [eq_comm]
      exact hwire x
    rw [e,card_insert_of_notMem (by simpa only [mem_singleton] using hab),card_singleton]
  have hmulti := count_with_singletons_and_pairs (rationalObservation q) 0
    (fun a => by rw [fibers]; simp) (by simp [fibers])
  have hd : Fintype.card Address = 64 := by decide
  rw [hd] at hmulti
  omega

private theorem common_three_singleton_addresses : ∀ σ : ZMod 3,
    (σ = 1 ∨ σ = -1) →
      (univ.filter (fun a : Address => rotationResidue (.inr a.1) ≠ σ*rotationResidue (.inr a.2))).card =
        32 := by decide +kernel

private theorem common_group_three_count {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 3) : (univ.image (rationalObservation q)).card = 48 := by
  obtain ⟨σ,hσ,h⟩ := common_three_fibers hq hs
  have fibers (a : Address) :
      (univ.filter (fun b => rationalObservation q b = rationalObservation q a)).card =
      if rotationResidue (.inr a.1) = σ*rotationResidue (.inr a.2) then 2 else 1 := by
    have e : (univ.filter (fun b => rationalObservation q b = rationalObservation q a)) =
        (univ.filter (fun b => rationalObservation q a = rationalObservation q b)) := by
      ext b
      simp only [mem_filter,mem_univ,true_and]
      exact eq_comm
    rw [e]
    exact h a
  have hall (a : Address) :
      (univ.filter (fun b => rationalObservation q b = rationalObservation q a)).card ∈ ({1,2} : Set ℕ) := by
    rw [fibers]
    split <;> simp
  have hone :
      (univ.filter (fun a => (univ.filter (fun b => rationalObservation q b =
        rationalObservation q a)).card = 1)).card = 32 := by
    have e : (univ.filter (fun a => (univ.filter (fun b => rationalObservation q b =
        rationalObservation q a)).card = 1)) =
        (univ.filter (fun a : Address => rotationResidue (.inr a.1) ≠ σ*rotationResidue (.inr a.2))) := by
      ext a
      simp only [mem_filter,mem_univ,true_and,fibers]
      split <;> simp_all
    rw [e]
    exact common_three_singleton_addresses σ hσ
  have hmulti := count_with_singletons_and_pairs (rationalObservation q) 32 hall hone
  have hd : Fintype.card Address = 64 := by decide
  rw [hd] at hmulti
  omega

private theorem finite_image_card_of_same_fibers {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z) (same : ∀ x x', f x = f x' ↔ g x = g x') :
    (univ.image f).card = (univ.image g).card := by
  let source := (univ : Finset X).image f
  let w (y : Y) (hy : y ∈ source) : X := Classical.choose (mem_image.mp hy)
  have hf (y : Y) (hy : y ∈ source) : f (w y hy) = y :=
    (Classical.choose_spec (mem_image.mp hy)).2
  apply Finset.card_bij (fun y hy => g (w y hy))
  · intro y hy
    exact mem_image_of_mem _ (mem_univ _)
  · intro y hy y' hy' h
    have hh := (same (w y hy) (w y' hy')).mpr h
    rw [hf y hy, hf y' hy'] at hh
    exact hh
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hx : f x ∈ source := mem_image_of_mem _ (mem_univ _)
    exact ⟨f x,hx,(same (w (f x) hx) x).mp (hf (f x) hx)⟩

local instance : DecidableEq (ProjectiveReadout ℝ) := Classical.decEq _

open D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers

/-- Every real preparation's native endpoint count is determined by the
number of tetrahedral rotations common to its two frames. -/
theorem real_common_group_distinct_outputs {q : ℍ[ℝ]} (hq : q ≠ 0) :
    let order := (realCommonGroup q).card
    let outputs := (univ.image (realObservation q)).card
    (order = 1 ∧ outputs = 64) ∨ (order = 2 ∧ outputs = 32) ∨
      (order = 3 ∧ outputs = 48) ∨ (order = 12 ∧ outputs = 12) := by
  obtain ⟨w,hw,same⟩ := real_probe_fibers_rational q hq
  have hgroup := common_group_of_fibers same
  have houtputs := finite_image_card_of_same_fibers (realObservation q) (rationalObservation w)
    (fun a b => (same (trigramAddress a) (trigramAddress b)).symm)
  dsimp only
  rw [hgroup,houtputs]
  rcases CommonProbeGroupOrder.commonGroup_card_cases hw with h | h | h | h
  · exact Or.inl ⟨h,common_group_one_count hw h⟩
  · exact Or.inr (Or.inl ⟨h,common_group_two_count hw h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,common_group_three_count hw h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,full_group_outputs hw h⟩))

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.SingleProbeCount
