/- GID: D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedCayleyQuotient
   mirror-E: none(waiver:finite-marked-cayley-quotient)
   anchors: []
   utility: none
   digest: Exact reflection-negative fixed class lifting and marked genus visibility under Cayley augmentation. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Tactic.Abel

namespace D5.S3.Arith.CyclotomicFields.MarkedCayleyQuotient

/-- For a marked quotient by fixed classes, the negative reflection part
of the fixed quotient is read exactly by the positive marked augmentation
image. No subgroup disjointness, uniqueness or saturation is assumed.
The Cayley anticommutation is supplied by the existing actual rotation law.
The ordinary relative-unit action is reversed only in the written
number-field attachment. -/
theorem marked_cayley_negative_fixed_lift {A Q : Type*}
    [AddCommGroup A] [AddCommGroup Q]
    (σ : A ≃+ A) (τ Y : A →+ A) (H : AddSubgroup A)
    (q : A →+ Q) (T Z : Q →+ Q)
    (hker : ∀ a : A, q a=0 ↔ a∈H)
    (honto : Function.Surjective q)
    (hτ : ∀ a, τ (τ a)=a)
    (hconj : ∀ a, τ (σ a)=σ.symm (τ a))
    (hcayley : ∀ a, σ a-a=σ (Y a)+Y a)
    (hplus : Function.Injective (fun a : A => σ a+a))
    (hcommτ : ∀ a, T (q a)=q (τ a))
    (hcommY : ∀ a, Z (q a)=q (Y a))
    (h2A : Function.Bijective (fun a : A => a+a))
    (h2Q : Function.Injective (fun x : Q => x+x))
    (hH : ∀ a∈H,Y a=0)
    (habs : ∀ a : A,Y a=0 → τ a= -a → a∈H) :
    (∀ h : A,
      (h∈H ∧ τ h=h ∧ (∃ a : A,Y a=h)) ↔
      ∃! x : Q,Z x=0 ∧ T x= -x ∧ ∃ a : A,q a=x ∧ Y a=h) ∧
    ((∀ h∈H,τ h=h → (∃ a : A,Y a=h) → h=0) ↔
      ∀ x : Q,Z x=0 → T x= -x → x=0) := by
  have hanti (a : A) : τ (Y a)= -Y (τ a) :=
    OrdinaryGoldenGenus.reflection_anticommutes_with_cayley σ τ Y hconj hcayley hplus a
  have hanti' (a : A) : Y (τ a)= -τ (Y a) := by rw [hanti,neg_neg]
  have hzero (a : A) (hz : Y a=0) (ht : T (q a)= -(q a)) : q a=0 := by
    have hYa : Y (a-τ a)=0 := by rw [map_sub,hanti',hz,map_zero,neg_zero,sub_zero]
    have hτa : τ (a-τ a)= -(a-τ a) := by rw [map_sub,hτ]; abel
    have hq : q (a-τ a)=0 := (hker _).mpr (habs _ hYa hτa)
    have h2 : q a+q a=0 := by
      rw [map_sub,←hcommτ,ht] at hq
      simpa only [sub_neg_eq_add] using hq
    apply h2Q
    change q a+q a=(0:Q)+0
    rw [h2,zero_add]
  have hread (x : Q) (a : A) (hx : Z x=0) (ht : T x= -x) (ha : q a=x) :
      Y a∈H ∧ τ (Y a)=Y a := by
    have hh : Y a∈H := (hker _).mp (by rw [←hcommY,ha,hx])
    have hsum : τ a+a∈H := (hker _).mp (by rw [map_add,←hcommτ,ha,ht,neg_add_cancel])
    have he := hH _ hsum
    rw [map_add,hanti'] at he
    refine ⟨hh,?_⟩
    calc
      τ (Y a) = τ (Y a)+0 := by abel
      _ = τ (Y a)+(-τ (Y a)+Y a) := by rw [he]
      _ = Y a := by abel
  have hmain : ∀ h : A,
      (h∈H ∧ τ h=h ∧ (∃ a : A,Y a=h)) ↔
      ∃! x : Q,Z x=0 ∧ T x= -x ∧ ∃ a : A,q a=x ∧ Y a=h := by
    intro h
    constructor
    · rintro ⟨hh,ht,a,ha⟩
      obtain ⟨b,hb⟩ := h2A.2 (a-τ a)
      change b+b=a-τ a at hb
      have htb : τ b= -b := by
        apply h2A.1
        calc
          τ b+τ b=τ (b+b) := (map_add τ _ _).symm
          _= -(b+b) := by rw [hb,map_sub,hτ]; abel
          _= -b+ -b := by abel
      have hyb : Y b=h := by
        apply h2A.1
        calc
          Y b+Y b=Y (b+b) := (map_add Y _ _).symm
          _=h+h := by rw [hb,map_sub,hanti',ha,ht,sub_neg_eq_add]
      refine ⟨q b,⟨by rw [hcommY,hyb]; exact (hker _).mpr hh,
        by rw [hcommτ,htb,map_neg],⟨b,rfl,hyb⟩⟩,?_⟩
      rintro x ⟨_,hxt,c,hc,hyc⟩
      have hy : Y (c-b)=0 := by rw [map_sub,hyc,hyb,sub_self]
      have hrc : T (q c)= -(q c) := by rw [hc,hxt]
      have hrb : T (q b)= -(q b) := by rw [hcommτ,htb,map_neg]
      have hrt : T (q (c-b))= -(q (c-b)) := by
        rw [map_sub,map_sub,hrc,hrb]
        abel
      have he := hzero (c-b) hy hrt
      rw [map_sub,hc] at he
      exact sub_eq_zero.mp he
    · rintro ⟨x,⟨hx,ht,a,ha,hy⟩,_⟩
      obtain ⟨hh,hhτ⟩ := hread x a hx ht ha
      rw [hy] at hh hhτ
      exact ⟨hh,hhτ,a,hy⟩
  refine ⟨hmain,?_⟩
  constructor
  · intro hd x hx ht
    obtain ⟨a,ha⟩ := honto x
    obtain ⟨hh,hτh⟩ := hread x a hx ht ha
    have hy : Y a=0 := hd (Y a) hh hτh ⟨a,rfl⟩
    rw [←ha]
    apply hzero a hy
    rwa [ha]
  · intro hz h hh ht he
    obtain ⟨x,⟨hx,hxt,a,ha,hy⟩,_⟩ := (hmain h).mp ⟨hh,ht,he⟩
    have hq : q a=0 := ha.trans (hz x hx hxt)
    exact hy.symm.trans (hH a ((hker a).mp hq))

/-- In the actual marked quotient, the genus is an exact cokernel of
augmentation, not an assumed quotient identity. A genus coordinate of
a fixed class has a representative with vanishing augmentation precisely
when its augmentation is already in the second augmentation image. -/
theorem marked_genus_visibility {A Q G R : Type*}
    [AddCommGroup A] [AddCommGroup Q] [AddCommGroup G] [AddCommGroup R]
    (Y : A→+A) (H : AddSubgroup A)
    (q : A→+Q) (g : A→+G) (ρ : G→+R)
    (Z : Q→+Q) (γ : Q→+R)
    (honto : Function.Surjective q)
    (hH : ∀ h∈H,q h=0)
    (hkerG : ∀ a : A,g a=0 ↔ ∃ b : A,a=Y b)
    (hkerρ : ∀ z : G,ρ z=0 ↔ ∃ h∈H,g h=z)
    (hg : ∀ a, γ (q a)=ρ (g a))
    (hZ : ∀ a,Z (q a)=q (Y a)) :
    (∀ x : Q,γ x=0 ↔ ∃ y : Q,x=Z y) ∧
    (∀ x : Q,(∃ y : Q,Z y=0 ∧ γ y=γ x) ↔ ∃ c : Q,Z x=Z (Z c)) := by
  have hker : ∀ x : Q,γ x=0 ↔ ∃ y : Q,x=Z y := by
    intro x
    obtain ⟨a,rfl⟩ := honto x
    constructor
    · intro h
      obtain ⟨b,hb,hgb⟩ := (hkerρ (g a)).mp ((hg a).symm.trans h)
      have hz : g (a-b)=0 := by rw [map_sub,hgb,sub_self]
      obtain ⟨c,hc⟩ := (hkerG _).mp hz
      refine ⟨q c,?_⟩
      rw [hZ,←hc,map_sub,hH b hb,sub_zero]
    · rintro ⟨y,hy⟩
      obtain ⟨b,rfl⟩ := honto y
      rw [hy,hZ,hg, (hkerG (Y b)).mpr ⟨b,rfl⟩,map_zero]
  refine ⟨hker,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,hgy⟩
    have hz : γ (x-y)=0 := by rw [map_sub,hgy,sub_self]
    obtain ⟨c,hc⟩ := (hker _).mp hz
    refine ⟨c,?_⟩
    rw [←hc,map_sub,hy,sub_zero]
  · rintro ⟨c,hc⟩
    have hγ : γ (Z c)=0 := (hker _).mpr ⟨c,rfl⟩
    refine ⟨x-Z c,?_,?_⟩
    · rw [map_sub,hc,sub_self]
    · rw [map_sub,hγ,sub_zero]

#print axioms marked_cayley_negative_fixed_lift
#print axioms marked_genus_visibility
end D5.S3.Arith.CyclotomicFields.MarkedCayleyQuotient
