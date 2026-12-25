/- GID: D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity
   mirror-E: none(waiver:marked-relative-tail-model)
   anchors: []
   utility: none
   digest: A fixed marked polynomial in a cyclic relative class kernel forces equality of p and Cayley-depth images; odd depth forces their deletion by reflection. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Tactic.Abel

namespace D5.S3.Arith.CyclotomicFields.MarkedRelativeTailRigidity
open OrdinaryGoldenGenus

private def powerHom {A : Type*} [AddCommGroup A] (Y : A →+ A) :
    ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | n+1 => Y.comp (powerHom Y n)

private theorem powerHom_apply {A : Type*} [AddCommGroup A]
    (Y : A →+ A) (n : ℕ) (a : A) :
    powerHom Y n a = power Y n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Y (powerHom Y n a) = Y (power Y n a)
    rw [ih]

private theorem power_comm {A : Type*} [AddCommGroup A]
    (Y H : A →+ A) (hc : ∀ a, H (Y a)=Y (H a))
    (n : ℕ) (a : A) :
    H (powerHom Y n a)=powerHom Y n (H a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change H (Y (powerHom Y n a))=Y (powerHom Y n (H a))
    rw [hc,ih]

private theorem orbit_intertwine {A : Type*} [AddCommGroup A]
    (S H : A →+ A) (hc : ∀ a, H (S a)=S (H a))
    (b : A) (w : List (ℕ × ℤ)) :
    H (orbitWord S b w)=orbitWord S (H b) w := by
  have hp (n : ℕ) : H (power S n b)=power S n (H b) := by
    simpa only [powerHom_apply] using power_comm S H hc n b
  induction w with
  | nil => simp [orbitWord]
  | cons a w ih =>
    simp only [orbitWord,List.map_cons,List.sum_cons] at ih ⊢
    rw [map_add,map_zsmul,hp,ih]

/-- The actual relative additive class kernel is the type A. Its
cyclic orbit generator is k, and the mark is a polynomial with
two invertible commuting factors p U + Y^d V. The field-level
origin of the kernel and polynomial decomposition is separate.
The fixed rotation mark forces equality of the two indicated
additive images, not an assumed p-power annihilator. If d is odd,
the ordinary inverse-rotation reflection forces both images zero. -/
theorem marked_relative_tail_rigidity {A : Type*} [AddCommGroup A]
    (σ : A ≃+ A) (τ Y : A →+ A) (U V : A ≃+ A)
    (p d : ℕ) (k : A)
    (hgen : ∀ a : A, ∃ w : List (ℕ × ℤ),
      a=orbitWord σ.toAddMonoidHom k w)
    (hk : τ k=k)
    (hconj : ∀ a, τ (σ a)=σ.symm (τ a))
    (hcayley : ∀ a, σ a-a=σ (Y a)+Y a)
    (hplus : Function.Injective (fun a : A => σ a+a))
    (hUσ : ∀ a, U (σ a)=σ (U a))
    (hVσ : ∀ a, V (σ a)=σ (V a))
    (hmark : σ (p • U k+power Y d (V k))=p • U k+power Y d (V k))
    (h2 : Function.Bijective (fun a : A => a+a))
    (hnil : ∃ N : ℕ, ∀ a : A,power Y N a=0) :
    (∀ a : A, (∃ b : A, a=p • Y b) ↔
      (∃ b : A, a=power Y d (Y b))) ∧
    ((∃ j : ℕ,d=2*j+1) → ∀ a : A,p • Y a=0) := by
  let S : A →+ A := σ.toAddMonoidHom
  let W : A →+ A := powerHom Y d
  have hYS (a : A) : Y (S a)=S (Y a) := by
    apply hplus
    change σ (Y (σ a))+Y (σ a)=σ (σ (Y a))+σ (Y a)
    calc
      _=σ (σ a)-σ a := (hcayley (σ a)).symm
      _=σ (σ a-a) := (map_sub σ _ _).symm
      _=σ (σ (Y a)+Y a) := by rw [hcayley a]
      _=_ := map_add σ _ _
  have hWS (a : A) : W (S a)=S (W a) := by
    exact (power_comm Y S (fun a => (hYS a).symm) d a).symm
  have hWY (a : A) : W (Y a)=Y (W a) := by
    exact (power_comm Y Y (fun _ => rfl) d a).symm
  have hanti (a : A) : τ (Y a)= -Y (τ a) :=
    reflection_anticommutes_with_cayley σ τ Y hconj hcayley hplus a
  let F : A →+ A :=
    { toFun := fun a => p • U a+W (V a)
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [map_add,nsmul_add]
        abel }
  have hFS (a : A) : F (S a)=S (F a) := by
    change p • U (σ a)+W (V (σ a))=σ (p • U a+W (V a))
    rw [hUσ,hVσ,show W (σ (V a))=σ (W (V a)) from hWS _,map_add,map_nsmul]
  have hFk : Y (F k)=0 := by
    apply hplus
    change σ (Y (F k))+Y (F k)=σ (0:A)+0
    rw [map_zero,add_zero,←hcayley]
    change σ (p • U k+W (V k))-(p • U k+W (V k))=0
    change σ (p • U k+powerHom Y d (V k))-
      (p • U k+powerHom Y d (V k))=0
    rw [powerHom_apply,hmark,sub_self]
  have hzero (a : A) : Y (F a)=0 := by
    obtain ⟨w,hw⟩ := hgen a
    change a=orbitWord S k w at hw
    have hcomp (b : A) : (Y.comp F) (S b)=S ((Y.comp F) b) := by
      change Y (F (S b))=S (Y (F b))
      rw [hFS,hYS]
    change (Y.comp F) a=0
    rw [hw,orbit_intertwine S (Y.comp F) hcomp]
    change orbitWord S (Y (F k)) w=0
    rw [hFk]
    clear hw
    induction w with
    | nil => simp [orbitWord]
    | cons a w ih =>
      simp only [orbitWord,List.map_cons,List.sum_cons] at ih ⊢
      have hz (i : ℕ) : power S i (0:A)=0 := by
        rw [←powerHom_apply]
        exact map_zero _
      rw [hz,zsmul_zero,ih,zero_add]
  have heq (a : A) : p • Y (U a)+W (Y (V a))=0 := by
    have hh := hzero a
    change Y (p • U a+W (V a))=0 at hh
    rwa [map_add,map_nsmul,←hWY] at hh
  have hpimage (a : A) : ∃ b : A,p • Y a=W (Y b) := by
    have hh := heq (U.symm a)
    rw [AddEquiv.apply_symm_apply] at hh
    refine ⟨-V (U.symm a),?_⟩
    rw [map_neg,map_neg]
    exact eq_neg_of_add_eq_zero_left hh
  have hdimage (a : A) : ∃ b : A,W (Y a)=p • Y b := by
    have hh := heq (V.symm a)
    rw [AddEquiv.apply_symm_apply] at hh
    refine ⟨-U (V.symm a),?_⟩
    rw [map_neg,smul_neg]
    exact eq_neg_of_add_eq_zero_right hh
  refine ⟨?_,?_⟩
  · intro a
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨c,hc⟩ := hpimage b
      exact ⟨c,by simpa only [W,powerHom_apply] using hc⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨c,hc⟩ := hdimage b
      exact ⟨c,by simpa only [W,powerHom_apply] using hc⟩
  · rintro ⟨j,hj⟩
    have hWanti (a : A) : τ (W (Y a))=W (Y (τ a)) := by
      have heven (i : ℕ) (b : A) :
          τ (powerHom Y (2*i) b)=powerHom Y (2*i) (τ b) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have hi : 2*(i+1)=2*i+1+1 := by omega
          rw [hi]
          change τ (Y (Y (powerHom Y (2*i) b)))=
            Y (Y (powerHom Y (2*i) (τ b)))
          rw [hanti,hanti,map_neg,neg_neg,ih]
      have he (a : A) : W (Y a)=powerHom Y (2*(j+1)) a := by
        dsimp [W]
        rw [hj]
        have hidx : 2*(j+1)=2*j+1+1 := by omega
        rw [hidx]
        change powerHom Y (2*j+1) (Y a)=Y (powerHom Y (2*j+1) a)
        exact (power_comm Y Y (fun _ => rfl) _ a).symm
      rw [he,he,heven]
    obtain ⟨a,ha⟩ := hpimage k
    have hτha := congrArg τ ha
    rw [map_nsmul,hanti,hk,smul_neg,hWanti] at hτha
    have hdiff : p • Y k+p • Y k=W (Y (a-τ a)) := by
      rw [map_sub,map_sub,←ha,←hτha]
      abel
    obtain ⟨w,hw⟩ := hgen a
    change a=orbitWord S k w at hw
    rw [orbit_word_augmentation] at hw
    let z := orbitPotential S k w
    have hza : delta S z=Y (S z+z) := by
      change σ z-z=Y (S z+z)
      rw [hcayley,map_add,hYS]
      rfl
    change a=aug w • k+delta S z at hw
    rw [hza] at hw
    have hdiffa : a-τ a=Y ((S z+z)+τ (S z+z)) := by
      rw [hw,map_add τ,map_zsmul,hk,hanti,map_add Y (S z+z) (τ (S z+z))]
      abel
    obtain ⟨b,hb⟩ := h2.2 ((S z+z)+τ (S z+z))
    change b+b=(S z+z)+τ (S z+z) at hb
    rw [hdiffa,←hb,map_add,map_add,map_add] at hdiff
    have hstep : p • Y k=W (Y (Y b)) := h2.1 hdiff
    rw [hWY] at hstep
    obtain ⟨c,hc⟩ := hdimage b
    rw [hc] at hstep
    let H : A →+ A :=
      { toFun := fun a => p • Y a
        map_zero' := by simp
        map_add' := by simp [map_add] }
    have hHS (a : A) : H (S a)=S (H a) := by
      change p • Y (S a)=S (p • Y a)
      rw [hYS,map_nsmul]
    have hJ (a : A) : (Y.comp H) (S a)=S ((Y.comp H) a) := by
      change Y (H (S a))=S (Y (H a))
      rw [hHS,hYS]
    have hpre (u : A) : ∃ v : A,H u=Y (H v) := by
      obtain ⟨w,hw⟩ := hgen u
      change u=orbitWord S k w at hw
      refine ⟨orbitWord S c w,?_⟩
      change H u=(Y.comp H) (orbitWord S c w)
      rw [hw,orbit_intertwine S H hHS,orbit_intertwine S (Y.comp H) hJ]
      have hh : H k=(Y.comp H) c := hstep
      rw [hh]
    have hiter (i : ℕ) (u : A) : ∃ v : A,H u=powerHom Y i (H v) := by
      induction i generalizing u with
      | zero => exact ⟨u,rfl⟩
      | succ i ih =>
        obtain ⟨v,hv⟩ := hpre u
        obtain ⟨b,hb⟩ := ih v
        refine ⟨b,?_⟩
        change H u=Y (powerHom Y i (H b))
        rw [hv,hb]
    obtain ⟨N,hN⟩ := hnil
    intro u
    obtain ⟨v,hv⟩ := hiter N u
    change H u=0
    rw [hv,powerHom_apply,hN]

#print axioms marked_relative_tail_rigidity
end D5.S3.Arith.CyclotomicFields.MarkedRelativeTailRigidity
