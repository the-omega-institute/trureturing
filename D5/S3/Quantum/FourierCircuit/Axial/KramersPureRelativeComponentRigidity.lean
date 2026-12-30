/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersPureRelativeComponentRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersPureRelativeComponentRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact pure unit component Fourier transport forces a repeated actual component mass. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersPureRelativeComponentRigidity
open KramersCommonPhaseAutocorrelation

private theorem unit_triangle_distance (u v z : ℂ)
    (hu : Complex.normSq u=1) (hv : Complex.normSq v=1) (hz : Complex.normSq z=1)
    (hs : u+v+z=0) : Complex.normSq (u-v)=3 := by
  have he : z= -(u+v) := by linear_combination hs
  rw [he,Complex.normSq_neg,Complex.normSq_apply] at hz
  simp only [Complex.add_re,Complex.add_im] at hz
  rw [Complex.normSq_apply] at hu hv ⊢
  simp only [Complex.sub_re,Complex.sub_im]
  nlinarith only [hu,hv,hz]

private theorem equal_adjacent_norm (u v z x y t : ℂ)
    (hu : Complex.normSq u=1) (hv : Complex.normSq v=1) (hz : Complex.normSq z=1)
    (hs : u+v+z=0) (hL : x+y+t=0)
    (hc : x*conj u+y*conj v+t*conj z=0) :
    Complex.normSq x=Complex.normSq y := by
  have h1 : x*(conj u-conj z)= -(y*(conj v-conj z)) := by
    linear_combination hc-conj z*hL
  have h2 := congrArg Complex.normSq h1
  rw [Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_mul,
    show conj u-conj z=conj (u-z) by simp,
    show conj v-conj z=conj (v-z) by simp,Complex.normSq_conj,Complex.normSq_conj] at h2
  rw [unit_triangle_distance u z v hu hz hv (by linear_combination hs),
    unit_triangle_distance v z u hv hz hu (by linear_combination hs)] at h2
  linarith

/-- A unit flat row transporting a separately flat component to another
separately flat row forces two original component squared masses to agree.
No nonzero condition on the transported component is required. -/
theorem flat_unit_transport_repeated_mass (a u : Fin 3 → ℂ)
    (hu : ∀ i, Complex.normSq (u i)=1)
    (ha : cross a a=0) (hs : cross u u=0)
    (ht : cross (fun i => a i*conj (u i)) (fun i => a i*conj (u i))=0) :
    ∃ i j : Fin 3, i≠j ∧ Complex.normSq (a i)=Complex.normSq (a j) := by
  let U := u 0*conj (u 1)
  let V := u 1*conj (u 2)
  let Z := u 2*conj (u 0)
  let X := a 0*conj (a 1)
  let Y := a 1*conj (a 2)
  let T := a 2*conj (a 0)
  have hu' : Complex.normSq U=1 := by simp [U,Complex.normSq_mul,Complex.normSq_conj,hu]
  have hv' : Complex.normSq V=1 := by simp [V,Complex.normSq_mul,Complex.normSq_conj,hu]
  have hz' : Complex.normSq Z=1 := by simp [Z,Complex.normSq_mul,Complex.normSq_conj,hu]
  have hs' : U+V+Z=0 := hs
  have ha' : X+Y+T=0 := ha
  have ht' : X*conj U+Y*conj V+T*conj Z=0 := by
    dsimp [X,Y,T,U,V,Z]
    simp only [cross,map_mul,Complex.conj_conj] at ht ⊢
    linear_combination ht
  have h1 := equal_adjacent_norm U V Z X Y T hu' hv' hz' hs' ha' ht'
  have h2 := equal_adjacent_norm V Z U Y T X hv' hz' hu'
    (by linear_combination hs') (by linear_combination ha') (by linear_combination ht')
  simp only [X,Y,T,Complex.normSq_mul,Complex.normSq_conj] at h1 h2
  by_contra! hh
  have h02 := hh 0 2 (by decide)
  have h10 := hh 1 0 (by decide)
  have h12 := hh 1 2 (by decide)
  have hf : Complex.normSq (a 1)*(Complex.normSq (a 0)-Complex.normSq (a 2))=0 := by
    linear_combination h1
  have hg : Complex.normSq (a 2)*(Complex.normSq (a 1)-Complex.normSq (a 0))=0 := by
    linear_combination h2
  have h01 := (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr h02)
  have h02' := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h10)
  exact h12 (h01.trans h02'.symm)

private theorem cross_conj_row (a : Fin 3 → ℂ) :
    cross (fun i=>conj (a i)) (fun i=>conj (a i))=conj (cross a a) := by
  simp [cross,map_mul,map_add]

/-- Literal actual relative first component: a pure unit quaternion row
cannot coexist with a different separately flat row of three distinct
first-component masses, if their relative first component is also flat. -/
theorem actual_pure_relative_repeated_mass
    (a b c d : Fin 3 → ℂ)
    (hunit : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (ha : cross a a=0) (hb : cross b b=0) (hc : cross c c=0) (hd : cross d d=0)
    (hpure : ((∀ i, d i=0) ∧ (∀ i, Complex.normSq (c i)=1)) ∨
             ((∀ i, c i=0) ∧ (∀ i, Complex.normSq (d i)=1)))
    (hrel : cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c d 1 1 1 1)=0) :
    ∃ i j : Fin 3, i≠j ∧ Complex.normSq (a i)=Complex.normSq (a j) := by
  rcases hpure with ⟨hd0,hcu⟩|⟨hc0,hdu⟩
  · have he : firstRelative a b c d 1 1 1 1=fun i=>conj (a i)*c i := by
      funext i; simp [firstRelative,hd0]
    rw [he] at hrel
    have ht : cross (fun i=>a i*conj (c i)) (fun i=>a i*conj (c i))=0 := by
      have hh := cross_conj_row (fun i=>conj (a i)*c i)
      rw [hrel,map_zero] at hh
      simpa [map_mul,Complex.conj_conj] using hh
    exact flat_unit_transport_repeated_mass a c hcu ha hc ht
  · have he : firstRelative a b c d 1 1 1 1=fun i=>b i*conj (d i) := by
      funext i; simp [firstRelative,hc0]
    rw [he] at hrel
    obtain ⟨i,j,hij,hb⟩ := flat_unit_transport_repeated_mass b d hdu hb hd hrel
    exact ⟨i,j,hij,by linarith only [hunit i,hunit j,hb]⟩

#print axioms flat_unit_transport_repeated_mass
#print axioms actual_pure_relative_repeated_mass
end D5.S3.Quantum.FourierCircuit.Axial.KramersPureRelativeComponentRigidity
