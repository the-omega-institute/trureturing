/- GID: D5/S3/Quantum/FourierCircuit/AdjacentBalancedSpokes
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/AdjacentBalancedSpokes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two balanced determinant-one physical spokes force the original third profile to be balanced. -/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace MUB.AdjacentBalanced
open scoped ComplexConjugate

private theorem unit_star (z : ℂ) (h : Complex.normSq z=1) :
    z*conj z=1 := by rw [Complex.mul_conj,h]; norm_num

private theorem primitive_poly (v : ℂ) (hv : v^3=1) (hn : v≠1) :
    v^2+v+1=0 := by
  have h : (v-1)*(v^2+v+1)=0 := by linear_combination hv
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

private theorem primitive_parts (v : ℂ) (hv : v^3=1)
    (hu : Complex.normSq v=1) (hn : v≠1) :
    v.re= -1/2 ∧ v.im^2=3/4 := by
  have hvn : v≠0 := by rintro rfl; norm_num at hv
  have he : v^2=conj v := by
    apply mul_left_cancel₀ hvn
    rw [unit_star v hu]
    calc
      _ = v^3 := by ring
      _ = 1 := hv
  have hh := primitive_poly v hv hn
  rw [he] at hh
  have he' := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re,Complex.one_re] at he'
  have hr : v.re= -1/2 := by linarith
  rw [Complex.normSq_apply,hr] at hu
  exact ⟨hr, by nlinarith⟩

private theorem two_root_hits_boundary (L v : ℂ)
    (ht : Complex.normSq L=1) (vv : v^3=1) (vu : Complex.normSq v=1) (vn : v≠1)
    (hs : L.re+L.re+(L*v).re=0) :
    (L*v).re^2=1 := by
  obtain ⟨vr,vi⟩ := primitive_parts v vv vu vn
  have h : L.im*v.im=3*L.re/2 := by
    rw [Complex.mul_re,vr] at hs
    linarith
  have hsq := congrArg (fun t : ℝ => t^2) h
  have hsq' : L.im^2*v.im^2=(3*L.re/2)^2 := by
    rwa [mul_pow] at hsq
  rw [vi] at hsq'
  rw [Complex.normSq_apply] at ht
  have he : L.re^2=1/4 := by nlinarith
  have hlin : (L*v).re = -(2*L.re) := by linarith
  rw [hlin]
  nlinarith

private theorem distinct_root_energy (L u v : ℂ) (hL : Complex.normSq L=1)
    (hu : Complex.normSq u=1) (hv : Complex.normSq v=1)
    (hu3 : u^3=1) (hv3 : v^3=1)
    (hU : u≠1) (hV : v≠1) (huv : u≠v) :
    L.re^2+(L*u).re^2+(L*v).re^2=3/2 := by
  have up := primitive_poly u hu3 hU
  have vp := primitive_poly v hv3 hV
  have hs : u+v+1=0 := by
    have h : (u-v)*(u+v+1)=0 := by linear_combination up-vp
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr huv)
  have hi := congrArg Complex.im hs
  simp only [Complex.add_im,Complex.one_im,Complex.zero_im,add_zero] at hi
  have vi : v.im= -u.im := by linarith
  obtain ⟨ur,ui⟩ := primitive_parts u hu3 hu hU
  obtain ⟨vr,_⟩ := primitive_parts v hv3 hv hV
  have he : L.re^2+(L.re*(-1/2)-L.im*u.im)^2+(L.re*(-1/2)-L.im*(-u.im))^2 =
      3/2*(L.re^2+L.im^2) := by
    have hm := congrArg (fun v : ℝ => 2*L.im^2*v) ui
    nlinarith
  rw [Complex.normSq_apply] at hL
  simp only [Complex.mul_re,ur,vr,vi]
  nlinarith

/-- The prescribed physical Bloch profile on an edge between two balanced
spokes collapses to zero, given the strict and energy bounds from both
physical readouts. Only two unit cubic-root coordinates are needed because
the phase ratio was normalized at the first charge sector. -/
private theorem cubic_profile_collapse (L u v : ℂ)
    (hL : Complex.normSq L=1) (hu : Complex.normSq u=1) (hv : Complex.normSq v=1)
    (hu3 : u^3=1) (hv3 : v^3=1)
    (hs : L.re+(L*u).re+(L*v).re=0)
    (h0 : L.re^2<1) (h1 : (L*u).re^2<1) (h2 : (L*v).re^2<1)
    (hE : L.re^2+(L*u).re^2+(L*v).re^2<3/2) :
    L.re=0 ∧ (L*u).re=0 ∧ (L*v).re=0 := by
  by_cases hu1 : u=1
  · subst u
    rw [mul_one] at hs h1 hE ⊢
    by_cases hv1 : v=1
    · subst v
      rw [mul_one] at hs ⊢
      have h : L.re=0 := by linarith
      exact ⟨h,h,h⟩
    · have he := two_root_hits_boundary L v hL hv3 hv hv1 hs
      linarith
  by_cases hv1 : v=1
  · subst v
    rw [mul_one] at hs
    have he := two_root_hits_boundary L u hL hu3 hu hu1 (by linarith)
    linarith
  by_cases he : u=v
  · subst v
    have hLu : Complex.normSq (L*u)=1 := by rw [Complex.normSq_mul,hL,hu,mul_one]
    have huc : Complex.normSq (conj u)=1 := by simpa using hu
    have huu : (conj u)^3=1 := by rw [← map_pow,hu3,map_one]
    have hune : conj u ≠ 1 := by
      intro h
      apply hu1
      have e := congrArg (starRingEnd ℂ) h
      simpa only [starRingEnd_self_apply,map_one] using e
    have hret : (L*u)*conj u=L := by rw [mul_assoc,unit_star u hu,mul_one]
    have h := two_root_hits_boundary (L*u) (conj u) hLu huu huc hune
      (by rw [hret]; linarith)
    rw [hret] at h
    linarith
  · have e := distinct_root_energy L u v hL hu hv hu3 hv3 hu1 hv1 he
    linarith

private def heron (a b c : ℝ) : ℝ :=
  2*(a*b*(b*c)+b*c*(c*a)+c*a*(a*b))-((a*b)^2+(b*c)^2+(c*a)^2)

private theorem triangle_heron (u v w : ℂ) (h : u+v+w=0) :
    0 ≤ 2*(Complex.normSq u*Complex.normSq v+Complex.normSq v*Complex.normSq w+
      Complex.normSq w*Complex.normSq u) -
      (Complex.normSq u^2+Complex.normSq v^2+Complex.normSq w^2) := by
  have hw : w= -(u+v) := by linear_combination h
  rw [hw]
  simp only [Complex.normSq_apply,Complex.neg_re,Complex.neg_im,Complex.add_re,
    Complex.add_im]
  have he : 0 ≤ 4*(u.re*v.im-u.im*v.re)^2 := by positivity
  convert he using 1
  ring

/-- A branch-independent energy bound from the two actual cyclic complex
closures, using only the relative row's complementary squared profile. -/
private theorem physical_two_row_energy (a b c d e f : ℂ)
    (ha : a*conj b+b*conj c+c*conj a=0)
    (hd : d*conj e+e*conj f+f*conj d=0)
    (h₀ : Complex.normSq d=1-Complex.normSq a)
    (h₁ : Complex.normSq e=1-Complex.normSq b)
    (h₂ : Complex.normSq f=1-Complex.normSq c)
    (hs : Complex.normSq a+Complex.normSq b+Complex.normSq c=3/2) :
    (2*Complex.normSq a-1)^2+(2*Complex.normSq b-1)^2+
      (2*Complex.normSq c-1)^2<1 := by
  have hA := triangle_heron _ _ _ ha
  have hB := triangle_heron _ _ _ hd
  simp only [Complex.normSq_mul,Complex.normSq_conj] at hA hB
  rw [h₀,h₁,h₂] at hB
  let x := 2*Complex.normSq a-1
  let y := 2*Complex.normSq b-1
  let z := 2*Complex.normSq c-1
  have hxy : x+y+z=0 := by dsimp [x,y,z]; linarith
  have ea : Complex.normSq a=(1+x)/2 := by dsimp [x]; ring
  have eb : Complex.normSq b=(1+y)/2 := by dsimp [y]; ring
  have ec : Complex.normSq c=(1+z)/2 := by dsimp [z]; ring
  rw [ea,eb,ec] at hA hB
  have eA : 0 ≤ heron ((1+x)/2) ((1+y)/2) ((1+z)/2) := hA
  have eB : 0 ≤ heron ((1-x)/2) ((1-y)/2) ((1-z)/2) := by
    have ex : 1-(1+x)/2=(1-x)/2 := by ring
    have ey : 1-(1+y)/2=(1-y)/2 := by ring
    have ez : 1-(1+z)/2=(1-z)/2 := by ring
    rwa [ex,ey,ez] at hB
  have ez : z= -x-y := by linarith
  have fact :
      32*(heron ((1+x)/2) ((1+y)/2) ((1+z)/2)+heron ((1-x)/2) ((1-y)/2) ((1-z)/2)) =
      12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2 := by
    rw [ez]
    simp only [heron]
    ring
  change x^2+y^2+z^2<1
  have pos : 0 < (x^2+y^2+z^2)^2 ∨ x^2+y^2+z^2=0 := by
    rcases eq_or_ne (x^2+y^2+z^2) 0 with e|e
    · exact Or.inr e
    · exact Or.inl (sq_pos_of_ne_zero e)
  rcases pos with p|p
  · linarith
  · linarith

private abbrev A3 := Fin 3 → ℂ
def cyclicAutocorrelation (a : A3) : ℂ := a 0*conj (a 1)+a 1*conj (a 2)+a 2*conj (a 0)
private theorem cubic_sum (u v w : ℂ) (hu : u*conj u=1) (hv : v*conj v=1)
    (hw : w*conj w=1) (hs : u+v+w=0) (hp : u*v*w=1) :
    u^3=1 ∧ v^3=1 ∧ w^3=1 := by
  have hc := congrArg (starRingEnd ℂ) hs
  simp only [map_add,map_zero] at hc
  have hpair : v*w+u*w+u*v=0 := by
    calc
      _ = (u*conj u)*(v*w)+(v*conj v)*(u*w)+(w*conj w)*(u*v) := by
        rw [hu,hv,hw]; simp
      _ = (u*v*w)*(conj u+conj v+conj w) := by ring
      _ = _ := by rw [hc]; ring
  constructor
  · linear_combination u^2 * hs - u * hpair + hp
  constructor
  · linear_combination v^2 * hs - v * hpair + hp
  · linear_combination w^2 * hs - w * hpair + hp

private theorem cubic_of_normalized (a : A3) (ha0 : a 0=1)
    (hu : ∀ s, a s*conj (a s)=1) (hc : cyclicAutocorrelation a=0) :
    ∀ s, a s^3=1 := by
  have hs : conj (a 1)+(a 1*conj (a 2))+a 2=0 := by
    simpa [cyclicAutocorrelation,ha0] using hc
  have hu₁ : conj (a 1)*conj (conj (a 1))=1 := by
    simp only [starRingEnd_self_apply]
    rw [mul_comm,hu]
  have hu₂ : (a 1*conj (a 2))*conj (a 1*conj (a 2))=1 := by
    simp only [map_mul,starRingEnd_self_apply]
    calc
      _ = (a 1*conj (a 1))*(a 2*conj (a 2)) := by ring
      _ = _ := by rw [hu,hu,one_mul]
  have hp : conj (a 1)*(a 1*conj (a 2))*a 2=1 := by
    calc
      _ = (a 1*conj (a 1))*(a 2*conj (a 2)) := by ring
      _ = _ := by rw [hu,hu,one_mul]
  obtain ⟨hc₁,_,hc₂⟩ := cubic_sum _ _ _ hu₁ hu₂ (hu 2) hs hp
  have hac₁ : a 1 ^ 3=1 := by
    have e := congrArg (starRingEnd ℂ) hc₁
    simpa only [← map_pow,starRingEnd_self_apply,map_one] using e
  intro s
  fin_cases s
  · change a 0^3=1
    rw [ha0,one_pow]
  · exact hac₁
  · exact hc₂
private theorem scalar_cy (a : A3) (z : ℂ) :
    cyclicAutocorrelation (fun s => z*a s) = (z*conj z)*cyclicAutocorrelation a := by
  simp only [cyclicAutocorrelation, map_mul]
  ring

private def normalized (a : A3) : A3 := fun s => (2*conj (a 0))*a s

private theorem half_mul_star (a : ℂ) (h : Complex.normSq a = 1/2) :
    a * conj a = 1/2 := by
  rw [Complex.mul_conj,h]
  norm_num

private theorem norm_two : Complex.normSq (2:ℂ) = 4 := by
  norm_num [Complex.normSq_apply]

private theorem norm_four : Complex.normSq (4:ℂ) = 16 := by
  norm_num [Complex.normSq_apply]

private theorem normalized_facts (a : A3) (h : ∀ s, Complex.normSq (a s)=1/2)
    (hc : cyclicAutocorrelation a=0) :
    normalized a 0=1 ∧ (∀ s, Complex.normSq (normalized a s)=1) ∧
    cyclicAutocorrelation (normalized a)=0 ∧ (∀ s, a s=a 0*normalized a s) := by
  have h0 := half_mul_star _ (h 0)
  constructor
  · calc
      normalized a 0 = 2*(a 0*conj (a 0)) := by dsimp [normalized]; ring
      _ = _ := by rw [h0]; norm_num
  constructor
  · intro s
    norm_num [normalized,Complex.normSq_mul,h,norm_two]
  constructor
  · change cyclicAutocorrelation (fun s => (2*conj (a 0))*a s)=0
    rw [scalar_cy,hc,mul_zero]
  · intro s
    calc
      _ = (2*(a 0*conj (a 0)))*a s := by rw [h0]; ring
      _ = _ := by dsimp [normalized]; ring

def sectorMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![a,b],![-conj b,conj a]]

open Matrix in
private theorem relative_entries (a b c d : ℂ) :
    ((sectorMatrix a b)ᴴ * sectorMatrix c d) 0 0 = conj a*c+b*conj d ∧
    ((sectorMatrix a b)ᴴ * sectorMatrix c d) 0 1 = conj a*d-b*conj c := by
  constructor <;>
    simp [sectorMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, ← Complex.star_def,sub_eq_add_neg]


private theorem strict_first (a b c : ℂ)
    (h : a*conj b+b*conj c+c*conj a=0)
    (hb : Complex.normSq b ≤ 1) (hc : Complex.normSq c ≤ 1)
    (hs : Complex.normSq a+Complex.normSq b+Complex.normSq c=3/2) :
    0 < Complex.normSq a := by
  by_contra! hna
  have e : Complex.normSq a=0 := le_antisymm hna (Complex.normSq_nonneg a)
  have ea := Complex.normSq_eq_zero.mp e
  rw [ea,map_zero,zero_mul,mul_zero,zero_add,add_zero] at h
  rw [e,zero_add] at hs
  rcases mul_eq_zero.mp h with eb|ec
  · rw [eb,Complex.normSq_zero,zero_add] at hs
    linarith
  · have ef : c=0 := by
      have he := congrArg (starRingEnd ℂ) ec
      simpa only [starRingEnd_self_apply,map_zero] using he
    rw [ef,Complex.normSq_zero,add_zero] at hs
    linarith

private theorem relative_unit_row (a b c d : ℂ) :
    Complex.normSq (conj a*c+b*conj d) + Complex.normSq (conj a*d-b*conj c) =
      (Complex.normSq a+Complex.normSq b)*(Complex.normSq c+Complex.normSq d) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem expanded_norm (x y : ℂ) :
    Complex.normSq (x+y)=Complex.normSq x+Complex.normSq y+2*(y*conj x).re := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem two_row_bounds (A B : A3)
    (ha : cyclicAutocorrelation A=0) (hb : cyclicAutocorrelation B=0)
    (hu : ∀ s, Complex.normSq (A s)+Complex.normSq (B s)=1)
    (hA : Complex.normSq (A 0)+Complex.normSq (A 1)+Complex.normSq (A 2)=3/2) :
    (∀ s, (2*Complex.normSq (A s)-1)^2<1) ∧
    (2*Complex.normSq (A 0)-1)^2+(2*Complex.normSq (A 1)-1)^2+
      (2*Complex.normSq (A 2)-1)^2<1 := by
  have comp (s : Fin 3) : Complex.normSq (B s)=1-Complex.normSq (A s) := by
    linarith [hu s]
  have hB : Complex.normSq (B 0)+Complex.normSq (B 1)+Complex.normSq (B 2)=3/2 := by
    rw [comp,comp,comp]
    linarith
  have leA (s : Fin 3) : Complex.normSq (A s) ≤ 1 := by
    linarith [hu s,Complex.normSq_nonneg (B s)]
  have leB (s : Fin 3) : Complex.normSq (B s) ≤ 1 := by
    linarith [hu s,Complex.normSq_nonneg (A s)]
  have pA (s : Fin 3) : 0 < Complex.normSq (A s) := by
    fin_cases s
    · exact strict_first _ _ _ ha (leA 1) (leA 2) hA
    · exact strict_first (A 1) (A 2) (A 0)
        (by unfold cyclicAutocorrelation at ha; linear_combination ha)
        (leA 2) (leA 0) (by linarith)
    · exact strict_first (A 2) (A 0) (A 1)
        (by unfold cyclicAutocorrelation at ha; linear_combination ha)
        (leA 0) (leA 1) (by linarith)
  have pB (s : Fin 3) : 0 < Complex.normSq (B s) := by
    fin_cases s
    · exact strict_first _ _ _ hb (leB 1) (leB 2) hB
    · exact strict_first (B 1) (B 2) (B 0)
        (by unfold cyclicAutocorrelation at hb; linear_combination hb)
        (leB 2) (leB 0) (by linarith)
    · exact strict_first (B 2) (B 0) (B 1)
        (by unfold cyclicAutocorrelation at hb; linear_combination hb)
        (leB 0) (leB 1) (by linarith)
  refine ⟨?_,physical_two_row_energy _ _ _ _ _ _ ha hb (comp 0) (comp 1) (comp 2) hA⟩
  intro s
  have h := mul_pos (pA s) (pB s)
  rw [comp] at h
  nlinarith

open Matrix in
/-- If two physical common-C3 determinant-one spokes are balanced and the
actual relative SU(2) row has both cyclic flatness conditions and the
physical squared norm total, then the third edge is also balanced.
No Pauli or Bell rank hypotheses are used. -/
theorem physical_two_balanced_spokes_force_third (a b c d : Fin 3 → ℂ)
    (ha : ∀ s, Complex.normSq (a s)=1/2) (hb : ∀ s, Complex.normSq (b s)=1/2)
    (hc : ∀ s, Complex.normSq (c s)=1/2) (hd : ∀ s, Complex.normSq (d s)=1/2)
    (hfa : cyclicAutocorrelation a=0) (hfb : cyclicAutocorrelation b=0)
    (hfc : cyclicAutocorrelation c=0) (hfd : cyclicAutocorrelation d=0) :
    let R := fun s : Fin 3 => (sectorMatrix (a s) (b s))ᴴ * sectorMatrix (c s) (d s)
    cyclicAutocorrelation (fun s => R s 0 0)=0 →
    cyclicAutocorrelation (fun s => R s 0 1)=0 →
    Complex.normSq (R 0 0 0)+Complex.normSq (R 1 0 0)+Complex.normSq (R 2 0 0)=3/2 →
    ∀ s, Complex.normSq (R s 0 0)=1/2 := by
  dsimp only
  intro hu hv htotal
  let U := fun s : Fin 3 => ((sectorMatrix (a s) (b s))ᴴ * sectorMatrix (c s) (d s)) 0 0
  let V := fun s : Fin 3 => ((sectorMatrix (a s) (b s))ᴴ * sectorMatrix (c s) (d s)) 0 1
  have unitrow (s : Fin 3) : Complex.normSq (U s)+Complex.normSq (V s)=1 := by
    obtain ⟨e,f⟩ := relative_entries (a s) (b s) (c s) (d s)
    dsimp only [U,V]
    rw [e,f,relative_unit_row,ha,hb,hc,hd]
    norm_num
  obtain ⟨hstrict,henergy⟩ := two_row_bounds U V hu hv unitrow htotal
  obtain ⟨ha0,han,hac,har⟩ := normalized_facts a ha hfa
  obtain ⟨hb0,hbn,hbc,hbr⟩ := normalized_facts b hb hfb
  obtain ⟨hc0,hcn,hcc,hcr⟩ := normalized_facts c hc hfc
  obtain ⟨hd0,hdn,hdc,hdr⟩ := normalized_facts d hd hfd
  have aa := cubic_of_normalized _ ha0 (fun s => unit_star _ (han s)) hac
  have bb := cubic_of_normalized _ hb0 (fun s => unit_star _ (hbn s)) hbc
  have cc := cubic_of_normalized _ hc0 (fun s => unit_star _ (hcn s)) hcc
  have dd := cubic_of_normalized _ hd0 (fun s => unit_star _ (hdn s)) hdc
  let L := 4*(a 0*b 0)*conj (c 0*d 0)
  let f := conj (a 0)*c 0
  let W := fun s => (normalized a s*normalized b s)*conj (normalized c s*normalized d s)
  have hL : Complex.normSq L=1 := by
    norm_num [L,Complex.normSq_mul,ha,hb,hc,hd,norm_four]
  have hf : Complex.normSq f=1/4 := by norm_num [f,Complex.normSq_mul,ha,hc]
  have fL : f*L=b 0*conj (d 0) := by
    dsimp only [f,L]
    rw [map_mul]
    calc
      _ = (4*(a 0*conj (a 0))*(c 0*conj (c 0)))*(b 0*conj (d 0)) := by ring
      _ = _ := by rw [half_mul_star _ (ha 0),half_mul_star _ (hc 0)]; ring
  have w0 : W 0=1 := by simp [W,ha0,hb0,hc0,hd0]
  have wn (s : Fin 3) : Complex.normSq (W s)=1 := by
    simp [W,Complex.normSq_mul,han,hbn,hcn,hdn]
  have w3 (s : Fin 3) : W s^3=1 := by
    simp [W,mul_pow,← map_pow,aa,bb,cc,dd]
  let P := fun s => conj (normalized a s)*normalized c s
  let Q := fun s => normalized b s*conj (normalized d s)
  have e (s : Fin 3) : U s=f*(P s+L*Q s) := by
    obtain ⟨e₁,_⟩ := relative_entries (a s) (b s) (c s) (d s)
    dsimp only [U]
    rw [e₁]
    calc
      _ = f*(conj (normalized a s)*normalized c s)+
          (b 0*conj (d 0))*(normalized b s*conj (normalized d s)) := by
            nth_rw 1 [har s,hcr s,hbr s,hdr s]
            simp only [f,map_mul]
            ring
      _ = _ := by rw [← fL]; dsimp only [P,Q]; ring
  have px (s : Fin 3) : 2*Complex.normSq (U s)-1=(L*W s).re := by
    have hp : Complex.normSq (P s)=1 := by simp [P,Complex.normSq_mul,han,hcn]
    have hq : Complex.normSq (Q s)=1 := by simp [Q,Complex.normSq_mul,hbn,hdn]
    have he : (L*Q s)*conj (P s)=L*W s := by
      simp only [P,Q,W,map_mul,starRingEnd_self_apply]
      ring
    rw [e s,Complex.normSq_mul f (P s + L*Q s),hf,expanded_norm,
      Complex.normSq_mul L (Q s),hL,hp,hq,he]
    ring
  have hx0 : 2*Complex.normSq (U 0)-1=L.re := by rw [px,w0,mul_one]
  have hx1 := px 1
  have hx2 := px 2
  have hnorm : L.re+(L*W 1).re+(L*W 2).re=0 := by
    rw [← hx0,← hx1,← hx2]
    linarith
  have st0 := hstrict 0
  have st1 := hstrict 1
  have st2 := hstrict 2
  rw [hx0] at st0
  rw [hx1] at st1
  rw [hx2] at st2
  rw [hx0,hx1,hx2] at henergy
  have ⟨k0,k1,k2⟩ := cubic_profile_collapse L (W 1) (W 2) hL (wn 1) (wn 2)
    (w3 1) (w3 2) hnorm st0 st1 st2 (by linarith)
  intro s
  change Complex.normSq (U s)=1/2
  fin_cases s
  · change Complex.normSq (U 0)=1/2
    linarith
  · change Complex.normSq (U 1)=1/2
    linarith
  · change Complex.normSq (U 2)=1/2
    linarith

end MUB.AdjacentBalanced
