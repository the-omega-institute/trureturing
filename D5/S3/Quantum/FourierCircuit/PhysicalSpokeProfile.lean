/- GID: D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/PhysicalSpokeProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original common-C3 sector profile transport and the balanced triangle obstruction. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MUB.PhysicalSpokeProfile
open scoped ComplexConjugate

/-- Both upper entries of the relative SU(2) transition share one phase ratio
after deleting their separate row prefactors. -/
private theorem coupled_upper_entries (a b c d α β γ δ : ℂ)
    (hα : α * conj α = 1) (hγ : γ * conj γ = 1) (hδ : δ * conj δ = 1) :
    let L := α * β * conj (γ * δ)
    conj (α*a)*(γ*c)+(β*b)*conj (δ*d) =
      (conj α*γ)*(conj a*c+L*(b*conj d)) ∧
    conj (α*a)*(δ*d)-(β*b)*conj (γ*c) =
      (conj α*δ)*(conj a*d-L*(b*conj c)) := by
  dsimp only
  have ha : (conj α * γ) * (α * β * conj (γ * δ)) = β * conj δ := by
    rw [map_mul]
    calc
      _ = (α * conj α) * (γ * conj γ) * (β * conj δ) := by ring
      _ = _ := by rw [hα,hγ]; simp
  have hb : (conj α * δ) * (α * β * conj (γ * δ)) = β * conj γ := by
    rw [map_mul]
    calc
      _ = (α * conj α) * (δ * conj δ) * (β * conj γ) := by ring
      _ = _ := by rw [hα,hδ]; simp
  constructor
  · calc
      _ = (conj α*γ)*(conj a*c)+(β*conj δ)*(b*conj d) := by
        rw [map_mul, map_mul]
        ring
      _ = _ := by rw [← ha]; ring
  · calc
      _ = (conj α*δ)*(conj a*d)-(β*conj γ)*(b*conj c) := by
        rw [map_mul, map_mul]
        ring
      _ = _ := by rw [← hb]; ring

abbrev Array3 := Fin 3 → ℂ

def isFlat (a : Array3) : Prop :=
  Complex.normSq (a 0) + Complex.normSq (a 1) + Complex.normSq (a 2) = (3:ℝ)/2 ∧
    a 0 * conj (a 1) + a 1 * conj (a 2) + a 2 * conj (a 0) = 0

def modulate (p c : ℂ) (a : Array3) : Array3 := fun s => p * c ^ s.val * a s

private theorem modulation_invariant (p c : ℂ) (a : Array3)
    (hp : Complex.normSq p = 1) (hc : Complex.normSq c = 1) (h3 : c ^ 3 = 1) :
    isFlat (modulate p c a) ↔ isFlat a := by
  have hn (s : Fin 3) : Complex.normSq (modulate p c a s) = Complex.normSq (a s) := by
    simp [modulate, Complex.normSq_mul, map_pow, hp, hc]
  have hpp : p * conj p = 1 := by rw [Complex.mul_conj, hp]; norm_num
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj, hc]; norm_num
  have h3' : c^2*c = 1 := by simpa only [pow_succ] using h3
  have hcs : c^2 = conj c := by
    calc
      _ = c^2*(c*conj c) := by rw [hcc,mul_one]
      _ = _ := by rw [← mul_assoc,h3',one_mul]
  have h0 : p * conj (p*c) = conj c := by rw [map_mul,← mul_assoc,hpp,one_mul]
  have h1 : (p*c) * conj (p*c^2) = conj c := by
    rw [map_mul,map_pow]
    calc
      _ = (p*conj p)*(c*conj c)*conj c := by ring
      _ = _ := by rw [hpp,hcc]; simp
  have h2 : (p*c^2) * conj p = conj c := by
    rw [hcs, mul_right_comm, hpp, one_mul]
  have hcn : conj c ≠ 0 := by
    intro h
    rw [h,mul_zero] at hcc
    exact zero_ne_one hcc
  unfold isFlat
  simp only [hn]
  have hco :
      modulate p c a 0 * conj (modulate p c a 1) +
      modulate p c a 1 * conj (modulate p c a 2) +
      modulate p c a 2 * conj (modulate p c a 0) =
      conj c * (a 0 * conj (a 1) + a 1 * conj (a 2) + a 2 * conj (a 0)) := by
    change (p*c^0*a 0) * conj (p*c^1*a 1) +
      (p*c^1*a 1) * conj (p*c^2*a 2) +
      (p*c^2*a 2) * conj (p*c^0*a 0) = _
    simp only [pow_zero, pow_one, mul_one]
    calc
      _ = (p*conj (p*c))*(a 0*conj (a 1)) +
        ((p*c)*conj (p*c^2))*(a 1*conj (a 2)) +
        ((p*c^2)*conj p)*(a 2*conj (a 0)) := by
          simp only [map_mul]
          ring
      _ = _ := by rw [h0,h1,h2]; ring
  rw [hco, mul_eq_zero]
  simp [hcn]

open Matrix in
def sectorFrame (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of ![![a,b],![-conj b,conj a]]

open Matrix in
private theorem relative_matrix_entries (a b c d : ℂ) :
    ((sectorFrame a b)ᴴ * sectorFrame c d) 0 0 = conj a*c+b*conj d ∧
    ((sectorFrame a b)ᴴ * sectorFrame c d) 0 1 = conj a*d-b*conj c := by
  constructor <;>
    simp [sectorFrame, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, ← Complex.star_def, sub_eq_add_neg]

open Matrix in
/-- Actual relative matrix row for the two spoke arrays after constant phases
and cube-character offsets. This theorem compares BOTH physical upper-row
DFT-flatness tests and every physical squared-profile readout. -/
theorem original_row_iff (a b c d : Array3) (α β γ δ u v w x : ℂ)
    (hα : Complex.normSq α = 1) (_hβ : Complex.normSq β = 1)
    (hγ : Complex.normSq γ = 1) (hδ : Complex.normSq δ = 1)
    (hu : Complex.normSq u = 1) (_hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) (hx : Complex.normSq x = 1)
    (hu3 : u^3 = 1) (hw3 : w^3 = 1) (hx3 : x^3 = 1)
    (profile : Fin 3 → ℝ) :
    let L := α*β*conj (γ*δ)
    let k := u*v*conj (w*x)
    let A := fun s => conj (a s)*c s + (L*k^s.val)*(b s*conj (d s))
    let B := fun s => conj (a s)*d s - (L*k^s.val)*(b s*conj (c s))
    let M := fun s => (sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
      sectorFrame (modulate γ w c s) (modulate δ x d s)
    (isFlat (fun s => M s 0 0) ∧ isFlat (fun s => M s 0 1) ∧
      (∀ s, Complex.normSq (M s 0 0) = profile s)) ↔
    (isFlat A ∧ isFlat B ∧ (∀ s, Complex.normSq (A s) = profile s)) := by
  dsimp only
  have gp (s : Fin 3) :
      Complex.normSq (modulate α u (fun _ => 1) s) = 1 := by
    simp [modulate, Complex.normSq_mul, map_pow, hα, hu]
  have gu (s : Fin 3) :
      Complex.normSq (γ*w^s.val) = 1 := by
    simp [Complex.normSq_mul, map_pow, hγ, hw]
  have gx (s : Fin 3) :
      Complex.normSq (δ*x^s.val) = 1 := by
    simp [Complex.normSq_mul, map_pow, hδ, hx]
  let L := α*β*conj (γ*δ)
  let k := u*v*conj (w*x)
  have hk (s : Fin 3) :
      (α*u^s.val)*(β*v^s.val)*conj ((γ*w^s.val)*(δ*x^s.val)) = L*k^s.val := by
    simp only [L, k, map_mul, map_pow, mul_pow]
    ac_rfl
  let A := fun s : Fin 3 => conj (a s)*c s+(L*k^s.val)*(b s*conj (d s))
  let B := fun s : Fin 3 => conj (a s)*d s-(L*k^s.val)*(b s*conj (c s))
  have e (s : Fin 3) :
      (((sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
        sectorFrame (modulate γ w c s) (modulate δ x d s)) 0 0 =
          modulate (conj α*γ) (conj u*w) A s) ∧
      (((sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
        sectorFrame (modulate γ w c s) (modulate δ x d s)) 0 1 =
          modulate (conj α*δ) (conj u*x) B s) := by
    have qa : (α*u^s.val)*conj (α*u^s.val) = 1 := by
      rw [Complex.mul_conj]
      exact congrArg Complex.ofReal (by simpa [modulate] using gp s)
    have qg : (γ*w^s.val)*conj (γ*w^s.val) = 1 := by rw [Complex.mul_conj,gu]; norm_num
    have qx : (δ*x^s.val)*conj (δ*x^s.val) = 1 := by rw [Complex.mul_conj,gx]; norm_num
    have h := coupled_upper_entries (a s) (b s) (c s) (d s)
      (α*u^s.val) (β*v^s.val) (γ*w^s.val) (δ*x^s.val) qa qg qx
    dsimp only at h
    rw [hk s] at h
    have hm := relative_matrix_entries (modulate α u a s) (modulate β v b s)
      (modulate γ w c s) (modulate δ x d s)
    constructor
    · rw [hm.1]
      simp only [modulate] at ⊢
      rw [h.1]
      simp only [A, map_mul, map_pow, mul_pow]
      ac_rfl
    · rw [hm.2]
      simp only [modulate] at ⊢
      rw [h.2]
      simp only [B, map_mul, map_pow, mul_pow]
      ac_rfl
  have ea : (fun s => ((sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
            sectorFrame (modulate γ w c s) (modulate δ x d s)) 0 0) =
          modulate (conj α*γ) (conj u*w) A := funext (fun s => (e s).1)
  have eb : (fun s => ((sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
            sectorFrame (modulate γ w c s) (modulate δ x d s)) 0 1) =
          modulate (conj α*δ) (conj u*x) B := funext (fun s => (e s).2)
  change (isFlat _ ∧ isFlat _ ∧ (∀ s, _ = profile s)) ↔
    (isFlat A ∧ isFlat B ∧ (∀ s, Complex.normSq (A s) = profile s))
  have hpa : Complex.normSq (conj α*γ) = 1 := by
    simp [Complex.normSq_mul, hα,hγ]
  have hpb : Complex.normSq (conj α*δ) = 1 := by
    simp [Complex.normSq_mul, hα,hδ]
  have hca : Complex.normSq (conj u*w) = 1 := by
    simp [Complex.normSq_mul, hu,hw]
  have hcb : Complex.normSq (conj u*x) = 1 := by
    simp [Complex.normSq_mul, hu,hx]
  have hc3 (z : ℂ) (hz : z^3=1) : (conj u*z)^3=1 := by
    simp [mul_pow, ← map_pow, hu3, hz]
  have hn (s : Fin 3) : Complex.normSq (modulate (conj α*γ) (conj u*w) A s) =
      Complex.normSq (A s) := by
    simp [modulate, Complex.normSq_mul, map_pow, hpa,hca]
  have hprofile :
      (∀ s, Complex.normSq (((sectorFrame (modulate α u a s) (modulate β v b s))ᴴ *
           sectorFrame (modulate γ w c s) (modulate δ x d s)) 0 0) = profile s) ↔
      (∀ s, Complex.normSq (A s) = profile s) := by
    constructor <;> intro hs s
    · simpa only [(e s).1,hn s] using hs s
    · simpa only [(e s).1,hn s] using hs s
  rw [ea,eb,hprofile,modulation_invariant _ _ _ hpa hca (hc3 w hw3),
    modulation_invariant _ _ _ hpb hcb (hc3 x hx3)]

private abbrev A3 := Fin 3 → ℂ
def cyclic_autocorrelation (a : A3) : ℂ := a 0*conj (a 1)+a 1*conj (a 2)+a 2*conj (a 0)
private def pt (a : A3) : ℂ := a 1 * a 2

private theorem norm_star (z : ℂ) (h : Complex.normSq z = 1) :
    z*conj z = 1 := by rw [Complex.mul_conj,h]; norm_num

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

private theorem cubic_tag (a : A3) (ha0 : a 0=1)
    (hu : ∀ s, a s*conj (a s)=1) (hc : cyclic_autocorrelation a=0) :
    (∀ s, a s^3=1) ∧ pt a ≠ 1 := by
  have hs : conj (a 1)+(a 1*conj (a 2))+a 2=0 := by
    simpa [cyclic_autocorrelation,ha0] using hc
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
  constructor
  · intro s
    fin_cases s
    · change a 0^3=1
      rw [ha0,one_pow]
    · exact hac₁
    · exact hc₂
  · intro ht
    change a 1*a 2=1 at ht
    have hne : a 1≠0 := by intro h; rw [h,zero_mul] at ht; exact zero_ne_one ht
    have hb : a 2=conj (a 1) := mul_left_cancel₀ hne (ht.trans (hu 1).symm)
    have hbs : a 1^2=conj (a 1) := by
      apply mul_left_cancel₀ hne
      rw [hu]
      calc
        _ = a 1^3 := by ring
        _ = 1 := hac₁
    rw [hb,starRingEnd_self_apply,← hbs] at hs
    have hz : a 1^2=0 := by linear_combination (1/3:ℂ)*hs
    exact (pow_ne_zero 2 hne) hz

private theorem tag_cubic (a : A3) (h : ∀ s, a s^3=1) : pt a ^ 3=1 := by
  simp [pt,mul_pow,h]

private theorem scalar_cy (a : A3) (z : ℂ) :
    cyclic_autocorrelation (fun s => z*a s) = (z*conj z)*cyclic_autocorrelation a := by
  simp only [cyclic_autocorrelation, map_mul]
  ring

private theorem primitive_cubic_pair (a c : ℂ) (ha : a^3=1) (hc : c^3=1)
    (ha1 : a≠1) (hc1 : c≠1) (hac : a≠c) : a*c=1 := by
  have ha2 : a^2+a+1=0 := by
    have hh : (a-1)*(a^2+a+1)=0 := by linear_combination ha
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ha1)
  have hc2 : c^2+c+1=0 := by
    have hh : (c-1)*(c^2+c+1)=0 := by linear_combination hc
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc1)
  have hs : a+c+1=0 := by
    have hh : (a-c)*(a+c+1)=0 := by linear_combination ha2-hc2
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hac)
  linear_combination a*hs-ha2

private theorem pure_unit_projection (L W : ℂ) (hL : Complex.normSq L=1)
    (hW : Complex.normSq W=1) (hW3 : W^3=1) (hr : L.re=0) (hw : (L*W).re=0) :
    W=1 := by
  have him : L.im≠0 := by
    intro h
    rw [Complex.normSq_apply,hr,h] at hL
    norm_num at hL
  have hk : W.im=0 := by
    rw [Complex.mul_re,hr,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hw
    exact hw.resolve_left him
  have eh : W^2=1 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,hk,
        mul_zero,zero_mul,add_zero,sub_zero]
    simpa only [Complex.normSq_apply,hk,zero_mul,add_zero] using hW
  have c := calc
    W = W^2*W := by rw [eh,one_mul]
    _ = W^3 := by ring
    _ = 1 := hW3
  exact c

private theorem unit_norm_expansion (p q z : ℂ) (hp : Complex.normSq p=1)
    (hq : Complex.normSq q=1) (hz : Complex.normSq z=1)
    (h : Complex.normSq (p+z*q)=2) : (z*(q*conj p)).re=0 := by
  have qh : Complex.normSq (z*q)=1 := by rw [Complex.normSq_mul,hz,hq,one_mul]
  have h' : Complex.normSq (p+z*q)=
      Complex.normSq p+Complex.normSq (z*q)+2*((z*q)*conj p).re := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [hp,qh,h,mul_assoc] at h'
  linarith

/-- With sectorwise balanced spokes in a common determinant gauge, their
original relative SU(2) row cannot be simultaneously balanced and cyclic-flat.
The inputs are the normalized actual spoke arrays, not independent candidate
internal phases; L is the single shared phase ratio in the relative row. -/
private theorem balanced_normalized_triangle_exclusion
    (a b c d : A3) (L : ℂ)
    (ha0 : a 0=1) (hb0 : b 0=1) (hc0 : c 0=1) (hd0 : d 0=1)
    (ha : ∀ s, Complex.normSq (a s)=1) (hb : ∀ s, Complex.normSq (b s)=1)
    (hc : ∀ s, Complex.normSq (c s)=1) (hd : ∀ s, Complex.normSq (d s)=1)
    (hca : cyclic_autocorrelation a=0) (hcb : cyclic_autocorrelation b=0) (hcc : cyclic_autocorrelation c=0) (hcd : cyclic_autocorrelation d=0)
    (hL : Complex.normSq L=1)
    (hprof : ∀ s, Complex.normSq (conj (a s)*c s+L*(b s*conj (d s)))=2)
    (hupper : cyclic_autocorrelation (fun s => conj (a s)*c s+L*(b s*conj (d s)))=0)
    (hmixed : cyclic_autocorrelation (fun s => conj (a s)*d s-L*(b s*conj (c s)))=0) :
    False := by
  have ua (s) := norm_star _ (ha s)
  have ub (s) := norm_star _ (hb s)
  have uc (s) := norm_star _ (hc s)
  have ud (s) := norm_star _ (hd s)
  obtain ⟨a3,atg⟩ := cubic_tag a ha0 ua hca
  obtain ⟨b3,bt⟩ := cubic_tag b hb0 ub hcb
  obtain ⟨c3,ct⟩ := cubic_tag c hc0 uc hcc
  obtain ⟨d3,dt⟩ := cubic_tag d hd0 ud hcd
  let W := fun s => (a s*b s)*conj (c s*d s)
  have wnorm (s) : Complex.normSq (W s)=1 := by
    simp [W, Complex.normSq_mul, ha,hb,hc,hd]
  have w3 (s) : W s^3=1 := by
    simp [W, mul_pow, ← map_pow, a3,b3,c3,d3]
  have reW (s) : (L*W s).re=0 := by
    have e := unit_norm_expansion (conj (a s)*c s) (b s*conj (d s)) L
      (by simp [Complex.normSq_mul,ha,hc]) (by simp [Complex.normSq_mul,hb,hd])
      hL (hprof s)
    convert e using 2
    simp only [W,map_mul,starRingEnd_self_apply]
    ring
  have hr : L.re=0 := by simpa [W,ha0,hb0,hc0,hd0] using reW 0
  have wo (s) : W s=1 := pure_unit_projection L _ hL (wnorm s) (w3 s) hr (reW s)
  have prodEq (s) : a s*b s=c s*d s := by
    have ee := congrArg (fun z : ℂ => z*(c s*d s)) (wo s)
    change ((a s*b s)*conj (c s*d s))*(c s*d s)=1*(c s*d s) at ee
    calc
      _ = ((a s*b s)*conj (c s*d s))*(c s*d s) := by
        simp only [map_mul]
        calc
          _ = (a s*b s)*((c s*conj (c s))*(d s*conj (d s))) := by rw [uc,ud]; simp
          _ = _ := by ring
      _ = _ := by simpa only [one_mul] using ee
  have hq (s) : b s*conj (d s)=conj (a s)*c s := by
    have hh := congrArg (fun z : ℂ => conj (a s)*z*conj (d s)) (prodEq s)
    calc
      _ = (a s*conj (a s))*(b s*conj (d s)) := by rw [ua,one_mul]
      _ = conj (a s)*(a s*b s)*conj (d s) := by ring
      _ = conj (a s)*(c s*d s)*conj (d s) := hh
      _ = (d s*conj (d s))*(conj (a s)*c s) := by ring
      _ = _ := by rw [ud,one_mul]
  have hq' (s) : b s*conj (c s)=conj (a s)*d s := by
    have hh := congrArg (fun z : ℂ => conj (a s)*z*conj (c s)) (prodEq s)
    calc
      _ = (a s*conj (a s))*(b s*conj (c s)) := by rw [ua,one_mul]
      _ = conj (a s)*(a s*b s)*conj (c s) := by ring
      _ = conj (a s)*(c s*d s)*conj (c s) := hh
      _ = (c s*conj (c s))*(conj (a s)*d s) := by ring
      _ = _ := by rw [uc,one_mul]
  have hplus : 1+L≠0 := by
    intro e
    have hh := congrArg Complex.re e
    simp [Complex.add_re,hr] at hh
  have hminus : 1-L≠0 := by
    intro e
    have hh := congrArg Complex.re e
    simp [Complex.sub_re,hr] at hh
  let p := fun s => conj (a s)*c s
  let q := fun s => conj (a s)*d s
  have hp : cyclic_autocorrelation p=0 := by
    have he : (fun s => conj (a s)*c s+L*(b s*conj (d s))) =
      fun s => (1+L)*p s := by
      funext s
      rw [hq s]
      dsimp [p]
      ring
    rw [he,scalar_cy,mul_eq_zero] at hupper
    exact hupper.resolve_left (mul_ne_zero hplus (fun h => hplus (by simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) h)))
  have hq0 : cyclic_autocorrelation q=0 := by
    have he : (fun s => conj (a s)*d s-L*(b s*conj (c s))) =
      fun s => (1-L)*q s := by
      funext s
      rw [hq' s]
      dsimp [q]
      ring
    rw [he,scalar_cy,mul_eq_zero] at hmixed
    exact hmixed.resolve_left (mul_ne_zero hminus (fun h => hminus (by simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) h)))
  have pun (s) : p s*conj (p s)=1 := by
    apply norm_star
    simp [p,Complex.normSq_mul,ha,hc]
  have qun (s) : q s*conj (q s)=1 := by
    apply norm_star
    simp [q,Complex.normSq_mul,ha,hd]
  obtain ⟨_,ptn⟩ := cubic_tag p (by simp [p,ha0,hc0]) pun hp
  obtain ⟨_,qtn⟩ := cubic_tag q (by simp [q,ha0,hd0]) qun hq0
  have ept : pt p=conj (pt a)*pt c := by simp only [p,pt,map_mul]; ring
  have eqt : pt q=conj (pt a)*pt d := by simp only [q,pt,map_mul]; ring
  have unA : conj (pt a)*pt a=1 := by
    calc
      _ = (a 1*conj (a 1))*(a 2*conj (a 2)) := by simp only [pt,map_mul]; ring
      _ = _ := by rw [ua,ua,one_mul]
  have acn : pt a≠pt c := by
    intro e
    exact ptn (by rwa [ept,← e])
  have adn : pt a≠pt d := by
    intro e
    exact qtn (by rwa [eqt,← e])
  have ea := primitive_cubic_pair _ _ (tag_cubic a a3) (tag_cubic c c3) atg ct acn
  have eb := primitive_cubic_pair _ _ (tag_cubic a a3) (tag_cubic d d3) atg dt adn
  have ecd : pt a*pt b=pt c*pt d := by
    calc
      _ = (a 1*b 1)*(a 2*b 2) := by dsimp [pt]; ring
      _ = (c 1*d 1)*(c 2*d 2) := by rw [prodEq,prodEq]
      _ = _ := by dsimp [pt]; ring
  have eend : pt a^3 * pt b = 1 := by
    calc
      _ = pt a^2*(pt a*pt b) := by ring
      _ = (pt a*pt c)*(pt a*pt d) := by rw [ecd]; ring
      _ = 1 := by rw [ea,eb,one_mul]
  rw [tag_cubic a a3,one_mul] at eend
  exact bt eend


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
    (hc : cyclic_autocorrelation a=0) :
    normalized a 0=1 ∧ (∀ s, Complex.normSq (normalized a s)=1) ∧
    cyclic_autocorrelation (normalized a)=0 ∧ (∀ s, a s=a 0*normalized a s) := by
  have h0 := half_mul_star _ (h 0)
  constructor
  · calc
      normalized a 0 = 2*(a 0*conj (a 0)) := by dsimp [normalized]; ring
      _ = _ := by rw [h0]; norm_num
  constructor
  · intro s
    norm_num [normalized,Complex.normSq_mul,h,norm_two]
  constructor
  · change cyclic_autocorrelation (fun s => (2*conj (a 0))*a s)=0
    rw [scalar_cy,hc,mul_zero]
  · intro s
    calc
      _ = (2*(a 0*conj (a 0)))*a s := by rw [h0]; ring
      _ = _ := by dsimp [normalized]; ring

open Matrix in
/-- Three actual same-determinant common-C3 relative SU(2) frames cannot have
balanced squared overlap in all charge sectors of the three edges. The two
spoke matrices' entries have physical square 1/2, and both original upper
rows are tested by the cyclic Born flatness coefficient. The third edge is
their original conjugate-transpose matrix product, not an independent array. -/
theorem physical_balanced_triangle_exclusion (a b c d : Fin 3 → ℂ)
    (ha : ∀ s, Complex.normSq (a s)=1/2) (hb : ∀ s, Complex.normSq (b s)=1/2)
    (hc : ∀ s, Complex.normSq (c s)=1/2) (hd : ∀ s, Complex.normSq (d s)=1/2)
    (hfa : cyclic_autocorrelation a=0) (hfb : cyclic_autocorrelation b=0) (hfc : cyclic_autocorrelation c=0) (hfd : cyclic_autocorrelation d=0) :
    let R := fun s : Fin 3 => (sectorFrame (a s) (b s))ᴴ * sectorFrame (c s) (d s)
    (∀ s, Complex.normSq (R s 0 0)=1/2) →
    cyclic_autocorrelation (fun s => R s 0 0)=0 →
    cyclic_autocorrelation (fun s => R s 0 1)=0 → False := by
  dsimp only
  intro hp hu hv
  obtain ⟨ha0,han,hac,har⟩ := normalized_facts a ha hfa
  obtain ⟨hb0,hbn,hbc,hbr⟩ := normalized_facts b hb hfb
  obtain ⟨hc0,hcn,hcc,hcr⟩ := normalized_facts c hc hfc
  obtain ⟨hd0,hdn,hdc,hdr⟩ := normalized_facts d hd hfd
  let L := 4*(a 0*b 0)*conj (c 0*d 0)
  let f := conj (a 0)*c 0
  let g := conj (a 0)*d 0
  have hL : Complex.normSq L=1 := by
    norm_num [L,Complex.normSq_mul,ha,hb,hc,hd,norm_four]
  have hf : Complex.normSq f=1/4 := by norm_num [f,Complex.normSq_mul,ha,hc]
  have hg : Complex.normSq g=1/4 := by norm_num [g,Complex.normSq_mul,ha,hd]
  have fL : f*L=b 0*conj (d 0) := by
    dsimp only [f,L]
    rw [map_mul]
    calc
      _ = (4*(a 0*conj (a 0))*(c 0*conj (c 0)))*(b 0*conj (d 0)) := by ring
      _ = _ := by rw [half_mul_star _ (ha 0),half_mul_star _ (hc 0)]; ring
  have gL : g*L=b 0*conj (c 0) := by
    dsimp only [g,L]
    rw [map_mul]
    calc
      _ = (4*(a 0*conj (a 0))*(d 0*conj (d 0)))*(b 0*conj (c 0)) := by ring
      _ = _ := by rw [half_mul_star _ (ha 0),half_mul_star _ (hd 0)]; ring
  let A := fun s => conj (normalized a s)*normalized c s+
    L*(normalized b s*conj (normalized d s))
  let B := fun s => conj (normalized a s)*normalized d s-
    L*(normalized b s*conj (normalized c s))
  have e (s : Fin 3) :
      ((sectorFrame (a s) (b s))ᴴ * sectorFrame (c s) (d s)) 0 0 = f*A s ∧
      ((sectorFrame (a s) (b s))ᴴ * sectorFrame (c s) (d s)) 0 1 = g*B s := by
    obtain ⟨e₁,e₂⟩ := relative_matrix_entries (a s) (b s) (c s) (d s)
    constructor
    · rw [e₁]
      calc
        _ = f*(conj (normalized a s)*normalized c s)+
            (b 0*conj (d 0))*(normalized b s*conj (normalized d s)) := by
              nth_rw 1 [har s,hcr s,hbr s,hdr s]
              simp only [f,map_mul]
              ring
        _ = _ := by rw [← fL]; dsimp only [A]; ring
    · rw [e₂]
      calc
        _ = g*(conj (normalized a s)*normalized d s)-
            (b 0*conj (c 0))*(normalized b s*conj (normalized c s)) := by
              nth_rw 1 [har s,hdr s,hbr s,hcr s]
              simp only [g,map_mul]
              ring
        _ = _ := by rw [← gL]; dsimp only [B]; ring
  have hap (s) : Complex.normSq (A s)=2 := by
    have hh := hp s
    rw [(e s).1,Complex.normSq_mul,hf] at hh
    linarith
  have hfa' : cyclic_autocorrelation A=0 := by
    have he := funext (fun s => (e s).1)
    rw [he,scalar_cy] at hu
    have hff : f*conj f≠0 := by rw [Complex.mul_conj,hf]; norm_num
    exact (mul_eq_zero.mp hu).resolve_left hff
  have hfb' : cyclic_autocorrelation B=0 := by
    have he := funext (fun s => (e s).2)
    rw [he,scalar_cy] at hv
    have hgg : g*conj g≠0 := by rw [Complex.mul_conj,hg]; norm_num
    exact (mul_eq_zero.mp hv).resolve_left hgg
  exact balanced_normalized_triangle_exclusion _ _ _ _ L ha0 hb0 hc0 hd0
    han hbn hcn hdn hac hbc hcc hdc hL hap hfa' hfb'


end MUB.PhysicalSpokeProfile
