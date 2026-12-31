/- GID: D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Literal ququart SIO dual support and exact Choi lower witness. -/

import D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper
import D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 100000
open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausLower
open D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper

abbrev GI := ℤ × ℤ
def gm (a b : GI) : GI := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def gs (a b : GI) : GI := (a.1-b.1,a.2-b.2)
def ga (a b : GI) : GI := (a.1+b.1,a.2+b.2)
def gn (a : GI) : GI := (-a.1,-a.2)
def gc (a : GI) : GI := (a.1,-a.2)
def gI : GI := (0,1)
def embedGI (a : GI) : ℂ := ⟨(a.1 : ℝ),(a.2 : ℝ)⟩
theorem embed_mul (a b : GI) : embedGI (gm a b) = embedGI a * embedGI b := by
  apply Complex.ext <;> simp [embedGI, gm, Complex.mul_re, Complex.mul_im]
theorem embed_sub (a b : GI) : embedGI (gs a b) = embedGI a - embedGI b := by
  apply Complex.ext <;> simp [embedGI, gs, Complex.sub_re, Complex.sub_im]
theorem embed_add (a b : GI) : embedGI (ga a b) = embedGI a + embedGI b := by
  apply Complex.ext <;> simp [embedGI, ga, Complex.add_re, Complex.add_im]
theorem embed_neg (a : GI) : embedGI (gn a) = -embedGI a := by
  apply Complex.ext <;> simp [embedGI,gn,Complex.neg_re,Complex.neg_im]
theorem embed_conj (a : GI) : embedGI (gc a) = star (embedGI a) := by
  apply Complex.ext <;> simp [embedGI,gc]
theorem embed_zero : embedGI (0,0) = 0 := by
  apply Complex.ext <;> simp [embedGI]
theorem embed_I : embedGI gI = Complex.I := by
  apply Complex.ext <;> simp [embedGI,gI]

def zv0 (r c : Q) : GI := ![![(3,7),(5,-1),(5,0),(-8,1)],![(-4,1),(0,-8),(6,6),(1,3)],![(-6,3),(8,-3),(1,-6),(3,-1)],![(1,1),(6,-6),(-8,6),(7,-5)]] c r
def zv1 (r c : Q) : GI := ![![(7,1),(6,-8),(-1,-1),(1,2)],![(-8,-1),(-4,-8),(1,-1),(0,5)],![(7,5),(1,-7),(-8,8),(7,-4)],![(2,6),(-3,7),(7,-8),(6,-6)]] c r
def v0 (r c : Q) : ℂ := embedGI (zv0 r c)
def v1 (r c : Q) : ℂ := embedGI (zv1 r c)

def detZ (x y : Coord) : GI :=
  gs (gm (zv0 x.1 x.2) (zv1 y.1 y.2)) (gm (zv0 y.1 y.2) (zv1 x.1 x.2))
def dualDet (x y : Coord) : ℂ :=
  v0 x.1 x.2 * v1 y.1 y.2 - v0 y.1 y.2 * v1 x.1 x.2
theorem det_embed (x y : Coord) : embedGI (detZ x y) = dualDet x y := by
  simp [detZ,dualDet,embed_sub,embed_mul,v0,v1]

theorem pair_nonzeroZ : ∀ x y : Coord, x ≠ y → detZ x y ≠ (0,0) := by decide
theorem pair_nonzero (x y : Coord) (h : x ≠ y) : dualDet x y ≠ 0 := by
  intro hz
  have he : embedGI (detZ x y) = embedGI (0,0) := by rw [det_embed,hz,embed_zero]
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  apply pair_nonzeroZ x y h
  apply Prod.ext
  · simp [embedGI] at hr
    exact_mod_cast hr
  · simp [embedGI] at hi
    exact_mod_cast hi

def coord (p : Fin 24) (c : Q) : Coord := (perm p c,c)
def delta (p : Fin 24) : ℂ := dualDet (coord p 0) (coord p 1)
theorem delta_ne (p : Fin 24) : delta p ≠ 0 := by
  apply pair_nonzero
  intro h
  have hh := congrArg Prod.snd h
  change (0:Q) = 1 at hh
  exact (by decide : (0:Q) ≠ 1) hh

def localZ (p : Fin 24) (k : Fin 2) (c : Q) : GI :=
  let a := coord p 0
  let b := coord p 1
  let e := coord p (if k = 0 then 2 else 3)
  if c = 0 then gn (detZ e b)
  else if c = 1 then gn (detZ a e)
  else if c = (if k = 0 then 2 else 3) then detZ a b
  else (0,0)

def witZ (p : Fin 24) (k : Fin 2) (z : Coord) : GI :=
  if z.1 = perm p z.2 then localZ p k z.2 else (0,0)
def witness (p : Fin 24) (k : Fin 2) (z : Coord) : ℂ := embedGI (witZ p k z)
theorem witness_support (p : Fin 24) (k : Fin 2) (r c : Q)
    (h : r ≠ perm p c) : witness p k (r,c)=0 := by simp [witness,witZ,h,embed_zero]
theorem witness_sio (p : Fin 24) (k : Fin 2) : SIO (witness p k) :=
  sio_of_support _ _ (perm_inj p) (witness_support p k)

theorem witness_on_support (p : Fin 24) (k : Fin 2) (c : Q) :
    witness p k (coord p c) =
      if c = 0 then -dualDet (coord p (if k = 0 then 2 else 3)) (coord p 1)
      else if c = 1 then -dualDet (coord p 0) (coord p (if k = 0 then 2 else 3))
      else if c = (if k = 0 then 2 else 3) then delta p else 0 := by
  fin_cases k <;> fin_cases c <;> simp [witness,witZ,coord,localZ,delta,det_embed,embed_neg,embed_zero]

def evaluate (f : V) (u : V) : ℂ := ∑ z, f z * u z

def energy (f : V) : Matrix Coord Coord ℂ →ₗ[ℂ] ℂ where
  toFun J := ∑ z, ∑ w, f z * J z w * star (f w)
  map_add' J L := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c J := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    ring

theorem energy_outer (f u : V) :
    energy f (outer u) = (Complex.normSq (evaluate f u) : ℂ) := by
  rw [← Complex.mul_conj]
  simp only [energy, LinearMap.coe_mk, AddHom.coe_mk, outer, Matrix.vecMulVec_apply,
    evaluate, map_sum, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change f z * (u z * (starRingEnd ℂ) (u w)) * (starRingEnd ℂ) (f w) = _
  ring

theorem zero_energy_each {ι : Type*} [Fintype ι] (K : ι → V) (f : V)
    (h : energy f (choi K) = 0) :
    ∀ k, evaluate f (K k) = 0 := by
  rw [choi, map_sum] at h
  simp only [energy_outer] at h
  have hR : ∑ k, Complex.normSq (evaluate f (K k)) = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom (∑ k, Complex.normSq (evaluate f (K k))) = Complex.ofRealHom 0
    rw [map_sum, map_zero]
    exact h
  intro k
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (evaluate f (K j)))).mp hR k (Finset.mem_univ k))

def DualKernel (u : V) : Prop :=
  evaluate (fun z => v0 z.1 z.2) u = 0 ∧ evaluate (fun z => v1 z.1 z.2) u = 0

theorem support_evaluation (f u : V) (p : Fin 24)
    (h : ∀ r c, r ≠ perm p c → u (r,c)=0) :
    evaluate f u = ∑ c : Q, f (coord p c) * u (coord p c) := by
  simp only [evaluate,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_eq_single (perm p c)
  · intro b _ hb
    rw [h b c hb,mul_zero]
  · simp

theorem witness_kernel (p : Fin 24) (k : Fin 2) : DualKernel (witness p k) := by
  constructor <;> rw [support_evaluation _ _ p (witness_support p k)]
  · fin_cases k <;> simp only [Fin.sum_univ_four,witness_on_support] <;> norm_num <;> simp [dualDet,delta,coord] <;> ring
  · fin_cases k <;> simp only [Fin.sum_univ_four,witness_on_support] <;> norm_num <;> simp [dualDet,delta,coord] <;> ring

/-- Every strict kernel vector on one actual permutation is a linear combination
    of the two literal Cramer vectors for that support. -/
theorem kernel_span (u : V) (p : Fin 24)
    (hs : ∀ r c, r ≠ perm p c → u (r,c)=0) (hk : DualKernel u) :
    ∃ a b : ℂ, ∀ z, u z = a*witness p 0 z+b*witness p 1 z := by
  let x : Q → ℂ := fun c => u (coord p c)
  let A : Q → ℂ := fun c => v0 (perm p c) c
  let B : Q → ℂ := fun c => v1 (perm p c) c
  have hA : ∑ c, A c*x c = 0 := by
    exact (support_evaluation (fun z => v0 z.1 z.2) u p hs).symm.trans hk.1
  have hB : ∑ c, B c*x c = 0 := by
    exact (support_evaluation (fun z => v1 z.1 z.2) u p hs).symm.trans hk.2
  have hd : A 0*B 1-A 1*B 0 = delta p := rfl
  have h0 : x 0*delta p = -x 2*(A 2*B 1-A 1*B 2)-x 3*(A 3*B 1-A 1*B 3) := by
    rw [← hd]
    simp [Fin.sum_univ_four] at hA hB
    linear_combination B 1*hA-A 1*hB
  have h1 : x 1*delta p = -x 2*(A 0*B 2-A 2*B 0)-x 3*(A 0*B 3-A 3*B 0) := by
    rw [← hd]
    simp [Fin.sum_univ_four] at hA hB
    linear_combination A 0*hB-B 0*hA
  refine ⟨x 2/delta p,x 3/delta p,?_⟩
  rintro ⟨r,c⟩
  by_cases h : r=perm p c
  · subst r
    change x c = (x 2/delta p)*witness p 0 (coord p c)+(x 3/delta p)*witness p 1 (coord p c)
    fin_cases c <;> simp [witness_on_support]
    · apply (eq_div_iff (delta_ne p)).mpr at h0
      rw [h0]
      have he : ∀ c d, dualDet (coord p c) (coord p d)=A c*B d-A d*B c := fun _ _ => rfl
      rw [he,he]
      ring
    · apply (eq_div_iff (delta_ne p)).mpr at h1
      rw [h1]
      have he : ∀ c d, dualDet (coord p c) (coord p d)=A c*B d-A d*B c := fun _ _ => rfl
      rw [he,he]
      ring
    · exact (div_mul_cancel₀ (x 2) (delta_ne p)).symm
    · exact (div_mul_cancel₀ (x 3) (delta_ne p)).symm
  · simp [hs r c h,witness_support p 0 r c h,witness_support p 1 r c h]

def rawK (i : Fin 24 × Fin 2) : V := witness i.1 i.2
def actualChoi : Matrix Coord Coord ℂ := choi rawK
theorem rawK_sio (i : Fin 24 × Fin 2) : SIO (rawK i) := witness_sio _ _

theorem choi_factors_kernel {ι : Type*} [Fintype ι]
    (K : ι → V) (hJ : choi K=actualChoi) : ∀ k, DualKernel (K k) := by
  have h0 : energy (fun z => v0 z.1 z.2) (choi K)=0 := by
    rw [hJ,actualChoi,choi,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [energy_outer,rawK,(witness_kernel i.1 i.2).1]
    simp
  have h1 : energy (fun z => v1 z.1 z.2) (choi K)=0 := by
    rw [hJ,actualChoi,choi,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [energy_outer,rawK,(witness_kernel i.1 i.2).2]
    simp
  intro k
  exact ⟨zero_energy_each K _ h0 k,zero_energy_each K _ h1 k⟩

theorem choi_factors_span {ι : Type*} [Fintype ι]
    (K : ι → V) (hK : ∀ k, SIO (K k)) (hJ : choi K=actualChoi) :
    ∀ k, ∃ p : Fin 24, ∃ a b : ℂ, ∀ z, K k z=a*witness p 0 z+b*witness p 1 z := by
  intro k
  obtain ⟨p,hp⟩ := sio_perm_support (K k) (hK k)
  obtain ⟨a,b,hab⟩ := kernel_span (K k) p hp (choi_factors_kernel K hJ k)
  exact ⟨p,a,b,hab⟩


def crossOuter (u v : V) : Matrix Coord Coord ℂ := Matrix.vecMulVec u (fun z => star (v z))
def hermBasis (p : Fin 24) (k : Fin 4) : Matrix Coord Coord ℂ :=
  if k = 0 then outer (witness p 0)
  else if k = 1 then outer (witness p 1)
  else if k = 2 then crossOuter (witness p 0) (witness p 1) + crossOuter (witness p 1) (witness p 0)
  else Complex.I • (crossOuter (witness p 0) (witness p 1) - crossOuter (witness p 1) (witness p 0))

def coeff (a b : ℂ) (k : Fin 4) : ℝ :=
  if k=0 then Complex.normSq a else if k=1 then Complex.normSq b
  else if k=2 then (a * star b).re else (a * star b).im

theorem factor_outer (p : Fin 24) (a b : ℂ) :
    outer (fun z => a*witness p 0 z+b*witness p 1 z) =
      ∑ k : Fin 4, (coeff a b k : ℂ) • hermBasis p k := by
  ext z w
  simp [outer,crossOuter,hermBasis,coeff,Matrix.vecMulVec_apply,Matrix.sum_apply,
    Fin.sum_univ_four,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply]
  apply Complex.ext <;>
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring

def mix (a : Fin 24 × Fin 4 → ℝ) : Matrix Coord Coord ℂ :=
  ∑ i, (a i : ℂ) • hermBasis i.1 i.2

theorem mix_sum {ι : Type*} [Fintype ι] (a : ι → Fin 24 × Fin 4 → ℝ) :
    mix (fun j => ∑ i, a i j) = ∑ i, mix (a i) := by
  unfold mix
  change (∑ j, Complex.ofRealHom (∑ i, a i j) • hermBasis j.1 j.2) = _
  simp only [map_sum,Finset.sum_smul]
  exact Finset.sum_comm

theorem mix_single (p : Fin 24) (a b : ℂ) :
    mix (fun j => if j.1=p then coeff a b j.2 else 0) =
      outer (fun z => a*witness p 0 z+b*witness p 1 z) := by
  rw [factor_outer,mix,Fintype.sum_prod_type,Finset.sum_eq_single p]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

def targetCoeff (i : Fin 24 × Fin 4) : ℝ :=
  if i.2=0 ∨ i.2=1 then 1 else 0

theorem actualChoi_mix : actualChoi = mix targetCoeff := by
  rw [actualChoi,choi,mix,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp [Fin.sum_univ_two,Fin.sum_univ_four,targetCoeff,hermBasis,rawK]

theorem choi_mix_weights {ι : Type*} [Fintype ι] (K : ι → V)
    (idx : ι → Fin 24) (a b : ι → ℂ)
    (h : ∀ k z, K k z=a k*witness (idx k) 0 z+b k*witness (idx k) 1 z) :
    choi K = mix (fun j => ∑ k, if j.1 = idx k then coeff (a k) (b k) j.2 else 0) := by
  rw [mix_sum,choi]
  apply Finset.sum_congr rfl
  intro k _
  rw [mix_single]
  congr 1
  funext z
  exact h k z

theorem actual_lower_of_injective (hinj : Function.Injective mix)
    {ι : Type*} [Fintype ι] (K : ι → V) (hK : ∀ k, SIO (K k))
    (hJ : choi K=actualChoi) : 48 ≤ Fintype.card ι := by
  classical
  choose idx a b h using choi_factors_span K hK hJ
  have hm := choi_mix_weights K idx a b h
  have he : (fun j : Fin 24 × Fin 4 => ∑ k, if j.1=idx k then coeff (a k) (b k) j.2 else 0) =
      targetCoeff := hinj (hm.symm.trans (hJ.trans actualChoi_mix))
  have htwo : ∀ p : Fin 24, ∃ k l : ι, idx k=p ∧ idx l=p ∧ k≠l := by
    intro p
    have ha : (∑ k, if p=idx k then Complex.normSq (a k) else 0)=1 := by
      simpa [coeff,targetCoeff] using congrFun he (p,0)
    have hb : (∑ k, if p=idx k then Complex.normSq (b k) else 0)=1 := by
      simpa [coeff,targetCoeff] using congrFun he (p,1)
    have hr : (∑ k, if p=idx k then (a k*star (b k)).re else 0)=0 := by
      simpa [coeff,targetCoeff] using congrFun he (p,2)
    have hi : (∑ k, if p=idx k then (a k*star (b k)).im else 0)=0 := by
      simpa [coeff,targetCoeff] using congrFun he (p,3)
    have hex : ∃ k, idx k=p ∧ a k≠0 := by
      by_contra hn
      have hz : (∑ k, if p=idx k then Complex.normSq (a k) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hh : p=idx k
        · have hv : a k=0 := by by_contra hv; exact hn ⟨k,hh.symm,hv⟩
          simp [hh,hv]
        · simp [hh]
      rw [ha] at hz
      norm_num at hz
    obtain ⟨k,hkp,hka⟩ := hex
    by_contra hn
    have hun : ∀ l, l≠k → p≠idx l := by
      intro l hl hp
      exact hn ⟨k,l,hkp,hp.symm,Ne.symm hl⟩
    have hb' : Complex.normSq (b k)=1 := by
      rw [Finset.sum_eq_single k] at hb
      · simpa [hkp] using hb
      · intro l _ hl
        simp [hun l hl]
      · simp
    have hr' : (a k*star (b k)).re=0 := by
      rw [Finset.sum_eq_single k] at hr
      · simpa [hkp] using hr
      · intro l _ hl
        simp [hun l hl]
      · simp
    have hi' : (a k*star (b k)).im=0 := by
      rw [Finset.sum_eq_single k] at hi
      · simpa [hkp] using hi
      · intro l _ hl
        simp [hun l hl]
      · simp
    have hz : a k*star (b k)=0 := by
      apply Complex.ext
      · exact hr'
      · exact hi'
    have hkb : b k≠0 := by
      intro hzero
      simp [hzero] at hb'
    exact mul_ne_zero hka (star_ne_zero.mpr hkb) hz
  choose k l hk hl hne using htwo
  let e : Fin 24 × Fin 2 → ι := fun z => if z.2=0 then k z.1 else l z.1
  have heidx : ∀ z, idx (e z)=z.1 := by
    rintro ⟨p,c⟩
    fin_cases c <;> simp [e,hk,hl]
  have hei : Function.Injective e := by
    rintro ⟨p,c⟩ ⟨q,d⟩ hcd
    have hp : p=q := by
      have hh := congrArg idx hcd
      simpa [heidx] using hh
    subst q
    have hc : c=d := by
      fin_cases c <;> fin_cases d <;> simp [e,hne,Ne.symm (hne p)] at hcd ⊢
    exact Prod.ext rfl hc
  simpa using Fintype.card_le_of_injective e hei


def outputTrace (J : Matrix Coord Coord ℂ) : Matrix Q Q ℂ :=
  fun c d => ∑ r : Q, J (r,c) (r,d)

def outerZ (p : Fin 24) (k : Fin 2) (z w : Coord) : GI :=
  gm (witZ p k z) (gc (witZ p k w))
theorem outerZ_embed (p : Fin 24) (k : Fin 2) (z w : Coord) :
    embedGI (outerZ p k z w) = outer (witness p k) z w := by
  simp [outerZ,embed_mul,embed_conj,outer,Matrix.vecMulVec_apply,witness]

def traceReNum (c d : Q) : ℤ :=
  ∑ r : Q, ∑ p : Fin 24, ∑ k : Fin 2, (outerZ p k (r,c) (r,d)).1
def traceImNum (c d : Q) : ℤ :=
  ∑ r : Q, ∑ p : Fin 24, ∑ k : Fin 2, (outerZ p k (r,c) (r,d)).2
def massNum : Q → ℤ := ![283710,242406,60768,60768]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_trace_re : ∀ c d : Q, traceReNum c d=if c=d then massNum c else 0 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_trace_im : ∀ c d : Q, traceImNum c d=0 := by decide

theorem trace_entry_re (c d : Q) :
    (outputTrace actualChoi c d).re = (traceReNum c d : ℝ) := by
  change Complex.reAddGroupHom (∑ r : Q, (choi rawK) (r,c) (r,d)) = _
  simp only [choi,Matrix.sum_apply,Fintype.sum_prod_type,map_sum,traceReNum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  change (outer (witness p k) (r,c) (r,d)).re = _
  rw [← outerZ_embed]
  rfl

theorem trace_entry_im (c d : Q) :
    (outputTrace actualChoi c d).im = (traceImNum c d : ℝ) := by
  change Complex.imAddGroupHom (∑ r : Q, (choi rawK) (r,c) (r,d)) = _
  simp only [choi,Matrix.sum_apply,Fintype.sum_prod_type,map_sum,traceImNum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  change (outer (witness p k) (r,c) (r,d)).im = _
  rw [← outerZ_embed]
  rfl

theorem actualChoi_trace (c d : Q) :
    outputTrace actualChoi c d = if c=d then (massNum c : ℂ) else 0 := by
  apply Complex.ext
  · rw [trace_entry_re,exact_trace_re]
    by_cases h : c=d <;> simp [h]
  · rw [trace_entry_im,exact_trace_im]
    by_cases h : c=d <;> simp [h]

theorem mass_positive (c : Q) : 0 < (massNum c : ℝ) := by
  fin_cases c <;> norm_num [massNum]

noncomputable def massRoot (c : Q) : ℝ := Real.sqrt (massNum c : ℝ)
theorem massRoot_ne (c : Q) : massRoot c ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (mass_positive c))
theorem massRoot_sq (c : Q) : massRoot c*massRoot c=(massNum c : ℝ) :=
  Real.mul_self_sqrt (le_of_lt (mass_positive c))

def scaledVec (f : Q → ℝ) (u : V) : V := fun z => (f z.2 : ℂ)*u z
def scaledChoi (f : Q → ℝ) (J : Matrix Coord Coord ℂ) : Matrix Coord Coord ℂ :=
  fun z w => (f z.2 : ℂ)*J z w*(f w.2 : ℂ)

theorem scaled_sio (f : Q → ℝ) (u : V) (h : SIO u) : SIO (scaledVec f u) := by
  constructor
  · intro c r s hr hs
    exact h.1 c r s (right_ne_zero_of_mul hr) (right_ne_zero_of_mul hs)
  · intro r c d hc hd
    exact h.2 r c d (right_ne_zero_of_mul hc) (right_ne_zero_of_mul hd)

theorem scaled_choi {ι : Type*} [Fintype ι] (f : Q → ℝ) (K : ι → V) :
    choi (fun k => scaledVec f (K k)) = scaledChoi f (choi K) := by
  ext z w
  simp only [choi, scaledChoi, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  change ((f z.2 : ℂ) * K k z) * (starRingEnd ℂ) ((f w.2 : ℂ) * K k w) =
    (f z.2 : ℂ) * (K k z * (starRingEnd ℂ) (K k w)) * (f w.2 : ℂ)
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem scaled_trace (f : Q → ℝ) (J : Matrix Coord Coord ℂ) (c d : Q) :
    outputTrace (scaledChoi f J) c d = (f c : ℂ) * outputTrace J c d * (f d : ℂ) := by
  simp only [outputTrace, scaledChoi, Finset.mul_sum, Finset.sum_mul]

noncomputable def normalizedChoi : Matrix Coord Coord ℂ :=
  scaledChoi (fun c => (massRoot c)⁻¹) actualChoi

theorem normalized_trace : outputTrace normalizedChoi=1 := by
  ext c d
  rw [normalizedChoi,scaled_trace,actualChoi_trace]
  by_cases h : c=d
  · subst d
    simp only [ite_true,Matrix.one_apply_eq]
    have hh : ((massRoot c*massRoot c : ℝ):ℂ) = (massNum c : ℂ) := by
      rw [massRoot_sq]
      norm_cast
    rw [← hh]
    push_cast
    have hn : (massRoot c : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne c
    calc
      (massRoot c : ℂ)⁻¹ * ((massRoot c : ℂ) * (massRoot c : ℂ)) * (massRoot c : ℂ)⁻¹ =
          ((massRoot c : ℂ)⁻¹ * (massRoot c : ℂ)) *
            ((massRoot c : ℂ) * (massRoot c : ℂ)⁻¹) := by ring
      _ = 1 := by simp [hn]
  · simp [h]

theorem normalized_exists :
    ∃ K : Fin 24 × Fin 2 → V, (∀ k, SIO (K k)) ∧ choi K=normalizedChoi := by
  refine ⟨fun k => scaledVec (fun c => (massRoot c)⁻¹) (rawK k),
    fun k => scaled_sio _ _ (rawK_sio k), ?_⟩
  rw [scaled_choi,normalizedChoi,actualChoi]

theorem unscale_normalized : scaledChoi massRoot normalizedChoi=actualChoi := by
  ext z w
  change (massRoot z.2 : ℂ) *
      ((↑((massRoot z.2)⁻¹) : ℂ) * actualChoi z w * (↑((massRoot w.2)⁻¹) : ℂ)) *
      (massRoot w.2 : ℂ) = actualChoi z w
  push_cast
  have hz : (massRoot z.2 : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne z.2
  have hw : (massRoot w.2 : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne w.2
  calc
    (massRoot z.2 : ℂ) * ((massRoot z.2 : ℂ)⁻¹ * actualChoi z w * (massRoot w.2 : ℂ)⁻¹) *
      (massRoot w.2 : ℂ) =
      ((massRoot z.2 : ℂ) * (massRoot z.2 : ℂ)⁻¹) *
        actualChoi z w * ((massRoot w.2 : ℂ)⁻¹ * (massRoot w.2 : ℂ)) := by ring
    _ = _ := by simp [hz,hw]

theorem normalized_lower_of_injective (hinj : Function.Injective mix)
    {ι : Type*} [Fintype ι] (K : ι → V) (hK : ∀ k, SIO (K k))
    (hJ : choi K=normalizedChoi) : 48 ≤ Fintype.card ι := by
  apply actual_lower_of_injective hinj (fun k => scaledVec massRoot (K k))
  · intro k
    exact scaled_sio _ _ (hK k)
  · rw [scaled_choi,hJ,unscale_normalized]

theorem normalized_psd : normalizedChoi.PosSemidef := by
  obtain ⟨K,_,hK⟩ := normalized_exists
  rw [← hK,choi]
  apply Matrix.posSemidef_sum
  intro i _
  exact Matrix.posSemidef_vecMulVec_self_star _


open D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausCertificate

def crossZ (p : Fin 24) (k l : Fin 2) (z w : Coord) : GI :=
  gm (witZ p k z) (gc (witZ p l w))
def hermBasisZ (p : Fin 24) (k : Fin 4) (z w : Coord) : GI :=
  if k = 0 then crossZ p 0 0 z w
  else if k = 1 then crossZ p 1 1 z w
  else if k = 2 then ga (crossZ p 0 1 z w) (crossZ p 1 0 z w)
  else gm gI (gs (crossZ p 0 1 z w) (crossZ p 1 0 z w))

theorem crossZ_embed (p : Fin 24) (k l : Fin 2) (z w : Coord) :
    embedGI (crossZ p k l z w)=crossOuter (witness p k) (witness p l) z w := by
  simp [crossZ,embed_mul,embed_conj,crossOuter,Matrix.vecMulVec_apply,witness]

theorem basisZ_embed (p : Fin 24) (k : Fin 4) (z w : Coord) :
    embedGI (hermBasisZ p k z w) = hermBasis p k z w := by
  fin_cases k <;> simp [hermBasisZ,hermBasis,crossZ_embed,embed_add,embed_sub,embed_mul,embed_I,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,crossOuter,outer]

def basisIndex : Fin 96 ≃ Fin 24 × Fin 4 where
  toFun j := (⟨j.val/4,by omega⟩,⟨j.val%4,by omega⟩)
  invFun j := ⟨4*j.1.val+j.2.val,by omega⟩
  left_inv j := by apply Fin.ext; simp; omega
  right_inv j := by
    apply Prod.ext
    · apply Fin.ext; simp; omega
    · apply Fin.ext; simp

def selData : Array (Coord × Coord × Bool) := #[((0,0),(0,0),false),((0,0),(1,1),false),((0,0),(1,1),true),((0,0),(2,1),false),((0,0),(2,1),true),((0,0),(3,1),false),((0,0),(3,1),true),((0,0),(1,2),false),((0,0),(1,2),true),((0,0),(2,2),false),((0,0),(2,2),true),((0,0),(3,2),false),((0,0),(3,2),true),((0,0),(1,3),false),((0,0),(1,3),true),((1,0),(1,0),false),((1,0),(0,1),false),((1,0),(0,1),true),((1,0),(2,1),false),((1,0),(2,1),true),((1,0),(3,1),false),((1,0),(3,1),true),((1,0),(0,2),false),((1,0),(0,2),true),((1,0),(2,2),false),((1,0),(2,2),true),((1,0),(3,2),false),((1,0),(3,2),true),((1,0),(0,3),false),((1,0),(0,3),true),((2,0),(2,0),false),((2,0),(0,1),false),((2,0),(0,1),true),((2,0),(1,1),false),((2,0),(1,1),true),((2,0),(3,1),false),((2,0),(3,1),true),((2,0),(0,2),false),((2,0),(0,2),true),((2,0),(1,2),false),((2,0),(1,2),true),((2,0),(3,2),false),((2,0),(3,2),true),((2,0),(0,3),false),((2,0),(0,3),true),((3,0),(3,0),false),((3,0),(0,1),false),((3,0),(0,1),true),((3,0),(1,1),false),((3,0),(1,1),true),((3,0),(2,1),false),((3,0),(2,1),true),((3,0),(0,2),false),((3,0),(0,2),true),((3,0),(1,2),false),((3,0),(1,2),true),((3,0),(2,2),false),((3,0),(2,2),true),((3,0),(0,3),false),((3,0),(0,3),true),((0,1),(0,1),false),((0,1),(1,2),false),((0,1),(1,2),true),((0,1),(2,2),false),((0,1),(2,2),true),((0,1),(3,2),false),((0,1),(3,2),true),((0,1),(1,3),false),((0,1),(1,3),true),((1,1),(1,1),false),((1,1),(0,2),false),((1,1),(0,2),true),((1,1),(2,2),false),((1,1),(2,2),true),((1,1),(3,2),false),((1,1),(3,2),true),((1,1),(0,3),false),((1,1),(0,3),true),((2,1),(2,1),false),((2,1),(0,2),false),((2,1),(0,2),true),((2,1),(1,2),false),((2,1),(1,2),true),((2,1),(3,2),false),((2,1),(3,2),true),((2,1),(0,3),false),((2,1),(0,3),true),((3,1),(3,1),false),((3,1),(0,2),false),((3,1),(0,2),true),((3,1),(1,2),false),((3,1),(1,2),true),((3,1),(2,2),false),((3,1),(2,2),true),((3,1),(0,3),false),((3,1),(0,3),true)]
def sel (i : Fin 96) : Coord × Coord × Bool := selData[i.val]!

def certEntry (i j : Fin 96) : ℤ :=
  let h := hermBasisZ (basisIndex j).1 (basisIndex j).2 (sel i).1 (sel i).2.1
  if (sel i).2.2 then h.2 else h.1
def certificate : Matrix (Fin 96) (Fin 96) ℤ := certEntry

def candidateData : Array (List (Fin 96)) := #[[0,1,2,3,4,5,6,7,8,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7],[24,25,26,27,28,29,30,31],[24,25,26,27,28,29,30,31],[8,9,10,11,20,21,22,23],[8,9,10,11,20,21,22,23],[8,9,10,11,28,29,30,31],[8,9,10,11,28,29,30,31],[0,1,2,3,20,21,22,23],[0,1,2,3,20,21,22,23],[4,5,6,7,24,25,26,27],[4,5,6,7,24,25,26,27],[20,21,22,23,24,25,26,27],[20,21,22,23,24,25,26,27],[64,65,66,67,68,69,70,71,72,73,74,75,84,85,86,87,88,89,90,91,92,93,94,95],[88,89,90,91,92,93,94,95],[88,89,90,91,92,93,94,95],[64,65,66,67,68,69,70,71],[64,65,66,67,68,69,70,71],[72,73,74,75,84,85,86,87],[72,73,74,75,84,85,86,87],[64,65,66,67,84,85,86,87],[64,65,66,67,84,85,86,87],[72,73,74,75,92,93,94,95],[72,73,74,75,92,93,94,95],[68,69,70,71,88,89,90,91],[68,69,70,71,88,89,90,91],[68,69,70,71,72,73,74,75],[68,69,70,71,72,73,74,75],[32,33,34,35,36,37,38,39,40,41,42,43,52,53,54,55,56,57,58,59,60,61,62,63],[32,33,34,35,36,37,38,39],[32,33,34,35,36,37,38,39],[56,57,58,59,60,61,62,63],[56,57,58,59,60,61,62,63],[40,41,42,43,52,53,54,55],[40,41,42,43,52,53,54,55],[40,41,42,43,60,61,62,63],[40,41,42,43,60,61,62,63],[32,33,34,35,52,53,54,55],[32,33,34,35,52,53,54,55],[36,37,38,39,56,57,58,59],[36,37,38,39,56,57,58,59],[52,53,54,55,56,57,58,59],[52,53,54,55,56,57,58,59],[12,13,14,15,16,17,18,19,44,45,46,47,48,49,50,51,76,77,78,79,80,81,82,83],[12,13,14,15,16,17,18,19],[12,13,14,15,16,17,18,19],[76,77,78,79,80,81,82,83],[76,77,78,79,80,81,82,83],[44,45,46,47,48,49,50,51],[44,45,46,47,48,49,50,51],[44,45,46,47,80,81,82,83],[44,45,46,47,80,81,82,83],[12,13,14,15,48,49,50,51],[12,13,14,15,48,49,50,51],[16,17,18,19,76,77,78,79],[16,17,18,19,76,77,78,79],[48,49,50,51,76,77,78,79],[48,49,50,51,76,77,78,79],[12,13,14,15,16,17,18,19,32,33,34,35,36,37,38,39,88,89,90,91,92,93,94,95],[12,13,14,15,32,33,34,35],[12,13,14,15,32,33,34,35],[16,17,18,19,92,93,94,95],[16,17,18,19,92,93,94,95],[36,37,38,39,88,89,90,91],[36,37,38,39,88,89,90,91],[16,17,18,19,36,37,38,39],[16,17,18,19,36,37,38,39],[0,1,2,3,4,5,6,7,56,57,58,59,60,61,62,63,76,77,78,79,80,81,82,83],[60,61,62,63,80,81,82,83],[60,61,62,63,80,81,82,83],[0,1,2,3,76,77,78,79],[0,1,2,3,76,77,78,79],[4,5,6,7,56,57,58,59],[4,5,6,7,56,57,58,59],[56,57,58,59,76,77,78,79],[56,57,58,59,76,77,78,79],[24,25,26,27,28,29,30,31,44,45,46,47,48,49,50,51,64,65,66,67,68,69,70,71],[44,45,46,47,64,65,66,67],[44,45,46,47,64,65,66,67],[28,29,30,31,48,49,50,51],[28,29,30,31,48,49,50,51],[24,25,26,27,68,69,70,71],[24,25,26,27,68,69,70,71],[48,49,50,51,68,69,70,71],[48,49,50,51,68,69,70,71],[8,9,10,11,20,21,22,23,40,41,42,43,52,53,54,55,72,73,74,75,84,85,86,87],[40,41,42,43,84,85,86,87],[40,41,42,43,84,85,86,87],[8,9,10,11,52,53,54,55],[8,9,10,11,52,53,54,55],[20,21,22,23,72,73,74,75],[20,21,22,23,72,73,74,75],[52,53,54,55,72,73,74,75],[52,53,54,55,72,73,74,75]]
def candidates (i : Fin 96) : List (Fin 96) := candidateData[i.val]!

def candidatesRef (i : Fin 96) : List (Fin 96) :=
  (List.finRange 96).filter (fun j => decide (
    (sel i).1.1 = perm (basisIndex j).1 (sel i).1.2 ∧
    (sel i).2.1.1 = perm (basisIndex j).1 (sel i).2.1.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem candidates_eq_ref (i : Fin 96) : candidates i=candidatesRef i := by
  fin_cases i <;> rfl

theorem candidates_nodup (i : Fin 96) : (candidates i).Nodup := by
  rw [candidates_eq_ref]
  exact (List.nodup_finRange 96).filter _

theorem candidates_iff (i j : Fin 96) : j ∈ candidates i ↔
    (sel i).1.1 = perm (basisIndex j).1 (sel i).1.2 ∧
    (sel i).2.1.1 = perm (basisIndex j).1 (sel i).2.1.2 := by
  simp [candidates_eq_ref,candidatesRef]

theorem certEntry_zero_of_noncandidate (i j : Fin 96) (h : j∉candidates i) :
    certEntry i j=0 := by
  have hh := mt (candidates_iff i j).mpr h
  by_cases hs : (sel i).1.1 = perm (basisIndex j).1 (sel i).1.2
  · have hw : (sel i).2.1.1 ≠ perm (basisIndex j).1 (sel i).2.1.2 := fun hw => hh ⟨hs,hw⟩
    simp [certEntry,hermBasisZ,crossZ,witZ,hw,gm,gc,gs,ga,gI]
  · simp [certEntry,hermBasisZ,crossZ,witZ,hs,gm,gc,gs,ga,gI]

def actualSparseRow (i : Fin 96) : SparseRow :=
  (candidates i).filterMap (fun j =>
    let a : F := (certEntry i j : ℤ)
    if a=0 then none else some (j,a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actualSparse_eq : ∀ i : Fin 96, actualSparseRow i=initialRow i := by
  intro i
  fin_cases i <;> rfl

theorem rowVal_filterMap (l : List Key) (hn : l.Nodup) (f : Key → F) (j : Key) :
    rowVal (l.filterMap (fun k => if f k=0 then none else some (k,f k))) j =
      if j∈l then f j else 0 := by
  induction l with
  | nil => simp [rowVal]
  | cons k l ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hnod := (List.nodup_cons.mp hn).2
    by_cases hz : f k=0
    · by_cases hj : j=k
      · subst j
        simp [hz,ih hnod,hnot]
      · simp [hz,ih hnod,hj]
    · by_cases hj : j=k
      · subst j
        simp [hz,rowVal,ih hnod,hnot]
      · simp [hz,rowVal,ih hnod,hj,Ne.symm hj]

theorem certificate_map : (Int.castRingHom F).mapMatrix certificate = sparseMatrix := by
  ext i j
  change (certEntry i j : F) = rowVal (initialRow i) j
  rw [← actualSparse_eq i]
  unfold actualSparseRow
  rw [rowVal_filterMap _ (candidates_nodup i)]
  by_cases h : j∈candidates i
  · simp [h]
  · simp [h,certEntry_zero_of_noncandidate i j h]

private theorem int_det_of_mod_injective {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℤ)
    (h : Function.Injective ((Int.castRingHom F).mapMatrix A).mulVec) : A.det ≠ 0 := by
  let : Nontrivial F := ⟨⟨0,1,by decide⟩⟩
  intro hz
  have hs := Finite.surjective_of_injective h
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp hs
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [← RingHom.map_det,hz,map_zero] at hn
  exact (not_isUnit_zero : ¬ IsUnit (0:F)) hn

theorem certificate_det_ne_zero : certificate.det ≠ 0 := by
  apply int_det_of_mod_injective
  rw [certificate_map]
  exact sparseMatrix_injective

def realCertificate : Matrix (Fin 96) (Fin 96) ℝ :=
  (Int.castRingHom ℝ).mapMatrix certificate

private theorem int_det_cast_real {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℤ) (h : A.det≠0) :
    ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr h

theorem realCertificate_det_ne_zero : realCertificate.det ≠ 0 :=
  int_det_cast_real certificate certificate_det_ne_zero

def readEntry (J : Matrix Coord Coord ℂ) (i : Fin 96) : ℝ :=
  if (sel i).2.2 then (J (sel i).1 (sel i).2.1).im else (J (sel i).1 (sel i).2.1).re

theorem basis_read (i j : Fin 96) :
    readEntry (hermBasis (basisIndex j).1 (basisIndex j).2) i = (certEntry i j : ℝ) := by
  unfold readEntry certEntry
  rw [← basisZ_embed]
  split <;> rfl

theorem read_sum {ι : Type*} [Fintype ι] (J : ι → Matrix Coord Coord ℂ) (i : Fin 96) :
    readEntry (∑ k,J k) i = ∑ k, readEntry (J k) i := by
  by_cases h : (sel i).2.2 = true
  · simp only [readEntry,h,ite_true,Matrix.sum_apply]
    exact map_sum Complex.imAddGroupHom _ _
  · simp only [readEntry,h,Matrix.sum_apply]
    exact map_sum Complex.reAddGroupHom _ _

theorem read_smul (a : ℝ) (J : Matrix Coord Coord ℂ) (i : Fin 96) :
    readEntry ((a : ℂ) • J) i = a * readEntry J i := by
  by_cases h : (sel i).2.2 = true <;>
    simp [readEntry,h,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]

theorem mix_entry (a : Fin 24 × Fin 4 → ℝ) (i : Fin 96) :
    readEntry (mix a) i = (realCertificate *ᵥ (fun j => a (basisIndex j))) i := by
  have hm : mix a = ∑ j : Fin 96, (a (basisIndex j) : ℂ) •
        hermBasis (basisIndex j).1 (basisIndex j).2 := by
    exact (Equiv.sum_comp basisIndex (fun j => (a j : ℂ) • hermBasis j.1 j.2)).symm
  rw [hm,read_sum]
  simp only [read_smul,basis_read,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change a (basisIndex j) * (certEntry i j : ℝ) = (certEntry i j : ℝ) * a (basisIndex j)
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mix_injective : Function.Injective mix := by
  intro a b h
  have hh : (realCertificate *ᵥ (fun j => a (basisIndex j))) =
      (realCertificate *ᵥ (fun j => b (basisIndex j))) := by
    funext i
    rw [← mix_entry,← mix_entry,h]
  have he := Matrix.mulVec_injective_of_det_ne_zero realCertificate_det_ne_zero hh
  funext j
  have hj := congrFun he (basisIndex.symm j)
  simpa using hj

theorem actualChoi_lower {ι : Type*} [Fintype ι] (K : ι → V) (hK : ∀ k, SIO (K k))
    (hJ : choi K=actualChoi) : 48 ≤ Fintype.card ι :=
  actual_lower_of_injective mix_injective K hK hJ

theorem normalized_lower {ι : Type*} [Fintype ι] (K : ι → V) (hK : ∀ k, SIO (K k))
    (hJ : choi K=normalizedChoi) : 48 ≤ Fintype.card ι :=
  normalized_lower_of_injective mix_injective K hK hJ

end D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausLower
