/- GID: D5/S3/Geometry/UnitQuaternions/PairedHopfSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedHopfSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two orders of a native gate and the Hopf map have sharp paired contrast intervals. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Algebra.Star.Unitary

/-! The public result quantifies over every unit spinor and every real requested
contrast. Its continuum range assertion follows from unitary transport and an
explicit lift of any pure unit target, including the antipodal case. Integer
address enumeration only counts the three resulting intervals. -/

noncomputable section
open scoped Quaternion
namespace D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
open HurwitzEndpointMoment
abbrev Q := ℍ[ℝ]
abbrev Spin := unitary Q
private def lift (q : Q) (h : Quaternion.normSq q = 1) : Spin :=
  ⟨q, by rw [Unitary.mem_iff, Quaternion.self_mul_star, Quaternion.star_mul_self, h]; simp⟩
private theorem norm_one (x : Spin) : Quaternion.normSq (x : Q) = 1 := by
  have h := congrArg (fun q : Q => q.re) (Unitary.coe_mul_star_self x)
  exact h
private def fixed : Spin := lift ⟨0,1,0,0⟩ (by norm_num [Quaternion.normSq_def'])
def spin : Spin := lift ⟨180/181,-19/181,0,0⟩ (by norm_num [Quaternion.normSq_def'])
private def address (b : Address) : Spin := lift (unit b) (by
  obtain ⟨i,j,k⟩ := b
  cases i <;> cases j <;> cases k <;> norm_num [Quaternion.normSq_def',unit,sign])
def gate (g : Gate) (x : Spin) : Spin := address g.1 * x * (address g.2)⁻¹
def hopf (x : Spin) : Spin := x * fixed * x⁻¹
def chord (x y : Spin) : ℝ := Quaternion.normSq ((x : Q) - (y : Q))
def orderLoss (g : Gate) (x : Spin) : ℝ := chord (hopf (gate g x)) (gate g (hopf x))
def paired (g : Gate) (x : Spin) : ℝ := orderLoss g (spin*x) - orderLoss g x
private def a (g : Gate) : Spin := (address g.2)⁻¹ * address g.1
private def t (g : Gate) : Spin := fixed⁻¹ * (address g.2)⁻¹ * fixed * address g.2
def pointer (g : Gate) (x : Spin) : Spin := x*t g*x⁻¹
def normal (g : Gate) : Q := ((spin⁻¹ * a g * spin : Spin) : Q) - (a g : Q)
def dot (y z : Q) : ℝ := (y*star z).re

private theorem transport (b c y z : Spin) : chord (b*y*c) (b*z*c) = chord y z := by
  simp only [chord,Submonoid.coe_mul]
  rw [← sub_mul, ← mul_sub, map_mul, map_mul, norm_one, norm_one, one_mul, mul_one]
private theorem inv_chord (y z : Spin) : chord y⁻¹ z⁻¹ = chord y z := by
  change Quaternion.normSq (star (y : Q) - star (z : Q)) = _
  rw [← star_sub,Quaternion.normSq_star]
  rfl
private theorem ordered (g : Gate) (x : Spin) : orderLoss g x = chord (a g) (pointer g x) := by
  let b := address g.1 * x * (address g.2)⁻¹ * fixed * address g.2 * x⁻¹
  let c := (address g.2)⁻¹
  have P : hopf (gate g x) = b*(a g)⁻¹*c := by unfold hopf gate b a c; group
  have Q' : gate g (hopf x) = b*(pointer g x)⁻¹*c := by unfold hopf gate b pointer t c; group
  rw [orderLoss,P,Q',transport,inv_chord]
private theorem polarized (y z : Spin) : chord y z = 2-2*dot (y:Q) (z:Q) := by
  rw [chord,sub_eq_add_neg,Quaternion.normSq_add,Quaternion.normSq_neg,norm_one,norm_one]
  simp [dot]; ring
private theorem projection (g : Gate) (x : Spin) :
    paired g x = -2*dot (normal g) (pointer g x : Q) := by
  have p : pointer g (spin*x) = spin * pointer g x * spin⁻¹ := by unfold pointer; group
  have k : chord (a g) (spin * pointer g x * spin⁻¹) = chord (spin⁻¹ * a g * spin) (pointer g x) := by
    have h := transport spin spin⁻¹ (spin⁻¹*a g*spin) (pointer g x)
    simpa [mul_assoc] using h
  rw [paired,ordered,ordered,p,k,polarized,polarized]
  simp only [dot,normal,sub_mul,Quaternion.re_sub]
  ring
private theorem phase_coordinates (g : Gate) : (normal g).re = 0 ∧ (normal g).imI = 0 ∧
    (normal g).imJ^2 + (normal g).imK^2 =
    (38/181)^2 * ((a g : Q).imJ^2+(a g : Q).imK^2) := by
  let r : Q := a g
  change (star (spin : Q) * r * (spin : Q) - r).re = _ ∧
    (star (spin : Q) * r * (spin : Q) - r).imI = _ ∧ _
  change _ ∧ _ ∧ (star (spin : Q) * r * (spin : Q) - r).imJ^2 +
    (star (spin : Q) * r * (spin : Q) - r).imK^2 = _
  change _ ∧ _ ∧ _ = (38/181)^2*(r.imJ^2+r.imK^2)
  simp only [spin,lift,Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem transverse_axis (g : Gate) : (t g : Q).re = 0 ∧ (t g : Q).imI = 0 := by
  obtain ⟨h,i,j,k⟩ := g
  change (star (fixed : Q) * star (unit (i,j,k)) * fixed.val * unit (i,j,k)).re = 0 ∧
    (star (fixed : Q) * star (unit (i,j,k)) * fixed.val * unit (i,j,k)).imI = 0
  cases i <;> cases j <;> cases k <;>
    norm_num [fixed,lift,unit,sign,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

private theorem pure_square (b : Q) (h : b.re = 0) (u : Quaternion.normSq b = 1) : b*b = -1 := by
  have neg : star b = -b := by ext <;> simp [h]
  have hh := Quaternion.self_mul_star b
  rw [neg,u,mul_neg] at hh
  simpa using congrArg Neg.neg hh

private theorem reachable (g : Gate) (y : Q) (pure : y.re=0) (unitY : Quaternion.normSq y=1) :
    ∃ x : Spin, (pointer g x : Q) = y := by
  let z : Q := t g
  have z0 : z.re = 0 := (transverse_axis g).1
  have z1 : z.imI = 0 := (transverse_axis g).2
  have nz : Quaternion.normSq z = 1 := norm_one (t g)
  have rot (r : Q) (nr : Quaternion.normSq r = 1) (key : r*z = y*r) :
      (pointer g (lift r nr) : Q) = y := by
    change r*z*star r = y
    rw [key,mul_assoc,Quaternion.self_mul_star,nr]; simp
  by_cases hz : y+z=0
  · have ht : y= -z := eq_neg_of_add_eq_zero_left hz
    refine ⟨fixed,rot _ _ ?_⟩
    change (⟨0,1,0,0⟩:Q)*z = y*(⟨0,1,0,0⟩:Q)
    rw [ht]
    ext <;> simp [z0,z1]
  · let q := y+z
    have hq : 0 < Quaternion.normSq q := lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm (Quaternion.normSq_ne_zero.mpr hz))
    let m := Real.sqrt (Quaternion.normSq q)
    have hm : m^2 = Quaternion.normSq q := Real.sq_sqrt hq.le
    have pos : 0 < m := Real.sqrt_pos.mpr hq
    have unitq : Quaternion.normSq (m⁻¹ • q) = 1 := by
      rw [Quaternion.normSq_smul,← hm,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ pos.ne')]
    refine ⟨lift _ unitq,rot _ unitq ?_⟩
    have comm : q*z=y*q := by
      simp only [q,add_mul,mul_add,pure_square z z0 nz,pure_square y pure unitY]
      abel
    rw [smul_mul_assoc,mul_smul_comm,comm]

/-- The raw integer code is sixteen times the squared transverse length of the relative gate. -/
def widthCode (g : Gate) : ℤ :=
  let bit (b : Bool) : ℤ := if b then 1 else -1
  let h := g.1
  let k := g.2
  let j := bit h.2.1-bit k.2.1+bit k.1*bit h.2.2-bit k.2.2*bit h.1
  let l := bit h.2.2-bit k.2.2-bit k.1*bit h.2.1+bit k.2.1*bit h.1
  j^2+l^2

private theorem scaled (g : Gate) : ((a g : Q).imJ^2+(a g : Q).imK^2) = (widthCode g:ℝ)/16 := by
  obtain ⟨⟨i,j,k⟩,⟨p,q,r⟩⟩ := g
  change (star (unit (p,q,r))*unit (i,j,k)).imJ^2 + (star (unit (p,q,r))*unit (i,j,k)).imK^2 = _
  cases i <;> cases j <;> cases k <;> cases p <;> cases q <;> cases r <;>
    norm_num [widthCode,unit,sign,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

private theorem scalar (g : Gate) (y : Q) : dot (normal g) y =
    (normal g).imJ*y.imJ + (normal g).imK*y.imK := by
  simp [dot,(phase_coordinates g).1,(phase_coordinates g).2.1]

private theorem disk (j k d : ℝ) :
    (∃ y : Q, y.re=0 ∧ Quaternion.normSq y=1 ∧ d = -2*(j*y.imJ+k*y.imK)) ↔
    d^2 ≤ 4*(j^2+k^2) := by
  constructor
  · rintro ⟨y,h,unitY,rfl⟩
    rw [Quaternion.normSq_def',h] at unitY
    have remainder : 0 ≤ (j^2+k^2)*(1-y.imJ^2-y.imK^2) :=
      mul_nonneg (by positivity) (by nlinarith [sq_nonneg y.imI])
    nlinarith only [remainder,sq_nonneg (j*y.imK-k*y.imJ)]
  · intro hd
    let m := j^2+k^2
    by_cases hm : m=0
    · have dd : d=0 := by change d^2 ≤ 4*m at hd; rw [hm] at hd; nlinarith [sq_nonneg d]
      exact ⟨⟨0,1,0,0⟩,rfl,by norm_num [Quaternion.normSq_def'],by simp [dd]⟩
    · have pos : 0 < m := lt_of_le_of_ne (by dsimp [m]; positivity) (Ne.symm hm)
      let c := -d/(2*m)
      have slope : c*(2*m) = -d := div_mul_cancel₀ _ (by positivity)
      have rem' : 0 ≤ 1-c^2*m := by
        have bound := hd
        change d^2 ≤ 4*m at bound
        have hsq := congrArg (fun v : ℝ => v^2) slope
        have hp : 0 < 4*m := by positivity
        have hh : 0 ≤ (1-c^2*m)*(4*m) := by nlinarith only [hsq,bound]
        exact nonneg_of_mul_nonneg_left hh hp
      let y : Q := ⟨0,Real.sqrt (1-c^2*m), c*j,c*k⟩
      refine ⟨y,rfl,?_,?_⟩
      · rw [Quaternion.normSq_def']
        change 0^2+(Real.sqrt (1-c^2*m))^2+(c*j)^2+(c*k)^2=1
        rw [Real.sq_sqrt rem']; dsimp [m]; ring
      · change d= -2*(j*(c*j)+k*(c*k))
        dsimp [m] at slope
        linarith only [slope]

/-- The signed difference between the two squared order discrepancies is a
spherical projection. Its range includes every interior point and both endpoints. -/
private theorem projected_range (g : Gate) (d : ℝ) :
    (∀ x : Spin, paired g x = -2*dot (normal g) (pointer g x : Q)) ∧
    ((∃ x : Spin, paired g x = d) ↔ d^2 ≤ (76/181)^2*((widthCode g:ℝ)/16)) := by
  refine ⟨projection g,?_⟩
  have e : 4*((normal g).imJ^2+(normal g).imK^2) =
      (76/181)^2*((widthCode g:ℝ)/16) := by rw [(phase_coordinates g).2.2,scaled]; ring
  rw [←e,←disk]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨pointer g x,?_,norm_one _,?_⟩
    · have re_comm (b c : Q) : (b*c).re=(c*b).re := by simp only [Quaternion.re_mul]; ring
      change ((x:Q)*(t g:Q)*star (x:Q)).re=0
      rw [re_comm,mul_assoc (star (x:Q)) (x:Q) _ |>.symm,Quaternion.star_mul_self,norm_one,Quaternion.coe_one,one_mul]
      exact (transverse_axis g).1
    · rw [projection,scalar]
  · rintro ⟨y,h,hy,hd⟩
    obtain ⟨x,hx⟩ := reachable g y h hy
    exact ⟨x,by rw [projection,scalar,hx,hd]⟩

/-- The native family has 16 silent addresses, 32 of half the maximal squared
width, and 16 of maximal squared width. These exhaust the 64 addresses. -/
private theorem width_classes :
    (∀ g : Gate, widthCode g=0 ∨ widthCode g=8 ∨ widthCode g=16) ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=0)).card=16 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=8)).card=32 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=16)).card=16 := by
  decide +kernel

/-- The sharp closed support intervals of the literal paired Hopf order
comparison, together with the gate multiplicity of each interval. -/
theorem paired_range :
    (∀ (g : Gate) (d : ℝ),
      (∀ x : Spin, paired g x = -2*dot (normal g) (pointer g x : Q)) ∧
      ((∃ x : Spin, paired g x = d) ↔ d^2 ≤ (76/181)^2*((widthCode g:ℝ)/16))) ∧
    (∀ g : Gate, widthCode g=0 ∨ widthCode g=8 ∨ widthCode g=16) ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=0)).card=16 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=8)).card=32 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=16)).card=16 :=
  ⟨projected_range,width_classes⟩

end D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
