/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn
   mirror-E: none(waiver:geometric-timelike-edge-return)
   anchors: []
   utility: none
   digest: Actual positive Lorentz seam compositions have trivial meridian holonomy at zero edge deficit. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn

def dot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im
def cross (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re

-- Use the frozen ray-aligned normal map after changing to real coordinates
-- and normalizing the outgoing frame by its unit boundary ray.
private theorem complex_from_positive_frame (L : ℂ →ₗ[ℝ] ℂ) (u : ℂ)
    (hu : dot u u = 1)
    (hN : dot (L u) (L u) = 1) (hD : dot (L u) (L (Complex.I*u)) = 0)
    (hC : cross (L u) (L (Complex.I*u)) = 1) :
    ∀ z : ℂ, L z = L u * (z/u) := by
  let v := L u
  let M : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => star v * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := by intro r z; simp [Complex.real_smul]; ring }
  let E := Complex.equivRealProdLm
  let F := E.toLinearMap.comp (M.comp (L.comp E.symm.toLinearMap))
  have hr : u.re^2 + u.im^2 = 1 := by simpa [dot,pow_two] using hu
  have hv : v * star v = 1 := by
    apply Complex.ext
    · simpa [Complex.mul_re, Complex.star_def, dot, v] using hN
    · simp [Complex.mul_im, Complex.star_def]
      ring
  have hu' : star u * u = 1 := by
    apply Complex.ext
    · simpa [Complex.mul_re, Complex.star_def, dot, mul_comm] using hu
    · simp [Complex.mul_im, Complex.star_def]
      ring
  have hne : u ≠ 0 := by intro h; simp [h,dot] at hu
  open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn in
  have hout : F (outgoing u.re u.im) = (1,0) := by
    change E (star v * L ⟨u.re,u.im⟩) = (1,0)
    rw [show (⟨u.re,u.im⟩ : ℂ) = u by exact Complex.eta u]
    rw [show star v * L u = 1 by change star v*v=1; rw [mul_comm,hv]]
    rfl
  open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn in
  have hadv : F (advance u.re u.im) = (0,1) := by
    change E (star v * L ⟨-u.im,u.re⟩) = (0,1)
    rw [show (⟨-u.im,u.re⟩ : ℂ) = Complex.I*u by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
    apply Prod.ext
    · change (star v * L (Complex.I*u)).re = 0
      simpa [Complex.mul_re, Complex.star_def, dot, v, mul_comm, add_comm] using hD
    · change (star v * L (Complex.I*u)).im = 1
      simpa [Complex.mul_im, Complex.star_def, cross, v, sub_eq_add_neg, add_comm,
        mul_comm] using hC
  have hF := D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn.uniquely_forced u.re u.im
    hr F hout (by rw [hadv]; norm_num [D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn.sq])
    (by rw [hadv]) (by rw [hadv]; norm_num)
  intro z
  have h := hF (z.re,z.im)
  have hcomp : star v * L z = star u * z := by
    apply Complex.ext
    · have h' := congrArg Prod.fst h
      change (star v * L ⟨z.re,z.im⟩).re = _ at h'
      rw [show (⟨z.re,z.im⟩ : ℂ) = z by exact Complex.eta z] at h'
      simpa [D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn.change,
        Complex.mul_re, Complex.star_def, add_comm, mul_comm] using h'
    · have h' := congrArg Prod.snd h
      change (star v * L ⟨z.re,z.im⟩).im = _ at h'
      rw [show (⟨z.re,z.im⟩ : ℂ) = z by exact Complex.eta z] at h'
      simpa [D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn.change,
        Complex.mul_im, Complex.star_def, sub_eq_add_neg, add_comm, mul_comm] using h'
  calc
    L z = v*(star v*L z) := by rw [← mul_assoc,hv,one_mul]
    _ = v*(star u*z) := by rw [hcomp]
    _ = v*(z/u) := by
      congr 1
      apply (eq_div_iff hne).2
      calc
        star u*z*u = z*(star u*u) := by ring
        _ = z := by rw [hu',mul_one]

def phase (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)
theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_tau : phase (2*Real.pi)=1 := by
  unfold phase
  push_cast
  have h : (2:ℂ)*(Real.pi:ℂ)*Complex.I = (2*(Real.pi:ℂ))*Complex.I := rfl
  rw [h]
  simpa [mul_comm,mul_left_comm,mul_assoc] using Complex.exp_two_pi_mul_I

def follow (f : List (ℂ →ₗ[ℝ] ℂ)) (z : ℂ) :=
  f.foldl (fun z L => L z) z

/-- Physical rays in the normal planes of successive actual occurrences.
The represented outgoing ray is phase(angle) times incoming. Only the
ray match and oriented Gram data are given for the *actual* linear seam. -/
inductive Tour : ℂ → ℂ → List (ℂ →ₗ[ℝ] ℂ) → List ℝ → Prop
  | nil (u : ℂ) (h : u ≠ 0) : Tour u u [] []
  | cons {u w v last : ℂ} {L : ℂ →ₗ[ℝ] ℂ} {Ls : List (ℂ →ₗ[ℝ] ℂ)}
      {a : ℝ} {as : List ℝ} (hu : u ≠ 0) (hw : dot w w = 1)
      (hsector : w = phase a * u) (hseam : L w = v)
      (hN : dot (L w) (L w)=1) (hD : dot (L w) (L (Complex.I*w))=0)
      (hC : cross (L w) (L (Complex.I*w))=1)
      (tail : Tour v last Ls as) : Tour u last (L::Ls) (a::as)


theorem phase_ne_zero (a : ℝ) : phase a ≠ 0 := Complex.exp_ne_zero _

theorem follow_transport {u v : ℂ} {L : List (ℂ →ₗ[ℝ] ℂ)} {a : List ℝ}
    (T : Tour u v L a) (z : ℂ) : follow L z = v * (z / (u * phase a.sum)) := by
  induction T generalizing z with
  | nil u hu =>
    simp only [follow,List.foldl_nil,List.sum_nil,phase_zero,mul_one]
    rw [← mul_div_assoc,mul_div_cancel_left₀ z hu]
  | @cons u w v last L Ls a as hu hw hsector hseam hN hD hC tail ih =>
    have hv : v ≠ 0 := by
      intro e
      rw [hseam,e] at hN
      simp [dot] at hN
    have hturn := complex_from_positive_frame L w hw hN hD hC z
    rw [hseam] at hturn
    simp only [follow,List.foldl_cons,List.sum_cons,phase_add]
    rw [show List.foldl (fun z L => L z) (L z) Ls = follow Ls (L z) by rfl,
      ih,hturn,hsector]
    have he : phase a ≠ 0 := phase_ne_zero _
    have hef : phase as.sum ≠ 0 := phase_ne_zero _
    field_simp
    <;> ring

theorem edge_zero_deficit_identity {u : ℂ} {L : List (ℂ →ₗ[ℝ] ℂ)} {a : List ℝ}
    (T : Tour u u L a) (hu : u ≠ 0) (h : a.sum=2*Real.pi) :
    ∀ z : ℂ, follow L z = z := by
  intro z
  rw [follow_transport T z,h,phase_tau,mul_one]
  rw [← mul_div_assoc,mul_div_cancel_left₀ z hu]

abbrev Ax := ℝ × ℝ
abbrev Carrier := Ax × ℂ
def pairing (x y : Carrier) : ℝ := -x.1.1*y.1.1+x.1.2*y.1.2+dot x.2 y.2
def eTime : Carrier := ((1,0),0)
def eLong : Carrier := ((0,1),0)

theorem lorentz_matching_no_cross_term (L : Carrier →ₗ[ℝ] Carrier)
  (hG : ∀ x y, pairing (L x) (L y)=pairing x y)
  (h₀ : L eTime=eTime) (h₁ : L eLong=eLong) (x : ℂ) :
    (L (0,x)).1=0 := by
  have a := hG (0,x) eTime
  have b := hG (0,x) eLong
  rw [h₀] at a
  rw [h₁] at b
  simp [pairing,eTime,eLong,dot] at a b ⊢
  exact Prod.ext a b


def normal (L : Carrier →ₗ[ℝ] Carrier) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.snd ℝ Ax ℂ).comp (L.comp (LinearMap.inr ℝ Ax ℂ))

structure EdgeSeam (L : Carrier →ₗ[ℝ] Carrier) : Prop where
  gram : ∀ x y, pairing (L x) (L y)=pairing x y
  time : L eTime=eTime
  long : L eLong=eLong

theorem actual_decomposition {L : Carrier →ₗ[ℝ] Carrier} (H : EdgeSeam L)
    (a : Ax) (z : ℂ) : L (a,z)=(a,normal L z) := by
  have he : (a,z) = a.1 • eTime + a.2 • eLong + (0,z) := by
    simp [eTime,eLong]
  rw [he,map_add,map_add,map_smul,map_smul,H.time,H.long]
  have hnorm : L (0,z) = (0,normal L z) :=
    Prod.ext (lorentz_matching_no_cross_term L H.gram H.time H.long z) rfl
  rw [hnorm]
  simp [eTime,eLong]

theorem normal_gram {L : Carrier →ₗ[ℝ] Carrier} (H : EdgeSeam L)
    (z w : ℂ) : dot (normal L z) (normal L w) = dot z w := by
  have hh := H.gram (0,z) (0,w)
  rw [actual_decomposition H, actual_decomposition H] at hh
  simpa [pairing] using hh

theorem actual_positive_frame {L : Carrier →ₗ[ℝ] Carrier} (H : EdgeSeam L)
    (z : ℂ) (hN : dot z z=1) (hC : 0 < cross (normal L z) (normal L (Complex.I*z))) :
    dot (normal L z) (normal L z)=1 ∧
    dot (normal L z) (normal L (Complex.I*z))=0 ∧
    cross (normal L z) (normal L (Complex.I*z))=1 := by
  have hA := (normal_gram H z z).trans hN
  have hB := normal_gram H z (Complex.I*z)
  have hB' : dot (normal L z) (normal L (Complex.I*z))=0 := by
    rw [hB]
    simp [dot,Complex.mul_re,Complex.mul_im]
    ring
  have hD := normal_gram H (Complex.I*z) (Complex.I*z)
  have hD' : dot (normal L (Complex.I*z)) (normal L (Complex.I*z))=1 := by
    rw [hD,←hN]
    simp [dot,Complex.mul_re,Complex.mul_im]
    ring
  have ident (u v : ℂ) : (cross u v)^2 = dot u u * dot v v - (dot u v)^2 := by
    simp only [cross,dot]; ring
  have hS := ident (normal L z) (normal L (Complex.I*z))
  rw [hA,hB',hD',one_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at hS
  exact ⟨hA,hB',by nlinarith⟩

def followActual (Ls : List (Carrier →ₗ[ℝ] Carrier)) (x : Carrier) : Carrier :=
  Ls.foldl (fun x L=>L x) x

theorem actual_return_formula (Ls : List (Carrier →ₗ[ℝ] Carrier))
    (H : ∀ L ∈ Ls, EdgeSeam L) (a : Ax) (z : ℂ) :
    followActual Ls (a,z) = (a,follow (Ls.map normal) z) := by
  induction Ls generalizing z with
  | nil => rfl
  | cons L tail ih =>
    have ht : ∀ K ∈ tail, EdgeSeam K := fun K h => H K (List.mem_cons_of_mem L h)
    change followActual tail (L (a,z)) = (a,follow (tail.map normal) (normal L z))
    rw [actual_decomposition (H L List.mem_cons_self),ih ht]

theorem actual_zero_deficit_identity (Ls : List (Carrier →ₗ[ℝ] Carrier))
    (H : ∀ L ∈ Ls, EdgeSeam L) {u : ℂ} {sector : List ℝ}
    (T : Tour u u (Ls.map normal) sector) (hu : u≠0) (h : sector.sum=2*Real.pi)
    (a : Ax) (z : ℂ) : followActual Ls (a,z)=(a,z) := by
  rw [actual_return_formula Ls H a z,edge_zero_deficit_identity T hu h z]


/-- In normalized edge coordinates the ordered endpoint vectors are
(0,1,0) and (s,t,0) with s ≠ 0. Fixing these *vectors*, rather than only
their projective lines as an unordered set, is enough. -/
theorem seam_from_ordered_endpoints {L : Carrier →ₗ[ℝ] Carrier}
    (s t : ℝ) (hs : s≠0) (hG : ∀ x y, pairing (L x) (L y)=pairing x y)
    (hFirst : L eLong=eLong) (hSecond : L ((s,t),0)=((s,t),0)) : EdgeSeam L := by
  refine ⟨hG,?_,hFirst⟩
  have e : ((s,t),0) = s • eTime + t • eLong := by simp [eTime,eLong]
  rw [e,map_add,map_smul,map_smul,hFirst,add_left_inj] at hSecond
  have h := congrArg (fun x : Carrier => s⁻¹ • x) hSecond
  simpa [smul_smul,inv_mul_cancel₀ hs] using h

inductive GeometricTour : ℂ → ℂ → List (Carrier →ₗ[ℝ] Carrier) → List ℝ → Prop
  | nil (u : ℂ) (h : u ≠ 0) : GeometricTour u u [] []
  | cons {u w v last : ℂ} {L : Carrier →ₗ[ℝ] Carrier} {Ls : List (Carrier →ₗ[ℝ] Carrier)}
      {a : ℝ} {as : List ℝ} (hu : u ≠ 0) (hw : dot w w=1)
      (hsector : w = phase a * u) (hseam : normal L w = v)
      (s t : ℝ) (hs : s≠0) (hG : ∀ x y, pairing (L x) (L y)=pairing x y)
      (hFirst : L eLong=eLong) (hSecond : L ((s,t),0)=((s,t),0))
      (positiveHand : 0 < cross (normal L w) (normal L (Complex.I*w)))
      (tail : GeometricTour v last Ls as) : GeometricTour u last (L::Ls) (a::as)

theorem actual_geometric_tour {u v : ℂ} {Ls : List (Carrier →ₗ[ℝ] Carrier)}
    {as : List ℝ} (T : GeometricTour u v Ls as) :
    (∀ L ∈ Ls, EdgeSeam L) ∧ Tour u v (Ls.map normal) as := by
  induction T with
  | nil u hu => simp only [List.map_nil,List.not_mem_nil,false_implies,implies_true,true_and]; exact Tour.nil u hu
  | @cons u w v last L Ls a as hu hw hsector hmatch s t hs hG hf hsecond hpos tail ih =>
    have hW : w ≠ 0 := by intro e; simp [e,dot] at hw
    have H := seam_from_ordered_endpoints s t hs hG hf hsecond
    have ⟨hN,hD,hC⟩ := actual_positive_frame H w hw hpos
    constructor
    · intro K hK
      rcases List.mem_cons.1 hK with e | hh
      · subst K; exact H
      · exact ih.1 K hh
    · exact Tour.cons hu hw hsector hmatch hN hD hC ih.2

theorem geometric_return_cocycle {u v : ℂ} {Ls : List (Carrier →ₗ[ℝ] Carrier)}
    {as : List ℝ} (T : GeometricTour u v Ls as) (a : Ax) (z : ℂ) :
    followActual Ls (a,z)=(a,v*(z/(u*phase as.sum))) := by
  have ⟨h,G⟩ := actual_geometric_tour T
  rw [actual_return_formula Ls h a z,follow_transport G z]

theorem geometric_meridian_identity {u : ℂ} {Ls : List (Carrier →ₗ[ℝ] Carrier)}
    {as : List ℝ} (T : GeometricTour u u Ls as)
    (h : as.sum=2*Real.pi) (a : Ax) (z : ℂ) : followActual Ls (a,z)=(a,z) := by
  have hu : u≠0 := by cases T <;> assumption
  have ⟨hH,G⟩ := actual_geometric_tour T
  exact actual_zero_deficit_identity Ls hH G hu h a z

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.edge_zero_deficit_identity
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.lorentz_matching_no_cross_term

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.actual_positive_frame
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.actual_zero_deficit_identity

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.geometric_return_cocycle
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.GeometricEdgeReturn.geometric_meridian_identity
