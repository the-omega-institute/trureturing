/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalBuresTiltCovariance
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalBuresTiltCovariance
   mirror-E: none(waiver:actual-tilted-charge-projected-covariance)
   anchors: []
   utility: none
   digest: Actual literal tilted count covariance and equilibrium harmonic charge-rate identity. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalBuresChargePath
import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalBuresTiltCovariance
open LiteralCategoryHistograms PhysicalBuresChargePath
noncomputable section
set_option autoImplicit false

/-- Actual noncap flag multiplicity at reverse-deficit activity t. The
protected category sizes and excess values, excluding only the cap
category, determine the site law. -/
def siteWeight (t : ℝ) (i : Fin 4) : ℝ :=
  (sizes i.succ:ℝ)*t^(5-excess i.succ)

def ordinary (i : Fin 4) : ℝ := if i=3 then 0 else 1

def deficit (i : Fin 4) : ℝ := (5-excess i.succ:ℕ)

def tiltedMoment (t : ℝ) (f : Fin 4→ℝ) : ℝ :=
  (∑ i,siteWeight t i*f i)/(∑ i,siteWeight t i)

def G (t : ℝ) : ℝ := 16*t^3+8*t^4+14*t^5

def G1 (t : ℝ) : ℝ := 48*t^3+32*t^4+70*t^5

def G2 (t : ℝ) : ℝ := 144*t^3+128*t^4+350*t^5

def ordinaryFraction (t : ℝ) : ℝ := G t/(G t+8)

def ordinaryMean (t : ℝ) : ℝ := G1 t/G t

def ordinaryVariance (t : ℝ) : ℝ := G2 t/G t-(ordinaryMean t)^2

def chargeDensity (t : ℝ) : ℝ := G1 t/(G t+8)

/-- The literal raw physical tilt gives its exact first and second
indicator, charge and mixed moments. -/
theorem actual_tilt_moments (t : ℝ) :
    tiltedMoment t ordinary=ordinaryFraction t ∧
    tiltedMoment t (fun i=>(ordinary i)^2)=ordinaryFraction t ∧
    tiltedMoment t deficit=chargeDensity t ∧
    tiltedMoment t (fun i=>(deficit i)^2)=G2 t/(G t+8) ∧
    tiltedMoment t (fun i=>ordinary i*deficit i)=chargeDensity t := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [tiltedMoment,siteWeight,ordinary,deficit,sizes,excess,
      ordinaryFraction,chargeDensity,G,G1,G2,Fin.sum_univ_four] <;> ring_nf

private theorem ordinary_det (t : ℝ) :
    G t*G2 t-(G1 t)^2=128*t^7+896*t^8+112*t^9 := by
  unfold G G1 G2
  ring

private theorem G_pos {t : ℝ} (ht : 0<t) : 0<G t := by
  unfold G
  positivity

private theorem G2_pos {t : ℝ} (ht : 0<t) : 0<G2 t := by
  unfold G2
  positivity

private theorem ordinary_det_pos {t : ℝ} (ht : 0<t) :
    0<G t*G2 t-(G1 t)^2 := by
  rw [ordinary_det]
  positivity

private theorem charge_det_pos {t : ℝ} (ht : 0<t) :
    0<(G t+8)*G2 t-(G1 t)^2 := by
  have h:=ordinary_det_pos ht
  nlinarith [G2_pos ht]

/-- Charge-projected covariance of the actual ordinary-site indicator:
subtract its squared charge covariance divided by charge variance. -/
def projectedCovariance (t : ℝ) : ℝ :=
  tiltedMoment t (fun i=>(ordinary i)^2)-(tiltedMoment t ordinary)^2 -
    (tiltedMoment t (fun i=>ordinary i*deficit i)-
      tiltedMoment t ordinary*tiltedMoment t deficit)^2/
    (tiltedMoment t (fun i=>(deficit i)^2)-(tiltedMoment t deficit)^2)

/-- Exact positive charge-projected covariance as a physical polynomial
ratio. The two determinants are strictly positive for every t>0. -/
theorem actual_projected_covariance (t : ℝ) (ht : 0<t) :
    projectedCovariance t=
      8*(G t*G2 t-(G1 t)^2)/((G t+8)*((G t+8)*G2 t-(G1 t)^2)) ∧
    0<projectedCovariance t := by
  obtain ⟨h1,h2,h3,h4,h5⟩:=actual_tilt_moments t
  have hg:=G_pos ht
  have hd:=charge_det_pos ht
  have hz : G t+8≠0 := ne_of_gt (by linarith : 0<G t+8)
  have hv : G2 t/(G t+8)-(G1 t/(G t+8))^2=
      ((G t+8)*G2 t-(G1 t)^2)/(G t+8)^2 := by
    field_simp [hz] <;> ring
  have hc : projectedCovariance t=
      8*(G t*G2 t-(G1 t)^2)/((G t+8)*((G t+8)*G2 t-(G1 t)^2)) := by
    unfold projectedCovariance
    rw [h1,h2,h3,h4,h5]
    unfold ordinaryFraction chargeDensity
    rw [hv]
    field_simp [hz,hd.ne'] <;> ring
  have ho:=ordinary_det_pos ht
  exact ⟨hc,by rw [hc]; positivity⟩

/-- Actual equilibrium tilt conductance comes from the two physical
three-site harmonic masses, with literal deficit-nine and deficit-ten
activity powers. -/
def equilibriumConductance (t : ℝ) : ℝ :=
  (harmonicPair 6*t^9+harmonicPair 5*t^10)/(G t+8)^3

def upwardRate (t s : ℝ) : ℝ :=
  (1-s)*s^2*(harmonicPair 6*t^9+harmonicPair 5*t^10)/(8*(G t)^2)

def downwardRate (t s : ℝ) : ℝ :=
  s^3*(harmonicPair 6*t^9+harmonicPair 5*t^10)/(G t)^3

/-- Literal equilibrium ordinary fraction makes both actual
three-site harmonic rate expressions coincide. -/
theorem actual_equilibrium_common_rate (t : ℝ) (ht : 0<t) :
    upwardRate t (ordinaryFraction t)=equilibriumConductance t ∧
    downwardRate t (ordinaryFraction t)=equilibriumConductance t := by
  have hg : G t≠0 := (G_pos ht).ne'
  have hgp:=G_pos ht
  have hz : G t+8≠0 := ne_of_gt (by linarith : 0<G t+8)
  constructor <;> simp only [upwardRate,downwardRate,ordinaryFraction,equilibriumConductance] <;>
    field_simp [hg,hz] <;> ring

/-- Exact covariance-normalized equilibrium rate identity. This is the
finite literal algebraic bridge in the density spectral theorem; the
analytic saddle, discrete derivative convergence and quantum attachment
are written mathematics, not asserted kernel-native here. -/
theorem actual_density_rate_covariance_bridge (t : ℝ) (ht : 0<t) :
    equilibriumConductance t/projectedCovariance t=
      equilibriumConductance t*
        (1/(ordinaryFraction t*(1-ordinaryFraction t))+
         (chargeDensity t)^2/((ordinaryFraction t)^3*ordinaryVariance t)) := by
  have hg:=G_pos ht
  have hz : G t+8≠0 := ne_of_gt (by linarith : 0<G t+8)
  have hd:=charge_det_pos ht
  have ho:=ordinary_det_pos ht
  have hv : G2 t/G t-(G1 t/G t)^2=
      (G t*G2 t-(G1 t)^2)/(G t)^2 := by
    field_simp [hg.ne'] <;> ring
  have hs : 1-G t/(G t+8)=8/(G t+8) := by
    field_simp [hz] <;> ring
  rw [(actual_projected_covariance t ht).1]
  unfold ordinaryFraction chargeDensity ordinaryVariance ordinaryMean
  rw [hv,hs]
  field_simp [hg.ne',hz,hd.ne',ho.ne'] <;> ring

end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalBuresTiltCovariance
