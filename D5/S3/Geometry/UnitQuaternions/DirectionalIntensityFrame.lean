/- GID: D5/S3/Geometry/UnitQuaternions/DirectionalIntensityFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/DirectionalIntensityFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A five-ray pentagon is the unique smallest directional intensity analyzer attaining the sharp robust Frobenius gain. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame

open Finset

/-- A rank-one intensity analyzer on a unit spatial ray. -/
structure Ray where
  a : ℝ
  b : ℝ
  c : ℝ
  unit : a^2+b^2+c^2=1

/-- The symmetric contrast with rows (0,x,y), (x,u,v), (y,v,−u). -/
structure Contrast where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def frob (h : Contrast) := 2*(h.x^2+h.y^2+h.u^2+h.v^2)

def intensity (r : Ray) (h : Contrast) :=
  r.a*(h.x*r.b+h.y*r.c) +
  r.b*(h.x*r.a+h.u*r.b+h.v*r.c) +
  r.c*(h.y*r.a+h.v*r.b-h.u*r.c)

def guarantee {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray) (g : ℝ) :=
  ∀ h, g*frob h ≤ ∑ i,p i*(intensity (r i) h)^2

def ex : Contrast := ⟨1,0,0,0⟩
def ey : Contrast := ⟨0,1,0,0⟩
def eu : Contrast := ⟨0,0,1,0⟩
def ev : Contrast := ⟨0,0,0,1⟩

private theorem ray_certificate (r : Ray) (w : ℝ) :
  w*(intensity r ex)^2/10+w*(intensity r ey)^2/10+
  3*(w*(intensity r eu)^2)/20+3*(w*(intensity r ev)^2)/20 =
  (4/25)*w - w*(r.a^2-1/5)^2/4 := by
  dsimp [intensity,ex,ey,eu,ev]
  linear_combination (w*(5*r.a^2+3*r.b^2+3*r.c^2+3)/20) * r.unit

/-- The loss below the best universal gain controls the weighted squared deviations
of the individual axial squared coordinates from the optimal value. -/
private theorem certificate {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (mass : ∑ i,p i=1) {g : ℝ} (bound : guarantee p r g) :
    g + (∑ i,p i*((r i).a^2-1/5)^2)/4 ≤ 4/25 := by
  have hx := bound ex
  have hy := bound ey
  have hu := bound eu
  have hv := bound ev
  norm_num [frob,ex,ey,eu,ev] at hx hy hu hv
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => ray_certificate (r i) (p i))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,mass,mul_one] at eq
  dsimp only [ex,ey,eu,ev] at eq
  linarith only [hx,hy,hu,hv,eq]

private theorem upper {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (pos : ∀ i,0 ≤ p i) (mass : ∑ i,p i=1) {g : ℝ} (bound : guarantee p r g) : g ≤ 4/25 := by
  have c := certificate p r mass bound
  have hn : 0 ≤ ∑ i,p i*((r i).a^2-1/5)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg _)
  linarith

private theorem forced_latitude {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (pos : ∀ i,0 < p i) (mass : ∑ i,p i=1) (bound : guarantee p r (4/25)) :
    ∀ i,(r i).a^2=1/5 := by
  have c := certificate p r mass bound
  have hn (i : Fin n) : 0 ≤ p i*((r i).a^2-1/5)^2 := mul_nonneg (pos i).le (sq_nonneg _)
  have total : (∑ i,p i*((r i).a^2-1/5)^2)=0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => hn i)
    linarith only [c]
  have each := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i) |>.mp total
  intro i
  have h := each i (Finset.mem_univ i)
  rcases mul_eq_zero.mp h with z|z
  · exact (ne_of_gt (pos i) z).elim
  · nlinarith

open Finset Complex Matrix
open scoped ComplexConjugate

def modes {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) :=
  ∀ k : ℕ, 1≤k → k≤4 → ∑ i, (p i:ℂ)*(z i)^k=0

private theorem cancelPowers (z : ℂ) (hz : z*conj z=1) (i j : ℕ) :
    conj z^i*z^j=if i≤j then z^(j-i) else conj z^(i-j) := by
  split_ifs with h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    simp [←mul_assoc,←mul_pow,mul_comm (conj z) z,hz]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [pow_add]
    calc
      conj z^j*conj z^k*z^j = (z*conj z)^j*conj z^k := by rw [mul_pow];ring
      _ = conj z^(j+k-j) := by simp [hz]

def analysis {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin 5) (Fin n) ℂ :=
  fun j i => conj (z i)^j.val

def synthesis {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin 5) ℂ :=
  fun i j => (p i:ℂ)*(z i)^j.val

private theorem harmonicIdentity {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : modes p z) :
    analysis z * synthesis p z=1 := by
  classical
  ext j k
  rw [Matrix.mul_apply]
  simp only [analysis,synthesis]
  have transform (i : Fin n) : conj (z i)^j.val*((p i:ℂ)*z i^k.val) =
      (p i:ℂ)*(if j.val≤k.val then z i^(k.val-j.val) else conj (z i)^(j.val-k.val)) := by
    rw [← cancelPowers (z i) (unit i)]; ring
  simp_rw [transform]
  by_cases eq : j=k
  · subst k
    simpa [Matrix.one_apply] using (congrArg Complex.ofReal mass)
  · rw [Matrix.one_apply_ne eq]
    by_cases le : j.val≤k.val
    · simp only [le,ite_true]
      apply mom <;> have h := k.isLt <;> have ne := fun e => eq (Fin.ext e) <;> omega
    · simp only [le,ite_false]
      have h := mom (j.val-k.val) (by omega) (by have h := j.isLt;omega)
      simpa using congrArg (fun a : ℂ => conj a) h

private theorem fiveNecessary {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : modes p z) : 5≤n := by
  have h := Matrix.rank_mul_le_left (analysis z) (synthesis p z)
  rw [harmonicIdentity p z mass unit mom,Matrix.rank_one] at h
  exact (by simpa using h : 5≤(analysis z).rank) |>.trans (by simpa using (analysis z).rank_le_card_width)

private theorem fifthRoot {a : ℂ} (h : (∑ k : Fin 5,a^k.val)=0) : a^5=1 ∧ a≠1 := by
  have eq : 1+a+a^2+a^3+a^4=0 := by simpa [Fin.sum_univ_succ, add_assoc] using h
  constructor
  · linear_combination (a-1)*eq
  · intro r;subst a;norm_num at eq

private theorem fiveRigid (p : Fin 5 → ℝ) (z : Fin 5 → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (mom : modes p z) :
    (∀ i,p i=1/5) ∧ (∀ i j,i≠j → (z i*conj (z j))^5=1 ∧ z i*conj (z j)≠1) := by
  have eq := mul_eq_one_comm.mp (harmonicIdentity p z mass unit mom)
  have entry (i j : Fin 5) : (p i:ℂ)*(∑ k : Fin 5,(z i*conj (z j))^k.val)=(1 : Matrix (Fin 5) (Fin 5) ℂ) i j := by
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M i j) eq
    simpa [Matrix.mul_apply,analysis,synthesis,Finset.mul_sum,mul_pow,mul_assoc] using h
  have weights (i : Fin 5) : p i=1/5 := by
    have h := entry i i
    simp [unit i] at h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  refine ⟨weights,?_⟩
  intro i j ne
  have h := entry i j
  rw [weights,Matrix.one_apply_ne ne] at h
  apply fifthRoot
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

open Finset Complex
open scoped ComplexConjugate

def angular (r : Ray) : ℂ := ⟨r.b/(2*r.a),r.c/(2*r.a)⟩

private theorem angle_unit (r : Ray) (lat : r.a^2=1/5) : angular r*conj (angular r)=1 := by
  have nz : r.a≠0 := by intro z;rw [z] at lat;norm_num at lat
  apply Complex.ext
  · simp only [angular,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re]
    field_simp
    nlinarith only [r.unit,lat]
  · simp [angular,Complex.mul_im]
    ring

def angularReading (z : ℂ) (h : Contrast) : ℝ :=
  h.x*z.re+h.y*z.im+h.u*(z^2).re+h.v*(z^2).im

private theorem cone_reading (r : Ray) (lat : r.a^2=1/5) (h : Contrast) :
    intensity r h = 4/5 * angularReading (angular r) h := by
  have nz : r.a≠0 := by intro z;rw [z] at lat;norm_num at lat
  simp only [angularReading,angular,pow_two,Complex.mul_re,Complex.mul_im,intensity]
  field_simp
  linear_combination (40*h.x*r.a*r.b+40*h.y*r.a*r.c+20*h.u*r.b^2-20*h.u*r.c^2+40*h.v*r.b*r.c)*lat

def coefficients (h : Contrast) (k : ℕ) : ℝ × ℝ :=
  match k with
  | 1 => (h.x*h.u+h.y*h.v,h.x*h.v-h.y*h.u)
  | 2 => ((h.x^2-h.y^2)/2,h.x*h.y)
  | 3 => (h.x*h.u-h.y*h.v,h.x*h.v+h.y*h.u)
  | 4 => ((h.u^2-h.v^2)/2,h.u*h.v)
  | _ => (0,0)

def momentEnergy {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (k : ℕ) :=
  ∑ i,(p i:ℂ)*(z i)^k

def contribution (m : ℂ) (h : Contrast) (k : ℕ) :=
  (coefficients h k).1*m.re + (coefficients h k).2*m.im

private theorem one_angle (z : ℂ) (hz : z*conj z=1) (h : Contrast) :
    (angularReading z h)^2 = frob h/4 + contribution (z^1) h 1 +
      contribution (z^2) h 2 + contribution (z^3) h 3 + contribution (z^4) h 4 := by
  have hu := congrArg Complex.re hz
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at hu
  simp only [angularReading,frob,contribution,coefficients,pow_succ,pow_zero,one_mul,
    Complex.mul_re,Complex.mul_im]
  linear_combination ((z.re^2*h.u^2 + z.re^2*h.v^2 + 2*z.re*h.u*h.x + 2*z.re*h.v*h.y + z.im^2*h.u^2 + z.im^2*h.v^2 - 2*z.im*h.u*h.y + 2*z.im*h.v*h.x + h.u^2 + h.v^2 + h.x^2 + h.y^2)/2)*hu

def mean {n : ℕ} (p : Fin n → ℝ) (f : Fin n → ℝ) := ∑ i, p i*f i

private theorem mean_contrib {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (h : Contrast) (k : ℕ) :
    (∑ i,p i*contribution ((z i)^k) h k)=contribution (momentEnergy p z k) h k := by
  simp only [momentEnergy,contribution,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

private theorem angular_expansion {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (mass : ∑ i,p i=1)
    (unit : ∀ i,z i*conj (z i)=1) (h : Contrast) :
    mean p (fun i => (angularReading (z i) h)^2) =
      frob h/4 + contribution (momentEnergy p z 1) h 1 + contribution (momentEnergy p z 2) h 2 +
      contribution (momentEnergy p z 3) h 3 + contribution (momentEnergy p z 4) h 4 := by
  unfold mean
  simp_rw [one_angle _ (unit _) h]
  simp only [mul_add,Finset.sum_add_distrib,mean_contrib,←Finset.sum_mul,mass,one_mul]

open Finset Complex
open scoped ComplexConjugate

def residual (m : ℕ → ℂ) (h : Contrast) :=
  contribution (m 1) h 1 + contribution (m 2) h 2 +
  contribution (m 3) h 3 + contribution (m 4) h 4

private theorem angular_test (m : ℕ → ℂ) :
    (∀ h,0≤residual m h) ↔ ∀ k, 1≤k → k≤4 → m k=0 := by
  constructor
  · intro good
    have diag1 := good ex
    have diag2 := good ey
    have diag3 := good eu
    have diag4 := good ev
    have pair (a b c d : ℝ) := good ⟨a,b,c,d⟩
    have xyPos := pair 1 1 0 0
    have xyNeg := pair 1 (-1) 0 0
    have uvPos := pair 0 0 1 1
    have uvNeg := pair 0 0 1 (-1)
    have xuPos := pair 1 0 1 0
    have xuNeg := pair 1 0 (-1) 0
    have yvPos := pair 0 1 0 1
    have yvNeg := pair 0 1 0 (-1)
    have xvPos := pair 1 0 0 1
    have xvNeg := pair 1 0 0 (-1)
    have yuPos := pair 0 1 1 0
    have yuNeg := pair 0 1 (-1) 0
    norm_num [residual,contribution,coefficients,ex,ey,eu,ev] at diag1 diag2 diag3 diag4 xyPos xyNeg uvPos uvNeg xuPos xuNeg yvPos yvNeg xvPos xvNeg yuPos yuNeg
    intro k lo hi
    interval_cases k <;> apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith
  · intro vanish h
    simp [residual,contribution,vanish 1 (by decide) (by decide),vanish 2 (by decide) (by decide),
      vanish 3 (by decide) (by decide),vanish 4 (by decide) (by decide)]

private theorem optimal_menu {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) :
    guarantee p r (4/25) ↔ (∀ i,(r i).a^2=1/5) ∧ modes p (fun i => angular (r i)) := by
  have equiv (lat : ∀ i,(r i).a^2=1/5) :
      guarantee p r (4/25) ↔ modes p (fun i => angular (r i)) := by
    let z := fun i => angular (r i)
    let m := momentEnergy p z
    have law (h : Contrast) : (∑ i,p i*(intensity (r i) h)^2) =
        (16/25)*(frob h/4+residual m h) := by
      have replace (i : Fin n) : p i*(intensity (r i) h)^2 =
          (16/25)*(p i*(angularReading (z i) h)^2) := by rw [cone_reading _ (lat i)];dsimp [z];ring
      simp_rw [replace]
      rw [←Finset.mul_sum]
      have E := angular_expansion p z mass (fun i => angle_unit (r i) (lat i)) h
      dsimp only [mean] at E
      rw [E]
      dsimp [residual,m]
      ring
    change (∀ h,_ ≤ _) ↔ ∀ k,1≤k → k≤4 → m k=0
    rw [←angular_test]
    constructor
    · intro valid h
      have lower := valid h
      rw [law] at lower
      linarith only [lower]
    · intro valid h
      rw [law]
      linarith only [valid h]
  constructor
  · intro optimal
    have lat := forced_latitude p r pos mass optimal
    exact ⟨lat,(equiv lat).mp optimal⟩
  · rintro ⟨lat,mom⟩
    exact (equiv lat).mpr mom

private theorem optimal_count {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) (opt : guarantee p r (4/25)) : 5≤n := by
  obtain ⟨lat,mom⟩ := (optimal_menu p r pos mass).mp opt
  exact fiveNecessary p _ mass (fun i => angle_unit (r i) (lat i)) mom

open Finset Complex
open scoped ComplexConjugate

def onCone (z : ℂ) (hz : z*conj z=1) : Ray :=
  ⟨Real.sqrt (1/5),2*Real.sqrt (1/5)*z.re,2*Real.sqrt (1/5)*z.im,by
    have hs : Real.sqrt (1/5)^2=1/5 := Real.sq_sqrt (by norm_num)
    have hu := congrArg Complex.re hz
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at hu
    linear_combination (1+4*z.re^2+4*z.im^2)*hs + (4/5)*hu⟩

private theorem angle_onCone (z : ℂ) (hz : z*conj z=1) : angular (onCone z hz)=z := by
  apply Complex.ext <;> simp [angular,onCone]

private theorem pentagon_attains :
    ∃ r : Fin 5 → Ray, guarantee (fun _ => (1/5:ℝ)) r (4/25) := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/5)
  have root : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  let z : Fin 5 → ℂ := fun i => ζ^i.val
  have unit (i : Fin 5) : z i*conj (z i)=1 := by
    rw [Complex.mul_conj'];simp [z,norm_pow,root.norm'_eq_one (by norm_num)]
  let r := fun i => onCone (z i) (unit i)
  refine ⟨r,(optimal_menu _ r (fun _ => by norm_num) (by norm_num)).mpr ⟨?_,?_⟩⟩
  · intro i
    exact Real.sq_sqrt (by norm_num)
  · intro k low high
    have coprime : k.Coprime 5 := by interval_cases k <;> decide
    have h := (root.pow_of_coprime k coprime).geom_sum_eq_zero (by norm_num)
    have powers (i : Fin 5) : (angular (r i))^k=(ζ^k)^i.val := by
      rw [show angular (r i)=z i from angle_onCone _ _]
      simp [z,←pow_mul,Nat.mul_comm]
    simp_rw [powers]
    rw [←Finset.mul_sum]
    have sumFive : (∑ i : Fin 5,(ζ^k)^i.val)=0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (ζ^k)^i) 5]
      exact h
    rw [sumFive,mul_zero]

/-- Equality requires at least five directional probes. For exactly five, all exposures
agree and the azimuths differ by non-identity fifth roots of unity. -/
private theorem minimal_pentagon_unique (p : Fin 5 → ℝ) (r : Fin 5 → Ray)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) (opt : guarantee p r (4/25)) :
    (∀ i,p i=1/5) ∧ ∀ i j,i≠j →
      (angular (r i)*conj (angular (r j)))^5=1 ∧ angular (r i)*conj (angular (r j))≠1 := by
  obtain ⟨lat,mom⟩ := (optimal_menu p r pos mass).mp opt
  exact fiveRigid p _ mass (fun i => angle_unit (r i) (lat i)) mom

/-- One directional intensity reading of the rank-one analyzer against the contrast. -/
structure Observation where
  ray : Ray
  contrast : Contrast

def reading (o : Observation) : ℝ := intensity o.ray o.contrast

def measuredGain {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (g : ℝ) (read : Observation → ℝ) :=
  ∀ h, g*frob h ≤ ∑ i, p i*(read ⟨r i,h⟩)^2

/-- Worst-direction energy, moment conditions and the minimum number of rays. -/
def frameLaw (read : Observation → ℝ) :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray), (∑ i,p i)=1 →
    ∀ g, measuredGain p r g read → g+(∑ i,p i*((r i).a^2-1/5)^2)/4≤4/25) ∧
  (∀ {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray), (∀ i,0<p i) → (∑ i,p i)=1 →
    (measuredGain p r (4/25) read ↔ (∀ i,(r i).a^2=1/5) ∧ modes p (fun i => angular (r i)))) ∧
  (∀ {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray), (∀ i,0<p i) → (∑ i,p i)=1 →
    measuredGain p r (4/25) read → 5≤n) ∧
  (∃ r : Fin 5 → Ray, measuredGain (fun _ => 1/5) r (4/25) read) ∧
  (∀ (p : Fin 5 → ℝ) (r : Fin 5 → Ray), (∀ i,0<p i) → (∑ i,p i)=1 →
    measuredGain p r (4/25) read → (∀ i,p i=1/5) ∧ ∀ i j,i≠j →
    (angular (r i)*conj (angular (r j)))^5=1 ∧ angular (r i)*conj (angular (r j))≠1)

/-- The sharp transfer for directional intensities is four twenty-fifths. Every optimal
positive exposure design has axial square one fifth and zero moments in the first four
angular harmonics. Five equally weighted rays attain equality and their azimuths are
unique up to a common rotation and permutation. -/
theorem directional_intensity_frame : frameLaw reading :=
  ⟨fun p r mass _ lower => certificate p r mass lower,
   fun p r pos mass => optimal_menu p r pos mass,
   fun p r pos mass lower => optimal_count p r pos mass lower,
   pentagon_attains, fun p r pos mass lower => minimal_pentagon_unique p r pos mass lower⟩

private theorem positive_count {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    {g : ℝ} (hg : 0 < g) (opt : guarantee p r g) :
    4 ≤ Fintype.card {i // 0 < p i} := by
  classical
  let mkH (v : Fin 4 → ℝ) : Contrast := ⟨v 0,v 1,v 2,v 3⟩
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ({i // 0 < p i} → ℝ) := {
    toFun := fun v j => intensity (r j.val) (mkH v)
    map_add' := by intro v w; funext j; simp [intensity,mkH]; ring
    map_smul' := by intro a v; funext j; simp [intensity,mkH]; ring }
  have kernel : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    have gt (i : Fin n) (hi : 0 < p i) : intensity (r i) (mkH v) = 0 :=
      congrFun hv ⟨i,hi⟩
    have total : (∑ i, p i*(intensity (r i) (mkH v))^2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : 0 < p i
      · simp [gt i hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    have limit := (opt (mkH v)).trans total
    have zero : frob (mkH v) ≤ 0 := nonpos_of_mul_nonpos_right limit hg
    dsimp [frob,mkH] at zero
    have hz (j : Fin 4) : v j ^ 2 = 0 := by
      fin_cases j
      all_goals first | change v 0 ^ 2 = 0 | change v 1 ^ 2 = 0 | change v 2 ^ 2 = 0 | change v 3 ^ 2 = 0
      all_goals linarith only [zero,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
    exact funext fun j => (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (hz j)
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr kernel)
  have dim := L.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using dim

private theorem signed_threshold_lower {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray)
    (mass : ∑ i, p i = 1) (opt : guarantee p r (4/25)) : 5 ≤ n := by
  classical
  by_cases pos : ∀ i, 0 < p i
  · exact optimal_count p r pos mass opt
  · obtain ⟨i, hi⟩ := not_forall.mp pos
    have four := positive_count p r (by norm_num : (0:ℝ) < 4/25) opt
    have strict := Fintype.card_subtype_lt (p := fun j : Fin n => 0 < p j) hi
    rw [Fintype.card_fin] at strict
    omega

/-- The minimum number of observations that attain the specified gain with signed
weights of total mass one. The positive pentagon supplies a witness at the threshold. -/
def signedThresholdLaw (read : Observation → ℝ) : Prop :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (r : Fin n → Ray), (∑ i, p i) = 1 →
    measuredGain p r (4/25) read → 5 ≤ n) ∧
  ∃ r : Fin 5 → Ray, measuredGain (fun _ => 1/5) r (4/25) read

/-- Five probes are necessary and sufficient for the fixed gain four twenty-fifths
when the real exposure weights sum to one. -/
theorem signed_threshold_count : signedThresholdLaw reading :=
  ⟨fun p r mass lower => signed_threshold_lower p r mass lower,
   directional_intensity_frame.2.2.2.1⟩

end D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
