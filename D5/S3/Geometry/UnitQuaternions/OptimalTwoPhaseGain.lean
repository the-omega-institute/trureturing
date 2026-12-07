/- GID: D5/S3/Geometry/UnitQuaternions/OptimalTwoPhaseGain
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OptimalTwoPhaseGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two calibrated mean projectors have a sharp worst-case gain, maximized at squared curvature one half and relative cosine minus one half. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
open Finset

structure Node where
  x : ℝ
  y : ℝ
  unit : x^2 + y^2=1

def similarity (p q : Node) := p.x*q.x+p.y*q.y
def hx (p : Node) := p.x^2-p.y^2
def hy (p : Node) := 2*p.x*p.y

private theorem point_kernel (p q : Node) :
    (1+2*similarity p q)^2 =
      3+4*similarity p q+2*(hx p*hx q+hy p*hy q) := by
  unfold similarity hx hy
  linear_combination 2*(q.x^2+q.y^2)*p.unit + 2*q.unit

def moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → Node) (f : Node → ℝ) :=
  ∑ i, w i * f (z i)

private theorem product_moment {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (z : ι → Node) (f : Node → ℝ) :
    ∑ i, ∑ j,w i*w j*(f (z i)*f (z j)) = (moment w z f)^2 := by
  unfold moment
  rw [pow_two,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def defect {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → Node) :=
  4*((moment w z Node.x)^2+(moment w z Node.y)^2)+
  2*((moment w z hx)^2+(moment w z hy)^2)

private theorem total_kernel {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (z : ι → Node) (hm : ∑ i,w i=1) :
    ∑ i,∑ j,w i*w j*(1+2*similarity (z i) (z j))^2 = 3+defect w z := by
  have term (i j : ι) : w i*w j*(1+2*similarity (z i) (z j))^2 =
      w i*w j*3 +
      4*(w i*w j*((z i).x*(z j).x)) + 4*(w i*w j*((z i).y*(z j).y)) +
      2*(w i*w j*(hx (z i)*hx (z j))) + 2*(w i*w j*(hy (z i)*hy (z j))) := by
    rw [point_kernel]
    unfold similarity
    ring
  have mass : ∑ i, ∑ j,w i*w j*3 = 3 := by
    simp only [←sum_mul,←mul_sum,hm,mul_one,one_mul]
  simp_rw [term,sum_add_distrib,←mul_sum]
  simp only [mass,product_moment,defect]
  ring

private theorem self (p : Node) : similarity p p = 1 := by
  simpa only [similarity,←pow_two] using p.unit

private theorem symm (p q : Node) : similarity p q = similarity q p := by
  unfold similarity
  ring

def pair (w : Fin 3 → ℝ) (z : Fin 3 → Node) (i j : Fin 3) :=
  w i*w j*(1+2*similarity (z i) (z j))^2

/-- The first two observed Fourier moments split as the squared weight defects
and three non-negative pairwise angular defects. -/
private theorem three_node_defect (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1) :
    defect w z =
      (3*w 0-1)^2+(3*w 1-1)^2+(3*w 2-1)^2 +
      2*(pair w z 0 1+pair w z 0 2+pair w z 1 2) := by
  have h := total_kernel w z hm
  simp only [Fin.sum_univ_three] at h hm
  rw [self,self,self,symm (z 1) (z 0),symm (z 2) (z 0),symm (z 2) (z 1)] at h
  unfold pair
  linear_combination -h+6*hm

private theorem weight_bound {a b c e : ℝ} (h : a+b+c=0)
    (budget : a^2+b^2+c^2≤e) : 3*a^2 ≤ 2*e := by
  have x : a = -(b+c) := by linarith only [h]
  rw [x] at budget ⊢
  nlinarith only [budget,sq_nonneg (b-c)]

/-- No single squared weight discrepancy can exceed two thirds of the Fourier budget.
Each distinct pair contributes twice its weight product times the angular discrepancy. -/
private theorem three_node_stability (w : Fin 3 → ℝ) (z : Fin 3 → Node)
    (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1) :
    (∀ i,3*(3*w i-1)^2≤2*defect w z) ∧
    (∀ i j, i≠j → 2*pair w z i j ≤ defect w z) := by
  have h := three_node_defect w z hm
  have hp (i j : Fin 3) : 0 ≤ pair w z i j :=
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  have q (i : Fin 3) : 0≤(3*w i-1)^2 := sq_nonneg _
  have hs : (3*w 0-1)+(3*w 1-1)+(3*w 2-1)=0 := by
    simp only [Fin.sum_univ_three] at hm
    linarith only [hm]
  have budget : (3*w 0-1)^2+(3*w 1-1)^2+(3*w 2-1)^2≤defect w z := by
    linarith only [h,hp 0 1,hp 0 2,hp 1 2]
  constructor
  · intro i
    fin_cases i
    · exact weight_bound hs budget
    · change 3*(3*w 1-1)^2≤2*defect w z
      apply weight_bound (b:=3*w 2-1) (c:=3*w 0-1) <;> linarith only [hs,budget]
    · change 3*(3*w 2-1)^2≤2*defect w z
      apply weight_bound (b:=3*w 0-1) (c:=3*w 1-1) <;> linarith only [hs,budget]
  · have perm (i j : Fin 3) : pair w z i j=pair w z j i := by
      unfold pair
      rw [symm (z i) (z j)]
      ring
    have d01 : 2*pair w z 0 1≤defect w z := by
      linarith only [h,hp 0 2,hp 1 2,q 0,q 1,q 2]
    have d02 : 2*pair w z 0 2≤defect w z := by
      linarith only [h,hp 0 1,hp 1 2,q 0,q 1,q 2]
    have d12 : 2*pair w z 1 2≤defect w z := by
      linarith only [h,hp 0 2,hp 0 1,q 0,q 1,q 2]
    have d10 : 2*pair w z 1 0≤defect w z := by rw [perm 1 0]; exact d01
    have d20 : 2*pair w z 2 0≤defect w z := by rw [perm 2 0]; exact d02
    have d21 : 2*pair w z 2 1≤defect w z := by rw [perm 2 1]; exact d12
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact d01 | exact d02 | exact d12 | exact d10 | exact d20 | exact d21

/-- Exact first- and second-harmonic cancellation determines both the three weights and
the equilateral geometry, including when the initial node list can contain repetitions. -/
private theorem zero_defect_iff (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hw : ∀ i,0≤w i)
    (hm : ∑ i,w i=1) :
    defect w z=0 ↔ (∀ i,w i=1/3) ∧ (∀ i j, i≠j → similarity (z i) (z j) = -1/2) := by
  constructor
  · intro he
    obtain ⟨weights,pairs⟩ := three_node_stability w z hw hm
    have uniform (i : Fin 3) : w i=1/3 := by
      have h := weights i
      rw [he] at h
      have zero : (3*w i-1)^2=0 := by linarith only [h,sq_nonneg (3*w i-1)]
      have h' := pow_eq_zero_iff (n:=2) (a:=3*w i-1) (by decide)
      linarith only [h'.mp zero]
    refine ⟨uniform,?_⟩
    intro i j hij
    have h := pairs i j hij
    rw [he] at h
    simp only [pair,uniform] at h
    have zero : (1+2*similarity (z i) (z j))^2=0 := by
      linarith only [h,sq_nonneg (1+2*similarity (z i) (z j))]
    have h' := pow_eq_zero_iff (n:=2) (a:=1+2*similarity (z i) (z j)) (by decide)
    linarith only [h'.mp zero]
  · rintro ⟨weights,angles⟩
    rw [three_node_defect w z hm]
    norm_num [pair,weights,angles 0 1 (by decide),angles 0 2 (by decide),angles 1 2 (by decide)]

def rotate (p q : Node) : Node :=
  ⟨p.x*q.x-p.y*q.y,p.y*q.x+p.x*q.y,by
    linear_combination (q.x^2+q.y^2)*p.unit + q.unit⟩

/-- Squared length of the first circular moment. -/
def firstPower (w : Fin 3 → ℝ) (z : Fin 3 → Node) :=
  (moment w z Node.x)^2 + (moment w z Node.y)^2

def secondPower (w : Fin 3 → ℝ) (z : Fin 3 → Node) :=
  (moment w z hx)^2 + (moment w z hy)^2

private def refPhase : Node := ⟨1,0,by norm_num⟩

/-- Symmetric second moments of the normalized rays (k,x,y)/sqrt(1+k²).
The entries are written in the order zz,zx,zy,xx,xy,yy. -/
def matrixAt (w : Fin 3 → ℝ) (z : Fin 3 → Node) (k : ℝ) (g : Node) : Fin 6 → ℝ :=
  let coord (f : Node → ℝ) := moment w z (fun p => f (rotate g p)) / (1+k^2)
  ![coord (fun _ => k^2),coord (fun p => k*p.x),coord (fun p => k*p.y),
    coord (fun p => p.x^2),coord (fun p => p.x*p.y),coord (fun p => p.y^2)]

/-- The Euclidean norm squared of all nine entries, including both off-diagonals. -/
def distanceSq (a b : Fin 6 → ℝ) :=
  (a 0-b 0)^2 + 2*(a 1-b 1)^2 + 2*(a 2-b 2)^2 +
  (a 3-b 3)^2 + 2*(a 4-b 4)^2 + (a 5-b 5)^2

/-- The six entries of an actual rotated mean projector in terms of its circular moments. -/
theorem coords (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1)
    (k : ℝ) (g : Node) :
    matrixAt w z k g = ![k^2/(1+k^2),
      k*(g.x*moment w z Node.x-g.y*moment w z Node.y)/(1+k^2),
      k*(g.y*moment w z Node.x+g.x*moment w z Node.y)/(1+k^2),
      (1+hx g*moment w z hx-hy g*moment w z hy)/(2*(1+k^2)),
      (hy g*moment w z hx+hx g*moment w z hy)/(2*(1+k^2)),
      (1-hx g*moment w z hx+hy g*moment w z hy)/(2*(1+k^2))] := by
  have den : 1+k^2 ≠ 0 := by positivity
  simp only [Fin.sum_univ_three] at hm
  have unit (i : Fin 3) := (z i).unit
  have g2 : g.y^2 = 1-g.x^2 := by linarith [g.unit]
  have p2 (i : Fin 3) : (z i).y^2 = 1-(z i).x^2 := by linarith [unit i]
  funext i
  fin_cases i <;> norm_num [matrixAt,moment,rotate,hx,hy,Fin.sum_univ_three] <;>
    field_simp [den] <;> ring_nf <;> (try simp only [p2,g2]) <;>
    first | (solve | ring) | linear_combination hm | linear_combination k^2*hm

private theorem first_rotation (u v : ℝ) (g : Node) :
    (g.x*u-g.y*v-u)^2+(g.y*u+g.x*v-v)^2 = 2*(1-g.x)*(u^2+v^2) := by
  linear_combination (u^2+v^2)*g.unit

private theorem second_rotation (u v : ℝ) (g : Node) :
    (hx g*u-hy g*v-u)^2+(hy g*u+hx g*v-v)^2 = 4*(1-g.x^2)*(u^2+v^2) := by
  unfold hx hy
  linear_combination (u^2+v^2)*(g.x^2+g.y^2+3)*g.unit

/-- The two measured phases separate the angular spectrum into its first two powers. -/
private theorem two_phase_distance (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1)
    (k : ℝ) (g : Node) :
    distanceSq (matrixAt w z k g) (matrixAt w z k refPhase) =
      (4*k^2*(1-g.x)*firstPower w z + 2*(1-g.x^2)*secondPower w z)/(1+k^2)^2 := by
  rw [coords w z hm,coords w z hm]
  simp [distanceSq,refPhase,hx,hy,firstPower,secondPower]
  have den : 1+k^2≠0 := by positivity
  field_simp [den]
  have h1 := first_rotation (moment w z Node.x) (moment w z Node.y) g
  have h2 := second_rotation (moment w z hx) (moment w z hy) g
  simp only [hx,hy] at h2
  linear_combination 8*k^2*h1 + 2*h2

/-- Worst-case gain in the squared Frobenius signal per unit of defect. -/
def gain (x c : ℝ) := (1-c)*min x (1+c)/(1+x)^2

private theorem gain_bounds (x c : ℝ) (hx : 0 ≤ x) (hc : -1 ≤ c) :
    gain x c ≤ 1/3 ∧ (gain x c = 1/3 ↔ x=1/2 ∧ c= -1/2) := by
  have hd : 0 < (1+x)^2 := by positivity
  have small (h : x ≤ 1+c) :
      0 ≤ (1+x)^2-3*(1-c)*x := by
    nlinarith only [sq_nonneg (2*x-1),mul_nonneg hx (sub_nonneg.mpr h)]
  have large (h : 1+c ≤ x) :
      0 ≤ (1+x)^2-3*(1-c)*(1+c) := by
    have hs : 0 ≤ 3+x+c := by linarith
    nlinarith only [sq_nonneg (2*c+1),mul_nonneg (sub_nonneg.mpr h) hs]
  constructor
  · unfold gain
    rw [div_le_iff₀ hd]
    rcases le_total x (1+c) with h|h
    · rw [min_eq_left h]
      linarith only [small h]
    · rw [min_eq_right h]
      linarith only [large h]
  · constructor
    · intro he
      unfold gain at he
      rw [div_eq_iff (ne_of_gt hd)] at he
      rcases le_total x (1+c) with h|h
      · rw [min_eq_left h] at he
        have hs : (2*x-1)^2=0 := by
          nlinarith only [he,mul_nonneg hx (sub_nonneg.mpr h),sq_nonneg (2*x-1)]
        have eq := (pow_eq_zero_iff (a:=2*x-1) (n:=2) (by decide)).mp hs
        have xx : x=1/2 := by linarith only [eq]
        rw [xx] at he
        exact ⟨xx,by linarith only [he]⟩
      · rw [min_eq_right h] at he
        have ht : 0 ≤ 3+x+c := by linarith
        have hs : (2*c+1)^2=0 := by
          nlinarith only [he,mul_nonneg (sub_nonneg.mpr h) ht,sq_nonneg (2*c+1)]
        have eq := (pow_eq_zero_iff (a:=2*c+1) (n:=2) (by decide)).mp hs
        have cc : c= -1/2 := by linarith only [eq]
        rw [cc] at he
        rw [cc] at h
        exact ⟨by nlinarith only [he,h,mul_nonneg (by linarith only [h] : 0≤x-1/2)
                    (by linarith only [hx] : 0≤x)],cc⟩
    · rintro ⟨rfl,rfl⟩
      norm_num [gain]

/-- Tests all positive normalized designs with three distinct nodes. -/
def allDesigns (k : ℝ) (g : Node) (b : ℝ) :=
  ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∀ i,0<w i) → (∑ i,w i)=1 →
    Function.Injective z →
    b*defect w z ≤ distanceSq (matrixAt w z k g) (matrixAt w z k refPhase)

private def firstWeights : Fin 3 → ℝ := ![7/32,25/64,25/64]
private def secondWeights : Fin 3 → ℝ := ![3/8,5/16,5/16]
private def threeNodes (x : ℝ) (h : x^2+(4/5)^2=1) : Fin 3 → Node :=
  ![refPhase,⟨x,4/5,h⟩,⟨x,-4/5,by linarith only [h]⟩]

private theorem threeDistinct (x : ℝ) (h : x^2+(4/5)^2=1) :
    Function.Injective (threeNodes x h) := by
  intro i j eq
  have y := congrArg Node.y eq
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [threeNodes,refPhase] at y

/-- Normalization alone gives the lower estimate for a signed design. -/
private theorem signed_bound (k : ℝ) (g : Node) (b : ℝ) (bound : b≤gain (k^2) g.x)
    (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1) :
    b*defect w z≤distanceSq (matrixAt w z k g) (matrixAt w z k refPhase) := by
  have den : 0 < (1+k^2)^2 := by positivity
  have gc : 0 ≤ 1-g.x := by
    nlinarith only [g.unit,sq_nonneg g.y,sq_nonneg (g.x-1)]
  have d (w : Fin 3 → ℝ) (z : Fin 3 → Node) :
      defect w z=4*firstPower w z+2*secondPower w z := rfl
  unfold gain at bound
  rw [le_div_iff₀ den] at bound
  rw [d,two_phase_distance w z hm,le_div_iff₀ den]
  have a : 0≤firstPower w z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : 0≤secondPower w z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₁ := bound.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) gc)
  have h₂ := bound.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) gc)
  nlinarith only [mul_le_mul_of_nonneg_right h₁ a,mul_le_mul_of_nonneg_right h₂ e]

/-- Every design realizes at least this gain. Pure first- and second-harmonic positive
three-node designs realize the two competing bounds individually. -/
private theorem uniform_gain (k : ℝ) (g : Node) (b : ℝ) :
    allDesigns k g b ↔ b ≤ gain (k^2) g.x := by
  have den : 0 < (1+k^2)^2 := by positivity
  have gc : 0 ≤ 1-g.x := by
    nlinarith only [g.unit,sq_nonneg g.y,sq_nonneg (g.x-1)]
  have d (w : Fin 3 → ℝ) (z : Fin 3 → Node) :
      defect w z=4*firstPower w z+2*secondPower w z := rfl
  unfold gain
  rw [le_div_iff₀ den]
  constructor
  · intro all
    have bounds (w : Fin 3 → ℝ) (z : Fin 3 → Node) (pos : ∀ i,0<w i)
        (hm : ∑ i,w i=1) (distinct : Function.Injective z) :
        b*(4*firstPower w z+2*secondPower w z)*(1+k^2)^2 ≤
          4*k^2*(1-g.x)*firstPower w z+2*(1-g.x^2)*secondPower w z := by
      have e := all w z pos hm distinct
      rwa [d,two_phase_distance w z hm,le_div_iff₀ den] at e
    let z1 := threeNodes (3/5) (by norm_num)
    let z2 := threeNodes (-3/5) (by norm_num)
    have a := bounds firstWeights z1 (by intro i; fin_cases i <;> norm_num [firstWeights])
      (by norm_num [firstWeights,Fin.sum_univ_three]) (threeDistinct _ _)
    have c := bounds secondWeights z2 (by intro i; fin_cases i <;> norm_num [secondWeights])
      (by norm_num [secondWeights,Fin.sum_univ_three]) (threeDistinct _ _)
    norm_num [firstPower,secondPower,moment,Fin.sum_univ_three,z1,z2,threeNodes,refPhase,
      firstWeights,secondWeights,hx,hy] at a c
    rcases le_total (k^2) (1+g.x) with low|high
    · rw [min_eq_left low]
      linarith only [a]
    · rw [min_eq_right high]
      linarith only [c]
  · intro bound w z _ hm _
    apply signed_bound k g b _ w z hm
    unfold gain
    exact (le_div_iff₀ den).mpr bound

/-- At the maximizing curvature and relative angle the measurement is an exact
isometry up to its common factor, for every choice of weights of mass one. -/
private theorem optimal_readout (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1)
    (k : ℝ) (g : Node) (hk : k^2=1/2) (hc : g.x= -1/2) :
    3*distanceSq (matrixAt w z k g) (matrixAt w z k refPhase)=defect w z := by
  rw [two_phase_distance w z hm,hk,hc]
  change _=4*firstPower w z+2*secondPower w z
  ring


/-- Input for a comparison of two small-circle quadratic observations. -/
structure Observation where
  weights : Fin 3 → ℝ
  nodes : Fin 3 → Node
  curvature : ℝ
  phase : Node

/-- Squared Frobenius difference of the two measured mean projectors. -/
def reading (o : Observation) :=
  distanceSq (matrixAt o.weights o.nodes o.curvature o.phase)
    (matrixAt o.weights o.nodes o.curvature refPhase)

/-- The sharp bound quantifies over distinct positive designs. The exact optimal
readout also applies to nonnegative weights and to repeated nodes. -/
def optimalLaw (k : ℝ) (g : Node) (read : Observation → ℝ) : Prop :=
  (∀ b : ℝ, (∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∀ i,0<w i) →
      (∑ i,w i)=1 → Function.Injective z → b*defect w z ≤ read ⟨w,z,k,g⟩) ↔
    b≤gain (k^2) g.x) ∧
  (gain (k^2) g.x ≤ 1/3 ∧ (gain (k^2) g.x=1/3 ↔ k^2=1/2 ∧ g.x= -1/2)) ∧
  (k^2=1/2 → g.x= -1/2 → ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∀ i,0≤w i) →
    (∑ i,w i)=1 → 3*read ⟨w,z,k,g⟩=defect w z ∧
      (read ⟨w,z,k,g⟩=0 ↔ (∀ i,w i=1/3) ∧ (∀ i j,i≠j → similarity (z i) (z j)= -1/2)))

/-- The best two-phase measurement retains exactly one third of the two-harmonic
defect. Positive three-node designs attain both competing mode bounds. -/
theorem optimal_two_phase_gain (k : ℝ) (g : Node) : optimalLaw k g reading := by
  have gc : -1 ≤ g.x := by
    nlinarith only [g.unit,sq_nonneg g.y,sq_nonneg (g.x+1)]
  refine ⟨uniform_gain k g,gain_bounds _ _ (sq_nonneg k) gc,?_⟩
  intro hk hc w z hw hm
  have h : 3*reading ⟨w,z,k,g⟩=defect w z := optimal_readout w z hm k g hk hc
  refine ⟨h,?_⟩
  rw [←zero_defect_iff w z hw hm]
  constructor <;> intro t <;> linarith only [h,t]

/-- The uniform gain and the optimal isometry quantified over all real mass-one triples. -/
def signedGainLaw (k : ℝ) (g : Node) (read : Observation → ℝ) : Prop :=
  (∀ b : ℝ, (∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∑ i,w i)=1 →
    b*defect w z≤read ⟨w,z,k,g⟩) ↔ b≤gain (k^2) g.x) ∧
  (k^2=1/2 → g.x= -1/2 → ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node),
    (∑ i,w i)=1 → 3*read ⟨w,z,k,g⟩=defect w z)

/-- The squared matrix distance has the sharp gain and optimal isometry on signed triples. -/
theorem signed_optimal_two_phase_gain (k : ℝ) (g : Node) : signedGainLaw k g reading := by
  refine ⟨fun b => ⟨?_,?_⟩,fun hk hc w z hm => optimal_readout w z hm k g hk hc⟩
  · intro h
    exact ((optimal_two_phase_gain k g).1 b).mp (fun w z _ hm _ => h w z hm)
  · intro hb w z hm
    exact signed_bound k g b hb w z hm

end D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
