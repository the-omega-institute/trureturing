/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp squared Frobenius comparison constant for real symmetric forms under all 64 bilateral Hurwitz fidelity probes is ten. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import D5.S3.LinearAlgebra.Matrix.TransportTableSigns
import Mathlib.LinearAlgebra.Matrix.Notation

namespace D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open scoped Quaternion Matrix
open Matrix
open D5.S3.LinearAlgebra.Matrix.TransportTableSigns (Rotation Table norm_preserved column column_apply complete_frame)
noncomputable section

/-- A symmetric three by three form with independent diagonal entries a,b,c and off-diagonal entries x,y,z. -/
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def energy (h : Form) : ℝ :=
  h.a^2+h.b^2+h.c^2+2*(h.x^2+h.y^2+h.z^2)

private def bit (b : Bool) : ℤ := if b then 1 else -1

/-- Four times the coefficient vector of the native amplitude, up to a common sign. -/
def coefficient (g : Gate) : ℤ × ℤ × ℤ :=
  let (a,b,c) := g.1
  let (d,e,f) := g.2
  (bit a-bit d+bit b*bit f-bit c*bit e,
   bit b-bit e+bit c*bit d-bit a*bit f,
   bit c-bit f+bit a*bit e-bit b*bit d)

private abbrev Weights := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def weights (g : Gate) : Weights :=
  let (i,j,k) := coefficient g
  (i^2,j^2,k^2,2*i*j,2*i*k,2*j*k)

private def eval (h : Form) (w : Weights) : ℝ :=
  let (a,b,c,x,y,z) := w
  (a*h.a+b*h.b+c*h.c+x*h.x+y*h.y+z*h.z)/16

/-- Quadratic measurement at one ordered pair of the eight native addresses. -/
def reading (h : Form) (g : Gate) : ℝ := eval h (weights g)

private def rows : Fin 8 → Weights :=
  ![(0,0,0,0,0,0),(16,0,0,0,0,0),(0,16,0,0,0,0),(0,0,16,0,0,0),
    (4,4,4,8,8,8),(4,4,4,8,-8,-8),(4,4,4,-8,8,-8),(4,4,4,-8,-8,8)]

set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 1024 in
private theorem table :
    (∀ g : Gate, ∃ i, weights g=rows i) ∧ (∀ i, ∃ g : Gate, weights g=rows i) := by decide

private theorem amplitude (g : Gate) (x y z : ℝ) :
    (unit g.1 * (⟨0,x,y,z⟩ : ℍ[ℝ]) * star (unit g.2)).re =
      -((coefficient g).1*x+(coefficient g).2.1*y+(coefficient g).2.2*z)/4 := by
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := g
  have cast (q : Bool) : ((bit q : ℤ) : ℝ)=sign q := by cases q <;> norm_num [bit,sign]
  simp [coefficient,unit,cast]
  ring

private theorem square_bound {u m : ℝ} (h : |u|≤m) : u^2≤m^2 :=
  sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

set_option maxRecDepth 5000 in
private theorem seven_square_bound (x : Fin 7 → ℝ) (zero : ∑ i, x i = 0)
    (bounded : ∀ i, |x i| ≤ 1) : ∑ i, (x i)^2 ≤ 6 := by
  let b : Fin 7 → Bool := fun i => decide (0 ≤ x i)
  let s : Fin 7 → ℤ := fun i => if b i then 1 else -1
  have odd_sum : ∀ z : Fin 7 → Bool, (∑ i, if z i then (1 : ℤ) else -1) ≠ 0 := by decide
  have positive : 0 < |∑ i, s i| := abs_pos.mpr (odd_sum b)
  have integral : (1 : ℤ) ≤ |∑ i, s i| := by omega
  have cast_bound : (1 : ℝ) ≤ |∑ i, (s i : ℝ)| := by exact_mod_cast integral
  have slack (i : Fin 7) : |(s i : ℝ) - x i| = 1 - |x i| := by
    have hb := abs_le.mp (bounded i)
    by_cases h : 0 ≤ x i
    · simp [s, b, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr hb.2)]
    · have hh : x i ≤ 0 := (lt_of_not_ge h).le
      have he : (-1 : ℝ) - x i ≤ 0 := sub_nonpos.mpr hb.1
      simp [s, b, h, abs_of_nonpos hh, abs_of_nonpos he, add_comm]
  have cap : 1 ≤ ∑ i, (1 - |x i|) := calc
    1 ≤ |∑ i, ((s i : ℝ) - x i)| := by rwa [Finset.sum_sub_distrib, zero, sub_zero]
    _ ≤ ∑ i, |(s i : ℝ) - x i| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [slack]
  have abs_cap : ∑ i, |x i| ≤ 6 := by
    rw [Finset.sum_sub_distrib] at cap
    norm_num at cap
    linarith
  refine (Finset.sum_le_sum fun i _ => ?_).trans abs_cap
  have h := mul_le_mul_of_nonneg_right (bounded i) (abs_nonneg (x i))
  simpa [← sq, sq_abs] using h


private theorem seven_scaled (x : Fin 7 → ℝ) (zero : ∑ i, x i = 0) (m : ℝ)
    (bounded : ∀ i, |x i| ≤ m) : ∑ i, (x i)^2 ≤ 6*m^2 := by
  have hm := (abs_nonneg (x 0)).trans (bounded 0)
  rcases hm.eq_or_lt with h0 | hm
  · subst m
    have empty (i) := abs_nonpos_iff.mp (bounded i)
    simp [empty]
  · have normalized := seven_square_bound (fun i => x i/m)
      (by rw [← Finset.sum_div, zero, zero_div])
      (fun i => by rw [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]; exact bounded i)
    calc
      ∑ i, (x i)^2 = (∑ i, (x i/m)^2)*m^2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        field_simp
      _ ≤ 6*m^2 := mul_le_mul_of_nonneg_right normalized (sq_nonneg m)

private theorem bound (h : Form) (m : ℝ) (le : ∀ g, |reading h g|≤m) :
    energy h≤10*m^2 := by
  have row (i : Fin 8) : |eval h (rows i)|≤m := by
    obtain ⟨g,hg⟩ := table.2 i
    rw [← hg]
    exact le g
  let r : Fin 7 → ℝ := ![eval h (rows 1),eval h (rows 2),eval h (rows 3),
    -eval h (rows 4),-eval h (rows 5),-eval h (rows 6),-eval h (rows 7)]
  have zero : ∑ i, r i = 0 := by norm_num [r, rows, eval, Fin.sum_univ_succ]; ring
  have bounded (i : Fin 7) : |r i| ≤ m := by
    fin_cases i
    · exact row 1
    · exact row 2
    · exact row 3
    · exact (abs_neg _).trans_le (row 4)
    · exact (abs_neg _).trans_le (row 5)
    · exact (abs_neg _).trans_le (row 6)
    · exact (abs_neg _).trans_le (row 7)
  have identity : energy h = (∑ i, (r i)^2) +
      ((r 3)^2+(r 4)^2+(r 5)^2+(r 6)^2) - (h.a+h.b+h.c)^2/2 := by
    norm_num [energy, r, rows, eval, Fin.sum_univ_succ]
    ring
  rw [identity]
  linarith only [seven_scaled r zero m bounded, square_bound (bounded 3),
    square_bound (bounded 4), square_bound (bounded 5), square_bound (bounded 6),
    sq_nonneg (h.a+h.b+h.c)]

/-- An integral rank-two extremizer with eigenvalues ±√5 and zero. -/
def extremizer : Form := ⟨1,-1,0,2,0,0⟩

private theorem extremal_bound (g : Gate) : |reading extremizer g|≤1 := by
  obtain ⟨i,hi⟩ := table.1 g
  unfold reading
  rw [hi]
  fin_cases i <;> norm_num [rows,eval,extremizer]

/-- A real factor K bounds the squared Frobenius norm of every real symmetric form exactly when it is at least ten. -/
theorem sharp_frobenius_constant (K : ℝ) :
    (∀ (h : Form) (m : ℝ), (∀ g : Gate, |reading h g|≤m) → energy h≤K*m^2) ↔ 10≤K := by
  constructor
  · intro hk
    have h := hk extremizer 1 extremal_bound
    norm_num [energy,extremizer] at h
    exact h
  · intro hk h m le
    exact (bound h m le).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg m))

abbrev Axis := Fin 3 → ℝ

/-- The native fidelity is the square of the real part of the bilateral quaternion output. -/
def fidelity (v : Axis) (g : Gate) : ℝ :=
  (unit g.1 * (⟨0,v 0,v 1,v 2⟩ : ℍ[ℝ]) * star (unit g.2)).re ^ 2

private def difference (u v : Axis) : Form :=
  ⟨u 0^2-v 0^2,u 1^2-v 1^2,u 2^2-v 2^2,u 0*u 1-v 0*v 1,
    u 0*u 2-v 0*v 2,u 1*u 2-v 1*v 2⟩

private theorem measured (u v : Axis) (g : Gate) :
    fidelity u g-fidelity v g=reading (difference u v) g := by
  unfold fidelity
  rw [amplitude,amplitude]
  generalize hq : coefficient g=q at *
  obtain ⟨i,j,k⟩ := q
  simp only [reading,weights,hq,eval,difference,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

private theorem projection_energy (u v : Axis) (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) :
    energy (difference u v)=2*(1-(u ⬝ᵥ v)^2) := by
  have id : energy (difference u v) = (u ⬝ᵥ u)^2+(v ⬝ᵥ v)^2-2*(u ⬝ᵥ v)^2 := by
    unfold energy difference
    simp only [dotProduct,Fin.sum_univ_three]
    ring
  rw [id,hu,hv]
  ring

private theorem target_frame : ∃ (p q : Axis), p ⬝ᵥ p=1 ∧ q ⬝ᵥ q=1 ∧ p ⬝ᵥ q=0 ∧
    (∀ i j, p i*q j+q i*p j =
      (1/Real.sqrt 5)*((!![1,2,0;2,-1,0;0,0,0] : Table) i j)) := by
  let z := 1/Real.sqrt 5
  have root : (Real.sqrt 5)^2=(5:ℝ) := Real.sq_sqrt (by norm_num)
  have hz : 5*z^2=1 := by dsimp [z]; field_simp; nlinarith
  have hzpos : 0<z := by dsimp [z]; positivity
  let x := Real.sqrt ((1+2*z)/2)
  have hx : x^2=(1+2*z)/2 := Real.sq_sqrt (by positivity)
  have hxpos : 0<x := by dsimp [x]; positivity
  let y := -z/(2*x)
  have xy : 2*x*y= -z := by dsimp [y]; field_simp
  have hy : y^2=(1-2*z)/2 := by
    apply (mul_left_cancel₀ (show (4:ℝ)*x^2≠0 by positivity))
    calc 4*x^2*y^2 = (2*x*y)^2 := by ring
         _ = z^2 := by rw [xy];ring
         _ = 4*x^2*((1-2*z)/2) := by rw [hx];nlinarith
  refine ⟨![x,y,0],![-y,x,0],?_,?_,?_,?_⟩
  · simp [dotProduct,Fin.sum_univ_three]; nlinarith
  · simp [dotProduct,Fin.sum_univ_three]; nlinarith
  · simp [dotProduct,Fin.sum_univ_three]; ring
  · intro i j
    change _ = z*_
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply] <;> nlinarith

private theorem frame_transport (p q x y : Axis) (pp : p ⬝ᵥ p=1) (qq : q ⬝ᵥ q=1)
    (pq : p ⬝ᵥ q=0) (xx : x ⬝ᵥ x=1) (yy : y ⬝ᵥ y=1) (xy : x ⬝ᵥ y=0) :
    ∃ Q : Rotation, (Q:Table)*ᵥ p=x ∧ (Q:Table)*ᵥ q=y := by
  obtain ⟨F,hp,hq⟩ := complete_frame p q pp qq pq
  obtain ⟨G,hx,hy⟩ := complete_frame x y xx yy xy
  let Q := G*F⁻¹
  have move (i : Fin 3) : (Q:Table)*ᵥ column F i = column G i := by
    unfold column
    rw [mulVec_mulVec]
    congr 1
    exact congrArg (fun A : Rotation => (A : Table)) (show Q*F=G by simp [Q])
  have cmp (A : Rotation) (i : Fin 3) (v : Axis) (h : ∀ j, (A:Table) j i=v j) :
      column A i=v := funext fun j => (column_apply A i j).trans (h j)
  exact ⟨Q,by simpa only [cmp F 0 p hp,cmp G 0 x hx] using move 0,
    by simpa only [cmp F 1 q hq,cmp G 1 y hy] using move 1⟩

private theorem attain_axes (u v : Axis) (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) :
    ∃ (Q : Rotation) (t : ℝ), 0≤t ∧ 5*t^2=1-(u ⬝ᵥ v)^2 ∧
      difference ((Q:Table)*ᵥ u) ((Q:Table)*ᵥ v)=
        ⟨t,-t,0,2*t,0,0⟩ := by
  let a := Real.sqrt ((u+v) ⬝ᵥ (u+v))
  let b := Real.sqrt ((u-v) ⬝ᵥ (u-v))
  have pos (w : Axis) : 0≤w ⬝ᵥ w := Fintype.sum_nonneg (fun i => mul_self_nonneg (w i))
  have asq : a^2=(u+v) ⬝ᵥ (u+v) := Real.sq_sqrt (pos _)
  have bsq : b^2=(u-v) ⬝ᵥ (u-v) := Real.sq_sqrt (pos _)
  have comm := dotProduct_comm v u
  have A : a^2=2+2*(u ⬝ᵥ v) := by
    rw [asq,add_dotProduct,dotProduct_add,dotProduct_add,hu,hv,comm]
    ring
  have B : b^2=2-2*(u ⬝ᵥ v) := by
    rw [bsq,sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hv,comm]
    ring
  by_cases zero : a=0 ∨ b=0
  · have same : u=v ∨ u= -v := by
      rcases zero with h|h
      · right
        have hzero : (u+v) ⬝ᵥ (u+v)=0 := by rw [←asq,h];norm_num
        exact eq_neg_of_add_eq_zero_left ((dotProduct_self_eq_zero.mp hzero))
      · left
        have hzero : (u-v) ⬝ᵥ (u-v)=0 := by rw [←bsq,h];norm_num
        exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)
    refine ⟨1,0,by norm_num,?_,?_⟩
    · rcases same with rfl|rfl <;> simp [neg_dotProduct,hv,hu] at *
    · change difference ((1:Table)*ᵥ u) ((1:Table)*ᵥ v)=_
      rw [one_mulVec,one_mulVec]
      rcases same with rfl|rfl <;> simp [difference]
  push Not at zero
  let p := a⁻¹ • (u+v)
  let q := b⁻¹ • (u-v)
  have pp : p ⬝ᵥ p=1 := by dsimp [p];rw [smul_dotProduct,dotProduct_smul,←asq];simp only [smul_eq_mul];field_simp [zero.1]
  have qq : q ⬝ᵥ q=1 := by dsimp [q];rw [smul_dotProduct,dotProduct_smul,←bsq];simp only [smul_eq_mul];field_simp [zero.2]
  have pq : p ⬝ᵥ q=0 := by
    dsimp [p,q]
    rw [smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_sub,dotProduct_sub,comm,hu,hv]
    simp
  obtain ⟨x,y,xx,yy,xy,mat⟩ := target_frame
  obtain ⟨Q,hp,hq⟩ := frame_transport p q x y pp qq pq xx yy xy
  have sum : u+v=a • p := by dsimp [p];simp [smul_smul,zero.1]
  have sub : u-v=b • q := by dsimp [q];simp [smul_smul,zero.2]
  have add (i : Fin 3) := congrFun (congrArg (fun z : Axis => (Q:Table)*ᵥ z) sum) i
  have diff (i : Fin 3) := congrFun (congrArg (fun z : Axis => (Q:Table)*ᵥ z) sub) i
  simp only [mulVec_add,mulVec_smul,hp,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at add
  simp only [mulVec_sub,mulVec_smul,hq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at diff
  let t := a*b/(2*Real.sqrt 5)
  have root : (Real.sqrt 5)^2=(5:ℝ) := Real.sq_sqrt (by norm_num)
  have tEq : t=(a*b/2)*(1/Real.sqrt 5) := by dsimp [t];ring
  refine ⟨Q,t,by dsimp [t,a,b];positivity,?_,?_⟩
  · have eq : 5*t^2=a^2*b^2/4 := by dsimp [t];rw [div_pow,mul_pow,mul_pow,root];ring
    rw [eq,A,B];ring
  · have entry (i j : Fin 3) :
        ((Q:Table)*ᵥ u) i*((Q:Table)*ᵥ u) j-((Q:Table)*ᵥ v) i*((Q:Table)*ᵥ v) j =
          t*((!![1,2,0;2,-1,0;0,0,0] : Table) i j) := by
      rw [tEq, mul_assoc, ← mat i j]
      obtain ⟨ai,aj,di,dj⟩ := And.intro (add i) (And.intro (add j) (And.intro (diff i) (diff j)))
      linear_combination (norm := ring) (((Q:Table)*ᵥ u) j-((Q:Table)*ᵥ v) j)/2*ai + (((Q:Table)*ᵥ u) j+((Q:Table)*ᵥ v) j)/2*di +
        a*x i/2*dj + b*y i/2*aj
    have d₀ := entry 0 0
    have d₁ := entry 1 1
    have d₅ := entry 2 2
    have d₂ := entry 0 1
    have d₃ := entry 0 2
    have d₄ := entry 1 2
    norm_num [Matrix.of_apply] at d₀ d₁ d₂ d₃ d₄ d₅
    unfold difference
    simp [*,pow_two]
    all_goals linarith

/-- Difference of both pointer measurements under the same proper rotation. -/
def mountedDifference (u v : Axis) (Q : Rotation) (g : Gate) : ℝ :=
  fidelity ((Q:Table)*ᵥ u) g-fidelity ((Q:Table)*ᵥ v) g

/-- Minimizing over common proper rotations the largest absolute native fidelity
difference across the 64 addresses gives the sine of the pointer angle divided by √5. -/
theorem sharp_common_mount (u v : Axis) (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) :
    IsLeast {m : ℝ | ∃ Q : Rotation, ∀ g : Gate, |mountedDifference u v Q g|≤m}
      (Real.sqrt (1-(u ⬝ᵥ v)^2)/Real.sqrt 5) := by
  have root : (Real.sqrt 5)^2=(5:ℝ) := Real.sq_sqrt (by norm_num)
  obtain ⟨Q,t,ht,tsq,htarget⟩ := attain_axes u v hu hv
  have nonneg : 0≤1-(u ⬝ᵥ v)^2 := by rw [←tsq];positivity
  have result : Real.sqrt (1-(u ⬝ᵥ v)^2)/Real.sqrt 5=t := by
    apply (div_eq_iff (by positivity : Real.sqrt 5≠0)).mpr
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt nonneg,mul_pow,root]
    linarith
  rw [result]
  constructor
  · refine ⟨Q,fun g => ?_⟩
    unfold mountedDifference
    rw [measured _ _,htarget]
    have scaled : reading ⟨t,-t,0,2*t,0,0⟩ g=t*reading extremizer g := by
      unfold reading
      obtain ⟨a,b,c,d,e,f⟩ := weights g
      simp [eval,extremizer]
      ring
    rw [scaled,abs_mul,abs_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_left (extremal_bound g) ht
  · rintro m ⟨S,hS⟩
    have su := (norm_preserved S u u).trans hu
    have sv := (norm_preserved S v v).trans hv
    have lower := bound (difference ((S:Table)*ᵥ u) ((S:Table)*ᵥ v)) m (fun g =>
      (measured _ _ g) ▸ hS g)
    rw [projection_energy _ _ su sv,norm_preserved] at lower
    have hm : 0≤m := (abs_nonneg _).trans (hS default)
    nlinarith

end
end D5.S3.Geometry.UnitQuaternions.HurwitzNativeFidelity
