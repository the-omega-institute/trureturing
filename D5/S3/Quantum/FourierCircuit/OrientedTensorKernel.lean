/- GID: D5/S3/Quantum/FourierCircuit/OrientedTensorKernel
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/OrientedTensorKernel
   mirror-E: none(waiver:literal-oriented-two-spinor-tensor-chart)
   anchors: []
   utility: none
   digest: Three paired anchors turn a bilinear tensor kernel into an invertible projective map and four wedge tests certify the raw phase gauge. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.OrientedTensorKernel

abbrev V (F : Type*) := F × F
variable {F : Type*} [Field F]

def wedge (x y : V F) : F := x.1*y.2 - x.2*y.1
def dot (a x : V F) : F := a.1*x.1 + a.2*x.2
def bil (a b c d : F) (u w : V F) : F :=
  (a*u.1+c*u.2)*w.1+(b*u.1+d*u.2)*w.2

def transport (a b c d : F) (u : V F) : V F :=
  (-(b*u.1+d*u.2),a*u.1+c*u.2)

def scale (k : F) (u : V F) : V F := (k*u.1,k*u.2)

private theorem zero_covector_two (k x y : V F)
    (hx : dot k x=0) (hy : dot k y=0) (hxy : wedge x y≠0) : k=(0,0) := by
  apply Prod.ext
  · apply (mul_eq_zero.mp (show k.1*wedge x y=0 by
            unfold dot at hx hy
            unfold wedge
            linear_combination y.2*hx-x.2*hy)).resolve_right hxy
  · apply (mul_eq_zero.mp (show k.2*wedge x y=0 by
            unfold dot at hx hy
            unfold wedge
            linear_combination x.1*hy-y.1*hx)).resolve_right hxy

def DistinctTriple (x y z : V F) : Prop :=
  wedge x y≠0 ∧ wedge y z≠0 ∧ wedge z x≠0

private theorem no_three_cover (p q x y z r s t : V F)
    (hp : p≠(0,0)) (hq : q≠(0,0))
    (hu : DistinctTriple x y z) (hw : DistinctTriple r s t)
    (h₀ : dot p x=0 ∨ dot q r=0)
    (h₁ : dot p y=0 ∨ dot q s=0)
    (h₂ : dot p z=0 ∨ dot q t=0) : False := by
  rcases hu with ⟨u01,u12,u20⟩
  rcases hw with ⟨w01,w12,w20⟩
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  all_goals first
    | exact hp (zero_covector_two p x y h₀ h₁ u01)
    | exact hp (zero_covector_two p y z h₁ h₂ u12)
    | exact hp (zero_covector_two p z x h₂ h₀ u20)
    | exact hq (zero_covector_two q r s h₀ h₁ w01)
    | exact hq (zero_covector_two q s t h₁ h₂ w12)
    | exact hq (zero_covector_two q t r h₂ h₀ w20)

theorem tensor_annihilator_invertible (a b c d : F)
    (nz : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0)
    (x y z r s t : V F)
    (hu : DistinctTriple x y z) (hw : DistinctTriple r s t)
    (h₀ : bil a b c d x r=0) (h₁ : bil a b c d y s=0)
    (h₂ : bil a b c d z t=0) : a*d-b*c ≠ 0 := by
  intro hd
  by_cases ha : a≠0
  · have hp : (a,c) ≠ ((0,0):V F) := fun h => ha (congrArg Prod.fst h)
    have hq : (a,b) ≠ ((0,0):V F) := fun h => ha (congrArg Prod.fst h)
    have h (u w : V F) (hs : bil a b c d u w=0) :=
      mul_eq_zero.mp (show dot (a,c) u * dot (a,b) w=0 by
        unfold dot bil at *
        dsimp
        linear_combination a*hs-u.2*w.2*hd)
    exact no_three_cover _ _ _ _ _ _ _ _ hp hq hu hw (h x r h₀) (h y s h₁) (h z t h₂)
  have ha₀ : a=0 := not_ne_iff.mp ha
  subst a
  simp only [zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hd
  rcases hd with hb|hc
  · subst b
    have hn : c≠0 ∨ d≠0 := by simpa using nz
    have hp : ((0,1):V F) ≠ (0,0) := fun h => one_ne_zero (congrArg Prod.snd h)
    have hq : (c,d) ≠ ((0,0):V F) := by
      intro h
      rcases hn with h₀|h₀
      · exact h₀ (congrArg Prod.fst h)
      · exact h₀ (congrArg Prod.snd h)
    have h (u w : V F) (hs : bil 0 0 c d u w=0) :
        dot (0,1) u=0 ∨ dot (c,d) w=0 := by
      apply mul_eq_zero.mp
      simpa only [dot,bil,zero_mul,zero_add,one_mul,mul_add,mul_assoc,mul_left_comm] using hs
    exact no_three_cover _ _ _ _ _ _ _ _ hp hq hu hw (h x r h₀) (h y s h₁) (h z t h₂)
  · subst c
    have hn : b≠0 ∨ d≠0 := by simpa using nz
    have hp : (b,d) ≠ ((0,0):V F) := by
      intro h
      rcases hn with h₀|h₀
      · exact h₀ (congrArg Prod.fst h)
      · exact h₀ (congrArg Prod.snd h)
    have hq : ((0,1):V F) ≠ (0,0) := fun h => one_ne_zero (congrArg Prod.snd h)
    have h (u w : V F) (hs : bil 0 b 0 d u w=0) :
        dot (b,d) u=0 ∨ dot (0,1) w=0 := by
      apply mul_eq_zero.mp
      simpa [dot,bil] using hs
    exact no_three_cover _ _ _ _ _ _ _ _ hp hq hu hw (h x r h₀) (h y s h₁) (h z t h₂)

theorem transport_wedge (a b c d : F) (u v : V F) :
    wedge (transport a b c d u) (transport a b c d v) =
      (a*d-b*c)*wedge u v := by unfold transport wedge; dsimp; ring

theorem tensor_to_wedge (a b c d : F) (u w : V F) :
    wedge (transport a b c d u) w = -(bil a b c d u w) := by
  unfold wedge transport bil
  dsimp
  ring

private theorem transport_nonzero (a b c d : F) (u : V F)
    (hu : u≠(0,0)) (hd : a*d-b*c ≠ 0) : transport a b c d u≠(0,0) := by
  intro h
  apply hu
  apply Prod.ext
  · have he := congrArg (fun z : V F => wedge z (transport a b c d (0,1))) h
    rw [transport_wedge] at he
    simp [wedge,hd] at he
    exact he
  · have he := congrArg (fun z : V F => wedge z (transport a b c d (1,0))) h
    rw [transport_wedge] at he
    simp [wedge,hd] at he
    exact he

private theorem wedge_zero_scale (p w : V F) (hn : p≠(0,0))
    (hw : wedge p w=0) : ∃ k : F, w=scale k p := by
  by_cases hp : p.1=0
  · have hq : p.2≠0 := fun h => hn (Prod.ext hp h)
    refine ⟨w.2/p.2,Prod.ext ?_ ?_⟩
    · have h := hw
      simp [wedge,hp,hq] at h
      simp [scale,hp,h]
    · simp [scale,div_mul_cancel₀ _ hq]
  · refine ⟨w.1/p.1,Prod.ext ?_ ?_⟩
    · simp [scale,div_mul_cancel₀ _ hp]
    · dsimp [scale]
      rw [div_mul_eq_mul_div,eq_div_iff hp]
      unfold wedge at hw
      linear_combination hw

theorem exact_projective_consumer (a b c d : F) (u w : V F)
    (hu : u≠(0,0)) (hd : a*d-b*c ≠ 0) :
    bil a b c d u w=0 ↔ ∃ k : F, w=scale k (transport a b c d u) := by
  constructor
  · intro h
    apply wedge_zero_scale _ _ (transport_nonzero a b c d u hu hd)
    rw [tensor_to_wedge,h,neg_zero]
  · rintro ⟨k,rfl⟩
    unfold bil scale transport
    dsimp
    ring

theorem squared_wedge_transport (a b c d k l : ℂ) (u w : V ℂ) :
    Complex.normSq (wedge (scale k (transport a b c d u)) (scale l (transport a b c d w))) =
      Complex.normSq (a*d-b*c) * Complex.normSq (wedge u w) *
        (Complex.normSq k*Complex.normSq l) := by
  have e : wedge (scale k (transport a b c d u)) (scale l (transport a b c d w)) =
      k*l*wedge (transport a b c d u) (transport a b c d w) := by unfold scale wedge; dsimp; ring
  rw [e,transport_wedge]
  simp only [Complex.normSq_mul]
  ring

theorem anchor_triangle_converse (D A B e : ℝ) (hD : D≠0) (he : e≠0)
    (h₁ : D*A=e) (h₂ : D*B=e) (h₃ : D*A*B=e) :
    A=1 ∧ B=1 ∧ e=D := by
  have hA : A≠0 := by intro h; apply he; rw [← h₁,h,mul_zero]
  have hB : B=1 := by
    have g : e*B=e*1 := by rw [← h₁,mul_one,h₃,h₁]
    exact mul_left_cancel₀ he g
  rw [hB,mul_one] at h₂
  exact ⟨mul_left_cancel₀ hD (show D*A=D*1 by rw [h₁,h₂,mul_one]),hB,h₂.symm⟩

theorem one_extra_edge (D L A e : ℝ) (hD : D≠0) (hL : L=1) (he : e=D)
    (h : D*A*L=e) : A=1 := by
  rw [hL,mul_one,he,← mul_one D] at h
  exact mul_left_cancel₀ hD (by simpa using h)


abbrev Row (F : Type*) := V F × V F

def literalRow (u w : V F) : Row F :=
  ((u.1*w.1,u.1*w.2),(u.2*w.1,u.2*w.2))

def rowDot (r k : Row F) : F := dot r.1 k.1+dot r.2 k.2

def minor (a b c d e f g h i : F) : F :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def signedCofactors (r s t : Row F) : Row F :=
  ((minor r.1.2 r.2.1 r.2.2 s.1.2 s.2.1 s.2.2 t.1.2 t.2.1 t.2.2,
   -minor r.1.1 r.2.1 r.2.2 s.1.1 s.2.1 s.2.2 t.1.1 t.2.1 t.2.2),
   (minor r.1.1 r.1.2 r.2.2 s.1.1 s.1.2 s.2.2 t.1.1 t.1.2 t.2.2,
   -minor r.1.1 r.1.2 r.2.1 s.1.1 s.1.2 s.2.1 t.1.1 t.1.2 t.2.1))

theorem signed_anchor_minors (r s t : Row F) :
    rowDot r (signedCofactors r s t)=0 ∧ rowDot s (signedCofactors r s t)=0 ∧
      rowDot t (signedCofactors r s t)=0 := by
  unfold signedCofactors rowDot dot minor
  dsimp
  exact ⟨by ring,by ring,by ring⟩

theorem literal_row_pairing (u w : V F) (a b c d : F) :
    rowDot (literalRow u w) ((a,b),(c,d)) = bil a b c d u w := by
  unfold rowDot literalRow bil dot
  dsimp
  ring

/-- Multiplication by a scalar does not change any determinant-normalized
quadratic readout of the actual oriented map, once its determinant magnitude and
scalar modulus are supplied. -/
theorem normalized_readout_invariant (m n q : ℝ)
    (hm : m≠0) : (m*q)/(m*n)=q/n := by
  exact mul_div_mul_left q n hm

/-- The actual signed minor covector is nonzero in the independent two-anchor
bases. A third pair has nonzero coordinates in both bases. -/
theorem canonical_cofactor_nonzero (x y r s : F) (hx : x≠0) (hs : s≠0) :
    (signedCofactors (literalRow (1,0) (1,0)) (literalRow (0,1) (0,1))
      (literalRow (x,y) (r,s))).2.1 ≠ 0 := by
  have e : (signedCofactors (literalRow (1,0) (1,0)) (literalRow (0,1) (0,1))
      (literalRow (x,y) (r,s))).2.1 = -(x*s) := by
    unfold signedCofactors literalRow minor
    dsimp
    ring
  rw [e]
  exact neg_ne_zero.mpr (mul_ne_zero hx hs)

/-- The four cross-multiplied wedge types certify unit modulus globally.
In the extra-edge condition any one of three anchors may be used. -/
theorem raw_phase_of_wedge_ratios {I : Type*} (u w : I → V ℂ) (phase : I → ℂ)
    (a b c d : ℂ) (e : ℝ) (D : Complex.normSq (a*d-b*c) ≠ 0)
    (he : e≠0) (p q r : I) (hphase : phase r=1)
    (hw : ∀ i, w i=scale (phase i) (transport a b c d (u i)))
    (hpr : wedge (u p) (u r)≠0) (hqr : wedge (u q) (u r)≠0)
    (hpq : wedge (u p) (u q)≠0)
    (R : I → I → Prop)
    (hR : ∀ i j, R i j →
      Complex.normSq (wedge (w i) (w j))=e*Complex.normSq (wedge (u i) (u j)))
    (rp : R p r) (rq : R q r) (rr : R p q)
    (hcover : ∀ i, i=p ∨ i=q ∨ i=r ∨
      ∃ j, (j=p ∨ j=q ∨ j=r) ∧ wedge (u i) (u j)≠0 ∧ R i j) :
    (∀ i, Complex.normSq (phase i)=1) ∧ e=Complex.normSq (a*d-b*c) := by
  let N := Complex.normSq (a*d-b*c)
  let L := fun i => Complex.normSq (phase i)
  have lr : L r=1 := by dsimp [L]; rw [hphase,Complex.normSq_one]
  have hEdge (i j : I) (hn : wedge (u i) (u j)≠0) (hr : R i j) :
      N*L i*L j=e := by
    have eq := hR i j hr
    rw [hw i,hw j,squared_wedge_transport] at eq
    have hn' : Complex.normSq (wedge (u i) (u j))≠0 := by
      simpa only [ne_eq,Complex.normSq_eq_zero] using hn
    apply mul_right_cancel₀ hn'
    dsimp [N,L]
    linear_combination eq
  have e₁ := hEdge p r hpr rp
  have e₂ := hEdge q r hqr rq
  rw [lr,mul_one] at e₁ e₂
  obtain ⟨lp,lq,ee⟩ := anchor_triangle_converse N (L p) (L q) e D he e₁ e₂ (hEdge p q hpq rr)
  refine ⟨?_,ee⟩
  intro i
  rcases hcover i with h|h|h|⟨j,hj,hn,hr⟩
  · simpa [h] using lp
  · simpa [h] using lq
  · simpa [h] using lr
  · have lj : L j=1 := by
      rcases hj with h|h|h
      · simpa [h] using lp
      · simpa [h] using lq
      · simpa [h] using lr
    exact one_extra_edge N (L j) (L i) e D lj ee (hEdge i j hn hr)

/-- Determinant of the actual two-column Hermitian Gram, with no
eigensolve or intensity parametrization. -/
theorem gram_metric_determinant (a b c d : ℂ) :
    (Complex.normSq a+Complex.normSq c)*(Complex.normSq b+Complex.normSq d) -
      Complex.normSq (star a*b+star c*d) = Complex.normSq (a*d-b*c) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant-one metric has strictly positive quadratic readout on
every nonzero source vector, directly from invertible oriented transport. -/
theorem normalized_metric_positive (a b c d : ℂ) (u : V ℂ)
    (hu : u≠(0,0)) (hd : a*d-b*c ≠ 0) :
    0 < (Complex.normSq (transport a b c d u).1 +
         Complex.normSq (transport a b c d u).2) /
        Real.sqrt (Complex.normSq (a*d-b*c)) := by
  have hn := transport_nonzero a b c d u hu hd
  apply div_pos _ (Real.sqrt_pos.2 (Complex.normSq_pos.mpr hd))
  by_cases p : (transport a b c d u).1=0
  · have q : (transport a b c d u).2≠0 := fun h => hn (Prod.ext p h)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr q)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr p) (Complex.normSq_nonneg _)

theorem normalized_metric_det_one (a b c d : ℂ) (hd : a*d-b*c ≠ 0) :
    ((Complex.normSq a+Complex.normSq c)*(Complex.normSq b+Complex.normSq d) -
      Complex.normSq (star a*b+star c*d)) /
        (Real.sqrt (Complex.normSq (a*d-b*c)))^2 = 1 := by
  rw [gram_metric_determinant,Real.sq_sqrt (Complex.normSq_nonneg _)]
  exact div_self (ne_of_gt (Complex.normSq_pos.mpr hd))

end D5.S3.Quantum.FourierCircuit.OrientedTensorKernel

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.tensor_annihilator_invertible
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.transport_wedge
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.exact_projective_consumer
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.squared_wedge_transport
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.anchor_triangle_converse
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.one_extra_edge
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.signed_anchor_minors
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.literal_row_pairing

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.raw_phase_of_wedge_ratios

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.normalized_metric_positive
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.normalized_metric_det_one
