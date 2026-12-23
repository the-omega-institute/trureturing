/- GID: D5/S3/Quantum/FourierCircuit/OrientedTensorKernel
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/OrientedTensorKernel
   mirror-E: none(waiver:literal-oriented-two-spinor-tensor-chart)
   anchors: []
   utility: none
   digest: Three paired anchors turn a bilinear tensor kernel into an invertible projective map and four wedge tests certify the raw phase gauge. -/
import D5.S3.Arith.Lattices.CofactorKernel
import D5.S3.Quantum.Recovery.ProjectiveTwist.ProductRayGramResidual
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fin.VecNotation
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

private theorem anchor_triangle_converse (D A B e : ℝ) (hD : D≠0) (he : e≠0)
    (h₁ : D*A=e) (h₂ : D*B=e) (h₃ : D*A*B=e) :
    A=1 ∧ B=1 ∧ e=D := by
  have hA : A≠0 := by intro h; apply he; rw [← h₁,h,mul_zero]
  have hB : B=1 := by
    have g : e*B=e*1 := by rw [← h₁,mul_one,h₃,h₁]
    exact mul_left_cancel₀ he g
  rw [hB,mul_one] at h₂
  exact ⟨mul_left_cancel₀ hD (show D*A=D*1 by rw [h₁,h₂,mul_one]),hB,h₂.symm⟩

private theorem one_extra_edge (D L A e : ℝ) (hD : D≠0) (hL : L=1) (he : e=D)
    (h : D*A*L=e) : A=1 := by
  rw [hL,mul_one,he,← mul_one D] at h
  exact mul_left_cancel₀ hD (by simpa using h)


abbrev Row (F : Type*) := V F × V F

def literalRow (u w : V F) : Row F :=
  ((u.1*w.1,u.1*w.2),(u.2*w.1,u.2*w.2))

def rowDot (r k : Row F) : F := dot r.1 k.1+dot r.2 k.2

open D5.S3.Arith.Lattices.CofactorKernel (cofactor cofactor_mulVec_eq_zero)

private def rowCoordinates (r : Row F) : Fin 4 → F :=
  ![r.1.1,r.1.2,r.2.1,r.2.2]

private def anchorMatrix (r s t : Row F) : Matrix (Fin 3) (Fin 4) F :=
  Matrix.of ![rowCoordinates r,rowCoordinates s,rowCoordinates t]

def signedCofactors (r s t : Row F) : Row F :=
  let k := cofactor (anchorMatrix r s t)
  ((k 0,k 1),(k 2,k 3))

private theorem signed_anchor_minors (r s t : Row F) :
    rowDot r (signedCofactors r s t)=0 ∧ rowDot s (signedCofactors r s t)=0 ∧
      rowDot t (signedCofactors r s t)=0 := by
  have h := cofactor_mulVec_eq_zero (anchorMatrix r s t)
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  have h₂ := congrFun h (2 : Fin 3)
  refine ⟨?_,?_,?_⟩ <;>
    simp only [rowDot,dot,signedCofactors]
  · simpa [Matrix.mulVec,dotProduct,anchorMatrix,rowCoordinates,Fin.sum_univ_four,add_assoc] using h₀
  · simpa [Matrix.mulVec,dotProduct,anchorMatrix,rowCoordinates,Fin.sum_univ_four,add_assoc] using h₁
  · simpa [Matrix.mulVec,dotProduct,anchorMatrix,rowCoordinates,Fin.sum_univ_four,add_assoc] using h₂

private theorem literal_row_pairing (u w : V F) (a b c d : F) :
    rowDot (literalRow u w) ((a,b),(c,d)) = bil a b c d u w := by
  unfold rowDot literalRow bil dot
  dsimp
  ring

/-- The mixed anchor row certifies that the actual cofactor covector is
nonzero in the original coordinates, for any two distinct anchor bases. -/
private theorem mixed_row_cofactor (x y z r s t : V F) :
    rowDot (literalRow x s)
      (signedCofactors (literalRow x r) (literalRow y s) (literalRow z t)) =
      wedge x y * wedge x z * wedge r s * wedge t s := by
  let U : Fin 4 → V F := ![x,x,y,z]
  let W : Fin 4 → V F := ![s,r,s,t]
  let M : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of (fun i => rowCoordinates (literalRow (U i) (W i)))
  let K := anchorMatrix (literalRow x r) (literalRow y s) (literalRow z t)
  have hsub (j : Fin 4) : M.submatrix Fin.succ j.succAbove = K.submatrix id j.succAbove := by
    ext i l
    fin_cases i <;> rfl
  have hdet : rowDot (literalRow x s) (signedCofactors (literalRow x r)
      (literalRow y s) (literalRow z t)) = M.det := by
    rw [Matrix.det_succ_row_zero]
    simp only [hsub]
    simp [M,U,W,rowCoordinates,literalRow,rowDot,dot,signedCofactors,
      cofactor,K,Fin.sum_univ_four]
    ring
  rw [hdet]
  have hp := RT.ProductRayGramResidual.product_spinor_determinant
    (fun i => (U i).1) (fun i => (U i).2)
    (fun i => (W i).1) (fun i => (W i).2)
  change M.det = _ at hp
  rw [hp]
  simp [U,W,RT.ProductRayGramResidual.wedge,wedge]
  ring

theorem signed_cofactor_invertible (x y z r s t : V F)
    (hu : DistinctTriple x y z) (hw : DistinctTriple r s t) :
    let k := signedCofactors (literalRow x r) (literalRow y s) (literalRow z t)
    k.1.1*k.2.2-k.1.2*k.2.1 ≠ 0 := by
  dsimp only
  set k := signedCofactors (literalRow x r) (literalRow y s) (literalRow z t)
  have hxz : wedge x z ≠ 0 := by
    intro h
    apply hu.2.2
    unfold wedge at h ⊢
    linear_combination -h
  have hts : wedge t s ≠ 0 := by
    intro h
    apply hw.2.1
    unfold wedge at h ⊢
    linear_combination -h
  have hrow : rowDot (literalRow x s) k ≠ 0 := by
    rw [show k = signedCofactors _ _ _ from rfl, mixed_row_cofactor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu.1 hxz) hw.1) hts
  have hnon : k.1.1 ≠ 0 ∨ k.1.2 ≠ 0 ∨ k.2.1 ≠ 0 ∨ k.2.2 ≠ 0 := by
    by_contra! hz
    apply hrow
    unfold rowDot dot
    simp [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  obtain ⟨h0,h1,h2⟩ := signed_anchor_minors (literalRow x r) (literalRow y s) (literalRow z t)
  change rowDot (literalRow x r) k=0 at h0
  change rowDot (literalRow y s) k=0 at h1
  change rowDot (literalRow z t) k=0 at h2
  apply tensor_annihilator_invertible k.1.1 k.1.2 k.2.1 k.2.2 hnon x y z r s t hu hw
  · rw [← literal_row_pairing]
    exact h0
  · rw [← literal_row_pairing]
    exact h1
  · rw [← literal_row_pairing]
    exact h2

/-- If every actual tensor row lies in the span of three paired anchor
rows, their signed cofactors produce an invertible projective supplier. -/
theorem signed_cofactor_projective_family {ι : Type*} (u w : ι → V F) (p q r : ι)
    (hu : DistinctTriple (u p) (u q) (u r))
    (hw : DistinctTriple (w p) (w q) (w r))
    (hspan : ∀ i, ∃ a b c : F,
      literalRow (u i) (w i) =
        a • literalRow (u p) (w p) + b • literalRow (u q) (w q) +
          c • literalRow (u r) (w r)) :
    let k := signedCofactors (literalRow (u p) (w p)) (literalRow (u q) (w q))
      (literalRow (u r) (w r))
    k.1.1*k.2.2-k.1.2*k.2.1 ≠ 0 ∧
      ∀ i, u i ≠ (0,0) → ∃ a : F, w i = scale a (transport k.1.1 k.1.2 k.2.1 k.2.2 (u i)) := by
  dsimp only
  let x := literalRow (u p) (w p)
  let y := literalRow (u q) (w q)
  let z := literalRow (u r) (w r)
  let k := signedCofactors x y z
  have hd := signed_cofactor_invertible (u p) (u q) (u r) (w p) (w q) (w r) hu hw
  change k.1.1*k.2.2-k.1.2*k.2.1 ≠ 0 at hd
  refine ⟨hd, fun i hn => ?_⟩
  obtain ⟨h0,h1,h2⟩ := signed_anchor_minors x y z
  obtain ⟨a,b,c,hi⟩ := hspan i
  change literalRow (u i) (w i) = a • x + b • y + c • z at hi
  have hrow : rowDot (literalRow (u i) (w i)) k = 0 := by
    rw [hi]
    unfold rowDot dot at h0 h1 h2 ⊢
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination a*h0+b*h1+c*h2
  apply (exact_projective_consumer _ _ _ _ (u i) (w i) hn hd).mp
  rw [← literal_row_pairing]
  exact hrow

private theorem tensor_dual_pairing (x y u v : V F) :
    rowDot (literalRow x y) (literalRow (-u.2,u.1) (-v.2,v.1)) =
      wedge u x * wedge v y := by
  unfold rowDot literalRow dot wedge
  dsimp
  ring

private theorem rowDot_combination (x y z k : Row F) (a b c : F) :
    rowDot (a • x+b • y+c • z) k =
      a*rowDot x k+b*rowDot y k+c*rowDot z k := by
  unfold rowDot dot
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem reverse_wedge_nonzero {x y : V F} (h : wedge x y ≠ 0) :
    wedge y x ≠ 0 := by
  intro hz
  apply h
  unfold wedge at hz ⊢
  linear_combination -hz

/-- Three paired anchors distinct on each side give independent literal
tensor rows. Each mixed wedge contraction isolates one coefficient. -/
theorem anchor_tensor_independent (x y z r s t : V F)
    (hu : DistinctTriple x y z) (hw : DistinctTriple r s t) :
    LinearIndependent F (![literalRow x r,literalRow y s,literalRow z t] : Fin 3 → Row F) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  rw [Fin.sum_univ_three] at hf
  change f 0 • literalRow x r + f 1 • literalRow y s + f 2 • literalRow z t = 0 at hf
  have hc (u v : V F) : f 0*(wedge u x*wedge v r) +
      f 1*(wedge u y*wedge v s) + f 2*(wedge u z*wedge v t) = 0 := by
    have h := congrArg (fun k => rowDot k (literalRow (-u.2,u.1) (-v.2,v.1))) hf
    rw [rowDot_combination, tensor_dual_pairing, tensor_dual_pairing, tensor_dual_pairing] at h
    simpa only [rowDot,dot,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add] using h
  have hs (u : V F) : wedge u u = 0 := by unfold wedge; ring
  have h0 := hc y t
  rw [hs y, hs t, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
  have e0 := (mul_eq_zero.mp h0).resolve_right
    (mul_ne_zero (reverse_wedge_nonzero hu.1) hw.2.2)
  have h1 := hc z r
  rw [hs r, hs z, mul_zero, mul_zero, zero_mul, mul_zero, zero_add, add_zero] at h1
  have e1 := (mul_eq_zero.mp h1).resolve_right
    (mul_ne_zero (reverse_wedge_nonzero hu.2.1) hw.1)
  have h2 := hc x s
  rw [hs x, hs s, zero_mul, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at h2
  have e2 := (mul_eq_zero.mp h2).resolve_right
    (mul_ne_zero (reverse_wedge_nonzero hu.2.2) hw.2.1)
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The original rank-at-most-three condition and three distinct paired
anchors supply the actual cofactor transport for the complete family. -/
theorem rank_three_cofactor_transport {ι : Type*} (u w : ι → V F) (p q r : ι)
    (hu : DistinctTriple (u p) (u q) (u r))
    (hw : DistinctTriple (w p) (w q) (w r))
    (hrank : Module.finrank F
      (Submodule.span F (Set.range (fun i => literalRow (u i) (w i)))) ≤ 3) :
    let k := signedCofactors (literalRow (u p) (w p)) (literalRow (u q) (w q))
      (literalRow (u r) (w r))
    k.1.1*k.2.2-k.1.2*k.2.1 ≠ 0 ∧
      ∀ i, u i ≠ (0,0) → ∃ a : F, w i = scale a (transport k.1.1 k.1.2 k.2.1 k.2.2 (u i)) := by
  let v : Fin 3 → Row F := ![literalRow (u p) (w p),literalRow (u q) (w q),
    literalRow (u r) (w r)]
  let A := Submodule.span F (Set.range v)
  let B := Submodule.span F (Set.range (fun i => literalRow (u i) (w i)))
  have hle : A ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    fin_cases j
    · exact ⟨p,rfl⟩
    · exact ⟨q,rfl⟩
    · exact ⟨r,rfl⟩
  have hdim : Module.finrank F A = 3 := by
    have h := anchor_tensor_independent (u p) (u q) (u r) (w p) (w q) (w r) hu hw
    exact (finrank_span_eq_card h).trans (Fintype.card_fin 3)
  have he : A = B := Submodule.eq_of_le_of_finrank_le hle (hrank.trans_eq hdim.symm)
  apply signed_cofactor_projective_family u w p q r hu hw
  intro i
  have hi : literalRow (u i) (w i) ∈ A := by
    rw [he]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hi
  rw [Fin.sum_univ_three] at hf
  exact ⟨f 0,f 1,f 2,hf.symm⟩

/-- The four cross-multiplied wedge types certify unit modulus globally.
In the extra-edge condition any one of three anchors may be used. -/
theorem raw_phase_of_wedge_ratios {I : Type*} (u w : I → V ℂ) (phase : I → ℂ)
    (a b c d : ℂ) (e : ℝ)
    (he : e≠0) (p q r : I) (hphase : Complex.normSq (phase r)=1)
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
  have lr : L r=1 := hphase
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
  have D : N ≠ 0 := by
    intro h
    rw [h,zero_mul] at e₁
    exact he e₁.symm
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
private theorem gram_metric_determinant (a b c d : ℂ) :
    (Complex.normSq a+Complex.normSq c)*(Complex.normSq b+Complex.normSq d) -
      Complex.normSq (star a*b+star c*d) = Complex.normSq (a*d-b*c) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant-one metric has strictly positive quadratic readout on
every nonzero source vector, directly from invertible oriented transport. -/
private theorem normalized_metric_positive (a b c d : ℂ) (u : V ℂ)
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

/-- Entries of the determinant-normalized Hermitian Gram of the
actual transport map, in the original source coordinates. -/
noncomputable def normalizedMetric (a b c d : ℂ) : ℝ × ℝ × ℂ :=
  let n := Real.sqrt (Complex.normSq (a*d-b*c))
  ((Complex.normSq a + Complex.normSq b)/n,
    (Complex.normSq c + Complex.normSq d)/n,
    (star a*c+star b*d)/(n:ℂ))

/-- The normalized Gram evaluates exactly the squared norm of the
transport divided by the determinant magnitude. -/
theorem normalized_metric_readout (a b c d : ℂ)
    (u : V ℂ) :
    let m := normalizedMetric a b c d
    m.1*Complex.normSq u.1 + m.2.1*Complex.normSq u.2 +
      2*(star u.1*m.2.2*u.2).re =
      (Complex.normSq (transport a b c d u).1 +
        Complex.normSq (transport a b c d u).2) /
        Real.sqrt (Complex.normSq (a*d-b*c)) := by
  by_cases hd : a*d-b*c = 0
  · simp [normalizedMetric,hd]
  dsimp [normalizedMetric]
  let n := Real.sqrt (Complex.normSq (a*d-b*c))
  have hn : 0 < n := Real.sqrt_pos.2 (Complex.normSq_pos.mpr hd)
  have he : Complex.normSq (transport a b c d u).1 +
      Complex.normSq (transport a b c d u).2 =
      (Complex.normSq a + Complex.normSq b)*Complex.normSq u.1 +
      (Complex.normSq c + Complex.normSq d)*Complex.normSq u.2 +
      2*(star u.1*(star a*c+star b*d)*u.2).re := by
    simp only [transport,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  change (Complex.normSq a + Complex.normSq b) / n * Complex.normSq u.1 +
    (Complex.normSq c + Complex.normSq d) / n * Complex.normSq u.2 +
    2*(star u.1*((star a*c+star b*d)/(n:ℂ))*u.2).re =
    ((Complex.normSq a + Complex.normSq b)*Complex.normSq u.1 +
      (Complex.normSq c + Complex.normSq d)*Complex.normSq u.2 +
      2*(star u.1*(star a*c+star b*d)*u.2).re) / n
  have hre : (star u.1*((star a*c+star b*d)/(n:ℂ))*u.2).re =
      (star u.1*(star a*c+star b*d)*u.2).re/n := by
    rw [show star u.1*((star a*c+star b*d)/(n:ℂ))*u.2 =
        (star u.1*(star a*c+star b*d)*u.2)/(n:ℂ) by ring]
    exact Complex.div_ofReal_re _ _
  rw [hre]
  field_simp [hn.ne']

/-- The explicit normalized Gram has determinant one and is strictly
positive on every nonzero source vector. -/
theorem normalized_metric_actual (a b c d : ℂ) (hd : a*d-b*c ≠ 0) :
    let m := normalizedMetric a b c d
    m.1*m.2.1 - Complex.normSq m.2.2 = 1 ∧
      ∀ u : V ℂ, u ≠ (0,0) →
      0 < m.1*Complex.normSq u.1 + m.2.1*Complex.normSq u.2 +
        2*(star u.1*m.2.2*u.2).re := by
  dsimp only
  constructor
  · dsimp [normalizedMetric]
    let n := Real.sqrt (Complex.normSq (a*d-b*c))
    have hn : 0 < n := Real.sqrt_pos.2 (Complex.normSq_pos.mpr hd)
    have hn2 : n^2 = Complex.normSq (a*d-b*c) := Real.sq_sqrt (Complex.normSq_nonneg _)
    change (Complex.normSq a + Complex.normSq b) / n *
      ((Complex.normSq c + Complex.normSq d) / n) -
      Complex.normSq ((star a*c+star b*d)/(n:ℂ)) = 1
    rw [Complex.normSq_div, Complex.normSq_ofReal]
    have he := gram_metric_determinant a c b d
    field_simp [hn.ne']
    rw [mul_comm c b, ← hn2] at he
    exact he
  · intro u hu
    rw [normalized_metric_readout a b c d u]
    exact normalized_metric_positive a b c d u hu hd

end D5.S3.Quantum.FourierCircuit.OrientedTensorKernel

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.tensor_annihilator_invertible
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.transport_wedge
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.exact_projective_consumer
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.squared_wedge_transport

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.raw_phase_of_wedge_ratios

#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.signed_cofactor_projective_family
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.normalized_metric_actual
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.rank_three_cofactor_transport
#print axioms D5.S3.Quantum.FourierCircuit.OrientedTensorKernel.normalized_metric_readout
