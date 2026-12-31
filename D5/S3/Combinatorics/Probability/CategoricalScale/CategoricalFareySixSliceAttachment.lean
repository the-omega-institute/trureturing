/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySixSliceAttachment
   mirror-E: none(waiver:actual-small-terminal-polygon)
   anchors: []
   utility: none
   digest: Actual determinant-six exceptional stripe slice and smallest two-dimensional ray height grids. -/
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallVertexEnvelope
import D5.S3.Combinatorics.Probability.CategoricalEvenStripeSlice

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySixSliceAttachment
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor

/-- In a nonprimitive active two-row panel of determinant at most six,
the divided matrix is unimodular and content absolute values are two
or three, with at least one two. -/
theorem six_panel_factor {I : Type*} (g : I→Fin 2→ℤ)
    (f : Fin 2→I) (hn : ∀ i,g (f i)≠0 ∧ ¬PrimitiveRow (g (f i)))
    (hdet : (Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det≠0)
    (hD : (Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6) :
    ∃ c : Fin 2→ℤ,∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j,g (f i) j=c i*A i j) ∧ A.det.natAbs=1 ∧
      (∀ i,(c i).natAbs=2∨(c i).natAbs=3) ∧ ((c 0).natAbs=2∨(c 1).natAbs=2) := by
  classical
  have H (i : Fin 2) := nonprimitive_row_factor (g (f i)) (hn i).1 (hn i).2
  choose c hc u hu using H
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of u
  have hAeq : (Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ)=
      Matrix.of (fun i j=>c i*A i j) := by
    ext i j
    exact hu i j
  have hA : A.det≠0 := by
    intro hz
    apply hdet
    rw [hAeq,det_mul_column,hz,mul_zero]
  rw [hAeq,det_mul_column,Int.natAbs_mul,Fin.prod_univ_two,Int.natAbs_mul] at hD
  have hF : 0<A.det.natAbs := Int.natAbs_pos.mpr hA
  have h0 := hc 0
  have h1 := hc 1
  have hP : 4≤(c 0).natAbs*(c 1).natAbs := by nlinarith
  have hF1 : A.det.natAbs=1 := by
    have H := Nat.mul_le_mul_right A.det.natAbs hP
    omega
  rw [hF1,mul_one] at hD
  have H0 : 2*(c 0).natAbs≤6 := by nlinarith
  have H1 : 2*(c 1).natAbs≤6 := by nlinarith
  refine ⟨c,A,hu,hF1,fun i=>?_,?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega
  · by_contra! H
    rcases H with ⟨H0',H1'⟩
    have h0' : (c 0).natAbs=3 := by omega
    have h1' : (c 1).natAbs=3 := by omega
    rw [h0',h1'] at hD
    omega

/-- The two selected normalized row axes force every retained row in the
completed chart to have an even first coordinate whenever its second
coordinate is nonzero, and that second coordinate is plus or minus two.
Every content-three row is exactly a signed third-axis multiple. -/
theorem six_transformed_row_structure {I : Type*} (g : I→Fin 2→ℤ)
    (hfac : ∀ i,∃ c : ℤ,2≤c.natAbs ∧ ∃ u : Fin 2→ℤ,∀ j,g i j=c*u j)
    (ha : ∀ i,g i≠0)
    (hD : ∀ f : Fin 2→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6)
    (a b : I) (ca cb : ℤ) (hca : ca.natAbs=3) (hcb : cb.natAbs=2)
    (ha0 : g a 0=ca) (ha1 : g a 1=0) (hb0 : g b 0=0) (hb1 : g b 1=cb) :
    (∀ i,g i 1=0∨((g i 1=2∨g i 1= -2) ∧ (2:ℤ)∣g i 0)) ∧
    (∀ i (c : ℤ) (u : Fin 2→ℤ),c.natAbs=3→(∀ j,g i j=c*u j)→
      g i 1=0 ∧ (g i 0=3∨g i 0= -3)) := by
  have h1 (i : I) : (g i 1).natAbs≤2 := by
    have H := hD (fun j=>if j=0 then a else i)
    simp [det_fin_two,ha0,ha1,Int.natAbs_mul,hca] at H
    omega
  have h0 (i : I) : (g i 0).natAbs≤3 := by
    have H := hD (fun j=>if j=0 then i else b)
    simp [det_fin_two,hb0,hb1,Int.natAbs_mul,hcb] at H
    omega
  constructor
  · intro i
    by_cases hi : g i 1=0
    · exact Or.inl hi
    · obtain ⟨c,hc,u,hu⟩ := hfac i
      have hu1 : u 1≠0 := by intro hz; exact hi (by rw [hu,hz,mul_zero])
      have H := h1 i
      rw [hu,Int.natAbs_mul] at H
      have hu1pos := Int.natAbs_pos.mpr hu1
      have hceq : c.natAbs=2 := by
        have H' := Nat.le_mul_of_pos_right c.natAbs hu1pos
        omega
      have hgeq : (g i 1).natAbs=2 := by
        have H' := Nat.mul_le_mul_left c.natAbs hu1pos
        rw [Nat.mul_one,hceq] at H'
        rw [hceq] at H
        rw [hu,Int.natAbs_mul,hceq]
        omega
      right
      refine ⟨?_,?_⟩
      · have := Int.natAbs_eq_iff.mp hgeq
        omega
      · rw [hu]
        have hcdvd : (2:ℤ)∣c := Int.natCast_dvd.mpr (by rw [hceq])
        exact dvd_mul_of_dvd_left hcdvd _
  · intro i c u hc hu
    have hzero : g i 1=0 := by
      have H := h1 i
      rw [hu,Int.natAbs_mul,hc] at H
      have H' : (u 1).natAbs=0 := by omega
      rw [hu,Int.natAbs_eq_zero.mp H',mul_zero]
    have hNZ : g i 0≠0 := by
      intro hh
      apply ha i
      funext j
      fin_cases j <;> simp_all
    have H := h0 i
    have hu0 : u 0≠0 := by intro hz; exact hNZ (by rw [hu,hz,mul_zero])
    have hu0pos := Int.natAbs_pos.mpr hu0
    rw [hu,Int.natAbs_mul,hc] at H
    have hu0one : (u 0).natAbs=1 := by omega
    have heq : (g i 0).natAbs=3 := by rw [hu,Int.natAbs_mul,hc,hu0one]
    exact ⟨hzero,by have := Int.natAbs_eq_iff.mp heq; omega⟩
private theorem ordered_two_panel_det_abs (A : Matrix (Fin 2) (Fin 2) ℤ)
    (a b : Fin 2) (hne : a≠b) :
    (Matrix.of (fun i j=>A (if i=0 then a else b) j)).det.natAbs=A.det.natAbs := by
  fin_cases a <;> fin_cases b
  · exact False.elim (hne rfl)
  · simp [det_fin_two]
  · simp [det_fin_two]
    rw [show A 1 0*A 0 1-A 1 1*A 0 0=-(A 0 0*A 1 1-A 0 1*A 1 0) by ring,
      Int.natAbs_neg]
  · exact False.elim (hne rfl)

private theorem transformed_real_stripe {I : Type*} (g : I→Fin 2→ℤ) (l : I→ℤ)
    (P T : Matrix (Fin 2) (Fin 2) ℤ) (hTP : T*P=1) (v : Fin 2→ℝ)
    (hv : RealStripe g l v) :
    RealStripe (transformed g T) l (P.map (Int.castRingHom ℝ) *ᵥ v) := by
  have hR : T.map (Int.castRingHom ℝ)*P.map (Int.castRingHom ℝ)=1 := by
    rw [←Matrix.map_mul,hTP]
    simp
  intro i
  have H : rowFunctional (transformed g T) i (P.map (Int.castRingHom ℝ) *ᵥ v)=
      rowFunctional g i v := by
    change (fun j=>(transformed g T i j:ℝ))⬝ᵥ(P.map (Int.castRingHom ℝ)*ᵥv)=_
    have H' : (fun j=>(g i j:ℝ))ᵥ*T.map (Int.castRingHom ℝ)=
        fun j=>(transformed g T i j:ℝ) := by
      funext j
      simp [transformed,vecMul,dotProduct,Matrix.map_apply]
    rw [←H',←dotProduct_mulVec,mulVec_mulVec,hR,one_mulVec]
    rfl
  change (l i:ℝ)≤rowFunctional (transformed g T) i (P.map (Int.castRingHom ℝ)*ᵥv) ∧
    rowFunctional (transformed g T) i (P.map (Int.castRingHom ℝ)*ᵥv)≤(l i:ℝ)+1
  rw [H]
  exact hv i

private theorem transformed_grid_lift {I : Type*} (g : I→Fin 2→ℤ) (l : I→ℤ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (m : ℤ) (z : Fin 2→ℤ)
    (hz : StripeGrid (transformed g T) l m z) :
    StripeGrid g l m (T*ᵥz) := by
  intro i
  rw [dotProduct_mulVec]
  exact hz i

private theorem transformed_panel_bound {I : Type*} (g : I→Fin 2→ℤ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hT : T.det.natAbs=1)
    (hD : ∀ f:Fin 2→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6) :
    ∀ f:Fin 2→I,(Matrix.of (fun i j=>transformed g T (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6 := by
  intro f
  have H : (Matrix.of (fun i j=>transformed g T (f i) j):Matrix (Fin 2) (Fin 2) ℤ)=
      (Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ)*T := by
    ext i j
    rfl
  rw [H,det_mul,Int.natAbs_mul,hT,mul_one]
  exact hD f

private theorem transform_row_factor {I : Type*} (g : I→Fin 2→ℤ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (i : I) (c : ℤ) (u : Fin 2→ℤ)
    (hu : ∀ j,g i j=c*u j) :
    ∀ j,transformed g T i j=c*(u ᵥ* T) j := by
  intro j
  simp only [transformed,vecMul,dotProduct,hu]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallVertexEnvelope
open D5.S3.Combinatorics.Probability.CategoricalEvenStripeSlice

/-- Actual determinant-six terminal polygon admits scale ten, even in
the exceptional case where selected vertices have no half-integral lift.
The retained row coordinate chart is completed by an actual divided
unimodular active panel, not by an assumed slice diagram. -/
theorem six_terminal_even_grid {I : Type*} [Fintype I]
    (g : I→Fin 2→ℤ) (l : I→ℤ)
    (hRows : ∀ i,g i≠0 ∧ ¬PrimitiveRow (g i))
    (hc : IsCompact (stripeSet g l))
    (hD : ∀ f:Fin 2→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6)
    (x : Fin 2→ℝ) (hx : StrictStripe g l x) :
    ∃ z : Fin 2→ℤ,StripeGrid g l (10:ℤ) z := by
  classical
  obtain ⟨v,hv,hs,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l hc x hx
  have H (a : Fin 3) := six_panel_factor g (f a) (fun i=>hRows (f a i)) (hdet a) (hD (f a))
  choose c A hfact hunit hcontents htwo using H
  have hAnc (a : Fin 3) : (A a).det≠0 := by
    intro H
    have HH := hunit a
    simp [H] at HH
  have hcNZ (a : Fin 3) (i : Fin 2) : c a i≠0 := by
    intro H
    have HH := hcontents a i
    simp [H] at HH
  have hcsol (a : Fin 3) (i : Fin 2) :
      ∑ j,((c a i*A a i j:ℤ):ℝ)*v a j=(b a i:ℝ) := by
    simpa only [←hfact a i] using hsol a i
  by_cases hhalf : ∃ a : Fin 3,∀ i,(c a i).natAbs=2
  · obtain ⟨a,ha⟩ := hhalf
    have hdiv (i : Fin 2) : c a i∣(2:ℤ) :=
      Int.natAbs_dvd_natAbs.mp (by rw [ha i]; decide)
    obtain ⟨d,hd,heq,q,hq⟩ := divided_panel_vertex_denominator (A a) (c a) (b a) (v a)
      (hAnc a) (hcNZ a) (hcsol a) 2 (by decide) hdiv
    have hd2 : d=2 := by rw [heq,hunit a]
    refine ⟨fun j=>5*q j,?_⟩
    have hs' : ∀ j,((5*q j:ℤ):ℝ)=(10:ℝ)*v a j := by
      intro j
      push_cast
      rw [hq j,hd2]
      norm_num
      ring
    exact stripe_grid_of_scaled_real g l (v a) (hs a) 10 _ hs'
  · have h3 (a : Fin 3) : ∃ i : Fin 2,(c a i).natAbs=3 := by
      by_contra! HH
      apply hhalf
      refine ⟨a,fun i=>?_⟩
      rcases hcontents a i with h|h
      · exact h
      · exact False.elim (HH i h)
    have h2 (a : Fin 3) : ∃ i : Fin 2,(c a i).natAbs=2 := by
      rcases htwo a with H|H
      · exact ⟨0,H⟩
      · exact ⟨1,H⟩
    choose i3 hi3 using h3
    choose i2 hi2 using h2
    have hne (a : Fin 3) : i3 a≠i2 a := by
      intro hh
      have H := hi3 a
      rw [hh,hi2 a] at H
      omega
    let P : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j=>A 0 (if i=0 then i3 0 else i2 0) j
    have hP : P.det.natAbs=1 := (ordered_two_panel_det_abs (A 0) (i3 0) (i2 0) (hne 0)).trans (hunit 0)
    let T := P⁻¹
    have hPu : IsUnit P.det := Int.isUnit_iff_natAbs_eq.mpr hP
    have hPT : P*T=1 := mul_nonsing_inv P hPu
    have hTP : T*P=1 := nonsing_inv_mul P hPu
    have hT : T.det.natAbs=1 := Int.isUnit_iff_natAbs_eq.mp (isUnit_det_of_left_inverse hPT)
    let G := transformed g T
    let w : Fin 3→Fin 2→ℝ := fun a=>P.map (Int.castRingHom ℝ)*ᵥv a
    have hGcap := transformed_panel_bound g T hT hD
    have hGfac (i : I) : ∃ e : ℤ,2≤e.natAbs ∧ ∃ u : Fin 2→ℤ,∀ j,G i j=e*u j := by
      obtain ⟨e,he,u,hu⟩ := nonprimitive_row_factor _ (hRows i).1 (hRows i).2
      exact ⟨e,he,u ᵥ* T,transform_row_factor g T i e u hu⟩
    have hGNZ (i : I) : G i≠0 := by
      intro HH
      apply (hRows i).1
      have H' : G i ᵥ* P=g i := by
        unfold G transformed
        rw [vecMul_vecMul,hTP,vecMul_one]
      rw [HH,zero_vecMul] at H'
      exact H'.symm
    have haxis (z j : Fin 2) :
        G (f 0 (if z=0 then i3 0 else i2 0)) j =
          c 0 (if z=0 then i3 0 else i2 0)*(1:Matrix (Fin 2) (Fin 2) ℤ) z j := by
      have HH := transform_row_factor g T (f 0 (if z=0 then i3 0 else i2 0))
        (c 0 (if z=0 then i3 0 else i2 0)) (A 0 (if z=0 then i3 0 else i2 0))
        (hfact 0 (if z=0 then i3 0 else i2 0)) j
      have H' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ=>M z j) hPT
      change (A 0 (if z=0 then i3 0 else i2 0) ᵥ* T) j=
        (1:Matrix (Fin 2) (Fin 2) ℤ) z j at H'
      change G _ j=_ at HH
      rw [HH,H']
    have hA0 : G (f 0 (i3 0)) 0=c 0 (i3 0) := by simpa using haxis 0 0
    have hA1 : G (f 0 (i3 0)) 1=0 := by simpa using haxis 0 1
    have hB0 : G (f 0 (i2 0)) 0=0 := by simpa using haxis 1 0
    have hB1 : G (f 0 (i2 0)) 1=c 0 (i2 0) := by simpa using haxis 1 1
    have hStructure := six_transformed_row_structure G hGfac hGNZ hGcap
      (f 0 (i3 0)) (f 0 (i2 0)) _ _ (hi3 0) (hi2 0) hA0 hA1 hB0 hB1
    have hw (a : Fin 3) : RealStripe G l (w a) :=
      transformed_real_stripe g l P T hTP (v a) (hs a)
    have hR : T.map (Int.castRingHom ℝ)*P.map (Int.castRingHom ℝ)=1 := by
      rw [←Matrix.map_mul,hTP]
      simp
    have heval (i : I) (a : Fin 3) :
        rowFunctional G i (w a)=rowFunctional g i (v a) := by
      change (fun j=>(transformed g T i j:ℝ))⬝ᵥ(P.map (Int.castRingHom ℝ)*ᵥv a)=_
      have H' : (fun j=>(g i j:ℝ))ᵥ*T.map (Int.castRingHom ℝ)=
          fun j=>(transformed g T i j:ℝ) := by
        funext j
        simp [transformed,vecMul,dotProduct,Matrix.map_apply]
      rw [←H',←dotProduct_mulVec,mulVec_mulVec,hR,one_mulVec]
      rfl
    have hThird (a : Fin 3) : ∃ z : ℤ,w a 0=(z:ℝ)/3 := by
      let i := f a (i3 a)
      have H := hStructure.2 i (c a (i3 a)) (A a (i3 a) ᵥ* T) (hi3 a)
        (transform_row_factor g T i _ _ (hfact a (i3 a)))
      have e : rowFunctional G i (w a)=(b a (i3 a):ℝ) := (heval i a).trans (hsol a (i3 a))
      change (∑ j,(G i j:ℝ)*w a j)=(b a (i3 a):ℝ) at e
      rw [Fin.sum_univ_two,H.1,Int.cast_zero,zero_mul,add_zero] at e
      rcases H.2 with H'|H'
      · rw [H'] at e
        exact ⟨b a (i3 a),by push_cast at e; linarith⟩
      · rw [H'] at e
        exact ⟨-b a (i3 a),by push_cast at e ⊢; linarith⟩
    let F : (Fin 2→ℝ)→ₗ[ℝ](Fin 2→ℝ) := (P.map (Int.castRingHom ℝ)).mulVecLin
    have hF : Function.Injective F.toAffineMap := by
      intro p q hpq
      change P.map (Int.castRingHom ℝ)*ᵥp=P.map (Int.castRingHom ℝ)*ᵥq at hpq
      have H := congrArg (fun u=>T.map (Int.castRingHom ℝ)*ᵥu) hpq
      rwa [mulVec_mulVec,hR,one_mulVec,mulVec_mulVec,hR,one_mulVec] at H
    have hwA : AffineIndependent ℝ w := hv.map' F.toAffineMap hF
    have hDiff : ∃ a b : Fin 3,w a 0<w b 0 := by
      by_contra! H
      have hEq (a : Fin 3) : w a 0=w 0 0 := le_antisymm (H 0 a) (H a 0)
      have hd := augmented_det_of_affineIndependent w hwA
      apply hd
      rw [det_fin_three]
      simp [augmentedVertices,hEq]
    obtain ⟨a,b',hab⟩ := hDiff
    obtain ⟨za,hza⟩ := hThird a
    obtain ⟨zb,hzb⟩ := hThird b'
    have hzab : za<zb := by
      rw [hza,hzb] at hab
      have H : (za:ℝ)<zb := by linarith
      exact_mod_cast H
    obtain ⟨q,hq⟩ := thirds_interval_grid za zb hzab 10 (by decide)
    have hq' : (10:ℝ)*w a 0≤q ∧ (q:ℝ)≤10*w b' 0 := by
      rw [hza,hzb]
      constructor <;> nlinarith [hq.1,hq.2]
    obtain ⟨z,hz,_⟩ := even_scale_two_dim_slice_grid G l 10 (by decide) (by decide)
      hStructure.1 (w a) (w b') (hw a) (hw b') q hq'
    exact ⟨T*ᵥz,transformed_grid_lift g l T 10 z hz⟩
/-- The determinant-six exceptional solution of the actual retained
presentation belongs to the original closed stripe as well. Exact real
equivalence of the retained rows is the only deletion hypothesis used. -/
theorem six_retained_terminal_grid {I : Type*} [Fintype I]
    (g : I→Fin 2→ℤ) (l : I→ℤ) (S : Finset I)
    (hEq : ∀ v,RealStripe g l v↔∀ i∈S,RowWeak g l v i)
    (hRows : ∀ i∈S,g i≠0 ∧ ¬PrimitiveRow (g i))
    (hspan : ∀ v : Fin 2→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f:Fin 2→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6)
    (x : Fin 2→ℝ) (hx : StrictStripe g l x) :
    ∃ z : Fin 2→ℤ,StripeGrid g l (10:ℤ) z := by
  classical
  let gS : S→Fin 2→ℤ := fun i=>g i.1
  let lS : S→ℤ := fun i=>l i.1
  have heq : stripeSet gS lS=stripeSet g l := by
    ext z
    constructor
    · intro hz
      exact (hEq z).2 (fun i hi=>hz ⟨i,hi⟩)
    · intro hz i
      exact hz i.1
  have hc : IsCompact (stripeSet gS lS) := by
    rw [heq]
    exact stripeSet_compact_of_intrinsic_rows g l hspan
  have hxs : StrictStripe gS lS x :=
    ⟨fun i=>hx.1 i.1,fun i hi=>hx.2 i.1 hi⟩
  have hDs (f : Fin 2→S) :
      (Matrix.of (fun i j=>gS (f i) j):Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤6 :=
    hD (fun i=>(f i).1)
  obtain ⟨z,hz⟩ := six_terminal_even_grid gS lS (fun i=>hRows i.1 i.2) hc hDs x hxs
  let t : Fin 2→ℝ := fun j=>(z j:ℝ)/10
  have ht : RealStripe gS lS t := by
    intro i
    have H := hz i
    have hLo : (10:ℝ)*(lS i:ℝ)≤∑ j,(gS i j:ℝ)*(z j:ℝ) := by
      exact_mod_cast H.1
    have hHi : (∑ j,(gS i j:ℝ)*(z j:ℝ))≤(10:ℝ)*((lS i:ℝ)+1) := by
      exact_mod_cast H.2
    have hEval : (∑ j,(gS i j:ℝ)*t j)=(∑ j,(gS i j:ℝ)*(z j:ℝ))/10 := by
      simp only [t,Fin.sum_univ_two]
      ring
    change (lS i:ℝ)≤∑ j,(gS i j:ℝ)*t j ∧ (∑ j,(gS i j:ℝ)*t j)≤(lS i:ℝ)+1
    rw [hEval]
    constructor <;> linarith
  have ht' : RealStripe g l t := (hEq t).2 (fun i hi=>ht ⟨i,hi⟩)
  exact ⟨z,stripe_grid_of_scaled_real g l t ht' 10 z (by intro j; dsimp [t]; ring)⟩


open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor

/-- The exact available vertex heights two and six suffice in the
two-dimensional smallest determinant terminal rays, except for the
single separate even-scale geometric case. -/
theorem tiny_two_dim_ray_grid {I : Type*}
    (g : I→Fin 2→ℤ) (l : I→ℤ) (R : Fin 3→Fin 3→ℤ)
    (hR : ∀ i,StripeGrid g l (R i 0) (Fin.tail (R i)))
    (d : Fin 3→ℕ) (hd : ∀ i,R i 0=(d i:ℤ))
    (htwo : ∀ i,d i=2∨d i=6) (m : ℕ)
    (hM : 12≤m∨((∀ i,d i=2) ∧ 2≤m))
    (hdet : (Matrix.of (fun a i=>R i a):Matrix (Fin 3) (Fin 3) ℤ).det≠0) :
    ∃ q : Fin 2→ℤ,StripeGrid g l (m:ℤ) q := by
  classical
  by_cases hAll : ∀ i,d i=2
  · let w : Fin 3→ℕ := fun _=>1
    have hg : Nat.setGcd (Set.range w)=1 := by
      apply Nat.dvd_one.mp
      exact Nat.setGcd_dvd_of_mem ⟨0,rfl⟩
    have hHeight (i : Fin 3) : R i 0=(2:ℤ)*(w i:ℤ) := by rw [hd,hAll]; rfl
    have hSum : (∑ i,R i 0)=6 := by simp [hd,hAll]
    have hm2 : 2≤m := by rcases hM with H|H <;> omega
    exact even_height_simplex_grid g l R hR w (fun _=>by decide) hg hHeight
      hdet 1 (fun _=>by decide) m (by rw [hSum]; norm_num; exact_mod_cast hm2)
  · have hm12 : 12≤m := by
      rcases hM with H|H
      · exact H
      · exact False.elim (hAll H.1)
    by_cases hSome : ∃ i,d i=2
    · obtain ⟨i,hi⟩ := hSome
      let w : Fin 3→ℕ := fun i=>d i/2
      have hw (i : Fin 3) : w i=1∨w i=3 := by
        rcases htwo i with h|h <;> simp [w,h]
      have hg : Nat.setGcd (Set.range w)=1 := by
        apply Nat.dvd_one.mp
        exact Nat.setGcd_dvd_of_mem ⟨i,by simp [w,hi]⟩
      have hHeight (a : Fin 3) : R a 0=(2:ℤ)*(w a:ℤ) := by
        rcases htwo a with h|h <;> simp [w,hd,h]
      have hs : (∑ a,R a 0)≤18 := by
        have H : (∑ a : Fin 3,R a 0)≤∑ _a : Fin 3,(6:ℤ) :=
          Finset.sum_le_sum fun a _=>by rw [hd]; rcases htwo a with h|h <;> omega
        simpa using H
      exact even_height_simplex_grid g l R hR w (fun a=>by rcases hw a with h|h <;> omega)
        hg hHeight hdet 3 (fun a=>by rcases hw a with h|h <;> omega) m (by
          have H : (12:ℤ)≤m := by exact_mod_cast hm12
          have hs' : (∑ i : Fin (2+1),R i 0)≤18 := hs
          have H2 := Int.ediv_le_ediv (show (0:ℤ)<2 by decide) hs'
          norm_num at H2 ⊢
          omega)
    · have hAll6 (i : Fin 3) : d i=6 := by
        rcases htwo i with h|h
        · exact False.elim (hSome ⟨i,h⟩)
        · exact h
      let w : Fin 3→ℕ := fun _=>1
      have hg : Nat.setGcd (Set.range w)=1 := by
        apply Nat.dvd_one.mp
        exact Nat.setGcd_dvd_of_mem ⟨0,rfl⟩
      have hHeight (i : Fin 3) : R i 0=(6:ℤ)*(w i:ℤ) := by rw [hd,hAll6]; rfl
      have hSum : (∑ i,R i 0)=18 := by simp [hd,hAll6]
      have hCoins := normalized_integer_coin_conductor w (fun _=>by decide) hg 1
        (fun _=>by decide) 6 (by decide) (fun i=>R i 0) hHeight
      exact stripe_grid_simplex_height_bound_of_det g l R hR (6:ℤ) 0 m (by decide)
        (fun i=>by rw [hHeight]; decide) (fun i=>⟨w i,hHeight i⟩) hdet
        (by simpa using hCoins) (by rw [hSum]; norm_num; exact_mod_cast hm12)

#print axioms tiny_two_dim_ray_grid

#print axioms six_panel_factor
#print axioms six_transformed_row_structure
#print axioms six_terminal_even_grid
#print axioms six_retained_terminal_grid
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySixSliceAttachment
