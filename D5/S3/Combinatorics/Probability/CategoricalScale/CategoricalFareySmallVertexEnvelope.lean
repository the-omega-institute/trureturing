/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallVertexEnvelope
   mirror-E: none(waiver:nonprimitive-farey-vertex-envelope)
   anchors: []
   utility: none
   digest: Actual minimal retained nonprimitive stripe geometry and denominator envelope from divided active row panels. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
import Mathlib.Algebra.GCDMonoid.Finset
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallVertexEnvelope
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent

/-- A common integral multiple of the nonzero row contents scales every
right side to an integer. Cramer's rule on the divided system supplies
an integral projective vertex lift, with height the common multiple
times the divided determinant. -/
theorem divided_panel_vertex_denominator {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (c : Fin k→ℤ) (b : Fin k→ℤ)
    (v : Fin k→ℝ) (hA : A.det≠0) (_hc : ∀ i,c i≠0)
    (hsol : ∀ i,∑ j,((c i*A i j:ℤ):ℝ)*v j=(b i:ℝ))
    (L : ℕ) (hL : 0<L) (hdiv : ∀ i,c i∣(L:ℤ)) :
    ∃ d : ℕ,0<d ∧ d=A.det.natAbs*L ∧ ∃ q : Fin k→ℤ,
       ∀ j,(q j:ℝ)=(d:ℝ)*v j := by
  classical
  choose e he using hdiv
  let b' : Fin k→ℤ := fun i=>e i*b i
  let v' : Fin k→ℝ := fun j=>(L:ℝ)*v j
  have hs (i : Fin k) : ∑ j,(A i j:ℝ)*v' j=(b' i:ℝ) := by
    have h : (c i:ℝ)*(∑ j,(A i j:ℝ)*v j)=(b i:ℝ) := by
      rw [Finset.mul_sum]
      convert hsol i using 1
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    have heR : (L:ℝ)=(c i:ℝ)*(e i:ℝ) := by exact_mod_cast he i
    simp only [v',b',Int.cast_mul]
    rw [show (∑ j,(A i j:ℝ)*((L:ℝ)*v j))=(L:ℝ)*(∑ j,(A i j:ℝ)*v j) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
    rw [heR, mul_comm (c i:ℝ) (e i:ℝ),mul_assoc,h]
  obtain ⟨f,hf,hfA,q,hq⟩ := integer_cramer_denominator A b' v' hA hs
  refine ⟨f*L,by positivity,by rw [hfA],q,?_⟩
  intro j
  rw [hq j]
  simp only [v',Nat.cast_mul]
  ring

/-- The finite row-content lcm is a common multiplier of the original
signed row factors and divides their absolute product. -/
theorem row_content_lcm {k : ℕ} (c : Fin k→ℤ) (hc : ∀ i,c i≠0) :
    let L := Finset.univ.lcm (fun i=> (c i).natAbs)
    0<L ∧ (∀ i,c i∣(L:ℤ)) ∧ L∣∏ i,(c i).natAbs := by
  classical
  dsimp
  let L := Finset.univ.lcm (fun i=> (c i).natAbs)
  have hprod : L∣∏ i,(c i).natAbs :=
    Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi
  have hprod0 : 0<∏ i,(c i).natAbs := Finset.prod_pos fun i _=>Int.natAbs_pos.mpr (hc i)
  have hL : 0<L := Nat.pos_of_dvd_of_pos hprod hprod0
  refine ⟨hL,?_,hprod⟩
  intro i
  have H : (c i).natAbs∣L := Finset.dvd_lcm (Finset.mem_univ i)
  exact Int.natAbs_dvd_natAbs.mp (by simpa using H)

/-- A shared nontrivial content divisor on distinct rows removes that
factor from the necessary common denominator. -/
theorem row_content_lcm_shared_divisor {k : ℕ} (c : Fin k→ℤ)
    (hc : ∀ i,c i≠0) (a b : Fin k) (hab : a≠b)
    (g : ℕ) (hg : 2≤g) (ha : g∣(c a).natAbs) (hb : g∣(c b).natAbs) :
    2*(Finset.univ.lcm (fun i=> (c i).natAbs))≤∏ i,(c i).natAbs := by
  classical
  let u : Fin k→ℕ := fun i=>(c i).natAbs
  let P := ∏ i,u i
  let L := Finset.univ.lcm u
  have hP : 0<P := Finset.prod_pos fun i _=>Int.natAbs_pos.mpr (hc i)
  have hgP : g∣P := ha.trans (Finset.dvd_prod_of_mem u (Finset.mem_univ a))
  have hdvd : L∣P/g := by
    apply Finset.lcm_dvd
    intro i hi
    rw [Nat.dvd_div_iff_mul_dvd hgP]
    have H (j : Fin k) (hij : i≠j) (hj : g∣u j) : g*u i∣P := by
      have hi' : i∈Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩
      have h := Nat.mul_dvd_mul (Finset.dvd_prod_of_mem u hi') hj
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)] at h
      simpa [mul_comm] using h
    by_cases h : i=a
    · exact H b (h ▸ hab) hb
    · exact H a h ha
  have hdivP : 0<P/g := by
    have H := Nat.div_mul_cancel hgP
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at H
    exact (ne_of_gt hP) H.symm
  have hLe : L≤P/g := Nat.le_of_dvd hdivP hdvd
  have H := Nat.mul_le_mul_right g hLe
  rw [Nat.div_mul_cancel hgP] at H
  have H' := Nat.mul_le_mul_left L hg
  have H'' : 2*L≤L*g := by simpa [mul_comm] using H'
  exact H''.trans H

private theorem triple_shared_gcd_check : ∀ a b c : Fin 8,
    2≤a.val → 2≤b.val → 2≤c.val → a.val*b.val*c.val<30 →
    2≤Nat.gcd a.val b.val ∨ 2≤Nat.gcd a.val c.val ∨ 2≤Nat.gcd b.val c.val := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Three integer row contents at least two with product below thirty
cannot be pairwise coprime. -/
theorem triple_shared_content (a b c : ℕ)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (h : a*b*c<30) :
    2≤Nat.gcd a b ∨ 2≤Nat.gcd a c ∨ 2≤Nat.gcd b c := by
  have H₁ : 4≤b*c := by nlinarith
  have H₂ : 4≤a*c := by nlinarith
  have H₃ : 4≤a*b := by nlinarith
  have Ha := Nat.mul_le_mul_left a H₁
  have Hb := Nat.mul_le_mul_left b H₂
  have Hc := Nat.mul_le_mul_left c H₃
  have hA : a<8 := by nlinarith
  have hB : b<8 := by nlinarith
  have hC : c<8 := by nlinarith
  exact triple_shared_gcd_check ⟨a,hA⟩ ⟨b,hB⟩ ⟨c,hC⟩ ha hb hc h

/-- Under the determinant product cap below thirty and at least three
nonprimitive rows, the common denominator loses a factor of at least two. -/
theorem small_panel_lcm_half {k : ℕ} (c : Fin k→ℤ) (hk : 3≤k)
    (hc : ∀ i,2≤(c i).natAbs) (hP : (∏ i,(c i).natAbs)<30) :
    2*(Finset.univ.lcm (fun i=> (c i).natAbs))≤∏ i,(c i).natAbs := by
  classical
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let d : Fin k := ⟨2,by omega⟩
  have hab : a≠b := by simp [a,b]
  have had : a≠d := by simp [a,d]
  have hbd : b≠d := by simp [b,d]
  let u : Fin k→ℕ := fun i=>(c i).natAbs
  have hSub : ({a,b,d}:Finset (Fin k))⊆Finset.univ := Finset.subset_univ _
  have H := Finset.prod_le_prod_of_subset_of_one_le (f:=u) hSub
      (fun i _ _=>show 1≤u i by exact (by decide : 1≤2).trans (hc i))
  have h3 : u a*u b*u d≤∏ i,u i := by
    simpa [Finset.prod_insert,hab,had,hbd,mul_assoc] using H
  have hlt : u a*u b*u d<30 := h3.trans_lt hP
  have hNZ (i : Fin k) : c i≠0 := by
    intro h
    have := hc i
    simp [h] at this
  rcases triple_shared_content (u a) (u b) (u d) (hc a) (hc b) (hc d) hlt with h|h|h
  · exact row_content_lcm_shared_divisor c hNZ a b hab _ h (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact row_content_lcm_shared_divisor c hNZ a d had _ h (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact row_content_lcm_shared_divisor c hNZ b d hbd _ h (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- The actual integer active row panel, divided by its nonprimitive
contents, provides a vertex denominator bounded by the full minor cap,
and by half the cap in the small dimension-at-least-three regime. -/
theorem nonprimitive_panel_vertex_envelope {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (c : Fin k→ℤ) (b : Fin k→ℤ)
    (v : Fin k→ℝ) (hA : A.det≠0) (hc : ∀ i,2≤(c i).natAbs)
    (hsol : ∀ i,∑ j,((c i*A i j:ℤ):ℝ)*v j=(b i:ℝ))
    (B : ℕ) (hB : (Matrix.of (fun i j=>c i*A i j)).det.natAbs≤B) :
    ∃ d : ℕ,0<d ∧ d≤B ∧ (3≤k→B<30→2*d≤B) ∧
      ∃ q : Fin k→ℤ,∀ j,(q j:ℝ)=(d:ℝ)*v j := by
  classical
  have hc0 (i : Fin k) : c i≠0 := by
    intro h
    have := hc i
    simp [h] at this
  let L := Finset.univ.lcm (fun i=> (c i).natAbs)
  have hL := row_content_lcm c hc0
  change 0<L ∧ (∀ i,c i∣(L:ℤ)) ∧ L∣∏ i,(c i).natAbs at hL
  obtain ⟨d,hd,heq,q,hq⟩ := divided_panel_vertex_denominator A c b v hA hc0 hsol L hL.1 hL.2.1
  have hprod : 0<∏ i,(c i).natAbs := Finset.prod_pos fun i _=>Int.natAbs_pos.mpr (hc0 i)
  have hLle : L≤∏ i,(c i).natAbs := Nat.le_of_dvd hprod hL.2.2
  have habs : (∏ i,c i).natAbs=∏ i,(c i).natAbs := map_prod Int.natAbsHom _ _
  rw [det_mul_column,Int.natAbs_mul,habs] at hB
  have hD : d≤B := by
    rw [heq]
    exact (Nat.mul_le_mul_left _ hLle).trans (by simpa [mul_comm] using hB)
  refine ⟨d,hd,hD,?_,q,hq⟩
  intro hk hsmall
  have hf : 0<A.det.natAbs := Int.natAbs_pos.mpr hA
  have hpB : (∏ i,(c i).natAbs)≤B :=
    (Nat.le_mul_of_pos_right _ hf).trans hB
  have H := small_panel_lcm_half c hk hc (hpB.trans_lt hsmall)
  rw [heq]
  have H' := Nat.mul_le_mul_left A.det.natAbs H
  nlinarith

private theorem small_two_content_arithmetic (a b f B : ℕ)
    (ha : 2≤a) (hb : 2≤b) (hf : 0<f) (hB : B≤8) (hP : a*b*f≤B) :
    f*Nat.lcm a b≤6 ∧
    (B≤5→f*Nat.lcm a b=2) ∧
    (B≤7→f*Nat.lcm a b=2∨f*Nat.lcm a b=6) := by
  have h1 : a*b≤B := (Nat.le_mul_of_pos_right _ hf).trans hP
  have h2 : 2*a≤a*b := by nlinarith
  have h3 : 2*b≤a*b := by nlinarith
  have h4 : 4≤a*b := by nlinarith
  have h5 : 4*f≤a*b*f := Nat.mul_le_mul_right f h4
  have haa : a≤4 := by omega
  have hbb : b≤4 := by omega
  have hff : f≤2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases f <;>
    norm_num [Nat.lcm] at hP ⊢ <;> omega

/-- In dimension two at cap at most eight, divided active rows give
height at most six. At cap at most seven the height can be chosen two
or six, and at most five it is exactly two. -/
theorem small_two_panel_vertex_envelope
    (A : Matrix (Fin 2) (Fin 2) ℤ) (c b : Fin 2→ℤ)
    (v : Fin 2→ℝ) (hA : A.det≠0) (hc : ∀ i,2≤(c i).natAbs)
    (hsol : ∀ i,∑ j,((c i*A i j:ℤ):ℝ)*v j=(b i:ℝ))
    (B : ℕ) (hB : (Matrix.of (fun i j=>c i*A i j)).det.natAbs≤B)
    (hSmall : B≤8) :
    ∃ d : ℕ,0<d ∧ d≤6 ∧ (B≤5→d=2) ∧ (B≤7→d=2∨d=6) ∧
      ∃ q : Fin 2→ℤ,∀ j,(q j:ℝ)=(d:ℝ)*v j := by
  classical
  have hc0 (i : Fin 2) : c i≠0 := by
    intro h
    have := hc i
    simp [h] at this
  let L := Finset.univ.lcm (fun i=> (c i).natAbs)
  have hL := row_content_lcm c hc0
  change 0<L ∧ (∀ i,c i∣(L:ℤ)) ∧ L∣∏ i,(c i).natAbs at hL
  obtain ⟨d,hd,heq,q,hq⟩ := divided_panel_vertex_denominator A c b v hA hc0 hsol L hL.1 hL.2.1
  have hLeq : L=Nat.lcm (c 0).natAbs (c 1).natAbs := by
    unfold L
    rw [Finset.univ_fin2,Finset.lcm_insert,Finset.lcm_singleton]
    simp
    exact lcm_eq_nat_lcm _ _
  have habs : (∏ i,c i).natAbs=∏ i,(c i).natAbs := map_prod Int.natAbsHom _ _
  rw [det_mul_column,Int.natAbs_mul,habs,Fin.prod_univ_two] at hB
  have H := small_two_content_arithmetic (c 0).natAbs (c 1).natAbs A.det.natAbs B
    (hc 0) (hc 1) (Int.natAbs_pos.mpr hA) hSmall hB
  refine ⟨d,hd,?_,?_,?_,q,hq⟩
  · simpa [heq,hLeq] using H.1
  · simpa [heq,hLeq] using H.2.1
  · simpa [heq,hLeq] using H.2.2

open Set
open D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry

/-- Keep the actual minimal presentation, not only its dimension bound:
if there is no primitive relative facet then all retained nonzero rows
can be factored by contents of absolute value at least two. -/
theorem primitive_facet_or_retained_nonprimitive {I : Type*} [Fintype I]
    {k : ℕ} (g : I→Fin (k+1)→ℤ) (l : I→ℤ)
    (x : Fin (k+1)→ℝ) (hx : StrictStripe g l x) :
    (∃ pivot : I, PrimitiveRow (g pivot) ∧ ∃ b : ℤ, ∃ v : Fin (k+1)→ℝ,
      rowFunctional g pivot v=(b:ℝ) ∧ ∃ O : Set (Fin (k+1)→ℝ),
      IsOpen O ∧ v∈O ∧ ∀ z∈O,rowFunctional g pivot z=(b:ℝ)→RealStripe g l z)
    ∨ (∃ S : Finset I, (∀ v, RealStripe g l v↔∀ i∈S,RowWeak g l v i) ∧
      ∀ i∈S,g i≠0 ∧ ¬PrimitiveRow (g i)) := by
  classical
  obtain ⟨S,hEq,hmin⟩ := minimal_stripe_rows g l
  have hNZ : ∀ i∈S,g i≠0 := by
    intro i hi
    obtain ⟨y,_,hy⟩ := hmin i hi
    exact nonredundant_row_nonzero g l x hx.1 i y hy
  by_cases H : ∃ i∈S, PrimitiveRow (g i)
  · obtain ⟨i,hi,hprim⟩ := H
    obtain ⟨y,hy,hbad⟩ := hmin i hi
    obtain ⟨b,_,v,hv,O,hO,hvO,hr⟩ :=
      nonredundant_row_relative_facet g l S hEq hNZ x hx i hi y hy hbad
    exact Or.inl ⟨i,hprim,b,v,hv,O,hO,hvO,hr⟩
  · exact Or.inr ⟨S,hEq,fun i hi=>⟨hNZ i hi,fun h=>H ⟨i,hi,h⟩⟩⟩

/-- Actual retained nonprimitive geometry supplies an affine independent
lifted simplex with the improved denominator envelope. No assumption is
made on the discarded redundant rows. -/
theorem retained_nonprimitive_vertex_envelope {I : Type*} [Fintype I]
    {k : ℕ} (g : I→Fin (k+1)→ℤ) (l : I→ℤ) (S : Finset I)
    (hEq : ∀ v,RealStripe g l v↔∀ i∈S,RowWeak g l v i)
    (hRows : ∀ i∈S,g i≠0 ∧ ¬PrimitiveRow (g i))
    (B : ℕ) (hspan : ∀ v : Fin (k+1)→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin (k+1)→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det.natAbs≤B)
    (x : Fin (k+1)→ℝ) (hx : StrictStripe g l x) :
    2^(k+1)≤B ∧ ∃ v : Fin (k+2)→Fin (k+1)→ℝ, AffineIndependent ℝ v ∧
      ∃ d : Fin (k+2)→ℕ, ∃ q : Fin (k+2)→Fin (k+1)→ℤ,
      (∀ a,0<d a ∧ d a≤B ∧ (3≤k+1→B<30→2*d a≤B) ∧
        (k+1=2→B≤8→d a≤6) ∧ (k+1=2→B≤5→d a=2) ∧
        (k+1=2→B≤7→d a=2∨d a=6) ∧
        (∀ j,(q a j:ℝ)=(d a:ℝ)*v a j) ∧ StripeGrid g l (d a:ℤ) (q a)) := by
  classical
  let gS : S→Fin (k+1)→ℤ := fun i=>g i.1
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
  have hxs : StrictStripe gS lS x := by
    exact ⟨fun i=>hx.1 i.1,fun i hi=>hx.2 i.1 hi⟩
  obtain ⟨v,hv,hs,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex gS lS hc x hxs
  have H (a : Fin (k+2)) :
      2^(k+1)≤B ∧ ∃ d : ℕ,0<d ∧ d≤B ∧ (3≤k+1→B<30→2*d≤B) ∧
      (k+1=2→B≤8→d≤6) ∧ (k+1=2→B≤5→d=2) ∧ (k+1=2→B≤7→d=2∨d=6) ∧
      ∃ q : Fin (k+1)→ℤ,(∀ j,(q j:ℝ)=(d:ℝ)*v a j) ∧ StripeGrid g l (d:ℤ) q := by
    have hFactors (i : Fin (k+1)) :
        ∃ c : ℤ,2≤c.natAbs ∧ ∃ u : Fin (k+1)→ℤ,∀ j,g (f a i).1 j=c*u j :=
      nonprimitive_row_factor _ (hRows _ (f a i).2).1 (hRows _ (f a i).2).2
    choose c hc u hu using hFactors
    let A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of u
    have hAeq : (Matrix.of (fun i j=>g (f a i).1 j):Matrix (Fin (k+1)) (Fin (k+1)) ℤ)=
        Matrix.of (fun i j=>c i*A i j) := by
      ext i j
      exact hu i j
    have hA : A.det≠0 := by
      intro hz
      apply hdet a
      change (Matrix.of (fun i j=>g (f a i).1 j):Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det=0
      rw [hAeq,det_mul_column,hz,mul_zero]
    have hcsol (i : Fin (k+1)) : ∑ j,((c i*A i j:ℤ):ℝ)*v a j=(b a i:ℝ) := by
      simpa only [A,Matrix.of_apply,←hu i] using hsol a i
    have hCap : (Matrix.of (fun i j=>c i*A i j)).det.natAbs≤B := by
      rw [←hAeq]
      exact hD (fun i=>(f a i).1)
    have hpow : 2^(k+1)≤B := terminal_nonprimitive_dimension_bound A c B hc hA hCap
    refine ⟨hpow,?_⟩
    have hv' : RealStripe g l (v a) := by
      apply (hEq _).2
      intro i hi
      exact hs a ⟨i,hi⟩
    by_cases hk : k=1
    · subst k
      by_cases hb : B≤8
      · obtain ⟨d,hd,h6,h2,h26,q,hq⟩ := small_two_panel_vertex_envelope A c (b a) (v a)
          hA hc hcsol B hCap hb
        have hdB : d≤B := by
          by_cases h : B≤5
          · have := h2 h
            norm_num at hpow
            omega
          · omega
        exact ⟨d,hd,hdB,by omega,fun _ _=>h6,fun _=>h2,fun _=>h26,q,hq,
          stripe_grid_of_scaled_real g l (v a) hv' d q hq⟩
      · obtain ⟨d,hd,hdb,hhalf,q,hq⟩ :=
          nonprimitive_panel_vertex_envelope A c (b a) (v a) hA hc hcsol B hCap
        exact ⟨d,hd,hdb,hhalf,by omega,by omega,by omega,q,hq,
          stripe_grid_of_scaled_real g l (v a) hv' d q hq⟩
    · obtain ⟨d,hd,hdb,hhalf,q,hq⟩ :=
        nonprimitive_panel_vertex_envelope A c (b a) (v a) hA hc hcsol B hCap
      exact ⟨d,hd,hdb,hhalf,by omega,by omega,by omega,q,hq,
        stripe_grid_of_scaled_real g l (v a) hv' d q hq⟩
  have hpow : 2^(k+1)≤B := (H 0).1
  have H' := fun a=>(H a).2
  choose d hd hdb hhalf h6 h2 h26 q hq hgrid using H'
  exact ⟨hpow,v,hv,d,q,fun a=>⟨hd a,hdb a,hhalf a,h6 a,h2 a,h26 a,hq a,hgrid a⟩⟩

#print axioms triple_shared_content
#print axioms retained_nonprimitive_vertex_envelope
#print axioms primitive_facet_or_retained_nonprimitive
#print axioms small_two_panel_vertex_envelope
#print axioms nonprimitive_panel_vertex_envelope
#print axioms small_panel_lcm_half
#print axioms row_content_lcm_shared_divisor
#print axioms divided_panel_vertex_denominator
#print axioms row_content_lcm
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallVertexEnvelope
