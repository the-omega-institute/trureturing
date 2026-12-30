/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyOneDim
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyOneDim
   mirror-E: none(waiver:exact-one-dimensional-farey-stripe)
   anchors: []
   utility: none
   digest: Exact arbitrary determinant Farey pair grid in a literal one-dimensional stripe. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFareyOneDim
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
variable {I : Type*}

/-- Exact real value of an integral numerator and natural denominator. -/
def rationalFraction (a : ℤ) (q : ℕ) : ℝ := (a:ℝ)/(q:ℝ)

/-- A finite Stern-Brocot descent around an irrational point reaches
a unimodular bracket with denominator sum above the desired cap.
Only denominator growth is used; no enumeration of Farey fractions. -/
private theorem terminal_bracket (B n : ℕ) (x : ℝ) (hx : Irrational x) :
    ∀ (a c : ℤ) (q e : ℕ),0<q→0<e→q≤B→e≤B→
      c*(q:ℤ)-a*(e:ℤ)=1→ rationalFraction a q<x→x< rationalFraction c e→B<q+e+n→
      ∃ (A C : ℤ) (Q E : ℕ),0<Q ∧ 0<E ∧ Q≤B ∧ E≤B ∧
        C*(Q:ℤ)-A*(E:ℤ)=1 ∧ B<Q+E ∧ rationalFraction A Q<x ∧ x< rationalFraction C E := by
  induction n with
  | zero =>
    intro a c q e hq he hqB heB hdet ha hc h
    exact ⟨a,c,q,e,hq,he,hqB,heB,hdet,by omega,ha,hc⟩
  | succ n ih =>
    intro a c q e hq he hqB heB hdet ha hc h
    by_cases H : B<q+e
    · exact ⟨a,c,q,e,hq,he,hqB,heB,hdet,H,ha,hc⟩
    · have hsum : q+e≤B := by omega
      have hn : x≠rationalFraction (a+c) (q+e) := by
        unfold rationalFraction
        simpa using hx.ne_rational (a+c) (q+e:ℕ)
      rcases lt_or_gt_of_ne hn with HL|HR
      · have hdet' : (a+c)*(q:ℤ)-a*((q+e:ℕ):ℤ)=1 := by
          push_cast; linear_combination hdet
        exact ih a (a+c) q (q+e) hq (by omega) hqB hsum hdet' ha HL (by omega)
      · have hdet' : c*((q+e:ℕ):ℤ)-(a+c)*(e:ℤ)=1 := by
          push_cast; linear_combination hdet
        exact ih (a+c) c (q+e) e (by omega) he hsum heB hdet' HR hc (by omega)

/-- A rational strictly inside a determinant-one bracket has denominator
at least the sum of its endpoint denominators, whether or not reduced. -/
theorem unimodular_bracket_interior_denominator
    (a c p : ℤ) (q e d : ℕ) (hq : 0<q) (he : 0<e) (hd : 0<d)
    (hdet : c*(q:ℤ)-a*(e:ℤ)=1)
    (hlo : rationalFraction a q< rationalFraction p d) (hhi : rationalFraction p d< rationalFraction c e) :
    q+e≤d := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have heR : (0:ℝ)<e := by exact_mod_cast he
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have L := (div_lt_div_iff₀ hqR hdR).mp hlo
  have U := (div_lt_div_iff₀ hdR heR).mp hhi
  have l : a*(d:ℤ)<p*(q:ℤ) := by exact_mod_cast L
  have u : p*(e:ℤ)<c*(d:ℤ) := by exact_mod_cast U
  let i : ℤ := c*(d:ℤ)-p*(e:ℤ)
  let j : ℤ := p*(q:ℤ)-a*(d:ℤ)
  have hi : (1:ℤ) ≤ i := by dsimp [i]; omega
  have hj : (1:ℤ) ≤ j := by dsimp [j]; omega
  have hsum : (q:ℤ)*i+(e:ℤ)*j=(d:ℤ) := by
    dsimp [i,j]
    linear_combination (d:ℤ)*hdet
  have hL := mul_le_mul_of_nonneg_left hi (show (0:ℤ)≤q by positivity)
  have hU := mul_le_mul_of_nonneg_left hj (show (0:ℤ)≤e by positivity)
  have H : (q:ℤ)+(e:ℤ)≤d := by nlinarith
  exact_mod_cast H

/-- Any pair of distinct rationals with positive bounded denominators
contains a genuine determinant-one terminal bracket with bounded endpoint
denominators. This is an all-order Farey interval refinement theorem. -/
theorem bounded_rational_interval_unimodular
    (B : ℕ) (a c : ℤ) (q e : ℕ) (hq : 0<q) (he : 0<e)
    (hqB : q≤B) (heB : e≤B) (h : rationalFraction a q< rationalFraction c e) :
    ∃ (A C : ℤ) (Q E : ℕ),0<Q ∧ 0<E ∧ Q≤B ∧ E≤B ∧
      C*(Q:ℤ)-A*(E:ℤ)=1 ∧ rationalFraction a q≤ rationalFraction A Q ∧ rationalFraction C E≤ rationalFraction c e := by
  obtain ⟨x,hx,hL,hU⟩ := exists_irrational_btwn h
  let N : ℤ := ⌊x⌋
  have hN : (N:ℝ)≤x := Int.floor_le x
  have hN' : x<(N:ℝ)+1 := Int.lt_floor_add_one x
  have hNa : rationalFraction N 1<x := by
    have H : x≠(N:ℝ) := hx.ne_int N
    simpa [rationalFraction] using lt_of_le_of_ne hN (Ne.symm H)
  have hNc : x< rationalFraction (N+1) 1 := by simpa [rationalFraction] using hN'
  have hB : 1≤B := by omega
  obtain ⟨A,C,Q,E,hQ,hE,hQB,hEB,hdet,hterminal,hAX,hXC⟩ :=
    terminal_bracket B B x hx N (N+1) 1 1 (by decide) (by decide) hB hB
      (by push_cast; ring) hNa hNc (by omega)
  have hA : rationalFraction a q≤ rationalFraction A Q := by
    by_contra! H
    have HH := unimodular_bracket_interior_denominator A C a Q E q hQ hE hq hdet H (hL.trans hXC)
    omega
  have hC : rationalFraction C E≤ rationalFraction c e := by
    by_contra! H
    have HH := unimodular_bracket_interior_denominator A C c Q E e hQ hE he hdet (hAX.trans hU) H
    omega
  exact ⟨A,C,Q,E,hQ,hE,hQB,hEB,hdet,hA,hC⟩

/-- Positive Farey pair scales hit every closed interval with distinct
rational endpoints of positive denominator bounded by B, at any B. -/
theorem farey_pair_interval_grid (B m : ℕ) (hm : 0<m) (hf : FareyPairScale B m)
    (a c : ℤ) (q e : ℕ) (hq : 0<q) (he : 0<e)
    (hqB : q≤B) (heB : e≤B) (h : rationalFraction a q< rationalFraction c e) :
    ∃ z : ℤ,(m:ℝ)*rationalFraction a q≤z ∧ (z:ℝ)≤(m:ℝ)*rationalFraction c e := by
  obtain ⟨A,C,Q,E,hQ,hE,hQB,hEB,hdet,hA,hC⟩ := bounded_rational_interval_unimodular B a c q e hq he hqB heB h
  have hbez : IsCoprime (Q:ℤ) (E:ℤ) := ⟨C,-A,by linear_combination hdet⟩
  have hg : Q.Coprime E := by
    rw [Nat.coprime_iff_gcd_eq_one,← Int.gcd_natCast_natCast,← Int.isCoprime_iff_gcd_eq_one]
    exact hbez
  obtain ⟨u,v,huv⟩ := hf Q E hQ hQB hE hEB hg
  let z : ℤ := A*(u:ℤ)+C*(v:ℤ)
  have hmZ : (Q:ℤ)*(u:ℤ)+(E:ℤ)*(v:ℤ)=m := by exact_mod_cast huv
  have hL : (Q:ℤ)*z-(m:ℤ)*A=(v:ℤ) := by
    dsimp [z]
    rw [← hmZ]
    linear_combination (v:ℤ)*hdet
  have hU : (m:ℤ)*C-(E:ℤ)*z=(u:ℤ) := by
    dsimp [z]
    rw [← hmZ]
    linear_combination (u:ℤ)*hdet
  have hQR : (0:ℝ)<Q := by exact_mod_cast hQ
  have hER : (0:ℝ)<E := by exact_mod_cast hE
  have hmR : (0:ℝ)≤m := by positivity
  have HL : (m:ℝ)*rationalFraction A Q≤z := by
    unfold rationalFraction
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hQR).2
    have H : (m:ℤ)*A≤(Q:ℤ)*z := by omega
    exact_mod_cast (show (m:ℤ)*A≤z*(Q:ℤ) by simpa [mul_comm] using H)
  have HU : (z:ℝ)≤(m:ℝ)*rationalFraction C E := by
    unfold rationalFraction
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hER).2
    have H : (E:ℤ)*z≤(m:ℤ)*C := by omega
    exact_mod_cast (show z*(E:ℤ)≤(m:ℤ)*C by simpa [mul_comm] using H)
  exact ⟨z,(mul_le_mul_of_nonneg_left hA hmR).trans HL,HU.trans (mul_le_mul_of_nonneg_left hC hmR)⟩

/-- Direct one-dimensional transport by signs of the literal rows. -/
private theorem literal_one_dim_grid_between {I : Type*}
    (g : I→Fin 1→ℤ) (l : I→ℤ) (x y : Fin 1→ℝ)
    (hx : RealStripe g l x) (hy : RealStripe g l y)
    (m : ℕ) (z : ℤ) (hz : (m:ℝ)*x 0≤z ∧ (z:ℝ)≤(m:ℝ)*y 0) :
    StripeGrid g l (m:ℤ) (fun _=>z) := by
  intro i
  have Hx := hx i
  have Hy := hy i
  simp [Fin.sum_univ_one] at Hx Hy
  have hmR : (0:ℝ)≤m := by positivity
  have hxL := mul_le_mul_of_nonneg_left Hx.1 hmR
  have hxU := mul_le_mul_of_nonneg_left Hx.2 hmR
  have hyL := mul_le_mul_of_nonneg_left Hy.1 hmR
  have hyU := mul_le_mul_of_nonneg_left Hy.2 hmR
  have H : (m:ℝ)*(l i:ℝ)≤(g i 0:ℝ)*z ∧ (g i 0:ℝ)*z≤(m:ℝ)*((l i:ℝ)+1) := by
    by_cases h : (0:ℝ)≤g i 0
    · have H₁ := mul_le_mul_of_nonneg_left hz.1 h
      have H₂ := mul_le_mul_of_nonneg_left hz.2 h
      exact ⟨by nlinarith,by nlinarith⟩
    · have h' : (g i 0:ℝ)≤0 := by linarith
      have H₁ := mul_le_mul_of_nonpos_left hz.1 h'
      have H₂ := mul_le_mul_of_nonpos_left hz.2 h'
      exact ⟨by nlinarith,by nlinarith⟩
  change (m:ℤ)*l i≤g i ⬝ᵥ (fun _=>z) ∧ g i ⬝ᵥ (fun _=>z)≤(m:ℤ)*(l i+1)
  simp [dotProduct,Fin.sum_univ_one]
  exact_mod_cast H

/-- Actual arbitrary determinant one-dimensional stripe sufficiency, not
an assumed interval theorem: the literal active vertex simplex supplies
two distinct rational vertices with bounded denominators. -/
theorem farey_one_dim_stripe [Fintype I] (g : I→Fin 1→ℤ) (l : I→ℤ)
    (B m : ℕ) (hm : 0<m)
    (hspan : ∀ v : Fin 1→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin 1→I,(Matrix.of (fun i j=>g (f i) j) : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs≤B)
    (x : Fin 1→ℝ) (hx : StrictStripe g l x) (hf : FareyPairScale B m) :
    ∃ q : Fin 1→ℤ,StripeGrid g l (m:ℤ) q := by
  obtain ⟨v,hv,hstripe,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) x hx
  have hne : v 0 0≠v 1 0 := by
    intro H
    have hV : v 0=v 1 := by funext i; have hi : i=0 := Subsingleton.elim _ _; simpa [hi] using H
    exact (by decide : (0:Fin 2)≠1) (hv.injective hV)
  have H := fun a=>active_stripe_vertex_denominator g l B hD (v a) (hstripe a)
    (f a) (b a) (hdet a) (hsol a)
  choose d hd hDd q hq hGrid using H
  have heq (i : Fin 2) : rationalFraction (q i 0) (d i)=v i 0 := by
    unfold rationalFraction
    apply (div_eq_iff (show (d i:ℝ)≠0 by exact_mod_cast (hd i).ne')).2
    simpa [mul_comm] using hq i 0
  rcases lt_or_gt_of_ne hne with Hlt|Hgt
  · have H' : rationalFraction (q 0 0) (d 0)< rationalFraction (q 1 0) (d 1) := by rwa [heq,heq]
    obtain ⟨z,hz⟩ := farey_pair_interval_grid B m hm hf (q 0 0) (q 1 0) (d 0) (d 1)
      (hd 0) (hd 1) (hDd 0) (hDd 1) H'
    rw [heq,heq] at hz
    exact ⟨_,literal_one_dim_grid_between g l (v 0) (v 1) (hstripe 0) (hstripe 1) m z hz⟩
  · have H' : rationalFraction (q 1 0) (d 1)< rationalFraction (q 0 0) (d 0) := by rwa [heq,heq]
    obtain ⟨z,hz⟩ := farey_pair_interval_grid B m hm hf (q 1 0) (q 0 0) (d 1) (d 0)
      (hd 1) (hd 0) (hDd 1) (hDd 0) H'
    rw [heq,heq] at hz
    exact ⟨_,literal_one_dim_grid_between g l (v 1) (v 0) (hstripe 1) (hstripe 0) m z hz⟩

#print axioms bounded_rational_interval_unimodular
#print axioms farey_pair_interval_grid
#print axioms farey_one_dim_stripe
end D5.S3.Combinatorics.Probability.CategoricalFareyOneDim
