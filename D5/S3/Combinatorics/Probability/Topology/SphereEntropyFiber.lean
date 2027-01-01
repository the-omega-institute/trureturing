/- GID: D5/S3/Combinatorics/Probability/Topology/SphereEntropyFiber
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SphereEntropyFiber
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Connected alternating literal marginal fibres with positive, negative and one exceptional flag have a unique normalized entropy optimizer, whose every supported coordinate has an exact unbounded algebraic degree by reciprocal Eisenstein. -/
import D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators
open Polynomial
namespace D5.S3.Combinatorics.Probability.Topology.SphereEntropyFiber
set_option autoImplicit false
noncomputable section

def reciprocalPolynomial (n : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.range n, monomial i (3 * (-1 : ℤ)^i)) + monomial n (-5)

theorem reciprocal_coeff (n j : ℕ) :
    (reciprocalPolynomial n).coeff j =
      if j < n then 3 * (-1 : ℤ)^j else if j=n then -5 else 0 := by
  classical
  simp only [reciprocalPolynomial, coeff_add, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : j < n
  · have hne : j ≠ n := by omega
    simp [h, Ne.symm hne]
  · simp [h, eq_comm]

theorem reciprocal_natDegree (n : ℕ) :
    (reciprocalPolynomial n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    simp [reciprocal_coeff, show ¬ m < n by omega, show m ≠ n by omega]
  · apply le_natDegree_of_ne_zero
    simp [reciprocal_coeff]


theorem reciprocal_primitive (n : ℕ) (hn : 0<n) :
    (reciprocalPolynomial n).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  have h0 := ((C_dvd_iff_dvd_coeff d (reciprocalPolynomial n)).mp hd) 0
  have hh := ((C_dvd_iff_dvd_coeff d (reciprocalPolynomial n)).mp hd) n
  simp [reciprocal_coeff, hn] at h0 hh
  have h2 : d ∣ 2 * (3:ℤ) := dvd_mul_of_dvd_right h0 2
  have h' : d ∣ (1 : ℤ) := by
    convert dvd_sub h2 hh using 1; norm_num
  exact isUnit_of_dvd_one h'
theorem reciprocal_irreducible_int (n : ℕ) (hn : 0<n) :
    Irreducible (reciprocalPolynomial n) := by
  let P : Ideal ℤ := Ideal.span {3}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (3:ℤ) ≠ 0)).mpr Int.prime_three
  have he : (reciprocalPolynomial n).IsEisensteinAt P := by
    constructor
    · rw [Polynomial.leadingCoeff, reciprocal_natDegree, reciprocal_coeff]
      simp [P, Ideal.mem_span_singleton]
    · intro j hj
      rw [reciprocal_natDegree] at hj
      rw [reciprocal_coeff, ite_eq_left hj]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · rw [reciprocal_coeff, ite_eq_left hn]
      simp [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact he.irreducible hp (reciprocal_primitive n hn) (by rwa [reciprocal_natDegree])

theorem reciprocal_irreducible_rat (n : ℕ) (hn : 0<n) :
    Irreducible ((reciprocalPolynomial n).map (algebraMap ℤ ℚ)) :=
  (reciprocal_primitive n hn).irreducible_iff_irreducible_map_fraction_map.mp
    (reciprocal_irreducible_int n hn)

theorem reciprocal_degree_rat (n : ℕ) :
    ((reciprocalPolynomial n).map (algebraMap ℤ ℚ)).natDegree = n := by
  rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), reciprocal_natDegree]

theorem reciprocal_eval (n : ℕ) (z : ℝ) :
    aeval z (reciprocalPolynomial n) =
      3 * (∑ i ∈ Finset.range n, (-z)^i) - 5*z^n := by
  simp only [reciprocalPolynomial, map_add, map_sum]
  simp [Polynomial.aeval_monomial, mul_comm, sub_eq_add_neg]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← neg_one_mul z, mul_pow]
  ring

theorem reciprocal_identity (n : ℕ) (hn : Odd n) (z : ℝ) :
    (1+z) * aeval z (reciprocalPolynomial n) = 3-2*z^n-5*z^(n+1) := by
  rw [reciprocal_eval]
  have hh := geom_sum_mul_neg (-z) n
  have hz : (-z)^n = -(z^n) := by exact hn.neg_pow z
  rw [hz] at hh
  rw [pow_succ]
  nlinarith [hh]

theorem stationary_root (n : ℕ) (hn : Odd n) (a b : ℝ)
    (hp : 0<a) (hb : 0<b) (hs : a+b=3)
    (h : a^(n+1)=b^n*(b+2)) :
    aeval (b/a) (reciprocalPolynomial n) = 0 := by
  have he : 3*a^(n+1)=2*a*b^n+5*b^(n+1) := by
    rw [h]
    rw [pow_succ b]
    nlinarith [congrArg (fun x : ℝ => x*b^n) hs]
  have hid := reciprocal_identity n hn (b/a)
  have hh : 3-2*(b/a)^n-5*(b/a)^(n+1)=0 := by
    rw [div_pow,div_pow, pow_succ a n, pow_succ b n] at *
    field_simp
    nlinarith [he]
  rw [hh] at hid
  exact (mul_eq_zero.mp hid).resolve_left (by positivity : 1+b/a ≠ 0)

open D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral
variable {V E : Type*} [DecidableEq V]

theorem signed_entropy_fibre (rows : E → Finset V) (s : V → ℤ)
    (hs : Alternating rows s) (b : E → ℤ) (base x : V → ℝ)
    (hb : Feasible rows b base) (hx : Feasible rows b x)
    (u : V) (hu : s u=1) (hc : ∀ v, ∃ n, Walk rows u v n) :
    ∃ t : ℝ, ∀ v, x v = base v+(s v:ℝ)*t := by
  refine ⟨x u-base u, ?_⟩
  intro v
  obtain ⟨n,p⟩ := hc v
  have h := signed_walk_difference rows s hs b base x hb hx p hu
  linarith

theorem conditional_det_gap (a : ℝ) :
    9/7 ≤ max |6*a-9| |8*a-15| := by
  have h1 := le_abs_self (6*a-9)
  have h2 := neg_le_abs (8*a-15)
  have h3 := le_max_left |6*a-9| |8*a-15|
  have h4 := le_max_right |6*a-9| |8*a-15|
  linarith


theorem stationary_exact_degree (n : ℕ) (hn : Odd n) (a b : ℝ)
    (hp : 0<a) (hb : 0<b) (hs : a+b=3)
    (h : a^(n+1)=b^n*(b+2)) : (minpoly ℚ (b/a)).natDegree=n := by
  have hnp : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  let p := (reciprocalPolynomial n).map (algebraMap ℤ ℚ)
  have hi : Irreducible p := reciprocal_irreducible_rat n hnp
  have hz : aeval (b/a) p = 0 := by
    change aeval (b/a) ((reciprocalPolynomial n).map (algebraMap ℤ ℚ)) = 0
    exact (Polynomial.aeval_map_algebraMap ℚ (b/a) (reciprocalPolynomial n)).trans
      (stationary_root n hn a b hp hb hs h)
  rw [← minpoly.eq_of_irreducible hi hz, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]
  exact reciprocal_degree_rat n

def entropyCost (n : ℕ) (a : ℝ) : ℝ :=
  (n+1:ℝ)* (a*Real.log a) + n*((3-a)*Real.log (3-a)) +
    (5-a)*Real.log (5-a)

private theorem mul_log_derivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun z : ℝ => z * Real.log z) (Real.log x+1) x := by
  convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx) using 1
  · rfl
  · simp [hx]

theorem entropy_cost_derivative (n : ℕ) (a : ℝ) (ha : 0<a) (hb : a<3) :
    HasDerivAt (entropyCost n)
      ((n+1:ℝ)*Real.log a - n*Real.log (3-a) - Real.log (5-a)) a := by
  have h1 := (mul_log_derivative ha.ne').const_mul (n+1:ℝ)
  have h2 := ((mul_log_derivative (show 3-a ≠ 0 by linarith)).comp a
    ((hasDerivAt_const a (3:ℝ)).sub (hasDerivAt_id a))).const_mul (n:ℝ)
  have h3 := (mul_log_derivative (show 5-a ≠ 0 by linarith)).comp a
    ((hasDerivAt_const a (5:ℝ)).sub (hasDerivAt_id a))
  convert (h1.add h2).add h3 using 1
  · funext y
    simp [entropyCost, Function.comp_def, Pi.add_apply]
  · ring

theorem entropy_local_min_stationary (n : ℕ) (a : ℝ) (ha : 0<a) (hb : a<3)
    (h : IsLocalMin (entropyCost n) a) :
    a^(n+1) = (3-a)^n*(5-a) := by
  have hz := h.hasDerivAt_eq_zero (entropy_cost_derivative n a ha hb)
  have hlog : Real.log (a^(n+1)) = Real.log ((3-a)^n*(5-a)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast
    linarith
  have hbpos : 0<3-a := by linarith
  have hcpos : 0<5-a := by linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos ha _))
    (Set.mem_Ioi.mpr (mul_pos (pow_pos hbpos _) hcpos)) hlog

theorem entropy_local_min_exact_degree (n : ℕ) (hn : Odd n) (a : ℝ)
    (ha : 0<a) (hb : a<3) (h : IsLocalMin (entropyCost n) a) :
    (minpoly ℚ ((3-a)/a)).natDegree = n := by
  apply stationary_exact_degree n hn a (3-a) ha (by linarith) (by ring)
  rw [show 3-a+2=5-a by ring]
  exact entropy_local_min_stationary n a ha hb h

theorem literal_entropy_sum (P Q : Finset V) (special : V) (n : ℕ) (a : ℝ)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : V → ℝ)
    (hP : ∀ v∈P, x v=a)
    (hQ : ∀ v∈Q, x v=3-a)
    (hS : x special=5-a) :
    (∑ v ∈ insert special (P∪Q), x v*Real.log (x v)) = entropyCost n a := by
  have hs : special ∉ P∪Q := by simp [hsP,hsQ]
  rw [Finset.sum_insert hs, Finset.sum_union hd, hS]
  have h1 : (∑ v∈P, x v*Real.log (x v)) = (P.card:ℝ)*(a*Real.log a) := by
    calc
      _ = ∑ _v∈P, a*Real.log a := Finset.sum_congr rfl (fun v hv => by rw [hP v hv])
      _ = _ := by simp
  have h2 : (∑ v∈Q, x v*Real.log (x v)) = (Q.card:ℝ)*((3-a)*Real.log (3-a)) := by
    calc
      _ = ∑ _v∈Q, (3-a)*Real.log (3-a) := Finset.sum_congr rfl (fun v hv => by rw [hQ v hv])
      _ = _ := by simp
  rw [h1,h2,hp,hq]
  simp [entropyCost]
  ring

theorem literal_entropy_local_min_degree (P Q : Finset V) (special : V)
    (n : ℕ) (hn : Odd n) (a : ℝ) (ha : 0<a) (hb : a<3)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : ℝ → V → ℝ)
    (hP : ∀ t v, v∈P → x t v=t)
    (hQ : ∀ t v, v∈Q → x t v=3-t)
    (hS : ∀ t, x t special=5-t)
    (h : IsLocalMin (fun t => ∑ v∈insert special (P∪Q), x t v*Real.log (x t v)) a) :
    (minpoly ℚ ((3-a)/a)).natDegree=n := by
  have he : (fun t => ∑ v∈insert special (P∪Q), x t v*Real.log (x t v)) = entropyCost n := by
    funext t
    exact literal_entropy_sum P Q special n t hd hsP hsQ hp hq (x t) (hP t) (hQ t) (hS t)
  rw [he] at h
  exact entropy_local_min_exact_degree n hn a ha hb h

theorem mul_log_strict_tangent (x y : ℝ) (hx : 0≤x) (hy : 0<y) (hne : x≠y) :
    y*Real.log y + (Real.log y+1)*(x-y) < x*Real.log x := by
  by_cases hz : x=0
  · subst x
    simp
    linarith
  have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
  have hq : y/x≠1 := by
    intro h
    apply hne
    have hh := (div_eq_iff hz).mp h
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hxp) hq
  rw [Real.log_div hy.ne' hz] at hlog
  have hm := mul_lt_mul_of_pos_left hlog hxp
  have hh : x*(y/x-1)=y-x := by field_simp
  rw [hh] at hm
  nlinarith

theorem stationary_global_strict_min (n : ℕ) (a x : ℝ)
    (ha : 0<a) (hb : a<3) (hx : 0≤x ∧ x≤3) (hne : x≠a)
    (hstation : a^(n+1)=(3-a)^n*(5-a)) :
    entropyCost n a < entropyCost n x := by
  have hlog := congrArg Real.log hstation
  rw [Real.log_pow, Real.log_mul (by positivity) (by linarith), Real.log_pow] at hlog
  push_cast at hlog
  have h1 := mul_log_strict_tangent x a hx.1 ha hne
  have h2 := mul_log_strict_tangent (3-x) (3-a) (by linarith [hx.2]) (by linarith) (by intro h; apply hne; linarith)
  have h3 := mul_log_strict_tangent (5-x) (5-a) (by linarith [hx.2]) (by linarith) (by intro h; apply hne; linarith)
  have h1' := mul_lt_mul_of_pos_left h1 (show 0<(n+1:ℝ) by positivity)
  have h2'' := mul_le_mul_of_nonneg_left h2.le (show 0≤(n:ℝ) by positivity)
  have hcancel : ((n+1:ℝ)*Real.log a - n*Real.log (3-a) - Real.log (5-a))*(x-a)=0 := by
    rw [show (n+1:ℝ)*Real.log a - n*Real.log (3-a) - Real.log (5-a)=0 by linarith,zero_mul]
  unfold entropyCost
  nlinarith only [h1',h2'',h3,hcancel]

theorem stationary_exists (n : ℕ) (hn : 0<n) :
    ∃ a : ℝ, 0<a ∧ a<3 ∧ a^(n+1)=(3-a)^n*(5-a) := by
  let f : ℝ → ℝ := fun a => a^(n+1)-(3-a)^n*(5-a)
  have hcont : Continuous f := by fun_prop
  have h0 : f 0<0 := by
    dsimp [f]
    rw [zero_pow (by omega : n+1 ≠ 0)]
    norm_num
  have h3 : 0<f 3 := by
    dsimp [f]
    rw [sub_self, zero_pow (by omega : n ≠ 0), zero_mul, sub_zero]
    positivity
  have h := intermediate_value_Icc (show (0:ℝ)≤3 by norm_num) hcont.continuousOn
  obtain ⟨a,ha,hzero⟩ := h (show (0:ℝ) ∈ Set.Icc (f 0) (f 3) from ⟨h0.le,h3.le⟩)
  have hap : 0<a := by
    apply lt_of_le_of_ne ha.1
    intro he
    rw [← he] at hzero
    linarith
  have hab : a<3 := by
    apply lt_of_le_of_ne ha.2
    intro he
    rw [he] at hzero
    linarith
  exact ⟨a,hap,hab,sub_eq_zero.mp hzero⟩

theorem entropy_global_optimizer_exact_degree (n : ℕ) (hn : Odd n) :
    ∃ a : ℝ, 0<a ∧ a<3 ∧
      (∀ x : ℝ, 0≤x → x≤3 → x≠a → entropyCost n a < entropyCost n x) ∧
      (minpoly ℚ ((3-a)/a)).natDegree=n := by
  have hnp : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨a,ha,hb,hs⟩ := stationary_exists n hnp
  refine ⟨a,ha,hb,?_,?_⟩
  · intro x hx hx' hne
    exact stationary_global_strict_min n a x ha hb ⟨hx,hx'⟩ hne hs
  · apply stationary_exact_degree n hn a (3-a) ha (by linarith) (by ring)
    rw [show 3-a+2=5-a by ring]
    exact hs

theorem literal_entropy_global_optimizer (P Q : Finset V) (special : V)
    (n : ℕ) (hn : Odd n)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : ℝ → V → ℝ)
    (hP : ∀ t v, v∈P → x t v=t)
    (hQ : ∀ t v, v∈Q → x t v=3-t)
    (hS : ∀ t, x t special=5-t) :
    ∃ a : ℝ, 0<a ∧ a<3 ∧
      (∀ b : ℝ, 0≤b → b≤3 → b≠a →
        (∑ v∈insert special (P∪Q), x a v*Real.log (x a v)) <
          ∑ v∈insert special (P∪Q), x b v*Real.log (x b v)) ∧
      (minpoly ℚ ((3-a)/a)).natDegree=n := by
  obtain ⟨a,ha,hb,hmin,hdegree⟩ := entropy_global_optimizer_exact_degree n hn
  refine ⟨a,ha,hb,?_,hdegree⟩
  intro b hb' hb'' hne
  rw [literal_entropy_sum P Q special n a hd hsP hsQ hp hq (x a) (hP a) (hQ a) (hS a),
      literal_entropy_sum P Q special n b hd hsP hsQ hp hq (x b) (hP b) (hQ b) (hS b)]
  exact hmin b hb' hb'' hne

open IntermediateField in
theorem ratio_degree_transfer (a : ℝ) (ha : 0<a) (n : ℕ) (hn : 0<n)
    (hd : (minpoly ℚ ((3-a)/a)).natDegree=n) :
    (minpoly ℚ a).natDegree=n := by
  let z := (3-a)/a
  have hz : IsIntegral ℚ z := by
    by_contra h
    have hh := minpoly.eq_zero h
    change (minpoly ℚ z).natDegree=n at hd
    rw [hh,natDegree_zero] at hd
    omega
  have haeq : a = 3/(1+z) := by
    dsimp [z]
    field_simp
    ring
  have hai : IsIntegral ℚ a := by
    rw [haeq, div_eq_mul_inv]
    exact (show IsIntegral ℚ (3:ℝ) by simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℝ) (x:=3))).mul ((isIntegral_one.add hz).inv)
  have he : adjoin ℚ ({a}:Set ℝ) = adjoin ℚ ({z}:Set ℝ) := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      rw [haeq]
      exact div_mem (by norm_num : (3:ℝ) ∈ adjoin ℚ ({z}:Set ℝ))
        (add_mem (one_mem _) (mem_adjoin_simple_self ℚ z))
    · rw [adjoin_simple_le_iff]
      exact div_mem (sub_mem (by norm_num : (3:ℝ) ∈ adjoin ℚ ({a}:Set ℝ))
        (mem_adjoin_simple_self ℚ a)) (mem_adjoin_simple_self ℚ a)
  rw [← adjoin.finrank hai, he, adjoin.finrank hz]
  exact hd


open IntermediateField in
theorem affine_degree_transfer (a : ℝ) (n : ℕ) (hn : 0<n)
    (hd : (minpoly ℚ a).natDegree=n) (c d : ℚ) (hc : c≠0) :
    (minpoly ℚ ((c:ℝ)*a+(d:ℝ))).natDegree=n := by
  let u : ℝ := (c:ℝ)*a+(d:ℝ)
  have hai : IsIntegral ℚ a := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  have hci : IsIntegral ℚ (c:ℝ) := by simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℝ) (x:=c))
  have hdi : IsIntegral ℚ (d:ℝ) := by simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℝ) (x:=d))
  have hui : IsIntegral ℚ u := (hci.mul hai).add hdi
  have hcr : (c:ℝ)≠0 := by exact_mod_cast hc
  have hae : a=(u-(d:ℝ))/(c:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have he : adjoin ℚ ({a}:Set ℝ) = adjoin ℚ ({u}:Set ℝ) := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff,hae]
      exact div_mem (sub_mem (mem_adjoin_simple_self ℚ u)
        (by simp)) (by simp)
    · rw [adjoin_simple_le_iff]
      exact add_mem (mul_mem (by simp) (mem_adjoin_simple_self ℚ a)) (by simp)
  change (minpoly ℚ u).natDegree=n
  rw [← adjoin.finrank hui, ← he, adjoin.finrank hai]
  exact hd

theorem normalized_flag_degrees (a : ℝ) (ha : 0<a) (n : ℕ) (hn : 0<n)
    (hd : (minpoly ℚ ((3-a)/a)).natDegree=n) (m : ℚ) (hm : m≠0) :
    (minpoly ℚ (a/(m:ℝ))).natDegree=n ∧
    (minpoly ℚ ((3-a)/(m:ℝ))).natDegree=n ∧
    (minpoly ℚ ((5-a)/(m:ℝ))).natDegree=n := by
  have hda := ratio_degree_transfer a ha n hn hd
  have h1 := affine_degree_transfer a n hn hda (1/m) 0 (by simp [hm])
  have h2 := affine_degree_transfer a n hn hda (-1/m) (3/m) (by simp [hm])
  have h3 := affine_degree_transfer a n hn hda (-1/m) (5/m) (by simp [hm])
  have hr : (m:ℝ)≠0 := by exact_mod_cast hm
  have e1 : ((1/m:ℚ):ℝ)*a+(0:ℚ) = a/(m:ℝ) := by
    push_cast
    field_simp
    ring
  have e2 : ((-1/m:ℚ):ℝ)*a+((3/m:ℚ):ℝ) = (3-a)/(m:ℝ) := by
    push_cast
    field_simp
    ring
  have e3 : ((-1/m:ℚ):ℝ)*a+((5/m:ℚ):ℝ) = (5-a)/(m:ℝ) := by
    push_cast
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  exact ⟨h1,h2,h3⟩

theorem literal_entropy_global_normalized_degrees (P Q : Finset V) (special : V)
    (n : ℕ) (hn : Odd n)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : ℝ → V → ℝ)
    (hP : ∀ t v, v∈P → x t v=t)
    (hQ : ∀ t v, v∈Q → x t v=3-t)
    (hS : ∀ t, x t special=5-t)
    (m : ℚ) (hm : m≠0) :
    ∃ a : ℝ, 0<a ∧ a<3 ∧
      (∀ b : ℝ, 0≤b → b≤3 → b≠a →
        (∑ v∈insert special (P∪Q), x a v*Real.log (x a v)) <
          ∑ v∈insert special (P∪Q), x b v*Real.log (x b v)) ∧
      (∀ v∈insert special (P∪Q), (minpoly ℚ (x a v/(m:ℝ))).natDegree=n) := by
  obtain ⟨a,ha,hb,hmin,hdegree⟩ :=
    literal_entropy_global_optimizer P Q special n hn hd hsP hsQ hp hq x hP hQ hS
  have hnp : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨h1,h2,h3⟩ := normalized_flag_degrees a ha n hnp hdegree m hm
  refine ⟨a,ha,hb,hmin,?_⟩
  intro v hv
  rw [Finset.mem_insert,Finset.mem_union] at hv
  rcases hv with rfl | h | h
  · rw [hS]; exact h3
  · rw [hP a v h]; exact h1
  · rw [hQ a v h]; exact h2

theorem literal_mass (P Q : Finset V) (special : V) (n : ℕ) (a : ℝ)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : V → ℝ)
    (hP : ∀ v∈P, x v=a) (hQ : ∀ v∈Q, x v=3-a) (hS : x special=5-a) :
    (∑ v ∈ insert special (P∪Q), x v) = 3*(n+1:ℝ)+2 := by
  have hs : special ∉ P∪Q := by simp [hsP,hsQ]
  rw [Finset.sum_insert hs, Finset.sum_union hd, hS]
  have h1 : (∑ v∈P, x v)=(P.card:ℝ)*a := by
    calc
      _ = ∑ _v∈P, a := Finset.sum_congr rfl (fun v hv => hP v hv)
      _ = _ := by simp
  have h2 : (∑ v∈Q, x v)=(Q.card:ℝ)*(3-a) := by
    calc
      _ = ∑ _v∈Q, (3-a) := Finset.sum_congr rfl (fun v hv => hQ v hv)
      _ = _ := by simp; ring
  rw [h1,h2,hp,hq]
  push_cast
  ring

omit [DecidableEq V] in
theorem normalized_entropy_formula (S : Finset V) (x : V → ℝ) (m : ℝ)
    (hm : 0<m) (hs : (∑ v∈S, x v)=m) :
    (∑ v∈S, -(x v/m)*Real.log (x v/m)) =
      Real.log m - (∑ v∈S, x v*Real.log (x v))/m := by
  calc
    _ = ∑ v∈S, ((x v/m)*Real.log m - (x v*Real.log (x v))/m) := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hz : x v=0
      · simp [hz]
      · rw [Real.log_div hz hm.ne']
        ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, hs]
      field_simp

theorem literal_probability_optimizer (P Q : Finset V) (special : V)
    (n : ℕ) (hn : Odd n)
    (hd : Disjoint P Q) (hsP : special ∉ P) (hsQ : special ∉ Q)
    (hp : P.card=n+1) (hq : Q.card=n) (x : ℝ → V → ℝ)
    (hP : ∀ t v, v∈P → x t v=t)
    (hQ : ∀ t v, v∈Q → x t v=3-t)
    (hS : ∀ t, x t special=5-t) :
    let m : ℚ := 3*(n+1:ℚ)+2
    let p := fun t v => x t v/(m:ℝ)
    ∃ a : ℝ, 0<a ∧ a<3 ∧
      (∀ v∈insert special (P∪Q), 0<p a v) ∧
      (∑ v∈insert special (P∪Q), p a v)=1 ∧
      (∀ b : ℝ, 0≤b → b≤3 → b≠a →
        (∑ v∈insert special (P∪Q), -(p b v)*Real.log (p b v)) <
          ∑ v∈insert special (P∪Q), -(p a v)*Real.log (p a v)) ∧
      (∀ v∈insert special (P∪Q), (minpoly ℚ (p a v)).natDegree=n) := by
  dsimp only
  let m : ℚ := 3*(n+1:ℚ)+2
  have hm : 0<m := by dsimp [m]; positivity
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hmass (t : ℝ) : (∑ v∈insert special (P∪Q), x t v)=(m:ℝ) := by
    dsimp [m]
    push_cast
    exact literal_mass P Q special n t hd hsP hsQ hp hq (x t) (hP t) (hQ t) (hS t)
  obtain ⟨a,ha,hb,hmin,hdegree⟩ :=
    literal_entropy_global_normalized_degrees P Q special n hn hd hsP hsQ hp hq x hP hQ hS m hm.ne'
  refine ⟨a,ha,hb,?_,?_,?_,hdegree⟩
  · intro v hv
    rw [Finset.mem_insert,Finset.mem_union] at hv
    rcases hv with rfl | h | h
    · rw [hS]; apply div_pos (by linarith) hmr
    · rw [hP a v h]; exact div_pos ha hmr
    · rw [hQ a v h]; exact div_pos (by linarith) hmr
  · change (∑ v∈insert special (P∪Q), x a v/(m:ℝ))=1
    rw [← Finset.sum_div, hmass, div_self hmr.ne']
  · intro b hb0 hb3 hne
    change (∑ v∈insert special (P∪Q), -(x b v/(m:ℝ))*Real.log (x b v/(m:ℝ))) <
      ∑ v∈insert special (P∪Q), -(x a v/(m:ℝ))*Real.log (x a v/(m:ℝ))
    rw [normalized_entropy_formula _ _ _ hmr (hmass b), normalized_entropy_formula _ _ _ hmr (hmass a)]
    have hh := div_lt_div_of_pos_right (hmin b hb0 hb3 hne) hmr
    linarith

end
end D5.S3.Combinatorics.Probability.Topology.SphereEntropyFiber
