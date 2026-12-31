/- GID: D5/S3/Arith/Recurrence/QuadraticPisotPeriod
   generality: G
   mirror-B: D5/B/S3/Arith/Recurrence/QuadraticPisotPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Arith/Recurrence/PlasticPisotPeriod]
   utility: none
   digest: Concrete degree-two Pisot nonunit counterexample to the uniform eventual digit period bound. -/

import D5.S3.Arith.Recurrence.PlasticPisotPeriod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open Polynomial
open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Arith.Recurrence.QuadraticPisotPeriod

open D5.S3.Arith.Recurrence.PlasticPisotPeriod (evalAt evalAt_X evalAt_C greedyRemainder greedyDigit periodic_digits_return)

noncomputable def quad : ℤ[X] := X^2 - (C 4 * X - C 2)

theorem quad_monic : quad.Monic := by
  unfold quad
  apply monic_X_pow_sub
  have h : (C (4:ℤ)*X - C 2).degree = 1 := by
    rw [degree_sub_eq_left_of_degree_lt (degree_C_lt_degree_C_mul_X (by decide : (4:ℤ)≠0))]
    exact degree_C_mul_X (by decide : (4:ℤ)≠0)
  rw [h]
  norm_num

theorem quad_rat_degree : (quad.map (Int.castRingHom ℚ)).natDegree=2 := by
  have heq : quad.map (Int.castRingHom ℚ) = (X^2-(C 4 * X-C 2) : ℚ[X]) := by
    simp [quad, Polynomial.C_ofNat]
  rw [heq]
  have h : (C (4:ℚ)*X - C 2).natDegree=1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X 4 (by decide : (4:ℚ)≠0)
    · rw [natDegree_C_mul_X 4 (by decide : (4:ℚ)≠0), natDegree_C]; decide
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [h]; simp

theorem quad_eval {K : Type*} [Field K] (b : K) (h : b^2=4*b-2) :
    evalAt b quad = 0 := by
  simp only [quad, map_sub, map_mul, map_pow, evalAt_X, evalAt_C, Int.cast_ofNat]
  rw [h]; ring

theorem quad_rat_irreducible : Irreducible (quad.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quad_rat_degree]; decide
  · intro x hx
    have hroot : aeval x quad = 0 := by
      simpa [Polynomial.IsRoot, quad, Polynomial.aeval_def] using hx
    obtain ⟨z,hz,hd⟩ := exists_integer_of_is_root_of_monic quad_monic hroot
    have h2 : z ∣ (2:ℤ) := by simpa [quad, coeff_sub, coeff_X_pow] using hd
    have habs : z.natAbs ∣ 2 := by
      exact Int.natAbs_dvd_natAbs.mpr h2
    have hle := Nat.le_of_dvd (by decide : 0<2) habs
    have hzlow : -2≤z := by omega
    have hzhigh : z≤2 := by omega
    interval_cases z <;> rw [hz] at hroot <;> norm_num [quad,Polynomial.aeval_def] at hroot

theorem quad_dvd_of_eval_zero {K : Type*} [Field K] [Algebra ℚ K]
    {b : K} (hb : b^2=4*b-2) {r : ℤ[X]} (h : evalAt b r = 0) :
    quad ∣ r := by
  have heval (r : ℤ[X]) : aeval b (r.map (Int.castRingHom ℚ)) = evalAt b r := by
    change aeval b (r.map (algebraMap ℤ ℚ)) = evalAt b r
    rw [Polynomial.aeval_map_algebraMap]
    rfl
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective quad_monic).mp
  have hp : aeval b (quad.map (Int.castRingHom ℚ)) = 0 := by rw [heval]; exact quad_eval b hb
  apply (quad_rat_irreducible.dvd_iff_aeval_eq_zero hp).mp
  rwa [heval]

noncomputable def quadRemainder (n : ℕ) (digit : ℕ→ℤ) : ℕ→ℤ[X]
  | 0 => X-3
  | s+1 => X^n*quadRemainder n digit s - C (digit s)

theorem eval_quad_greedy (β : ℝ) (n s : ℕ) :
    evalAt β (quadRemainder n (greedyDigit (β^n) (β-3)) s) =
      greedyRemainder (β^n) (β-3) s := by
  induction s with
  | zero => simp [quadRemainder, greedyRemainder, evalAt]
  | succ s ih =>
    simp only [quadRemainder,map_sub,map_mul,map_pow,evalAt_X,evalAt_C]
    rw [ih]
    rfl

theorem quad_remainder_diff {K : Type*} [Field K] {b c : K} {n : ℕ}
    (hbase : b^n=c^n) (digit : ℕ→ℤ) (s : ℕ) :
    evalAt b (quadRemainder n digit s) - evalAt c (quadRemainder n digit s) =
      (b^n)^s*(b-c) := by
  induction s with
  | zero => simp [quadRemainder,evalAt]
  | succ s ih =>
    simp only [quadRemainder,map_sub,map_mul,map_pow,evalAt_X,evalAt_C]
    rw [← hbase]
    calc
      _ = b^n*(evalAt b (quadRemainder n digit s) - evalAt c (quadRemainder n digit s)) := by ring
      _ = _ := by rw [ih,pow_succ]; ring

theorem quad_collision {β : ℝ} (hβ : β^2=4*β-2)
    {K : Type*} [Field K] {b c : K}
    (hb : b^2=4*b-2) (hc : c^2=4*c-2) (hne : b≠c)
    {n s t : ℕ} (hbase : b^n=c^n) (hunit : b^n≠0)
    (hreturn : greedyRemainder (β^n) (β-3) (s+t) = greedyRemainder (β^n) (β-3) s) :
    (b^n)^t=1 := by
  let digit := greedyDigit (β^n) (β-3)
  have hdiv : quad ∣ quadRemainder n digit (s+t)-quadRemainder n digit s := by
    apply quad_dvd_of_eval_zero hβ
    rw [map_sub,eval_quad_greedy,eval_quad_greedy,hreturn,sub_self]
  obtain ⟨Q,hQ⟩ := hdiv
  have hbeq : evalAt b (quadRemainder n digit (s+t)) = evalAt b (quadRemainder n digit s) := by
    have h := congrArg (evalAt b) hQ
    simpa only [map_sub,map_mul,quad_eval b hb,zero_mul,sub_eq_zero] using h
  have hceq : evalAt c (quadRemainder n digit (s+t)) = evalAt c (quadRemainder n digit s) := by
    have h := congrArg (evalAt c) hQ
    simpa only [map_sub,map_mul,quad_eval c hc,zero_mul,sub_eq_zero] using h
  have hdiff : (b^n)^(s+t)*(b-c)=(b^n)^s*(b-c) := by
    rw [←quad_remainder_diff hbase digit (s+t),←quad_remainder_diff hbase digit s,hbeq,hceq]
  have hp := mul_right_cancel₀ (sub_ne_zero.mpr hne) hdiff
  rw [pow_add] at hp
  have hp' : (b^n)^s*(b^n)^t=(b^n)^s*1 := by simpa using hp
  exact mul_left_cancel₀ (pow_ne_zero _ hunit) hp'

/-- A quadratic prime-field inert extension forces any genuine real greedy
    return at exponent p+1 to have 2^t=1 in characteristic p. -/
theorem inert_return_pow_two {β : ℝ} (hβ : β^2=4*β-2)
    {p s t : ℕ} [Fact p.Prime] (hp : 2<p) (hn : ¬IsSquare (2 : ZMod p))
    (hreturn : greedyRemainder (β^(p+1)) (β-3) (s+t)=
      greedyRemainder (β^(p+1)) (β-3) s) :
    p ∣ 2^t-1 := by
  let K := QuadraticAlgebra (ZMod p) 2 0
  let _ : Fact (¬IsSquare (2 : ZMod p)) := ⟨hn⟩
  let _ : Field K := inferInstanceAs (Field (QuadraticAlgebra (ZMod p) 2 0))
  let _ : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  let _ : Fintype K := Fintype.ofEquiv (ZMod p × ZMod p)
    (QuadraticAlgebra.equivProd (2:ZMod p) 0).symm
  have hcard : Fintype.card K = p^2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (2:ZMod p) 0),
      Fintype.card_prod,ZMod.card,pow_two]
  let w : K := QuadraticAlgebra.omega
  have hmap2 : algebraMap (ZMod p) K (2 : ZMod p) = (2 : K) := by
    exact map_natCast _ 2
  have hw : w^2=2 := by
    rw [pow_two]
    calc
      w*w = algebraMap (ZMod p) K 2 + algebraMap (ZMod p) K 0*w :=
        QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      _ = 2 := by rw [map_zero,zero_mul,add_zero,hmap2]
  have htwo : (2:K) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  have hfixed (r : ZMod p) : (algebraMap (ZMod p) K r)^p =
      algebraMap (ZMod p) K r := by rw [←map_pow,ZMod.pow_card]
  have hfixed2 : (2:K)^p=2 := by
    have h := hfixed (2:ZMod p)
    rw [hmap2] at h
    exact h
  have hwp : w^p ≠ w := by
    intro h
    have hall (z : K) : z^p=z := by
      obtain ⟨x,y⟩ := z
      have hz : (⟨x,y⟩ : K) = algebraMap (ZMod p) K x + algebraMap (ZMod p) K y * w := by
        rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def]
      rw [hz,add_pow_char,mul_pow,hfixed,hfixed,h]
    let P : K[X] := X^p-X
    have hP : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero K (by omega)
    have hdegree : P.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq K (by omega)
    classical
    have hs : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
      intro z _
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots hP]
      simp [Polynomial.IsRoot,P,hall]
    have hc : Fintype.card K ≤ P.natDegree := by
      calc
        Fintype.card K = (Finset.univ : Finset K).card := by simp
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
    rw [hcard,hdegree,pow_two] at hc
    have hh : p<p*p := by
      calc
        p=p*1 := by simp
        _<p*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact (not_le_of_gt hh) hc
  have hwpsq : (w^p)^2=2 := by
    have h := congrArg (frobenius K p) hw
    simpa only [map_pow,frobenius_def,hfixed2] using h
  have hwp' : w^p = -w := by
    have h : (w^p-w)*(w^p+w)=0 := by
      calc
        _ = (w^p)^2-w^2 := by ring
        _ = 0 := by rw [hwpsq,hw,sub_self]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hwp))
  let b : K := 2+w
  let c : K := 2-w
  have hbc : b^p=c := by
    dsimp [b,c]
    rw [add_pow_char,hfixed2,hwp']
    ring
  have hcb : c^p=b := by
    rw [←hbc,←pow_mul,←pow_two,←hcard]
    exact FiniteField.pow_card b
  have hbr : b^2=4*b-2 := by dsimp [b]; linear_combination hw
  have hcr : c^2=4*c-2 := by dsimp [c]; linear_combination hw
  have hne : b≠c := by
    intro h
    apply hwp
    have hzero : (2:K)*w=0 := by dsimp [b,c] at h; linear_combination h
    have hw0 := (mul_eq_zero.mp hzero).resolve_left htwo
    simp [hw0,show p≠0 by omega]
  have hbase : b^(p+1)=2 := by
    rw [pow_succ,hbc]
    dsimp [b,c]
    linear_combination -hw
  have hbasec : c^(p+1)=2 := by
    rw [pow_succ,hcb]
    dsimp [b,c]
    linear_combination -hw
  have ht := quad_collision hβ hbr hcr hne (hbase.trans hbasec.symm)
    (by rw [hbase]; exact htwo) hreturn
  rw [hbase] at ht
  have hle : 1≤(2:ℕ)^t := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  exact (CharP.cast_eq_zero_iff K p _).mp (by rw [Nat.cast_sub hle,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ht,sub_self])

noncomputable def oddProduct (L : ℕ) : ℕ := ∏ i ∈ Finset.range L, (2*i+3)

theorem oddProduct_mod_two (L : ℕ) : oddProduct L % 2=1 := by
  induction L with
  | zero => simp [oddProduct]
  | succ L ih =>
    unfold oddProduct at *
    rw [Finset.prod_range_succ, Nat.mul_mod, ih]
    omega

private theorem char8_prod (l : List ℕ)
    (h : ∀ x ∈ l, ZMod.χ₈ (x : ZMod 8) = 1) :
    ZMod.χ₈ (l.prod : ZMod 8) = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons,Nat.cast_mul,map_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy])),one_mul]

/-- Euclid's argument with the supplementary quadratic character of 2. -/
theorem exists_large_inert_two_prime (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ 2<p ∧ ¬IsSquare (2 : ZMod p) := by
  let P := oddProduct (max L 2)
  let N := 2*P^2+1
  have hP : P%2=1 := oddProduct_mod_two _
  have hn : N ≠ 0 := by dsimp [N]; omega
  have hNodd : N%2=1 := by dsimp [N]; omega
  have hNmod : N%8=3 := by
    dsimp [N]
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    have hh : P%8=1∨P%8=3∨P%8=5∨P%8=7 := by omega
    rcases hh with h|h|h|h <;> simp [h]
  have hchar : ZMod.χ₈ (N : ZMod 8) = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight,hNodd,hNmod]
    decide
  obtain ⟨p,hmem,hnc⟩ : ∃ p ∈ N.primeFactorsList, ZMod.χ₈ (p : ZMod 8) ≠ 1 := by
    by_contra H
    push Not at H
    have h := char8_prod N.primeFactorsList H
    rw [Nat.prod_primeFactorsList hn,hchar] at h
    norm_num at h
  have hp := Nat.prime_of_mem_primeFactorsList hmem
  have hd := Nat.dvd_of_mem_primeFactorsList hmem
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hd
    have H := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have hpo : p%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hmod : ¬(p%8=1∨p%8=7) := by
    intro hh
    apply hnc
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    split
    · omega
    · rfl
  let _ : Fact p.Prime := ⟨hp⟩
  have hnonsq : ¬ IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp2).not.mpr hmod
  refine ⟨p,hp,?_,by omega,hnonsq⟩
  by_contra! hle
  have hindex : (p-3)/2 < max L 2 := by omega
  have heq : 2*((p-3)/2)+3=p := by omega
  have hPd : p ∣ P := by
    unfold P oddProduct
    rw [←heq]
    exact Finset.dvd_prod_of_mem (fun i : ℕ => 2*i+3) (Finset.mem_range.mpr hindex)
  have hNd : p ∣ 2*P^2 := dvd_mul_of_dvd_right (dvd_pow hPd (by decide : (2:ℕ)≠0)) 2
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hNd).2 hd
  exact hp.not_dvd_one h1

noncomputable def quadraticBeta : ℝ := 2 + Real.sqrt 2

theorem quadraticBeta_range : 3 < quadraticBeta ∧ quadraticBeta < 4 := by
  unfold quadraticBeta
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem quadraticBeta_root : quadraticBeta^2 = 4*quadraticBeta-2 := by
  unfold quadraticBeta
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

theorem quadratic_other_root_contracts {z : ℂ}
    (hz : z^2=4*z-2) (hne : z ≠ (quadraticBeta:ℂ)) : ‖z‖<1 := by
  have hb : (quadraticBeta:ℂ)^2 = 4*(quadraticBeta:ℂ)-2 := by
    exact_mod_cast quadraticBeta_root
  have hfac : (z-(quadraticBeta:ℂ))*(z+(quadraticBeta:ℂ)-4)=0 := by
    calc
      _ = (z^2-4*z+2)-((quadraticBeta:ℂ)^2-4*(quadraticBeta:ℂ)+2) := by ring
      _ = 0 := by rw [hz,hb]; ring
  have h := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hz' : z = ((4-quadraticBeta:ℝ):ℂ) := by
    push_cast
    linear_combination h
  rw [hz',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · linarith [quadraticBeta_range.1]
  · linarith [quadraticBeta_range.2]

/-- Arbitrarily large power exponents exclude every positive real return up
    to a prescribed bound, by exact divisibility p|2^t-1. -/
theorem quadratic_unbounded_returns (M N : ℕ) :
    ∃ n : ℕ, N<n ∧ ∀ s t : ℕ, t≠0 →
      greedyRemainder (quadraticBeta^n) (quadraticBeta-3) (s+t)=
        greedyRemainder (quadraticBeta^n) (quadraticBeta-3) s → M<t := by
  obtain ⟨p,hp,hlarge,hp2,hn⟩ := exists_large_inert_two_prime (max N (2^M))
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p+1,by omega,?_⟩
  intro s t ht hreturn
  have hd := inert_return_pow_two quadraticBeta_root hp2 hn hreturn
  have hpos : 0<2^t-1 := by
    have h2 : 1<2^t := one_lt_pow₀ (by decide : (1:ℕ)<2) ht
    omega
  have hle := Nat.le_of_dvd hpos hd
  by_contra! htM
  have hpow : 2^t≤2^M := Nat.pow_le_pow_right (by decide : 0<2) htM
  have hh := lt_of_le_of_lt (le_max_right N (2^M)) hlarge
  omega

/-- Literal degree-two counterexample to the printed Corollary 1, with q=1
    and the fixed seed sqrt(2)-1=beta-3. -/
theorem quadratic_corollary1_refuted :
    IsIntegral ℤ quadraticBeta ∧ (minpoly ℚ quadraticBeta).natDegree=2 ∧
      1<quadraticBeta ∧
      (∀ z : ℂ, aeval z (minpoly ℚ quadraticBeta)=0 →
        z≠(quadraticBeta:ℂ) → ‖z‖<1) ∧
      quadraticBeta-3 ∈ Algebra.adjoin ℤ ({quadraticBeta} : Set ℝ) ∧
      0≤quadraticBeta-3 ∧ quadraticBeta-3≤1 ∧
      ¬∃ M N : ℕ, ∀ n : ℕ, N≤n → ∃ s t : ℕ, t≠0 ∧ t≤M ∧
        ∀ k : ℕ, greedyDigit (quadraticBeta^n) (quadraticBeta-3) (s+t+k) =
          greedyDigit (quadraticBeta^n) (quadraticBeta-3) (s+k) := by
  have hint : IsIntegral ℤ quadraticBeta := ⟨quad,quad_monic,quad_eval _ quadraticBeta_root⟩
  have hmin : minpoly ℚ quadraticBeta = quad.map (Int.castRingHom ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic quad_rat_irreducible
    · change aeval quadraticBeta (quad.map (algebraMap ℤ ℚ))=0
      rw [Polynomial.aeval_map_algebraMap]
      exact quad_eval _ quadraticBeta_root
    · exact quad_monic.map _
  have hseed : quadraticBeta-3 ∈ Algebra.adjoin ℤ ({quadraticBeta}:Set ℝ) := by
    apply (Algebra.adjoin ℤ ({quadraticBeta}:Set ℝ)).sub_mem
    · exact Algebra.subset_adjoin (Set.mem_singleton quadraticBeta)
    · exact (Algebra.adjoin ℤ ({quadraticBeta}:Set ℝ)).algebraMap_mem (3:ℤ)
  have hgt : 1<quadraticBeta := by linarith [quadraticBeta_range.1]
  have hy : 0≤quadraticBeta-3 ∧ quadraticBeta-3<1 := by
    constructor <;> linarith [quadraticBeta_range.1,quadraticBeta_range.2]
  refine ⟨hint,hmin ▸ quad_rat_degree,hgt,?_,hseed,hy.1,hy.2.le,?_⟩
  · intro z hz hne
    rw [hmin] at hz
    change aeval z (quad.map (algebraMap ℤ ℚ))=0 at hz
    rw [Polynomial.aeval_map_algebraMap] at hz
    have hz' : z^2=4*z-2 := by
      simp [quad,Polynomial.aeval_def] at hz
      linear_combination hz
    exact quadratic_other_root_contracts hz' hne
  · rintro ⟨M,N,H⟩
    obtain ⟨n,hn,hreturn⟩ := quadratic_unbounded_returns M (max N 1)
    have hn0 : n≠0 := by omega
    obtain ⟨s,t,ht,hle,hdigits⟩ := H n (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn))
    have hB : 1<quadraticBeta^n := one_lt_pow₀ hgt hn0
    exact (not_le_of_gt (hreturn s t ht (periodic_digits_return hB hy hdigits))) hle

#print axioms quadratic_corollary1_refuted
#print axioms quadratic_unbounded_returns
#print axioms quadratic_other_root_contracts
#print axioms quadraticBeta_root
#print axioms quadraticBeta_range
#print axioms oddProduct_mod_two
#print axioms exists_large_inert_two_prime
#print axioms inert_return_pow_two
#print axioms quad_monic
#print axioms quad_rat_degree
#print axioms quad_rat_irreducible
#print axioms quad_eval
#print axioms quad_dvd_of_eval_zero
#print axioms eval_quad_greedy
#print axioms quad_remainder_diff
#print axioms quad_collision

end D5.S3.Arith.Recurrence.QuadraticPisotPeriod
