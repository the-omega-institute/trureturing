/- GID: D5/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual nongeometric gibonacci multipliers are excluded by independent squared characteristic roots or ordered unequal rational nonunit roots. -/

import D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
import Mathlib.Data.Finset.Sigma

namespace D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
open scoped BigOperators

/-- Vandermonde independence in a finite exponential panel, proved by finite differences. -/
theorem finite_power_sum_zero {K ι : Type*} [Field K] [DecidableEq ι]
    (S : Finset ι) (v : ι → K) (hv : Set.InjOn v (S:Set ι)) (c : ι → K)
    (H : ∀ n : ℕ, ∑ i ∈ S, c i*v i^n=0) :
    ∀ i ∈ S, c i=0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    have hvS : Set.InjOn v (S:Set ι) := by
      intro i hi j hj h
      exact hv (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) h
    have Hd (n : ℕ) : ∑ i ∈ S, (c i*(v i-v a))*v i^n=0 := by
      have hz : (∑ i ∈ insert a S, (c i*(v i-v a))*v i^n)=0 := by
        calc
          _ = (∑ i ∈ insert a S, c i*v i^(n+1)) -
            v a*(∑ i ∈ insert a S,c i*v i^n) := by
              rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              rw [pow_succ]
              ring
          _ = 0 := by rw [H,H,mul_zero,sub_zero]
      simpa [Finset.sum_insert ha] using hz
    have Hz (i : ι) (hi : i∈S) : c i=0 := by
      have hi' := ih hvS (fun j => c j*(v j-v a)) Hd i hi
      have hvne : v i-v a≠0 := by
        intro h
        have he := hv (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a S) (sub_eq_zero.mp h)
        exact ha (he ▸ hi)
      exact (mul_eq_zero.mp hi').resolve_right hvne
    have h0 := H 0
    simp only [pow_zero,mul_one,Finset.sum_insert ha] at h0
    have hsum : ∑ i ∈ S,c i=0 := Finset.sum_eq_zero Hz
    rw [hsum,add_zero] at h0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h0
    · exact Hz i hi

def ExpPanel (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (k+1)).sigma fun i => Finset.range (i+1)

def ExpBase {K : Type*} [Field K] (x y : K) (i : Σ _ : ℕ, ℕ) : K :=
  x^i.2 * y^(i.1-i.2)

def ExpCoeff {K : Type*} [Field K] (A B : K) (c : ℕ → K) (i : Σ _ : ℕ, ℕ) : K :=
  c i.1 * (i.1.choose i.2 : K) * A^i.2 * B^(i.1-i.2)

def IndepBases {K : Type*} [Field K] (x y : K) : Prop :=
  ∀ i j i' j' : ℕ, x^i*y^j=x^i'*y^j' → i=i' ∧ j=j'

theorem panel_injective {K : Type*} [Field K] (k : ℕ) (x y : K) (H : IndepBases x y) :
    Set.InjOn (ExpBase x y) (ExpPanel k : Set (Σ _ : ℕ, ℕ)) := by
  intro i hi j hj h
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  have hi' : u ≤ i := by simpa [ExpPanel,Finset.mem_sigma] using (Finset.mem_sigma.mp hi).2
  have hj' : v ≤ j := by simpa [ExpPanel,Finset.mem_sigma] using (Finset.mem_sigma.mp hj).2
  obtain ⟨hu,hrem⟩ := H u (i-u) v (j-v) h
  have hij : i=j := by omega
  subst j; subst v; rfl

theorem panel_expand {K : Type*} [Field K] (A B x y : K) (c : ℕ→K) (k n : ℕ) :
    (∑ i ∈ Finset.range (k+1), c i*(A*x^n+B*y^n)^i) =
      ∑ z ∈ ExpPanel k, ExpCoeff A B c z*(ExpBase x y z)^n := by
  unfold ExpPanel
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ExpCoeff,ExpBase,mul_pow,←pow_mul]
  rw [Nat.mul_comm n j,Nat.mul_comm n (i-j)]
  ring

theorem nontrivial_power_polynomial_impossible {K : Type*} [Field K] [CharZero K]
    (A B x y : K) (hA : A≠0) (hB : B≠0) (hI : IndepBases x y) (k : ℕ) (hk : 2≤k)
    (c : ℕ → K)
    (H : ∀ n : ℕ, A*(x^k)^n + B*(y^k)^n =
      ∑ i ∈ Finset.range (k+1), c i*(A*x^n+B*y^n)^i) : False := by
  let p : Σ _ : ℕ, ℕ := ⟨k,k⟩
  let q : Σ _ : ℕ, ℕ := ⟨k,0⟩
  let d (z : Σ _ : ℕ, ℕ) := ExpCoeff A B c z-(if z=p then A else 0)-(if z=q then B else 0)
  have hp : p∈ExpPanel k := by simp [p,ExpPanel,Finset.mem_sigma]
  have hq : q∈ExpPanel k := by simp [q,ExpPanel,Finset.mem_sigma]
  have Hd (n : ℕ) : ∑ z ∈ ExpPanel k, d z*(ExpBase x y z)^n=0 := by
    have h := (H n).trans (panel_expand A B x y c k n)
    unfold d
    simp only [sub_mul,Finset.sum_sub_distrib]
    have hs₁ : (∑ z ∈ ExpPanel k, (if z=p then A else 0)*(ExpBase x y z)^n)=A*(x^k)^n := by
      rw [Finset.sum_eq_single p]
      · simp [p,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hp]
    have hs₂ : (∑ z ∈ ExpPanel k, (if z=q then B else 0)*(ExpBase x y z)^n)=B*(y^k)^n := by
      rw [Finset.sum_eq_single q]
      · simp [q,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hq]
    rw [hs₁,hs₂,←h]
    ring
  have Hzero := finite_power_sum_zero (ExpPanel k) (ExpBase x y) (panel_injective k x y hI) d Hd
  have hpzero := Hzero p hp
  have hpq : p≠q := by simp [p,q]; omega
  have hc : c k≠0 := by
    intro hz
    simp [d,ExpCoeff,p,q,hpq,hz] at hpzero
    exact hA (by simpa using hpzero)
  let z : Σ _ : ℕ, ℕ := ⟨k,k-1⟩
  have hz : z∈ExpPanel k := by
    simp [z,ExpPanel,Finset.mem_sigma]
  have hzp : z≠p := by simp [z,p]; omega
  have hzq : z≠q := by simp [z,q]; omega
  have hcz := Hzero z hz
  have hchoose : k.choose (k-1)=k := by
    rw [Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right]
  simp only [d,hzp,hzq,ite_false,sub_zero,z,ExpCoeff,hchoose,show k-(k-1)=1 by omega,pow_one] at hcz
  have hkn : (k:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hkn) (pow_ne_zero _ hA)) hB) hcz

open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers

theorem gib_binet_of_roots {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (A B α β : K)
    (hα : α^2=(r:K)*α+(s:K)) (hβ : β^2=(r:K)*β+(s:K))
    (ha : (a:K)=A+B) (hb : (b:K)=A*α+B*β) (n : ℕ) :
    (gib a b r s n : K)=A*α^n+B*β^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using ha
  | one => simpa using hb
  | more n hn hn1 =>
    rw [gib_step,Int.cast_add,Int.cast_mul,Int.cast_mul,hn1,hn]
    rw [pow_add α n 1,pow_add β n 1,pow_add α n 2,pow_add β n 2]
    simp only [pow_one,hα,hβ]
    ring

theorem actual_nontrivial_multiplier_impossible {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (A B α β : K)
    (hα : α^2=(r:K)*α+(s:K)) (hβ : β^2=(r:K)*β+(s:K))
    (ha : (a:K)=A+B) (hb : (b:K)=A*α+B*β)
    (hA : A≠0) (hB : B≠0) (hI : IndepBases (α^2) (β^2)) (k : ℕ) (hk : 2≤k) :
    ¬ Admits K a b r s k := by
  rintro ⟨c,mask,H⟩
  let C : ℕ→K := fun i => if h : i<k+1 then c ⟨i,h⟩ else 0
  apply nontrivial_power_polynomial_impossible A B (α^2) (β^2) hA hB hI k hk C
  intro n
  have H' := H (2*n)
  have he : Even (2*n) := ⟨n,by ring⟩
  simp only [he.neg_one_pow,ite_self,mul_one] at H'
  rw [gib_binet_of_roots a b r s A B α β hα hβ ha hb (k*(2*n)),
      gib_binet_of_roots a b r s A B α β hα hβ ha hb (2*n)] at H'
  have hsum : ∑ i : Fin (k+1), c i*(A*α^(2*n)+B*β^(2*n))^i.val =
      ∑ i ∈ Finset.range (k+1), C i*(A*α^(2*n)+B*β^(2*n))^i := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [C,dite_eq_left i.isLt]
  rw [hsum] at H'
  simpa only [←pow_mul,Nat.mul_assoc,Nat.mul_left_comm k 2 n] using H'

theorem binet_coefficients {K : Type*} [Field K] [CharZero K]
    (a b : ℤ) (α β : K) (h : α≠β) :
    ∃ A B : K, (a:K)=A+B ∧ (b:K)=A*α+B*β := by
  refine ⟨((b:K)-(a:K)*β)/(α-β),((a:K)*α-(b:K))/(α-β),?_,?_⟩
  · field_simp [sub_ne_zero.mpr h]; ring
  · field_simp [sub_ne_zero.mpr h]; ring

theorem binet_coefficients_nonzero {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (A B α β : K)
    (hα : α^2=(r:K)*α+(s:K)) (hβ : β^2=(r:K)*β+(s:K))
    (ha : (a:K)=A+B) (hb : (b:K)=A*α+B*β)
    (hab : a≠0 ∨ b≠0) (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2)) :
    A≠0 ∧ B≠0 := by
  constructor
  · intro hz
    have ha' : (a:K)=B := by simpa [hz] using ha
    have hb' : (b:K)=B*β := by simpa [hz] using hb
    have hanz : a≠0 := by
      intro h
      have hB : B=0 := by simpa [h] using ha'.symm
      have hbz : b=0 := by exact_mod_cast (show (b:K)=0 by rw [hb',hB]; ring)
      exact (hab.resolve_left (fun hn => hn h)) hbz
    have hEq : (b:K)^2=(r:K)*(a:K)*(b:K)+(s:K)*(a:K)^2 := by
      rw [ha',hb']
      linear_combination B^2*hβ
    exact hng ⟨hanz,by exact_mod_cast hEq⟩
  · intro hz
    have ha' : (a:K)=A := by simpa [hz] using ha
    have hb' : (b:K)=A*α := by simpa [hz] using hb
    have hanz : a≠0 := by
      intro h
      have hA : A=0 := by simpa [h] using ha'.symm
      have hbz : b=0 := by exact_mod_cast (show (b:K)=0 by rw [hb',hA]; ring)
      exact (hab.resolve_left (fun hn => hn h)) hbz
    have hEq : (b:K)^2=(r:K)*(a:K)*(b:K)+(s:K)*(a:K)^2 := by
      rw [ha',hb']
      linear_combination A^2*hα
    exact hng ⟨hanz,by exact_mod_cast hEq⟩

/-- For actual non-geometric gibonacci data with independent squared characteristic
roots in the given field, the precise Eq.10 polynomial identity is impossible. -/
theorem actual_independent_roots_no_multiplier {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (α β : K)
    (hα : α^2=(r:K)*α+(s:K)) (hβ : β^2=(r:K)*β+(s:K)) (hd : α≠β)
    (hI : IndepBases (α^2) (β^2)) (hab : a≠0 ∨ b≠0)
    (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2)) (k : ℕ) (hk : 2≤k) :
    ¬ Admits K a b r s k := by
  obtain ⟨A,B,ha,hb⟩ := binet_coefficients a b α β hd
  obtain ⟨hA,hB⟩ := binet_coefficients_nonzero a b r s A B α β hα hβ ha hb hab hng
  exact actual_nontrivial_multiplier_impossible a b r s A B α β hα hβ ha hb hA hB hI k hk

theorem power_sum_annihilator {K ι : Type*} [Field K] [DecidableEq ι]
    (S W : Finset ι) (v c : ι→K)
    (H : ∀ n : ℕ, ∑ i ∈ S,c i*v i^n=0) (n : ℕ) :
    ∑ i ∈ S,c i*(∏ j ∈ W,(v i-v j))*v i^n=0 := by
  induction W using Finset.induction_on generalizing n with
  | empty => simp [H]
  | @insert a W ha ih =>
    calc
      _ = (∑ i ∈ S,c i*(∏ j ∈ W,(v i-v j))*v i^(n+1)) -
          v a*(∑ i ∈ S,c i*(∏ j ∈ W,(v i-v j))*v i^n) := by
            rw [Finset.mul_sum,←Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.prod_insert ha,pow_succ]
            ring
      _ = 0 := by rw [ih,ih,mul_zero,sub_zero]

def Isolated {K ι : Type*} [Field K] (S : Finset ι) (v : ι→K) (p : ι) : Prop :=
  ∀ i∈S, v i=v p → i=p

theorem isolated_coeff_zero {K ι : Type*} [Field K] [DecidableEq ι]
    (S : Finset ι) (v c : ι→K) (p : ι) (hp : p∈S) (hi : Isolated S v p)
    (H : ∀ n : ℕ, ∑ i ∈ S,c i*v i^n=0) : c p=0 := by
  have h := power_sum_annihilator S (S.erase p) v c H 0
  simp only [pow_zero,mul_one] at h
  rw [Finset.sum_eq_single p] at h
  · have hpne : (∏ j ∈ S.erase p,(v p-v j))≠0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hmem := Finset.mem_erase.mp hj
      intro hzero
      apply hmem.1
      apply hi j hmem.2
      exact (sub_eq_zero.mp hzero).symm
    exact (mul_eq_zero.mp h).resolve_right hpne
  · intro j hj hne
    have he : j∈S.erase p := Finset.mem_erase.mpr ⟨hne,hj⟩
    rw [Finset.prod_eq_zero he (by simp)]
    simp
  · simp [hp]

theorem ordered_panel_leading_isolated (x y : ℚ) (hy : 1<y) (hxy : y<x) (k : ℕ) :
    Isolated (ExpPanel k) (ExpBase x y) ⟨k,k⟩ := by
  intro i hi h
  rcases i with ⟨i,j⟩
  have hmem := Finset.mem_sigma.mp hi
  have hj : j ≤ i := by simpa using hmem.2
  have hiK : i ≤ k := by simpa using hmem.1
  have hx : 1<x := lt_trans hy hxy
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hle : x^j*y^(i-j) ≤ x^i := by
    calc
      _ ≤ x^j*x^(i-j) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hy0) (le_of_lt hxy) _) (pow_nonneg (le_of_lt hx0) _)
      _ = x^i := by rw [←pow_add]; congr 1; omega
  simp only [ExpBase,Nat.sub_self,pow_zero,mul_one] at h
  have hie : i=k := by
    by_contra hn
    have hlt : i<k := by omega
    exact (not_lt_of_ge (h ▸ hle)) (pow_lt_pow_right₀ hx hlt)
  subst i
  have hje : j=k := by
    by_contra hn
    have hpos : k-j≠0 := by omega
    have hh : x^j*y^(k-j) < x^k := by
      calc
        _ < x^j*x^(k-j) := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (le_of_lt hy0) hpos) (pow_pos hx0 _)
        _ = x^k := by rw [←pow_add]; congr 1; omega
    exact (ne_of_lt hh) h
  subst j
  rfl

theorem ordered_panel_mixed_isolated (x y : ℚ) (hy : 1<y) (hxy : y<x) (k : ℕ) (hk : 2≤k) :
    Isolated (ExpPanel k) (ExpBase x y) ⟨k,k-1⟩ := by
  intro i hi h
  rcases i with ⟨i,j⟩
  have hmem := Finset.mem_sigma.mp hi
  have hj : j ≤ i := by simpa using hmem.2
  have hiK : i ≤ k := by simpa using hmem.1
  have hx : 1<x := lt_trans hy hxy
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hle : x^j*y^(i-j) ≤ x^i := by
    calc
      _ ≤ x^j*x^(i-j) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hy0) (le_of_lt hxy) _) (pow_nonneg (le_of_lt hx0) _)
      _ = x^i := by rw [←pow_add]; congr 1; omega
  simp only [ExpBase,show k-(k-1)=1 by omega,pow_one] at h
  have hltmix : x^(k-1) < x^(k-1)*y := by
    simpa using mul_lt_mul_of_pos_left hy (pow_pos hx0 (k-1))
  have hie : i=k := by
    by_contra hn
    have hi' : i≤k-1 := by omega
    have hh := hle.trans (pow_le_pow_right₀ (le_of_lt hx) hi')
    exact (ne_of_lt (lt_of_le_of_lt hh hltmix)) h
  subst i
  by_cases hje : j=k
  · subst j
    simp at h
    have hlt : x^(k-1)*y < x^k := by
      calc
        _ < x^(k-1)*x := mul_lt_mul_of_pos_left hxy (pow_pos hx0 _)
        _ = x^k := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    exact False.elim ((ne_of_gt hlt) h)
  have hj' : j=k-1 := by
    by_contra hn
    have hp : 0<k-j-1 := by omega
    have hh : x^j*y^(k-j) < x^(k-1)*y := by
      calc
        _ = x^j*y^(k-j-1)*y := by
          conv_lhs => rw [show k-j=(k-j-1)+1 by omega,pow_succ]
          ring
        _ < x^j*x^(k-j-1)*y := mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (le_of_lt hy0) (ne_of_gt hp)) (pow_pos hx0 _)) hy0
        _ = x^(k-1)*y := by rw [←pow_add]; congr 2; omega
    exact (ne_of_lt hh) h
  subst j
  rfl

theorem isolated_power_polynomial_impossible {K : Type*} [Field K] [CharZero K]
    (A B x y : K) (hA : A≠0) (hB : B≠0) (k : ℕ) (hk : 2≤k)
    (hIp : Isolated (ExpPanel k) (ExpBase x y) ⟨k,k⟩)
    (hIz : Isolated (ExpPanel k) (ExpBase x y) ⟨k,k-1⟩)
    (c : ℕ → K)
    (H : ∀ n : ℕ, A*(x^k)^n + B*(y^k)^n =
      ∑ i ∈ Finset.range (k+1), c i*(A*x^n+B*y^n)^i) : False := by
  let p : Σ _ : ℕ, ℕ := ⟨k,k⟩
  let q : Σ _ : ℕ, ℕ := ⟨k,0⟩
  let d (z : Σ _ : ℕ, ℕ) := ExpCoeff A B c z-(if z=p then A else 0)-(if z=q then B else 0)
  have hp : p∈ExpPanel k := by simp [p,ExpPanel,Finset.mem_sigma]
  have hq : q∈ExpPanel k := by simp [q,ExpPanel,Finset.mem_sigma]
  have Hd (n : ℕ) : ∑ z ∈ ExpPanel k, d z*(ExpBase x y z)^n=0 := by
    have h := (H n).trans (panel_expand A B x y c k n)
    unfold d
    simp only [sub_mul,Finset.sum_sub_distrib]
    have hs₁ : (∑ z ∈ ExpPanel k, (if z=p then A else 0)*(ExpBase x y z)^n)=A*(x^k)^n := by
      rw [Finset.sum_eq_single p]
      · simp [p,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hp]
    have hs₂ : (∑ z ∈ ExpPanel k, (if z=q then B else 0)*(ExpBase x y z)^n)=B*(y^k)^n := by
      rw [Finset.sum_eq_single q]
      · simp [q,ExpBase]
      · intro z hz hne; simp [hne]
      · simp [hq]
    rw [hs₁,hs₂,←h]
    ring
  have hpzero := isolated_coeff_zero (ExpPanel k) (ExpBase x y) d p hp hIp Hd
  have hpq : p≠q := by simp [p,q]; omega
  have hc : c k≠0 := by
    intro hz
    simp [d,ExpCoeff,p,q,hpq,hz] at hpzero
    exact hA (by simpa using hpzero)
  let z : Σ _ : ℕ, ℕ := ⟨k,k-1⟩
  have hz : z∈ExpPanel k := by
    simp [z,ExpPanel,Finset.mem_sigma]
  have hzp : z≠p := by simp [z,p]; omega
  have hzq : z≠q := by simp [z,q]; omega
  have hcz := isolated_coeff_zero (ExpPanel k) (ExpBase x y) d z hz hIz Hd
  have hchoose : k.choose (k-1)=k := by
    rw [Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right]
  simp only [d,hzp,hzq,ite_false,sub_zero,z,ExpCoeff,hchoose,show k-(k-1)=1 by omega,pow_one] at hcz
  have hkn : (k:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hkn) (pow_ne_zero _ hA)) hB) hcz


theorem isolated_rat_cast {K : Type*} [Field K] [CharZero K] (k : ℕ) (x y : ℚ)
    (p : Σ _ : ℕ, ℕ) (H : Isolated (ExpPanel k) (ExpBase x y) p) :
    Isolated (ExpPanel k) (ExpBase (x:K) (y:K)) p := by
  intro i hi h
  apply H i hi
  apply Rat.cast_injective (α:=K)
  change (Rat.castHom K) (ExpBase x y i)=(Rat.castHom K) (ExpBase x y p)
  simp only [ExpBase,map_mul,map_pow,Rat.coe_castHom] at ⊢
  exact h

theorem actual_ordered_rational_roots_no_multiplier {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (α β : ℚ)
    (hα : α^2=(r:ℚ)*α+(s:ℚ)) (hβ : β^2=(r:ℚ)*β+(s:ℚ))
    (hβ1 : 1<β^2) (hab2 : β^2<α^2) (hab : a≠0 ∨ b≠0)
    (hng : ¬(a≠0 ∧ b^2=r*a*b+s*a^2)) (k : ℕ) (hk : 2≤k) :
    ¬ Admits K a b r s k := by
  have hαK : (α:K)^2=(r:K)*(α:K)+(s:K) := by
    have hh := congrArg (Rat.castHom K) hα
    simpa only [map_pow,map_mul,map_add,Rat.coe_castHom,Rat.cast_intCast] using hh
  have hβK : (β:K)^2=(r:K)*(β:K)+(s:K) := by
    have hh := congrArg (Rat.castHom K) hβ
    simpa only [map_pow,map_mul,map_add,Rat.coe_castHom,Rat.cast_intCast] using hh
  have hneq : (α:K)≠(β:K) := by
    intro h
    have he : α=β := Rat.cast_injective (α:=K) h
    rw [he] at hab2
    exact (lt_irrefl _ hab2)
  obtain ⟨A,B,ha,hb⟩ := binet_coefficients a b (α:K) (β:K) hneq
  obtain ⟨hA,hB⟩ := binet_coefficients_nonzero a b r s A B (α:K) (β:K) hαK hβK ha hb hab hng
  have hIp : Isolated (ExpPanel k) (ExpBase ((α:K)^2) ((β:K)^2)) ⟨k,k⟩ := by
    have H := isolated_rat_cast (K:=K) k (α^2) (β^2) ⟨k,k⟩
      (ordered_panel_leading_isolated (α^2) (β^2) hβ1 hab2 k)
    change Isolated (ExpPanel k) (ExpBase ((Rat.castHom K) α ^2) ((Rat.castHom K) β ^2)) _
    rw [←map_pow,←map_pow]
    exact H
  have hIz : Isolated (ExpPanel k) (ExpBase ((α:K)^2) ((β:K)^2)) ⟨k,k-1⟩ := by
    have H := isolated_rat_cast (K:=K) k (α^2) (β^2) ⟨k,k-1⟩
      (ordered_panel_mixed_isolated (α^2) (β^2) hβ1 hab2 k hk)
    change Isolated (ExpPanel k) (ExpBase ((Rat.castHom K) α ^2) ((Rat.castHom K) β ^2)) _
    rw [←map_pow,←map_pow]
    exact H
  rintro ⟨c,mask,H⟩
  let C : ℕ→K := fun i => if h : i<k+1 then c ⟨i,h⟩ else 0
  apply isolated_power_polynomial_impossible A B ((α:K)^2) ((β:K)^2) hA hB k hk hIp hIz C
  intro n
  have H' := H (2*n)
  have he : Even (2*n) := ⟨n,by ring⟩
  simp only [he.neg_one_pow,ite_self,mul_one] at H'
  rw [gib_binet_of_roots a b r s A B (α:K) (β:K) hαK hβK ha hb (k*(2*n)),
      gib_binet_of_roots a b r s A B (α:K) (β:K) hαK hβK ha hb (2*n)] at H'
  have hsum : ∑ i : Fin (k+1), c i*(A*(α:K)^(2*n)+B*(β:K)^(2*n))^i.val =
      ∑ i ∈ Finset.range (k+1), C i*(A*(α:K)^(2*n)+B*(β:K)^(2*n))^i := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [C,dite_eq_left i.isLt]
  rw [hsum] at H'
  simpa only [←pow_mul,Nat.mul_assoc,Nat.mul_left_comm k 2 n] using H'

end D5.S1.Recurrence.Glampe.GlampeNonTorsionMultipliers
