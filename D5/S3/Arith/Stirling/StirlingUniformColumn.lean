/- GID: D5/S3/Arith/Stirling/StirlingUniformColumn
   generality: G
   mirror-B: D5/B/S3/Arith/Stirling/StirlingUniformColumn
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Exact triangular residue permutation, actual complete homogeneous Stirling coefficients, Newton divisibility and all nonleading square-residue perturbation terms. The final finite coefficient bridge is explicit. -/
import D5.S3.Arith.Stirling.StirlingDyadicDominance
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.ModEq
open Finset
open scoped BigOperators Nat
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S3.Arith.Stirling.StirlingUniformColumn
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def triangle (i : ℕ) : ℕ := i*(i+1)/2

theorem twice_triangle (i : ℕ) : 2*triangle i = i*(i+1) := by
  have he : 2 ∣ i*(i+1) := by
    by_cases h : i%2=0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · have h' : (i+1)%2=0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h') _
  simp [triangle, Nat.mul_div_cancel' he]

private theorem triangle_le (i j : ℕ) (h : i ≤ j) : triangle i ≤ triangle j := by
  unfold triangle
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem triangle_injective_ordered (s i j : ℕ) (_hi : i < 2^s) (hj : j < 2^s)
    (hij : i ≤ j) (h : triangle i ≡ triangle j [MOD 2^s]) : i=j := by
  have ht : triangle i ≤ triangle j := triangle_le i j hij
  have hd : 2^s ∣ triangle j-triangle i := (Nat.modEq_iff_dvd' ht).mp h
  have hdd : 2^(s+1) ∣ 2*(triangle j-triangle i) := by
    obtain ⟨v,hv⟩ := hd
    use v
    rw [hv,pow_succ]
    ring
  have he : 2*(triangle j-triangle i) = (j-i)*(j+i+1) := by
    rw [Nat.mul_sub_left_distrib,twice_triangle,twice_triangle]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [Nat.add_sub_cancel_left]
    have hsum : (i+d)*(i+d+1) = i*(i+1)+d*(i+d+i+1) := by ring
    omega
  rw [he] at hdd
  by_contra hne
  have hlt : i<j := by omega
  have h₁ : 0 < j-i := by omega
  have h₂ : 0 < j+i+1 := by omega
  have h₃ : j-i < 2^(s+1) := by rw [pow_succ]; omega
  have h₄ : j+i+1 < 2^(s+1) := by rw [pow_succ]; omega
  by_cases ho : Odd (j-i)
  · exact (not_le_of_gt h₄) (Nat.le_of_dvd h₂ ((Nat.coprime_two_left.mpr ho).pow_left _ |>.dvd_of_dvd_mul_left hdd))
  · have ho' : Odd (j+i+1) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    exact (not_le_of_gt h₃) (Nat.le_of_dvd h₁ ((Nat.coprime_two_left.mpr ho').pow_left _ |>.dvd_of_dvd_mul_right hdd))

theorem triangle_residue_injective (s : ℕ) :
    Function.Injective (fun i : Fin (2^s) => (⟨triangle i.val % (2^s), Nat.mod_lt _ (by positivity)⟩ : Fin (2^s))) := by
  intro i j h
  have hm : triangle i.val ≡ triangle j.val [MOD 2^s] := congrArg Fin.val h
  apply Fin.ext
  rcases le_total i.val j.val with hij | hij
  · exact triangle_injective_ordered s i.val j.val i.isLt j.isLt hij hm
  · exact (triangle_injective_ordered s j.val i.val j.isLt i.isLt hij hm.symm).symm

noncomputable def triangleResidue (s : ℕ) : Fin (2^s) ≃ Fin (2^s) :=
  Equiv.ofBijective _ ⟨triangle_residue_injective s, Finite.injective_iff_surjective.mp (triangle_residue_injective s)⟩

private theorem sum_congruent {a : ℕ} {f g : ℕ → ℕ} (S : Finset ℕ)
    (h : ∀ i ∈ S, f i ≡ g i [MOD a]) : (∑ i ∈ S, f i) ≡ ∑ i ∈ S, g i [MOD a] := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Nat.ModEq.refl _
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem dyadic_power_sum (s d : ℕ) : 2^s ∣ ∑ i ∈ range (2^(s+1)), i^d := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : 2^(s+1+1) = 2^(s+1)+2^(s+1) := by rw [pow_succ]; omega
    rw [hsplit,sum_range_add]
    let L := 2^(s+1)
    have hcong : (∑ i ∈ range L, i^d) ≡ (∑ i ∈ range L, (L+i)^d) [MOD L] := by
      apply sum_congruent
      intro i hi
      have hz : 0 ≡ L [MOD L] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl L)).symm
      simpa using (hz.add (Nat.ModEq.refl i)).pow d
    have hdouble : L ∣ 2*(∑ i ∈ range L, i^d) := by
      obtain ⟨a,ha⟩ := ih
      use a
      change 2*(∑ i ∈ range (2^(s+1)), i^d) = 2^(s+1)*a
      rw [ha,pow_succ]
      ring
    have hs : (2*(∑ i ∈ range L, i^d)) ≡
      (∑ i ∈ range L, i^d) + (∑ i ∈ range L, (L+i)^d) [MOD L] := by
      rw [two_mul]
      exact (Nat.ModEq.refl _).add hcong
    exact Nat.modEq_zero_iff_dvd.mp (hs.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdouble))


def homCoeff : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | x::xs, n => ∑ i ∈ range (n+1), x^i * homCoeff xs (n-i)

theorem homCoeff_zero (xs : List ℕ) : homCoeff xs 0 = 1 := by
  induction xs with
  | nil => simp [homCoeff]
  | cons x xs ih => simp [homCoeff, ih]

theorem homCoeff_succ (x : ℕ) (xs : List ℕ) (n : ℕ) :
    homCoeff (x::xs) (n+1) = x*homCoeff (x::xs) n + homCoeff xs (n+1) := by
  simp only [homCoeff]
  rw [sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,pow_succ,Nat.add_sub_add_right,mul_comm _ x]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring

def columnCarrier : ℕ → List ℕ
  | 0 => []
  | k+1 => (k+1)::columnCarrier k

theorem actual_stirling_coefficient (k d : ℕ) :
    homCoeff (columnCarrier k) d = Nat.stirlingSecond (k+d) k := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d => simp [columnCarrier,homCoeff,Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    induction d with
    | zero => simp [homCoeff_zero,Nat.stirlingSecond_self]
    | succ d idh =>
      rw [columnCarrier,homCoeff_succ, ← columnCarrier, idh, ih]
      have he : k+1+(d+1) = (k+1+d)+1 := by omega
      rw [he,Nat.stirlingSecond_succ_succ]
      congr 1
      rw [show k+(d+1)=k+1+d by omega]


private theorem sum_modEq_fin {s a : ℕ} {f g : Fin s → ℕ}
    (h : ∀ i, f i ≡ g i [MOD a]) : (∑ i, f i) ≡ ∑ i, g i [MOD a] := by
  have hh : ∀ (S : Finset (Fin s)), (∑ i ∈ S, f i) ≡ ∑ i ∈ S, g i [MOD a] := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Nat.ModEq.refl _
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (h i).add ih
  exact hh univ

theorem triangular_power_sum (s d : ℕ) :
    2^s ∣ ∑ i ∈ range (2^(s+1)), (triangle i)^d := by
  let e := triangleResidue (s+1)
  have hm : ∀ i : Fin (2^(s+1)), triangle i.val ≡ (e i).val [MOD 2^s] := by
    intro i
    have he : (e i).val = triangle i.val % (2^(s+1)) := rfl
    rw [he]
    have h0 : triangle i.val ≡ triangle i.val % (2^(s+1)) [MOD 2^(s+1)] := by
      simp [Nat.ModEq]
    exact h0.of_dvd (by rw [pow_succ]; exact dvd_mul_right _ _)
  have hp : (∑ i : Fin (2^(s+1)), (triangle i.val)^d) ≡
      (∑ i : Fin (2^(s+1)), (e i).val^d) [MOD 2^s] := sum_modEq_fin (fun i => (hm i).pow d)
  have hr : (∑ i : Fin (2^(s+1)), (e i).val^d) = ∑ i : Fin (2^(s+1)), i.val^d :=
    Equiv.sum_comp e (fun i => i.val^d)
  rw [hr] at hp
  simp only [Fin.sum_univ_eq_sum_range (fun i => triangle i ^ d), Fin.sum_univ_eq_sum_range (fun i => i^d)] at hp
  exact Nat.modEq_zero_iff_dvd.mp (hp.trans (Nat.modEq_zero_iff_dvd.mpr (dyadic_power_sum s d)))

theorem square_power_sum (s d : ℕ) :
    2^s ∣ ∑ i ∈ range (2^(s+1)), (i^2)^d := by
  simpa only [← pow_mul] using dyadic_power_sum s (2*d)

def listPowerSum (xs : List ℕ) (d : ℕ) : ℕ := (xs.map (fun x => x^d)).sum

def newtonSum (xs : List ℕ) (n : ℕ) : ℕ :=
    ∑ i ∈ range n, listPowerSum xs (i+1) * homCoeff xs (n-1-i)

private theorem newton_sum_succ (x : ℕ) (xs : List ℕ) (n : ℕ) :
    newtonSum (x::xs) (n+1) =
      x*newtonSum (x::xs) n + x*homCoeff (x::xs) n + newtonSum xs (n+1) := by
  simp only [newtonSum, listPowerSum, List.map_cons,List.sum_cons,add_mul,Nat.add_sub_cancel]
  rw [sum_add_distrib,sum_add_distrib]
  have h₁ :
      (∑ i ∈ range (n+1), x^(i+1)*homCoeff (x::xs) (n-i)) =
      x*(∑ i ∈ range n, x^(i+1)*homCoeff (x::xs) (n-1-i)) + x*homCoeff (x::xs) n := by
    rw [sum_range_succ',mul_sum]
    simp only [Nat.zero_add,pow_one,Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro i hi
    have he : n-(i+1)=n-1-i := by omega
    rw [he,pow_succ]
    ring
  have h₂ :
      (∑ i ∈ range (n+1), (List.map (fun y => y^(i+1)) xs).sum*homCoeff (x::xs) (n-i)) =
      x*(∑ i ∈ range n, (List.map (fun y => y^(i+1)) xs).sum*homCoeff (x::xs) (n-1-i)) +
      (∑ i ∈ range (n+1), (List.map (fun y => y^(i+1)) xs).sum*homCoeff xs (n-i)) := by
    rw [sum_range_succ,sum_range_succ,mul_sum]
    simp only [Nat.sub_self,homCoeff_zero,mul_one]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have he : n-i = (n-1-i)+1 := by have hi' := mem_range.mp hi; omega
    rw [he,homCoeff_succ]
    ring
  rw [h₁,h₂,mul_add]
  ring

theorem actual_newton_identity (xs : List ℕ) (n : ℕ) : n*homCoeff xs n = newtonSum xs n := by
  induction xs generalizing n with
  | nil => simp [newtonSum,listPowerSum,homCoeff]
  | cons x xs ih =>
    induction n with
    | zero => simp [newtonSum]
    | succ n hn =>
      rw [newton_sum_succ,← hn,← ih,homCoeff_succ]
      ring


private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def triangularCarrier (s : ℕ) : List ℕ := (List.range (2^(s+1))).map triangle
def squaredCarrier (s : ℕ) : List ℕ := (List.range (2^(s+1))).map (fun i => i^2)

theorem triangle_carrier_power_sum (s d : ℕ) : 2^s ∣ listPowerSum (triangularCarrier s) d := by
  simpa only [listPowerSum,triangularCarrier,List.map_map,Function.comp_def,list_range_sum]
    using triangular_power_sum s d

theorem square_carrier_power_sum (s d : ℕ) : 2^s ∣ listPowerSum (squaredCarrier s) d := by
  simpa only [listPowerSum,squaredCarrier,List.map_map,Function.comp_def,list_range_sum]
    using square_power_sum s d

theorem homCoeff_newton_dvd (xs : List ℕ) (n s : ℕ)
    (h : ∀ d, 0<d → 2^s ∣ listPowerSum xs d) :
    2^s ∣ n*homCoeff xs n := by
  rw [actual_newton_identity,newtonSum]
  apply dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (h (i+1) (by omega)) _

theorem homCoeff_scale (xs : List ℕ) (p n : ℕ) :
    homCoeff (xs.map (fun x => p*x)) n = p^n * homCoeff xs n := by
  induction xs generalizing n with
  | nil =>
    simp only [List.map_nil,homCoeff]
    split
    · subst n; simp
    · simp
  | cons x xs ih =>
    simp only [List.map_cons,homCoeff,ih,mul_pow]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by have h := mem_range.mp hi; omega
    have he : i+(n-i)=n := by omega
    calc
      p^i*x^i*(p^(n-i)*homCoeff xs (n-i)) =
          p^(i+(n-i))*(x^i*homCoeff xs (n-i)) := by rw [pow_add]; ring
      _ = _ := by rw [he]

def oddSquarePerturbation (s : ℕ) : List ℕ := (triangularCarrier s).map (fun x => 8*x)
def evenSquarePerturbation (s : ℕ) : List ℕ := (squaredCarrier s).map (fun x => 4*x)

theorem odd_perturbation_arithmetic (s a : ℕ) :
    2^(3*a+s) ∣ a*homCoeff (oddSquarePerturbation s) a := by
  rw [oddSquarePerturbation,homCoeff_scale]
  have he : a*(8^a*homCoeff (triangularCarrier s) a) =
      2^(3*a)*(a*homCoeff (triangularCarrier s) a) := by
    rw [pow_mul]
    ring
  rw [he,pow_add]
  exact Nat.mul_dvd_mul_left _ (homCoeff_newton_dvd _ _ _ (fun d _ => triangle_carrier_power_sum s d))

theorem even_perturbation_arithmetic (s a : ℕ) :
    2^(2*a+s) ∣ a*homCoeff (evenSquarePerturbation s) a := by
  rw [evenSquarePerturbation,homCoeff_scale]
  have he : a*(4^a*homCoeff (squaredCarrier s) a) =
      2^(2*a)*(a*homCoeff (squaredCarrier s) a) := by
    rw [pow_mul]
    ring
  rw [he,pow_add]
  exact Nat.mul_dvd_mul_left _ (homCoeff_newton_dvd _ _ _ (fun d _ => square_carrier_power_sum s d))

theorem odd_perturbation_valuation (s a : ℕ) (ha : a≠0)
    (hc : homCoeff (oddSquarePerturbation s) a ≠ 0) :
    3*a+s ≤ padicValNat 2 a+padicValNat 2 (homCoeff (oddSquarePerturbation s) a) := by
  have h := (padicValNat_dvd_iff _ _).mp (odd_perturbation_arithmetic s a)
  rw [padicValNat.mul ha hc] at h
  exact h.resolve_left (mul_ne_zero ha hc)

theorem even_perturbation_valuation (s a : ℕ) (ha : a≠0)
    (hc : homCoeff (evenSquarePerturbation s) a ≠ 0) :
    2*a+s ≤ padicValNat 2 a+padicValNat 2 (homCoeff (evenSquarePerturbation s) a) := by
  have h := (padicValNat_dvd_iff _ _).mp (even_perturbation_arithmetic s a)
  rw [padicValNat.mul ha hc] at h
  exact h.resolve_left (mul_ne_zero ha hc)


open D5.S3.Arith.Stirling.StirlingDyadicDominance in
private theorem weight_ones (s : ℕ) : weight (2^s-1) = s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have he : (2^(s+1)-1 : ℕ) = 1*2^s+(2^s-1) := by
      rw [pow_succ]
      have hp : 0 < (2^s : ℕ) := by positivity
      omega
    have hlt : 2^s-1 < (2^s : ℕ) := by
      have hp : 0 < (2^s : ℕ) := by positivity
      omega
    rw [he,weight_block _ _ _ hlt,ih]
    have h : weight 1 = 1 := by decide
    omega

open D5.S3.Arith.Stirling.StirlingDyadicDominance in
private theorem weight_three_pow_sub_two (s : ℕ) (hs : 0<s) :
    weight (3*2^s-2) = s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  have hp : 0 < 2^u := by positivity
  have he : (3*2^(u+1)-2 : ℕ) = ((2*2^u+(2^u-1))*2) := by
    rw [pow_succ]; omega
  rw [he]
  have hh := weight_block (2*2^u+(2^u-1)) 0 1 (by decide)
  simp only [pow_one,add_zero] at hh
  have hz : weight 0 = 0 := by decide
  rw [hz,add_zero] at hh
  rw [hh,weight_block _ _ _ (by omega),weight_ones]
  have h : weight 2 = 1 := by decide
  omega

open D5.S3.Arith.Stirling.StirlingDyadicDominance in
theorem actual_baseline_choose (s t : ℕ) (hs : 1≤s) :
    padicValNat 2 ((t*2^(s+2)+(2^(s+1)-1)+(2^s-1)).choose (2^s-1)) = s+1 := by
  have hp : 0 < 2^s := by positivity
  have he : t*2^(s+2)+(2^(s+1)-1)+(2^s-1) =
      t*2^(s+2)+(3*2^s-2) := by rw [pow_succ 2 s]; omega
  have hsmall₁ : 2^(s+1)-1 < (2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1)]
    have hp : 0 < (2^(s+1) : ℕ) := by positivity
    omega
  have hsmall₂ : 3*2^s-2 < (2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1),pow_succ 2 s]; omega
  have h := carry (t*2^(s+2)+(2^(s+1)-1)) (2^s-1)
  have hw₁ := weight_block t (2^(s+1)-1) (s+2) hsmall₁
  have hw₂ := weight_block t (3*2^s-2) (s+2) hsmall₂
  rw [weight_ones] at hw₁
  rw [weight_three_pow_sub_two s (by omega)] at hw₂
  rw [hw₁,weight_ones] at h
  rw [he,hw₂] at h
  rw [he]
  omega


open D5.S3.Arith.Stirling.StirlingDyadicDominance in
theorem weight_complement (s a : ℕ) (ha : a < 2^s) :
    weight (2^s-1-a)+weight a=s := by
  induction s generalizing a with
  | zero =>
    have he : a=0 := by simpa using ha
    subst a
    decide
  | succ s ih =>
    have hb : a/2 < (2^s : ℕ) := by rw [pow_succ] at ha; omega
    have hp : 0<(2^s : ℕ) := by positivity
    have hr : a%2<2 := Nat.mod_lt _ (by decide)
    have he : 2^(s+1)-1-a = (2^s-1-a/2)*2^1+(1-a%2) := by
      rw [pow_succ 2 s,pow_one]
      have hdiv := Nat.mod_add_div a 2
      omega
    have he' : a = (a/2)*2^1+a%2 := by
      rw [pow_one]
      have hdiv := Nat.mod_add_div a 2
      omega
    have hw := weight_block (a/2) (a%2) 1 (by simpa using hr)
    rw [← he'] at hw
    rw [he,weight_block _ _ _ (by simp),hw]
    have hi := ih (a/2) hb
    have hlow : weight (1-a%2)+weight (a%2)=1 := by
      have hrc : a%2=0 ∨ a%2=1 := by omega
      rcases hrc with hrc|hrc <;> rw [hrc] <;> decide
    omega

def anchorIndex (s t : ℕ) : ℕ := t*2^(s+2)+(2^(s+1)-1)
def perturbBinomial (s t a b : ℕ) : ℕ :=
  (anchorIndex s t-b+2^s-1).choose (2^s+a-1)

private theorem perturb_index_arithmetic (s t a b : ℕ) (hab : a+b+1 < 2^s) :
    anchorIndex s t-a-b = t*2^(s+2)+(2^(s+1)-1-(a+b)) ∧
    anchorIndex s t-b+2^s-1 = t*2^(s+2)+(2*2^s+(2^s-1-(b+1))) ∧
    anchorIndex s t-a-b+(2^s+a-1) = anchorIndex s t-b+2^s-1 := by
  unfold anchorIndex
  rw [pow_succ 2 s]
  constructor
  · omega
  constructor <;> omega

open D5.S3.Arith.Stirling.StirlingDyadicDominance in
theorem perturb_choose_positive (s t a b : ℕ) (ha : 0<a) (hab : a+b+1<2^s) :
    1 ≤ padicValNat 2 (perturbBinomial s t a b) := by
  rcases perturb_index_arithmetic s t a b hab with ⟨h₁,h₂,h₃⟩
  have hp : 0<(2^s : ℕ) := by positivity
  have hab' : a+b<2^(s+1) := by rw [pow_succ]; omega
  have hlow₁ : 2^(s+1)-1-(a+b)<(2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1),pow_succ 2 s]; omega
  have hlow₂ : 2*2^s+(2^s-1-(b+1)) < (2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1),pow_succ 2 s]; omega
  have hlow₃ : 2^s-1-(b+1)<(2^s : ℕ) := by omega
  have hbot : 2^s+a-1=1*2^s+(a-1) := by omega
  have hw₂ := weight_block 2 (2^s-1-(b+1)) s hlow₃
  have hw₁ : weight 1=1 := by decide
  have hw2 : weight 2=1 := by decide
  rw [hw2] at hw₂
  have hc := carry (anchorIndex s t-a-b) (2^s+a-1)
  rw [h₃,h₁,h₂,hbot,weight_block _ _ _ hlow₁,weight_block _ _ _ hlow₂,
      weight_block 1 (a-1) s (by omega),hw₁,hw₂] at hc
  have hcomp₁ := weight_complement (s+1) (a+b) hab'
  have hcomp₂ := weight_complement s (b+1) (by omega)
  have hc' := carry (b+1) (a-1)
  rw [show b+1+(a-1)=a+b by omega] at hc'
  unfold perturbBinomial
  rw [h₂,hbot]
  omega

open D5.S3.Arith.Stirling.StirlingDyadicDominance in
theorem perturb_choose_zero (s t b : ℕ) (hb : b+1<2^s) :
    s ≤ padicValNat 2 (perturbBinomial s t 0 b)+b := by
  rcases perturb_index_arithmetic s t 0 b (by simpa using hb) with ⟨h₁,h₂,h₃⟩
  simp only [Nat.sub_zero,zero_add,add_zero] at h₁ h₂ h₃
  have hp : 0<(2^s : ℕ) := by positivity
  have hb' : b<2^(s+1) := by rw [pow_succ]; omega
  have hlow₁ : 2^(s+1)-1-b < (2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1),pow_succ 2 s]; omega
  have hlow₂ : 2*2^s+(2^s-1-(b+1)) < (2^(s+2) : ℕ) := by
    rw [pow_succ 2 (s+1),pow_succ 2 s]; omega
  have hlow₃ : 2^s-1-(b+1)<(2^s : ℕ) := by omega
  have hw₂ := weight_block 2 (2^s-1-(b+1)) s hlow₃
  have hw2 : weight 2=1 := by decide
  rw [hw2] at hw₂
  have hc := carry (anchorIndex s t-b) (2^s-1)
  rw [h₃,h₂,h₁,weight_block _ _ _ hlow₁,weight_block _ _ _ hlow₂,
      weight_ones,hw₂] at hc
  have hcomp₁ := weight_complement (s+1) b hb'
  have hcomp₂ := weight_complement s (b+1) hb
  have hbw : weight b ≤ b := Nat.digit_sum_le 2 b
  unfold perturbBinomial
  simp only [add_zero]
  rw [h₂]
  omega


private theorem pow_two_ge_succ (v : ℕ) : v+1 ≤ 2^v := by
  induction v with
  | zero => decide
  | succ v ih => rw [pow_succ]; omega

private theorem val_lt_positive (a : ℕ) (ha : 0<a) : padicValNat 2 a +1 ≤ a := by
  exact (pow_two_ge_succ _).trans (Nat.le_of_dvd ha pow_padicValNat_dvd)

private theorem odd_perturbation_trivial (s a : ℕ) :
    2^(3*a) ∣ homCoeff (oddSquarePerturbation s) a := by
  rw [oddSquarePerturbation,homCoeff_scale,pow_mul]
  exact dvd_mul_right _ _

private theorem even_perturbation_trivial (s a : ℕ) :
    2^(2*a) ∣ homCoeff (evenSquarePerturbation s) a := by
  rw [evenSquarePerturbation,homCoeff_scale,pow_mul]
  exact dvd_mul_right _ _

def perturbCoeff (s t a b : ℕ) : ℕ :=
  homCoeff (oddSquarePerturbation (s-1)) a *
    homCoeff (evenSquarePerturbation (s-1)) b * perturbBinomial s t a b

/-- Every non-leading actual integer perturbation coefficient is divisible by
    one more power of two than the leading coefficient. -/
theorem all_nonleading_perturbations (s t a b : ℕ) (hs : 2≤s)
    (hab : a+b>0) : 2^(s+2) ∣ perturbCoeff s t a b := by
  by_cases hlarge : s+2 ≤ 3*a+2*b
  · have hE := odd_perturbation_trivial (s-1) a
    have hD := even_perturbation_trivial (s-1) b
    have hED : 2^(3*a+2*b) ∣
        homCoeff (oddSquarePerturbation (s-1)) a*homCoeff (evenSquarePerturbation (s-1)) b := by
      rw [pow_add]
      exact Nat.mul_dvd_mul hE hD
    exact (Nat.pow_dvd_pow 2 hlarge).trans (dvd_mul_of_dvd_left hED _)
  · have hpow : s+2 ≤ 2^s := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [pow_add]
      have h := pow_two_ge_succ u
      norm_num
      omega
    have hsmall : a+b+1<2^s := by omega
    let E := homCoeff (oddSquarePerturbation (s-1)) a
    let D := homCoeff (evenSquarePerturbation (s-1)) b
    let C := perturbBinomial s t a b
    change 2^(s+2) ∣ E*D*C
    by_cases hE : E=0
    · simp [hE]
    by_cases hD : D=0
    · simp [hD]
    by_cases hC : C=0
    · simp [hC]
    apply (padicValNat_dvd_iff _ _).mpr
    right
    rw [padicValNat.mul (mul_ne_zero hE hD) hC,padicValNat.mul hE hD]
    by_cases ha : a=0
    · have hb : 0<b := by omega
      have hD' := even_perturbation_valuation (s-1) b (by omega) hD
      change 2*b+(s-1) ≤ padicValNat 2 b+padicValNat 2 D at hD'
      have hv := val_lt_positive b hb
      have hc := perturb_choose_zero s t b (by omega)
      have he : C=perturbBinomial s t 0 b := by simp [C,ha]
      rw [← he] at hc
      omega
    · have hE' := odd_perturbation_valuation (s-1) a ha hE
      change 3*a+(s-1) ≤ padicValNat 2 a+padicValNat 2 E at hE'
      have hv := val_lt_positive a (by omega)
      have hc := perturb_choose_positive s t a b (by omega) hsmall
      change 1≤padicValNat 2 C at hc
      omega

/-- The actual coefficient sum in the square-residue expansion has exact
    expected modulo residue, independently of the written expansion bridge. -/
def perturbationFamily (s t : ℕ) : Finset (ℕ × ℕ) :=
  ((range (anchorIndex s t+1)).product (range (anchorIndex s t+1))).filter
    (fun ab => ab.1+ab.2≤anchorIndex s t)

def squareResidueSum (s t : ℕ) : ℕ :=
  ∑ ab ∈ perturbationFamily s t, perturbCoeff s t ab.1 ab.2

theorem actual_perturbation_sum_congruence (s t : ℕ) (hs : 2≤s) :
    squareResidueSum s t ≡ (anchorIndex s t+2^s-1).choose (2^s-1) [MOD 2^(s+2)] := by
  have hm : (0,0) ∈ perturbationFamily s t := by
    simp [perturbationFamily]
  have hzero : perturbCoeff s t 0 0 = (anchorIndex s t+2^s-1).choose (2^s-1) := by
    simp [perturbCoeff,perturbBinomial,homCoeff_zero]
  have hd : 2^(s+2) ∣
      ∑ ab ∈ (perturbationFamily s t).erase (0,0), perturbCoeff s t ab.1 ab.2 := by
    apply dvd_sum
    intro ab hab
    have hn := (mem_erase.mp hab).1
    have hpos : ab.1+ab.2>0 := by
      by_contra hc
      have hab0 : ab.1=0 ∧ ab.2=0 := by omega
      exact hn (Prod.ext hab0.1 hab0.2)
    exact all_nonleading_perturbations s t ab.1 ab.2 hs hpos
  unfold squareResidueSum
  rw [← sum_erase_add _ _ hm,hzero]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add
    (Nat.ModEq.refl ((anchorIndex s t+2^s-1).choose (2^s-1)))


private theorem valuation_preserved {d x y : ℕ} (hy : y≠0)
    (hv : padicValNat 2 y=d) (hm : x ≡ y [MOD 2^(d+1)]) :
    padicValNat 2 x=d := by
  have hdy : 2^d ∣ y := (padicValNat_dvd_iff _ _).mpr (Or.inr (by omega))
  have hndy : ¬ 2^(d+1) ∣ y := by
    intro hh
    have h := ((padicValNat_dvd_iff _ _).mp hh).resolve_left hy
    omega
  have hm' : x ≡ y [MOD 2^d] := hm.of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hdx : 2^d ∣ x := Nat.modEq_zero_iff_dvd.mp
      (hm'.trans (Nat.modEq_zero_iff_dvd.mpr hdy))
  have hndx : ¬ 2^(d+1)∣x := by
    intro h
    exact hndy (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hx : x≠0 := by intro he; simp [he] at hndx
  have h₁ := ((padicValNat_dvd_iff _ _).mp hdx).resolve_left hx
  have h₂ : ¬ d+1 ≤ padicValNat 2 x := by
    intro h
    exact hndx ((padicValNat_dvd_iff _ _).mpr (Or.inr h))
  omega

theorem actual_square_residue_valuation (s t : ℕ) (hs : 2≤s) :
    padicValNat 2 (squareResidueSum s t)=s+1 := by
  have hbase := actual_baseline_choose s t (by omega)
  change padicValNat 2 ((anchorIndex s t+(2^s-1)).choose (2^s-1))=s+1 at hbase
  have he : anchorIndex s t+(2^s-1)=anchorIndex s t+2^s-1 := by
    have hp : 0<(2^s : ℕ) := by positivity
    omega
  rw [he] at hbase
  have hne : ((anchorIndex s t+2^s-1).choose (2^s-1))≠0 := by
    exact Nat.choose_ne_zero (by omega)
  exact valuation_preserved hne hbase (actual_perturbation_sum_congruence s t hs)

def uniformIndex (s t : ℕ) : ℕ := (t+1)*2^(s+3)-1

theorem uniform_index_odd (s t : ℕ) : uniformIndex s t % 2 = 1 := by
  unfold uniformIndex
  have hp : 0 < (2^(s+2) : ℕ) := by positivity
  rw [pow_succ 2 (s+2),← mul_assoc]
  have he : 0 < (t+1)*2^(s+2) := by positivity
  omega

/-- Consumer for the full written finite coefficient bridge. The bridge is
    deliberately an explicit premise, while every arithmetic coefficient
    valuation and the actual Stirling coefficient model above are native. -/
theorem uniform_stirling_of_explicit_coefficient_bridge (s t : ℕ) (hs : 2≤s)
    (bridge : Nat.stirlingSecond (uniformIndex s t) (2^(s+2)) ≡
      2^(s+1)*uniformIndex s t*squareResidueSum s t [MOD 2^(2*s+3)]) :
    padicValNat 2 (Nat.stirlingSecond (uniformIndex s t) (2^(s+2)))=2*s+2 := by
  have hn : uniformIndex s t ≠ 0 := by
    have hp := uniform_index_odd s t
    omega
  have hvn : padicValNat 2 (uniformIndex s t)=0 := by
    by_contra h
    have hd : 2^1 ∣ uniformIndex s t :=
      (padicValNat_dvd_iff _ _).mpr (Or.inr (by omega))
    have hp := uniform_index_odd s t
    simp only [pow_one] at hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  have hv := actual_square_residue_valuation s t hs
  have hR : squareResidueSum s t≠0 := by
    intro he
    simp [he] at hv
  have hP : (2^(s+1) : ℕ)≠0 := by positivity
  have hvP : padicValNat 2 (2^(s+1))=s+1 := padicValNat.prime_pow _
  have hz : 2^(s+1)*uniformIndex s t*squareResidueSum s t≠0 :=
    mul_ne_zero (mul_ne_zero hP hn) hR
  have hval : padicValNat 2 (2^(s+1)*uniformIndex s t*squareResidueSum s t)=2*s+2 := by
    rw [padicValNat.mul (mul_ne_zero hP hn) hR,padicValNat.mul hP hn,hvP,hvn,hv]
    omega
  exact valuation_preserved hz hval bridge

end D5.S3.Arith.Stirling.StirlingUniformColumn
