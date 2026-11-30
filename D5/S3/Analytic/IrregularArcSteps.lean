/- GID: D5/S3/Analytic/IrregularArcSteps
   generality: G
   mirror-B: D5/B/S3/Analytic/IrregularArcSteps
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: certify sharp speed recovery from four unordered unsigned positions -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Analytic.IrregularArcSteps

abbrev I := Fin 4

private def four {α : Type*} (a b c d : α) (i : I) : α :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d

def time : I → ℤ := four 0 1 2 5

def chooseSign (mask : Fin 16) (i : I) : ℤ := if mask.val.testBit i.val then 1 else -1

private def orders : Array (Array I) := #[
  (#[0, 1, 2, 3]), (#[0, 1, 3, 2]), (#[0, 2, 1, 3]),
  (#[0, 2, 3, 1]), (#[0, 3, 1, 2]), (#[0, 3, 2, 1]),
  (#[1, 0, 2, 3]), (#[1, 0, 3, 2]), (#[1, 2, 0, 3]),
  (#[1, 2, 3, 0]), (#[1, 3, 0, 2]), (#[1, 3, 2, 0]),
  (#[2, 0, 1, 3]), (#[2, 0, 3, 1]), (#[2, 1, 0, 3]),
  (#[2, 1, 3, 0]), (#[2, 3, 0, 1]), (#[2, 3, 1, 0]),
  (#[3, 0, 1, 2]), (#[3, 0, 2, 1]), (#[3, 1, 0, 2]),
  (#[3, 1, 2, 0]), (#[3, 2, 0, 1]), (#[3, 2, 1, 0])]
private def permute (q : Fin 24) (i : I) : I := (orders[q.val]!)[i.val]!

private structure ProofRow where
  i : I
  j : I
  k : I
  m : I
  l : ℤ
  deriving Inhabited

private def jump (i j : I) := time j-time i
private def indexPairs : List (I × I) := (List.finRange 4).flatMap fun i =>
  (List.finRange 4).map fun j => (i,j)

/-- A single oriented jump works in 380 cases. Four cases combine two jumps. -/
private def data (q : Fin 24) (s : Fin 16) : ProofRow :=
  match q.val, s.val with
  | 3, 3 => ⟨1,0,2,3,2⟩
  | 3, 7 => ⟨0,1,2,1,2⟩
  | 12, 12 => ⟨1,0,2,3,2⟩
  | 22, 8 => ⟨1,0,1,2,1⟩
  | _, _ =>
    let pair := (indexPairs.find? fun (i,j) =>
      decide (chooseSign s i = chooseSign s j ∧ 1 ≤ jump i j ∧
        chooseSign s i * jump (permute q i) (permute q j) ≤ jump i j)).getD (0,0)
    ⟨pair.1,pair.2,pair.1,pair.2,3⟩

private def aCoeff (r : ProofRow) := r.l*jump r.i r.j+(3-r.l)*jump r.k r.m
private def bCoeff (q : Fin 24) (s : Fin 16) (r : ProofRow) :=
  -(r.l*chooseSign s r.i*jump (permute q r.i) (permute q r.j) +
    (3-r.l)*chooseSign s r.k*jump (permute q r.k) (permute q r.m))

private theorem verified (q : Fin 24) (s : Fin 16) :
    let r := data q s
    chooseSign s r.i = chooseSign s r.j ∧ chooseSign s r.k = chooseSign s r.m ∧
    0 ≤ r.l ∧ r.l ≤ 3 ∧ 1 ≤ aCoeff r ∧ 0 ≤ aCoeff r + bCoeff q s r := by
  fin_cases q <;> fin_cases s <;> decide +kernel

private theorem cover_order (p : Equiv.Perm I) : ∃ q : Fin 24, ∀ i, p i = permute q i := by
  have all (a b c d : I) : a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ q : Fin 24, ∀ i, (four a b c d : I → I) i = permute q i := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel
  obtain ⟨q,hq⟩ := all (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  refine ⟨q,fun i => ?_⟩
  fin_cases i <;> first | exact hq 0 | exact hq 1 | exact hq 2 | exact hq 3

private theorem cover_sign (f : I → Bool) : ∃ s : Fin 16, ∀ i,
    chooseSign s i = if f i then 1 else -1 := by
  have all (a b c d : Bool) : ∃ s : Fin 16, ∀ i,
      chooseSign s i = if (four a b c d : I → Bool) i then 1 else -1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  obtain ⟨s,h⟩ := all (f 0) (f 1) (f 2) (f 3)
  refine ⟨s,fun i => ?_⟩
  fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3

def reading (a h : ℝ) (i : I) : ℝ := |a + h * (time i : ℝ)|

private theorem lift_sign (u v : ℝ) :
    ∃ b : Bool, |u - (if b then (1:ℝ) else -1)*v| = |(|u|-|v|)| := by
  rcases le_total 0 u with h | h <;> rcases le_total 0 v with g | g
  · exact ⟨true,by simp [abs_of_nonneg h,abs_of_nonneg g]⟩
  · refine ⟨false,?_⟩
    simp [abs_of_nonneg h,abs_of_nonpos g]
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add,
      abs_of_nonpos h, abs_of_nonneg g]
    rw [← abs_neg (u+v)]
    congr 1
    ring
  · refine ⟨true,?_⟩
    simp only [↓reduceIte,one_mul,abs_of_nonpos h,abs_of_nonpos g]
    rw [← abs_neg (u-v)]
    congr 1
    ring

private theorem directed (q : Fin 24) (s : Fin 16) {a b h k E : ℝ} (hk : 0 ≤ k) (hle : k ≤ h)
    (err : ∀ i : I, |(a+h*(time i:ℝ)) -
      (chooseSign s i : ℝ)*(b+k*(time (permute q i):ℝ))| ≤ E) : h-k ≤ 6*E := by
  let r := data q s
  obtain ⟨s₁,s₂,wl,wu,ha,hab⟩ := verified q s
  have jumpBound (i j : I) (same : chooseSign s i = chooseSign s j) :
      h*(jump i j:ℝ) - k*(chooseSign s i:ℝ)*(jump (permute q i) (permute q j):ℝ) ≤ 2*E := by
    obtain ⟨ei,_⟩ := abs_le.mp (err i)
    obtain ⟨_,ej⟩ := abs_le.mp (err j)
    rw [← same] at ej
    simp only [jump,Int.cast_sub]
    linarith only [ei,ej]
  have wl' : 0 ≤ (r.l:ℝ) := by exact_mod_cast wl
  have wu' : 0 ≤ 3-(r.l:ℝ) := by exact_mod_cast (sub_nonneg.mpr wu)
  have bound : h*(aCoeff r:ℝ)+k*(bCoeff q s r:ℝ) ≤ 6*E := by
    simp only [aCoeff,bCoeff,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left (jumpBound r.i r.j s₁) wl',
      mul_le_mul_of_nonneg_left (jumpBound r.k r.m s₂) wu']
  have ha' : 1 ≤ (aCoeff r:ℝ) := by exact_mod_cast ha
  have hab' : 0 ≤ (aCoeff r:ℝ)+(bCoeff q s r:ℝ) := by exact_mod_cast hab
  nlinarith only [bound,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ha'),mul_nonneg hk hab']

private theorem ordered_speed {a b h k E : ℝ} (hk : 0 ≤ k) (hle : k ≤ h) (p : Equiv.Perm I)
    (err : ∀ i, |reading a h i - reading b k (p i)| ≤ E) : h-k ≤ 6*E := by
  obtain ⟨q,hq⟩ := cover_order p
  choose f hf using fun i : I => lift_sign (a+h*(time i:ℝ)) (b+k*(time (p i):ℝ))
  obtain ⟨s,hs⟩ := cover_sign f
  refine directed (a := a) (b := b) q s hk hle ?_
  intro i
  rw [← hq,hs i]
  have this := (hf i).trans_le (err i)
  cases hi : f i <;> simpa [hi] using this

theorem speed_bound {a b h k E : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (p : Equiv.Perm I)
    (err : ∀ i, |reading a h i - reading b k (p i)| ≤ E) : |h-k| ≤ 6*E := by
  rcases le_total k h with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact ordered_speed hk hl p err
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
    refine ordered_speed (a := b) (b := a) hh hl p.symm ?_
    intro i
    simpa only [p.apply_symm_apply, abs_sub_comm (reading a h _) (reading b k _)]
      using err (p.symm i)

theorem equal_speed {a b h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (p : Equiv.Perm I)
    (eq : ∀ i, reading a h i = reading b k (p i)) : h = k := by
  have v := speed_bound (a := a) (b := b) (E := 0) hh hk p (fun i => by rw [eq i]; simp)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using v))

theorem sharp_example : ∃ p : Equiv.Perm I, ∀ i,
    |reading (-9/2) (5/3) i - reading (-13/3) (2/3) (p i)| ≤ (1/6:ℝ) := by
  let p : Equiv.Perm I := (Equiv.swap (2 : I) 3).trans (Equiv.swap (1 : I) 2)
  have table (i : I) : p i = four 0 2 3 1 i := by
    dsimp [p]
    fin_cases i <;> decide +kernel
  refine ⟨p,fun i => ?_⟩
  rw [table]
  fin_cases i <;> norm_num [reading,time,four]

/-- At positive speed, the unordered values determine the signed starting position as well. -/
theorem exact_recovery {a b h k : ℝ} (hh : 0 < h) (hk : 0 < k) (p : Equiv.Perm I)
    (eq : ∀ i, reading a h i = reading b k (p i)) : a = b ∧ h = k := by
  have sp := equal_speed hh.le hk.le p eq
  subst k
  refine ⟨?_,rfl⟩
  have sum_eq (n : ℕ) : (∑ i : I, (reading a h i)^n) = ∑ i : I, (reading b h i)^n := by
    simp_rw [eq]
    exact Equiv.sum_comp p (fun j : I => (reading b h j)^n)
  have e₂ := sum_eq 2
  have e₄ := sum_eq 4
  have habs (x : ℝ) : |x|^4 = x^4 := by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]
  simp only [reading, time, four, sq_abs, Fin.sum_univ_succ, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Int.cast_zero, mul_zero, add_zero, Fin.val_succ, zero_add, Int.cast_one,
    mul_one, Nat.reduceAdd, Int.cast_ofNat, Finset.univ_unique, Fin.default_eq_zero,
    Fin.val_eq_zero, Finset.sum_const, Finset.card_singleton, one_smul, habs] at e₂ e₄
  have twice : (a-b)*(a+b+4*h) = 0 := by linear_combination e₂/4
  rcases mul_eq_zero.mp twice with h₁ | h₁
  · exact sub_eq_zero.mp h₁
  · have hb : b = -a-4*h := by linarith
    rw [hb] at e₄
    have diff : (a+2*h)*h^3 = 0 := by linear_combination e₄/144
    have hc := (mul_eq_zero.mp diff).resolve_right (pow_ne_zero _ hh.ne')
    linarith

/-- Two tracks matched to the same noisy record via arbitrary assignments of readings to times. -/
theorem shared_record_bound {a b h k ε : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (z : I → ℝ) (p q : Equiv.Perm I)
    (hp : ∀ i, |reading a h i - z (p i)| ≤ ε)
    (hq : ∀ j, |reading b k j - z (q j)| ≤ ε) : |h - k| ≤ 12 * ε := by
  let matchIdx := p.trans q.symm
  have err (i : I) : |reading a h i - reading b k (matchIdx i)| ≤ 2 * ε := by
    have same : q (matchIdx i) = p i := q.apply_symm_apply _
    have hx := hp i
    have hy := hq (matchIdx i)
    rw [same, abs_sub_comm] at hy
    have ht := abs_sub_le (reading a h i) (z (p i)) (reading b k (matchIdx i))
    linarith
  have hb := speed_bound hh hk matchIdx err
  linarith

private theorem midpoint_distances (x y : ℝ) :
    |x - (x+y)/2| = |x-y|/2 ∧ |y - (x+y)/2| = |x-y|/2 := by
  rw [show x - (x+y)/2 = (x-y)/2 by ring, show y - (x+y)/2 = -((x-y)/2) by ring]
  simp [abs_div]

/-- One common record within 1/12 of both tracks attains the speed discrepancy 12ε. -/
theorem shared_record_sharp : ∃ (p : Equiv.Perm I) (z : I → ℝ),
    (∀ i, |reading (-9/2) (5/3) i - z i| ≤ 1/12 ∧
      |reading (-13/3) (2/3) (p i) - z i| ≤ 1/12) ∧
    |(5:ℝ)/3 - 2/3| = 12 * (1/12) := by
  obtain ⟨p,hp⟩ := sharp_example
  refine ⟨p, fun i => (reading (-9/2) (5/3) i + reading (-13/3) (2/3) (p i))/2, ?_, ?_⟩
  · intro i
    dsimp only
    obtain ⟨h₁,h₂⟩ := midpoint_distances (reading (-9/2) (5/3) i) (reading (-13/3) (2/3) (p i))
    rw [h₁,h₂]
    have := hp i
    constructor <;> linarith
  · norm_num

end D5.S3.Analytic.IrregularArcSteps
