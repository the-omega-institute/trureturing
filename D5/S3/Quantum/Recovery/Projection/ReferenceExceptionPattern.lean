/- GID: D5/S3/Quantum/Recovery/Projection/ReferenceExceptionPattern
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReferenceExceptionPattern
   mirror-E: none(waiver:literal-two-label-branching)
   anchors: []
   utility: none
   digest: Positive integer private incidence rows realize every finite pattern of exceptional quantum reference dimensions. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.ReferenceExceptionPattern
open IncidenceRecoveryCone (weighted_branch_gain_iff)
noncomputable section
set_option autoImplicit false

/-- Integer Gram diagonal contribution of actual private incidence
rows at processed reference dimension k. Every occurrence in the
multiset is a separate singleton target row. -/
def privateCost (k : ℕ) (L : Multiset ℕ) : ℤ :=
  (L.map fun n : ℕ => (n : ℤ) * ((min n k : ℕ) : ℤ)).sum

private def firstBlock : ℕ → Multiset ℕ
  | 0 => 0
  | 1 => Multiset.replicate 4 1
  | j+2 => Multiset.replicate (2*(j+1)*(j+3)) (j+2)

private def secondBlock : ℕ → Multiset ℕ
  | 0 => 0
  | 1 => Multiset.replicate 1 2
  | j+2 => Multiset.replicate ((j+2)*(j+3)) (j+1) +
           Multiset.replicate ((j+2)*(j+1)) (j+3)

private def height : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | j+2 => (j+1)*(j+2)*(j+3)

private theorem cost_add (k : ℕ) (L R : Multiset ℕ) :
    privateCost k (L+R) = privateCost k L + privateCost k R := by
  simp [privateCost,Multiset.map_add,Multiset.sum_add]

private theorem cost_replicate (k a b : ℕ) :
    privateCost k (Multiset.replicate a b) =
      (a : ℤ)*(b : ℤ)*(min b k : ℕ) := by
  simp [privateCost,Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,
    mul_assoc]

private theorem cost_sum (k : ℕ) (E : Finset ℕ) (f : ℕ → Multiset ℕ) :
    privateCost k (∑ m ∈ E, f m) = ∑ m ∈ E, privateCost k (f m) := by
  let h : Multiset ℕ →+ ℤ :=
    (Multiset.sumAddMonoidHom : Multiset ℤ →+ ℤ).comp
      (Multiset.mapAddMonoidHom fun n : ℕ => (n : ℤ)*((min n k : ℕ):ℤ))
  exact map_sum h f E

private theorem block_positive (m : ℕ) (hm : 0<m) :
    (∀ n∈firstBlock m, 0<n) ∧ (∀ n∈secondBlock m, 0<n) := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      constructor <;> intro n hn <;>
        simp [firstBlock,secondBlock,Multiset.mem_replicate] at hn <;> omega
    | succ j =>
      constructor <;> intro n hn <;>
        simp [firstBlock,secondBlock,Multiset.mem_replicate,Multiset.mem_add] at hn <;> omega

private theorem height_ge (m : ℕ) (hm : 0<m) : m≤height m := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => norm_num [height]
    | succ j =>
      change j+2 ≤ (j+1)*(j+2)*(j+3)
      have h₁ : 1≤j+1 := by omega
      have h₂ : 1≤j+3 := by omega
      calc
        j+2 = 1*(j+2)*1 := by simp
        _ ≤ (j+1)*(j+2)*(j+3) := Nat.mul_le_mul
          (Nat.mul_le_mul h₁ (le_refl _)) h₂

/-- The separate actual row blocks provide a one-dimension spike.
No negative multiplicity is used: the difference is formed only
after summing the two nonnegative incidence inventories. -/
private theorem block_difference (m k : ℕ) (hm : 0<m) (hk : 0<k) :
    privateCost k (firstBlock m)-privateCost k (secondBlock m) =
      if k=m then (height m : ℤ) else 0 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      change privateCost k (Multiset.replicate 4 1) -
        privateCost k (Multiset.replicate 1 2) = if k=1 then (2:ℤ) else 0
      rw [cost_replicate,cost_replicate]
      by_cases h : k=1
      · subst k
        norm_num
      · have h₂ : 2≤k := by omega
        simp [min_eq_left (show 1≤k by omega),min_eq_left h₂,h] <;> norm_num
    | succ j =>
      change privateCost k (Multiset.replicate (2*(j+1)*(j+3)) (j+2)) -
        privateCost k (Multiset.replicate ((j+2)*(j+3)) (j+1) +
          Multiset.replicate ((j+2)*(j+1)) (j+3)) =
        if k=j+2 then (((j+1)*(j+2)*(j+3) : ℕ):ℤ) else 0
      rw [cost_add,cost_replicate,cost_replicate,cost_replicate]
      rcases lt_trichotomy k (j+2) with h|h|h
      · simp only [if_neg h.ne, min_eq_right (show k≤j+1 by omega),
          min_eq_right h.le,min_eq_right (show k≤j+3 by omega)]
        push_cast
        ring
      · subst k
        simp only [if_pos rfl,min_self,min_eq_left (show j+1≤j+2 by omega),
          min_eq_right (show j+2≤j+3 by omega)]
        push_cast
        ring
      · simp only [if_neg h.ne',min_eq_left (show j+1≤k by omega),
          min_eq_left h.le,min_eq_left (show j+3≤k by omega)]
        push_cast
        ring

private theorem inventory_difference (E : Finset ℕ) (hE : ∀ m∈E,0<m)
    (k : ℕ) (hk : 0<k) :
    privateCost k (∑ m ∈ E,firstBlock m) -
      privateCost k (∑ m ∈ E,secondBlock m) =
      if k∈E then (height k : ℤ) else 0 := by
  rw [cost_sum,cost_sum,←Finset.sum_sub_distrib]
  calc
    _ = ∑ m ∈ E, if k=m then (height m : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      exact block_difference m k (hE m hm) hk
    _ = _ := by
      by_cases hkE : k∈E
      · rw [if_pos hkE]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hn
          exact (hn hkE).elim
      · rw [if_neg hkE]
        apply Finset.sum_eq_zero
        intro m hm
        have hn : k≠m := fun he => hkE (he.symm ▸ hm)
        simp [hn]

/-- A single actual shared unit-incidence row, together with finite
positive private singleton incidence rows, realizes an arbitrary
prescribed finite set of positive processed-reference dimensions.

The shared-row two-label Gram matrix has diagonal entries equal to
one plus the respective private cost and both off-diagonal entries
one. The positive eigenpair is constructed explicitly. Its two
actual cross-vs-own gains are exactly those of the protected
weighted branching supplier. The physical all-CPTP identification
of this contrast with canonical suboptimality is the separate
written incidence recovery theorem. -/
theorem finite_reference_exception_pattern (E : Finset ℕ)
    (hE : ∀ m∈E,0<m) :
    ∃ L R : Multiset ℕ,
      (∀ n∈L,0<n) ∧ (∀ n∈R,0<n) ∧
      ∀ k : ℕ, 0<k →
        ∃ K v : ℝ, 0<v ∧
          1+(privateCost k L : ℝ)+v=K ∧
          1+(1+(privateCost k R : ℝ))*v=K*v ∧
          ((0 < v/(k:ℝ)-1 ∨ 0 < v/(k:ℝ)-v^2) ↔ k∈E) := by
  classical
  let L : Multiset ℕ := ∑ m ∈ E,firstBlock m
  let R : Multiset ℕ := ∑ m ∈ E,secondBlock m
  refine ⟨L,R,?_,?_,?_⟩
  · intro n hn
    obtain ⟨m,hm,hn'⟩ := Multiset.mem_sum.mp (show n∈∑ m ∈ E,firstBlock m from hn)
    exact (block_positive m (hE m hm)).1 n hn'
  · intro n hn
    obtain ⟨m,hm,hn'⟩ := Multiset.mem_sum.mp (show n∈∑ m ∈ E,secondBlock m from hn)
    exact (block_positive m (hE m hm)).2 n hn'
  · intro k hk
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk
    let P : ℝ := privateCost k L
    let Q : ℝ := privateCost k R
    let d : ℝ := P-Q
    let s : ℝ := Real.sqrt (d^2+4)
    let v : ℝ := (s-d)/2
    let w : ℝ := (s+d)/2
    let K : ℝ := 1+P+v
    have hs : s^2=d^2+4 := Real.sq_sqrt (by positivity)
    have hsn : 0≤s := Real.sqrt_nonneg _
    have hvw : v*w=1 := by dsimp [v,w]; nlinarith only [hs]
    have hsum : 0≤v+w := by dsimp [v,w]; linarith only [hsn]
    have hv : 0<v := by
      by_contra! hn
      have hw' : 0≤w := by linarith
      have hp := mul_nonpos_of_nonpos_of_nonneg hn hw'
      linarith
    have hw : 0<w := by
      by_contra! hn
      have hp := mul_nonpos_of_nonneg_of_nonpos hv.le hn
      linarith
    have hdiff : w-v=d := by dsimp [w,v]; ring
    have hdiff' : w=v+(P-Q) := by
      change w-v=P-Q at hdiff
      linarith
    have hK : 1+(1+Q)*v=K*v := by
      dsimp [K]
      rw [hdiff'] at hvw
      nlinarith only [hvw]
    have gain₁ : (0<v/(k:ℝ)-1) ↔ (k:ℝ)<v := by
      simpa using weighted_branch_gain_iff 1 1 1 v 1 (k:ℝ)
        (by norm_num) (by norm_num) hkR
    have hcompare : (k:ℝ)*v<1 ↔ (k:ℝ)<w := by
      rw [←hvw]
      constructor
      · intro hh
        by_contra! hn
        have hh' := mul_le_mul_of_nonneg_right hn hv.le
        rw [mul_comm w v] at hh'
        linarith
      · intro hh
        have hh' := mul_lt_mul_of_pos_right hh hv
        rwa [mul_comm w v] at hh'
    have gain₂ : (0<v/(k:ℝ)-v^2) ↔ (k:ℝ)<w := by
      have hh : (0<v/(k:ℝ)-v^2) ↔ (k:ℝ)*v<1 := by
        simpa using weighted_branch_gain_iff 1 1 v 1 1 (k:ℝ)
          hv (by norm_num) hkR
      exact hh.trans hcompare
    have hD : d = (if k∈E then (height k : ℝ) else 0) := by
      have he := inventory_difference E hE k hk
      change privateCost k L-privateCost k R= _ at he
      by_cases hh : k∈E
      · rw [if_pos hh] at he ⊢
        dsimp [d,P,Q]
        exact_mod_cast he
      · rw [if_neg hh] at he ⊢
        dsimp [d,P,Q]
        exact_mod_cast he
    refine ⟨K,v,hv,rfl,hK,?_⟩
    rw [gain₁,gain₂]
    by_cases he : k∈E
    · rw [if_pos he] at hD
      have hh : (k:ℝ)≤height k := by exact_mod_cast height_ge k hk
      have hn : (k:ℝ)<w := by linarith only [hD,hdiff,hv,hh]
      simp [he,hn]
    · rw [if_neg he] at hD
      have heq : w=v := by linarith only [hD,hdiff]
      have hp : v*v=1 := by simpa [heq] using hvw
      have hf : (v-1)*(v+1)=0 := by nlinarith only [hp]
      have hone : v=1 := by
        rcases mul_eq_zero.mp hf with h|h <;> linarith
      have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      simp [he,heq,hone,not_lt_of_ge hk1]

#print axioms finite_reference_exception_pattern
end
end D5.S3.Quantum.Recovery.Projection.ReferenceExceptionPattern
