/- GID: D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits
   mirror-E: none(waiver:auxiliary-inert-balanced-allocation)
   anchors: []
   utility: none
   digest: A two-parity scan characterizes compatible balanced pair allocations, including the marked root exception and a uniform additive trap. -/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.AuxiliaryInertSharpDigits

/-- The remaining high loads are assigned to k conjugate pairs. -/
def PairFill (cap forced total : ℕ) : Prop :=
  ∃ k : ℕ, 2*k ≤ cap ∧ total = forced + 2*k

private theorem fill_iff (cap forced total : ℕ) :
    PairFill cap forced total ↔
      forced ≤ total ∧ total ≤ forced+cap ∧ total%2 = forced%2 := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · intro h
    refine ⟨(total-forced)/2, ?_, ?_⟩ <;> omega

/-- Even-prefix parents of both fixed sorts can distribute the balanced loads. -/
theorem even_prefix (M r : ℕ) (hM : M%2=0) :
    (PairFill M 0 (r+r%2) ∧ PairFill M 1 (r+(1-r%2))) ↔ r ≤ M := by
  rw [fill_iff,fill_iff]
  omega

/-- Odd-prefix parents of both fixed sorts can distribute the balanced loads.
The q fixed children have forced high counts q and q-1 respectively. -/
theorem odd_prefix (M q r : ℕ) (hM : M%2=0) (hq : 1 ≤ q)
    (hr : r < M+q) :
    (PairFill M q (r+(q+r)%2) ∧ PairFill M (q-1) (r+(1-(q+r)%2))) ↔ q-1 ≤ r := by
  rw [fill_iff,fill_iff]
  omega

/-- At the actual root only the marked fixed node exists. -/
theorem even_prefix_root (M r : ℕ) (hr : r%2=1) :
    PairFill M 1 r ↔ r ≤ M+1 := by
  rw [fill_iff]
  omega

theorem odd_prefix_root (M q r : ℕ) (hq : 1 ≤ q) (hr : r < M+q)
    (ho : (q+r)%2=1) :
    PairFill M (q-1) r ↔ q-1 ≤ r := by
  rw [fill_iff]
  omega

/-- A base-b step updates prefix parity without computing the prefix. -/
def nextParity (b p r : ℕ) : ℕ := ((b%2)*p+r)%2

theorem nextParity_sound (b m r : ℕ) :
    nextParity b (m%2) r = (b*m+r)%2 := by
  unfold nextParity
  calc
    _ = (((b%2)*(m%2))%2+r%2)%2 := Nat.add_mod _ _ _
    _ = ((b*m)%2+r%2)%2 := by rw [← Nat.mul_mod]
    _ = _ := (Nat.add_mod _ _ _).symm

def accepts (b q M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | p, [r] =>
    decide (r < b ∧ nextParity b p r = 1 ∧
      (if p = 0 then r ≤ M+1 else q-1 ≤ r))
  | p, r :: s :: rs =>
    decide (r < b ∧ (if p=0 then r ≤ M else q-1 ≤ r)) &&
       accepts b q M (nextParity b p r) (s::rs)

def compatible (b q M : ℕ) : ℕ → List ℕ → Prop
  | _, [] => False
  | m, [r] =>
      r < b ∧ (b*m+r)%2=1 ∧
        PairFill M (if m%2=0 then 1 else q-1) r
  | m, r :: s :: rs =>
      r < b ∧
        (if m%2=0 then
          PairFill M 0 (r+r%2) ∧ PairFill M 1 (r+(1-r%2))
         else
          PairFill M q (r+(q+r)%2) ∧ PairFill M (q-1) (r+(1-(q+r)%2))) ∧
        compatible b q M (b*m+r) (s::rs)

/-- The two-state scan decides the exact compatibility of all local marked and
unmarked balanced allocations. The finite-tree realization is separate. -/
theorem scan_correct (q M : ℕ) (hq : 2 ≤ q) (hM : M%2=0)
    (m : ℕ) (rs : List ℕ) :
    accepts (M+q) q M (m%2) rs = true ↔ compatible (M+q) q M m rs := by
  induction rs generalizing m with
  | nil => simp [accepts, compatible]
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp only [accepts,compatible,decide_eq_true_eq,nextParity_sound]
      by_cases hm : m%2=0
      · simp only [hm,ite_true]
        constructor <;> rintro ⟨hr,ho,ht⟩
        · have he : r%2=1 := by
            rw [← nextParity_sound] at ho
            simpa [nextParity,hm] using ho
          exact ⟨hr,ho,(even_prefix_root M r he).2 ht⟩
        · have he : r%2=1 := by
            rw [← nextParity_sound] at ho
            simpa [nextParity,hm] using ho
          exact ⟨hr,ho,(even_prefix_root M r he).1 ht⟩
      · simp only [hm,ite_false]
        have hm1 : m%2=1 := by omega
        constructor <;> rintro ⟨hr,ho,ht⟩
        · have hh : (q+r)%2=1 := by
            rw [← nextParity_sound] at ho
            simp [nextParity,hm1] at ho
            omega
          exact ⟨hr,ho,(odd_prefix_root M q r (by omega) hr hh).2 ht⟩
        · have hh : (q+r)%2=1 := by
            rw [← nextParity_sound] at ho
            simp [nextParity,hm1] at ho
            omega
          exact ⟨hr,ho,(odd_prefix_root M q r (by omega) hr hh).1 ht⟩
    | cons s ts =>
      simp only [accepts,compatible,Bool.and_eq_true,decide_eq_true_eq,nextParity_sound,ih]
      by_cases hm : m%2=0
      · simp only [hm,ite_true]
        constructor
        · rintro ⟨⟨hr,ht⟩,hc⟩
          exact ⟨hr,(even_prefix M r hM).2 ht,hc⟩
        · rintro ⟨hr,ht,hc⟩
          exact ⟨⟨hr,(even_prefix M r hM).1 ht⟩,hc⟩
      · simp only [hm,ite_false]
        constructor
        · rintro ⟨⟨hr,ht⟩,hc⟩
          exact ⟨hr,(odd_prefix M q r hM (by omega) hr).2 ht,hc⟩
        · rintro ⟨hr,ht,hc⟩
          exact ⟨⟨hr,(odd_prefix M q r hM (by omega) hr).1 ht⟩,hc⟩

/-- The first trap rejects even though the preceding level alone can balance. -/
theorem first_trap :
    accepts 4 2 2 0 [2,3] = true ∧ accepts 4 2 2 0 [3,1] = false := by decide


/-- An infinite symbolic family fails at the first ordinary digit, though
the number itself is odd and both base digits are legal. -/
theorem symbolic_trap (q M : ℕ) (hq : 2 ≤ q) (hM : M%2=0) :
    (M+1 < M+q ∧ q-1 < M+q) ∧
    ((M+q)*(M+1)+(q-1))%2=1 ∧
    accepts (M+q) q M 0 [M+1,q-1] = false := by
  refine ⟨⟨by omega,by omega⟩, ?_, ?_⟩
  · rw [← nextParity_sound]
    have hh : (M+1)%2=1 := by omega
    simp [nextParity,hh]
    omega
  · simp [accepts]

/-- Each unmarked fixed bin at the trap costs at least one extra collision:
either the occupancy misses the balanced loads, or a child collision is
forced. Twice the cost is used to keep the identity integral. -/
theorem trap_bin_cost (M k c : ℤ) (hM : M%2=0) (hk : k%2=0)
    (hc : 0 ≤ c) (capacity : c=0 → k ≤ M) :
    2 ≤ (k-(M+1))*(k-(M+2)) + 2*c := by
  by_cases h : k ≤ M
  · have h₁ : 1 ≤ M+1-k := by omega
    have h₂ : 2 ≤ M+2-k := by omega
    have h₃ : 2 ≤ (M+1-k)*(M+2-k) := by
      simpa using (mul_le_mul h₁ h₂ (by omega : (0:ℤ) ≤ 2) (by omega : 0 ≤ M+1-k))
    have H : (k-(M+1))*(k-(M+2)) = (M+1-k)*(M+2-k) := by ring
    rw [H]
    omega
  · have hc1 : 1 ≤ c := by
      by_contra! hz
      exact h (capacity (by omega))
    have h' : M+2 ≤ k := by omega
    have hp : 0 ≤ (k-(M+1))*(k-(M+2)) := by
      exact mul_nonneg (by omega) (by omega)
    omega

theorem trap_bin_attainment (M : ℤ) :
    ((M+2)-(M+1))*((M+2)-(M+2)) + 2*1 = 2 := by ring

/-- In the literal quadratic alphabet the number of free children is even. -/
theorem square_radix (q : ℕ) (hq : 2 ≤ q) :
    (q*q-q)%2=0 ∧ (q*q-q)+q=q*q := by
  have hle : q ≤ q*q := by
    calc q = q*1 := by simp
         _ ≤ q*q := Nat.mul_le_mul_left _ (by omega)
  have hp : (q*q)%2=q%2 := by
    rw [Nat.mul_mod]
    have hm : q%2=0 ∨ q%2=1 := by omega
    rcases hm with h|h <;> simp [h]
  omega

/-- At the root of the scan, padding any nonempty string with zero does not
change its classification. -/
theorem leading_zero (b q M r : ℕ) (rs : List ℕ) (hb : 0 < b) :
    accepts b q M 0 (0::r::rs) = accepts b q M 0 (r::rs) := by
  simp [accepts,nextParity,hb]

def twiceTotalTrap (M : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (k,c)::tail => (k-(M+1))*(k-(M+2)) + 2*c + twiceTotalTrap M tail

/-- The per-bin obstruction is additive across all unmarked fixed bins. -/
theorem trap_sum (M : ℤ) (hM : M%2=0) (bins : List (ℤ × ℤ))
    (h : ∀ w ∈ bins, w.1%2=0 ∧ 0 ≤ w.2 ∧ (w.2=0 → w.1≤M)) :
    2*(bins.length : ℤ) ≤ twiceTotalTrap M bins := by
  induction bins with
  | nil => simp [twiceTotalTrap]
  | cons w tail ih =>
    obtain ⟨k,c⟩ := w
    obtain ⟨hk,hc,hcap⟩ := h (k,c) (by simp)
    have hlocal := trap_bin_cost M k c hM hk hc hcap
    have hrest := ih (by intro w hw; exact h w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,twiceTotalTrap]
    omega

end D5.S3.Arith.CyclotomicFields.AuxiliaryInertSharpDigits
