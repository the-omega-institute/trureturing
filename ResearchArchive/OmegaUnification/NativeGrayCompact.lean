import NativeGrayFixed
namespace NativeGrayCompact
open NativePrimeGray NativePrimeSchedule Omega.Fractran NativeWords Filter
noncomputable section
set_option maxHeartbeats 4000000

def order (i : Fin 64) : Fin 64 :=
  (#[0,1,3,2,6,7,5,4,12,8,9,11,10,14,15,13,29,28,24,25,27,26,30,31,23,21,20,16,17,19,18,22,54,55,53,52,48,49,51,50,58,62,63,61,60,56,57,59,43,42,46,47,45,44,40,41,33,35,34,38,39,37,36,32] : Array (Fin 64))[i.val]'(by change i.val < 64; exact i.isLt)

def inverse (i : Fin 64) : Fin 64 :=
  (#[0,1,3,2,7,6,4,5,9,10,12,11,8,15,13,14,27,28,30,29,26,25,31,24,18,19,21,20,17,16,22,23,63,56,58,57,62,61,59,60,54,55,49,48,53,52,50,51,36,37,39,38,35,34,32,33,45,46,40,47,44,43,41,42] : Array (Fin 64))[i.val]'(by change i.val < 64; exact i.isLt)

def tour : Equiv.Perm (Fin 64) :=
  ⟨order,inverse,by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩

def rules : List Rule :=
  ([(39,37),
    (38,39),
    (37,36),
    (36,32),
    (31,23),
    (7,5),
    (14,15),
    (29,28),
    (13,29),
    (5,4),
    (12,8),
    (22,54),
    (6,7),
    (20,16),
    (4,12),
    (59,43),
    (3,2),
    (10,14),
    (17,19),
    (24,25),
    (50,58),
    (2,6),
    (16,17),
    (41,33),
    (1,3),
    (8,9),
    (32,0),
    (0,1)] : List (Fin 64 × Fin 64)).map
      fun e => ⟨code e.2 - 1, code e.1 - 1⟩

def verify (n m : ℕ) : List Rule → Bool
  | [] => false
  | r :: rs => if n % r.denominator = 0 then
      decide (n / r.denominator * r.numerator = m)
    else verify n m rs

theorem sound (n m : ℕ) (rs : List Rule) (h : verify n m rs = true) :
    Step (NativeGrayFixed.compile rs) n m := by
  induction rs with
  | nil => simp [verify] at h
  | cons r rs ih =>
    rw [verify] at h
    rw [NativeGrayFixed.compile]
    split at h
    · rename_i a
      rw [← of_decide_eq_true h]
      exact Step.fire (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero a))
    · rename_i a
      apply Step.skip _ (ih h)
      rintro ⟨q,b⟩
      exact a (Nat.mod_eq_zero_of_dvd ⟨q,b.symm⟩)

theorem certificate : rules.length = 28 ∧ ∀ i : Fin 64,
    ((order i).val ^^^ (order (i+1)).val) ∈ ([1,2,4,8,16,32] : List ℕ) ∧
    verify (code (order i)) (code (order (i+1))) rules = true := by decide

def machine := NativeGrayFixed.compile rules
def position (n : ℕ) := code (tour ⟨n%64,Nat.mod_lt _ (by decide)⟩)

theorem tick (n : ℕ) : step machine (position n) = .some (position (n+1)) := by
  let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
  have e : (⟨(n+1)%64,Nat.mod_lt _ (by decide)⟩ : Fin 64) = i+1 := by
    apply Fin.ext
    change (n+1)%64 = (n%64+1)%64
    omega
  unfold position
  rw [e]
  exact (sound _ _ rules (certificate.2 i).2).sound

theorem trajectory (n : ℕ) : run machine n 1 = position n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Omega.Fractran.advance machine (run machine n 1) = position (n+1)
    rw [ih, Omega.Fractran.advance, tick]

theorem period (m n : ℕ) : run machine m 1 = run machine n 1 ↔ m%64=n%64 := by
  rw [trajectory,trajectory,position,position,uniqueCode.eq_iff,tour.injective.eq_iff,Fin.ext_iff]

theorem visits (g : Fin 64) (n : ℕ) :
    selected (fun _ => tour) g n ↔ position n = code g := by
  unfold position
  rw [uniqueCode.eq_iff,← Equiv.eq_symm_apply,Fin.ext_iff]
  change (∃ k, n = 64*k + (tour.symm g).val) ↔ n%64 = (tour.symm g).val
  constructor
  · rintro ⟨k,h⟩
    omega
  · intro h
    exact ⟨n/64,by omega⟩

theorem compactRH (g : Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, run machine n 1 = code g →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis := by
  simp only [trajectory,← visits]
  exact scheduleRH _ g

#print axioms period
#print axioms compactRH
#print axioms trajectory
#print axioms certificate
#print axioms sound
end
end NativeGrayCompact
