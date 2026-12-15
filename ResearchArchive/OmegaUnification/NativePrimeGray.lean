import NativePrimeSchedule
namespace NativePrimeGray
open NativePrimeSchedule NativeWords Filter
set_option maxHeartbeats 1600000

def gray (i : Fin 64) : Fin 64 := ⟨(i.val ^^^ (i.val / 2)) % 64, Nat.mod_lt _ (by decide)⟩
def back (i : Fin 64) : Fin 64 :=
  let n := i.val
  ⟨(n ^^^ (n/2) ^^^ (n/4) ^^^ (n/8) ^^^ (n/16) ^^^ (n/32)) % 64, Nat.mod_lt _ (by decide)⟩

def cycle : Equiv.Perm (Fin 64) :=
  ⟨gray,back,by unfold Function.LeftInverse; decide,by unfold Function.RightInverse Function.LeftInverse; decide⟩

def code (g : Fin 64) : ℕ :=
  let n := g.val
  2^(n%2)*3^(n/2%2)*5^(n/4%2)*7^(n/8%2)*11^(n/16%2)*13^(n/32%2)

def gate (p n : ℕ) : Option ℕ :=
  if n % (17*p) = 0 then some (n/(17*p))
  else if n % 17 = 0 then some (n/17*p) else none

def channel (i : Fin 64) : ℕ :=
  let mask := (gray i).val ^^^ (gray (i+1)).val
  match mask with
  | 1 => 2
  | 2 => 3
  | 4 => 5
  | 8 => 7
  | 16 => 11
  | 32 => 13
  | _ => 0

theorem edges : ∀ i : Fin 64,
    channel i ∈ ([2,3,5,7,11,13] : List ℕ) ∧
    30030 % code (gray i) = 0 ∧
    gate (channel i) (17*code (gray i)) = some (code (gray (i+1))) ∧
    gate (channel i) (code (gray (i+1))) = none := by decide

theorem grayRH (g : Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, selected (fun _ => cycle) g n →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis :=
  scheduleRH _ g

def decode (n : ℕ) : ℕ :=
  (if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 2 else 0) +
  (if 5 ∣ n then 4 else 0) + (if 7 ∣ n then 8 else 0) +
  (if 11 ∣ n then 16 else 0) + (if 13 ∣ n then 32 else 0)

theorem restore : ∀ g : Fin 64, decode (code g) = g.val := by decide

theorem uniqueCode : Function.Injective code := by
  intro g h e
  apply Fin.ext
  rw [← restore g,← restore h,e]

def state (n : ℕ) := code (cycle ⟨n%64,Nat.mod_lt _ (by decide)⟩)

theorem visits (g : Fin 64) (n : ℕ) :
    selected (fun _ => cycle) g n ↔ state n = code g := by
  unfold state
  rw [uniqueCode.eq_iff,← Equiv.eq_symm_apply,Fin.ext_iff]
  change (∃ k, n = 64*k + (cycle.symm g).val) ↔ n%64 = (cycle.symm g).val
  constructor
  · rintro ⟨k,h⟩
    omega
  · intro h
    exact ⟨n/64,by omega⟩

theorem stateRH (g : Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, state n = code g →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis := by
  simpa only [visits] using grayRH g

theorem advance (n : ℕ) :
    let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
    gate (channel i) (17*state n) = some (state (n+1)) ∧
    gate (channel i) (state (n+1)) = none := by
  let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
  have e : (⟨(n+1)%64,Nat.mod_lt _ (by decide)⟩ : Fin 64) = i+1 := by
    apply Fin.ext
    change (n+1)%64 = (n%64+1)%64
    omega
  unfold state
  rw [e]
  exact (edges i).2.2

#print axioms advance
#print axioms stateRH
#print axioms uniqueCode
#print axioms edges
#print axioms cycle
#print axioms grayRH
end NativePrimeGray
