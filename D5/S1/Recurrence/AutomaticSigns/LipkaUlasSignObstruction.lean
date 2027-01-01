/- GID: D5/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction
   generality: G
   mirror-B: D5/B/S1/Recurrence/AutomaticSigns/LipkaUlasSignObstruction
   mirror-E: none(waiver:exact-recurrence-and-kernel-proof)
   anchors: [mathlib/module/Mathlib.Data.Nat.Log]
   utility: none
   digest: Explicit signed shear blocks and dyadic pulse accumulators produce pairwise distinct binary zero-predicate kernels. -/
import D5.S0.Automata.FiniteKernelDFAO
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace D5.S1.Recurrence.AutomaticSigns.LipkaUlasSignObstruction
open D5.S0.Automata.FiniteKernelDFAO

def powerCount (r t : ℕ) : ℕ :=
  if t = 0 then 0 else min r (Nat.log 2 t + 1)

theorem powerCount_zero (r : ℕ) : powerCount r 0 = 0 := by simp [powerCount]

theorem powerCount_succ (r t : ℕ) :
    powerCount r t ≤ powerCount r (t+1) ∧
    powerCount r (t+1) ≤ powerCount r t + 1 := by
  by_cases ht : t = 0
  · subst t
    simp [powerCount]
  · have h := Nat.log_mono_right (b:=2) (show t ≤ t+1 by omega)
    have hpow : t + 1 ≤ 2^(Nat.log 2 t+1) := by
      have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) t
      omega
    have hp : 2^(Nat.log 2 t+1) < 2^(Nat.log 2 t+2) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hlog : Nat.log 2 (t+1) < Nat.log 2 t+2 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (lt_of_le_of_lt hpow hp)
    simp only [powerCount, ite_eq_right ht, ite_eq_right (show t+1 ≠ 0 by omega)]
    omega

theorem powerCount_saturated (r t : ℕ) (ht : t ≠ 0) (h : 2^r ≤ t) :
    powerCount r t = r := by
  have hr := (Nat.le_log_iff_pow_le (b:=2) (by decide) ht).mpr h
  simp only [powerCount, ite_eq_right ht]
  omega

-- The two pulse trains of level m have m-1 pulses each.
def pulseSum (j : ℕ) : ℤ :=
  if j < 4 then 0 else
    let m := Nat.log 2 j;
    (-(↑(m-1) : ℤ) + 2 * (↑(powerCount (m-1) (j-2^m)) : ℤ) -
      2 * (↑(powerCount (m-1) (j-2^m-2^(m-1))) : ℤ))

def pulse (n : ℕ) : ℤ := pulseSum (n+1) - pulseSum n

theorem pulseSum_at_power (m : ℕ) (hm : 2 ≤ m) :
    pulseSum (2^m) = -(↑(m-1) : ℤ) := by
  have hp : 4 ≤ 2^m := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) hm
    norm_num at this ⊢
    exact this
  simp [pulseSum, Nat.log_pow (by decide : 1 < (2:ℕ)), not_lt.mpr hp, powerCount]

theorem pulseSum_before_power (m : ℕ) (hm : 2 ≤ m) :
    pulseSum (2^(m+1)-1) = -(↑(m-1) : ℤ) := by
  have hme : m-1+1=m := by omega
  have hm2 : 1 ≤ 2^(m-1) := Nat.one_le_pow _ _ (by decide)
  have hpow : 2^m = 2*2^(m-1) := by
    calc
      2^m = 2^(m-1+1) := by rw [hme]
      _ = 2*2^(m-1) := by rw [pow_succ]; ring
  have hnext : 2^(m+1)=2*2^m := by rw [pow_succ]; ring
  have hm4 : 4 ≤ 2^m := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) hm
    norm_num at this ⊢
    exact this
  have hj : 2^m ≤ 2^(m+1)-1 := by omega
  have hj4 : ¬ 2^(m+1)-1 < 4 := by omega
  have hlog : Nat.log 2 (2^(m+1)-1)=m :=
    (Nat.log_eq_iff (Or.inl (by omega : m ≠ 0))).mpr ⟨hj, by omega⟩
  have hpos : 2^(m-1) ≤ 2^(m+1)-1-2^m := by omega
  have hneg : powerCount (m-1) (2^(m+1)-1-2^m-2^(m-1))=m-1 := by
    -- At the end the negative train has all m-1 pulses (through exponent m-2).
    have hm3 : m-2+1=m-1 := by omega
    have heq : 2^(m-1)=2*2^(m-2) := by
      calc
        2^(m-1) = 2^(m-2+1) := by rw [hm3]
        _ = 2*2^(m-2) := by rw [pow_succ]; ring
    have hp2 : 1 ≤ 2^(m-2) := Nat.one_le_pow _ _ (by decide)
    have hn : 2^(m+1)-1-2^m-2^(m-1) ≠ 0 := by omega
    have hle : 2^(m-2) ≤ 2^(m+1)-1-2^m-2^(m-1) := by omega
    have hh := (Nat.le_log_iff_pow_le (b:=2) (by decide) hn).mpr hle
    simp only [powerCount, ite_eq_right hn]
    omega
  have hpos' := powerCount_saturated (m-1) (2^(m+1)-1-2^m) (by omega) hpos
  simp only [pulseSum, ite_eq_right hj4, hlog, hpos', hneg]
  ring

theorem pulse_range (n : ℕ) : pulse n = -2 ∨ pulse n = -1 ∨ pulse n = 0 ∨ pulse n = 2 := by
  by_cases hn : n < 4
  · interval_cases n <;> decide
  · let m := Nat.log 2 n
    have hn0 : n ≠ 0 := by omega
    have hml : 2 ≤ m :=
      (Nat.le_log_iff_pow_le (b:=2) (by decide) hn0).mpr (by omega)
    have hp := Nat.pow_log_le_self 2 hn0
    have hq := Nat.lt_pow_succ_log_self (b:=2) (by decide) n
    change 2^m ≤ n at hp
    change n < 2^(m+1) at hq
    by_cases hc : n+1=2^(m+1)
    · have hprev : n = 2^(m+1)-1 := by omega
      have hS := pulseSum_before_power m hml
      have hSn := pulseSum_at_power (m+1) (by omega)
      unfold pulse
      rw [hc,hprev,hS,hSn]
      right; left
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      omega
    · have hlog : Nat.log 2 (n+1)=m :=
        (Nat.log_eq_iff (Or.inl (by omega : m ≠ 0))).mpr ⟨by omega,by omega⟩
      have ht : n+1-2^m = (n-2^m)+1 := by omega
      have hP := powerCount_succ (m-1) (n-2^m)
      have hN : powerCount (m-1) (n-2^m-2^(m-1)) ≤
          powerCount (m-1) (n+1-2^m-2^(m-1)) ∧
          powerCount (m-1) (n+1-2^m-2^(m-1)) ≤
            powerCount (m-1) (n-2^m-2^(m-1))+1 := by
        by_cases h : 2^(m-1) ≤ n-2^m
        · have hf : n+1-2^m-2^(m-1)= (n-2^m-2^(m-1))+1 := by omega
          rw [hf]
          exact powerCount_succ _ _
        · have h0 : n-2^m-2^(m-1)=0 := by omega
          have h1 : n+1-2^m-2^(m-1)=0 := by omega
          simp [h0,h1]
      unfold pulse
      simp only [pulseSum, ite_eq_right hn, ite_eq_right (show ¬ n+1 < 4 by omega), hlog, ← show m=Nat.log 2 n from rfl,ht]
      have hN' := hN
      rw [ht] at hN'
      omega

theorem pulseSum_witness (d e : ℕ) :
    pulseSum (2^(d+e+3)+2^e) = (e:ℤ)-(d:ℤ) := by
  let m := d+e+3
  have hml : 2 ≤ m := by omega
  have hmp : 2^e < 2^(m-1) := Nat.pow_lt_pow_right (by decide) (by dsimp [m]; omega)
  have hm1 : m-1 < m := by omega
  have hmp' : 2^(m-1) < 2^m := Nat.pow_lt_pow_right (by decide) hm1
  have hm4 : 4 ≤ 2^m := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) hml
    norm_num at this ⊢
    exact this
  change pulseSum (2^m+2^e) = _
  have hepos : 0 < (2:ℕ)^e := pow_pos (by decide) _
  have hnext : (2:ℕ)^(m+1)=2*2^m := by rw [pow_succ]; ring
  have hlog : Nat.log 2 (2^m+2^e)=m :=
    (Nat.log_eq_iff (Or.inl (by omega : m ≠ 0))).mpr ⟨by omega, by omega⟩
  have hP : powerCount (m-1) (2^e) = e+1 := by
    simp only [powerCount, pow_ne_zero _ (by decide : (2:ℕ) ≠ 0), ite_false, Nat.log_pow (by decide : 1<(2:ℕ))]
    dsimp [m]
    omega
  simp only [pulseSum, ite_eq_right (show ¬ 2^m+2^e<4 by omega), hlog, Nat.add_sub_cancel_left, hP]
  have hz : 2^e-2^(m-1)=0 := by omega
  rw [hz,powerCount_zero]
  dsimp [m]
  omega

-- The literal ±1 word encodings of lower shears.
def wordM : List ℤ := [-1,-1,-1,1,-1,-1]
def wordP : List ℤ := [1,-1,1,-1,-1,1]
def wordI : List ℤ := [-1,-1,1,-1,-1,1]

def block (n : ℕ) : List ℤ :=
  if pulse n = -2 then wordM ++ wordM else
  if pulse n = -1 then wordM ++ wordI else
  if pulse n = 0 then wordI ++ wordI else wordP ++ wordP

theorem block_length (n : ℕ) : (block n).length = 12 := by
  rcases pulse_range n with h|h|h|h <;> simp [block,h,wordM,wordP,wordI]

theorem block_all_sign (n : ℕ) (x : ℤ) (h : x ∈ block n) :
    x = -1 ∨ x = 1 := by
  rcases pulse_range n with hp|hp|hp|hp <;> simp [block,hp,wordM,wordP,wordI] at h <;> tauto

def coeffSlot (n : ℕ) : ℤ := (block (n/12)).getD (n%12) 1

def coeff (n : ℕ) : ℤ := if n < 2 then 1 else coeffSlot (n-2)

theorem coeffSlot_in_block (n i : ℕ) (hi : i < 12) :
    coeffSlot (12*n+i) = (block n).getD i 1 := by
  have hdiv : (12*n+i)/12=n := by omega
  have hmod : (12*n+i)%12=i := by omega
  simp [coeffSlot,hdiv,hmod]

theorem coeff_is_sign (n : ℕ) : coeff n = -1 ∨ coeff n = 1 := by
  by_cases hn : n < 2
  · simp [coeff,hn]
  · simp only [coeff, ite_eq_right hn, coeffSlot]
    have hm : (n-2)%12 < (block ((n-2)/12)).length := by rw [block_length]; omega
    have hh : (block ((n-2)/12)).getD ((n-2)%12) 1 ∈ block ((n-2)/12) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm]
      exact List.getElem_mem hm
    exact block_all_sign _ _ hh

def advance (a : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (a*v.1+v.2,v.1)

def state : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => advance (coeffSlot n) (state n)

theorem state_add (s i : ℕ) :
    state (s+i) = (List.range i).foldl (fun v j => advance (coeffSlot (s+j)) v) (state s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ, state, List.range_succ, List.foldl_append, ih]
    rfl

theorem state_block_transfer (n : ℕ) :
    state (12*n+12) = ((state (12*n)).1, (state (12*n)).2 + 2*pulse n*(state (12*n)).1) := by
  rw [state_add]
  -- Literal block expansion with all twelve exact slots, in reading order.
  norm_num [List.range_succ, List.foldl_append]
  have h0 : coeffSlot (12*n) = (block n).getD 0 1 := by simpa using coeffSlot_in_block n 0 (by decide)
  simp only [h0, coeffSlot_in_block n 1 (by decide), coeffSlot_in_block n 2 (by decide), coeffSlot_in_block n 3 (by decide), coeffSlot_in_block n 4 (by decide), coeffSlot_in_block n 5 (by decide), coeffSlot_in_block n 6 (by decide), coeffSlot_in_block n 7 (by decide), coeffSlot_in_block n 8 (by decide), coeffSlot_in_block n 9 (by decide), coeffSlot_in_block n 10 (by decide), coeffSlot_in_block n 11 (by decide)]
  rcases pulse_range n with h|h|h|h <;> simp [block,h,wordM,wordP,wordI,advance] <;>
    constructor <;> ring

theorem state_after_blocks (n : ℕ) :
    state (12*n) = (1,2*pulseSum n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 12*(n+1)=12*n+12 by omega,state_block_transfer,ih]
    simp [pulse]
    ring

def seq : ℕ → ℤ
  | 0 => 0
  | n+1 => (state n).1

theorem state_components (n : ℕ) : state n = (seq (n+1),seq n) := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem seq_zero : seq 0 = 0 := rfl
theorem seq_one : seq 1 = 1 := rfl

theorem seq_recurrence (n : ℕ) :
    seq (n+2) = coeff (n+2)*seq (n+1)+seq n := by
  have hc : coeff (n+2)=coeffSlot n := by simp [coeff, show ¬ n+2<2 by omega]
  change (advance (coeffSlot n) (state n)).1 = coeff (n+2)*(state n).1+seq n
  rw [hc]
  change coeffSlot n * (state n).1 + (state n).2 =
    coeffSlot n * (state n).1 + seq n
  rw [congrArg Prod.snd (state_components n)]

theorem seq_multiple12 (n : ℕ) : seq (12*n) = 2*pulseSum n := by
  have h := congrArg Prod.snd (state_after_blocks n)
  rw [state_components] at h
  exact h

def witness (d : ℕ) : ℕ := 12*(2^(d+3)+1)

theorem seq_kernel_witness (d e : ℕ) :
    seq (2^e * witness d) = 2*((e:ℤ)-(d:ℤ)) := by
  unfold witness
  have h : 2^e*(12*(2^(d+3)+1)) = 12*(2^(d+e+3)+2^e) := by
    rw [show d+e+3=e+(d+3) by omega,pow_add]
    ring
  rw [h,seq_multiple12,pulseSum_witness]

def zeroPred (n : ℕ) : Bool := decide (seq n = 0)

theorem zeroPred_kernel_not_finite : ¬ IsKAutomatic 2 zeroPred := by
  rintro ⟨_,hfin⟩
  let := hfin
  let f : ℕ → ↥(kKernel 2 zeroPred) := fun e =>
    ⟨fun n => zeroPred (2^e*n), ⟨e,0,by positivity, by simp⟩⟩
  have hf : Function.Injective f := by
    intro e h he
    have he' : zeroPred (2^e*witness e) = zeroPred (2^h*witness e) :=
      congrFun (congrArg Subtype.val he) _
    simp [zeroPred,seq_kernel_witness] at he'
    omega
  let := Finite.of_injective f hf
  exact not_finite ℕ


end D5.S1.Recurrence.AutomaticSigns.LipkaUlasSignObstruction
