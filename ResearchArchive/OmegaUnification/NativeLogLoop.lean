import NativeLogTail

namespace NativeDrive
open Finset Filter Real
open scoped Topology

def ceilDiv (a b : ℕ) : ℤ := - ((-(a:ℤ)) / (b:ℤ))
def numL (x p i : ℕ) := 2*2^p*x^(2*i+1)
def denL (y i : ℕ) := y^(2*i+1)
def oddL (i : ℕ) := 2*i+1
def tailL (x y p i : ℕ) := ceilDiv (9*numL x p i) (8*oddL i*denL y i)

theorem advance (x y p i : ℕ) :
    numL x p (i+1) = numL x p i * x*x ∧ denL y (i+1) = denL y i * y*y ∧
    oddL (i+1) = oddL i + 2 := by
  unfold numL denL oddL
  rw [show 2*(i+1)+1 = 2*i+1+2 by omega,pow_add,pow_add y]
  constructor
  · ring
  constructor <;> ring

theorem down (a b : ℕ) : (a:ℤ)/(b:ℤ) = ⌊(a:ℝ)/b⌋ := by
  rw [Int.floor_div_natCast,Int.floor_natCast]

theorem up (a b : ℕ) : ceilDiv a b = ⌈(a:ℝ)/b⌉ := by
  rw [← neg_neg ⌈(a:ℝ)/b⌉,← Int.floor_neg,← neg_div,Int.floor_div_natCast]
  rw [← Int.cast_natCast (R := ℝ) a,← Int.cast_neg,Int.floor_intCast]
  rfl

theorem value (x y p i : ℕ) (hy : 0 < y) :
    (numL x p i:ℝ)/(↑(denL y i*oddL i : ℕ):ℝ) = 2^p * term ((x:ℝ)/y) i := by
  unfold numL denL oddL term
  push_cast
  rw [div_pow]
  field_simp

theorem tail_value (x y p i : ℕ) (hy : 0 < y) :
    tailL x y p i = ⌈9/8 * term ((x:ℝ)/y) i * 2^p⌉ := by
  rw [tailL,up]
  congr 1
  have h := value x y p i hy
  rw [show 9/8 * term ((x:ℝ)/y) i * 2^p = 9/8 * (2^p * term ((x:ℝ)/y) i) by ring,← h]
  push_cast
  unfold oddL denL
  push_cast
  field_simp

def bottom (x y p n : ℕ) : ℤ :=
  ∑ i ∈ range n, (numL x p i : ℤ) / ((denL y i*oddL i:ℕ):ℤ)

def topL (x y p n : ℕ) : ℤ :=
  (∑ i ∈ range n, ceilDiv (numL x p i) (denL y i*oddL i)) + tailL x y p n

theorem exact_loop (x y p n : ℕ) (hy : 0 < y) :
    bottom x y p n = lo ((x:ℝ)/y) p n ∧ topL x y p n = hi ((x:ℝ)/y) p n := by
  unfold bottom topL lo hi
  simp only [down,up,value x y p _ hy,tail_value x y p n hy]
  simp

def stop (x y p : ℕ) : ℕ :=
  if x = 0 then 0 else
    ((List.range (p+1)).find? fun i => decide (tailL x y p (i+1) ≤ 1)).getD p + 1

theorem tail_ok {x y : ℕ} (hy : 0 < y) (p n : ℕ) :
    tailL x y p n ≤ 1 ↔ 9/8 * term ((x:ℝ)/y) n * 2^p ≤ 1 := by
  rw [tail_value x y p n hy,Int.ceil_le,Int.cast_one]

theorem zero_case (y p : ℕ) :
    bottom 0 y p (stop 0 y p) = 0 ∧ topL 0 y p (stop 0 y p) = 0 := by
  simp [stop,bottom,topL,tailL,numL,ceilDiv]

theorem stopped (x y p : ℕ) (hy : 0 < y) (hu : 3*x ≤ y) :
    stop x y p ≤ p+1 ∧ tailL x y p (stop x y p) ≤ 1 := by
  have hm : (x:ℝ)/y ≤ 1/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hr : 3*(x:ℝ) ≤ y := by exact_mod_cast hu
    linarith
  unfold stop
  split
  · subst x
    norm_num [tailL,numL,ceilDiv]
  · cases he : (List.range (p+1)).find? (fun i => decide (tailL x y p (i+1) ≤ 1)) with
    | none => exact ⟨le_rfl,(tail_ok hy _ _).mpr (stop_bound (by positivity) hm p)⟩
    | some i =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some he)
      have hhit := List.find?_some he
      exact ⟨Nat.succ_le_of_lt hi,of_decide_eq_true hhit⟩

theorem loop_limit (a b : ℕ) (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b) :
    let x := a-b
    let y := a+b
    Tendsto (fun p => (bottom x y p (stop x y p):ℝ)/2^p) atTop (𝓝 (log ((a:ℝ)/b))) ∧
    Tendsto (fun p => (topL x y p (stop x y p):ℝ)/2^p) atTop (𝓝 (log ((a:ℝ)/b))) := by
  have hy : 0 < a+b := by omega
  have hn (p : ℕ) := stopped (a-b) (a+b) p hy (by omega)
  have hs (p : ℕ) := (tail_ok hy _ _).mp (hn p).2
  have h := ratio_limit (a:ℝ) b (by exact_mod_cast hb) (by exact_mod_cast hl)
    (by exact_mod_cast hu) (stop (a-b) (a+b)) (fun p => (hn p).1)
    (by simpa only [Nat.cast_sub hl,Nat.cast_add] using hs)
  simpa only [(exact_loop (a-b) (a+b) _ _ hy).1,(exact_loop (a-b) (a+b) _ _ hy).2,
    Nat.cast_sub hl,Nat.cast_add] using h

theorem loop_bounds (a b p : ℕ) (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b) :
    let x := a-b
    let y := a+b
    let n := stop x y p
    let l := (bottom x y p n : ℝ)/2^p
    let u := (topL x y p n : ℝ)/2^p
    (l ≤ log ((a:ℝ)/b) ∧ log ((a:ℝ)/b) ≤ u) ∧ u-l ≤ (p+2:ℝ)/2^p := by
  have hy : 0 < a+b := by omega
  obtain ⟨hn, ht⟩ := stopped (a-b) (a+b) p hy (by omega)
  obtain ⟨h₁,h₂⟩ := exact_loop (a-b) (a+b) p (stop (a-b) (a+b) p) hy
  dsimp only
  rw [h₁,h₂]
  refine ⟨?_, width _ _ _ hn ((tail_ok hy _ _).mp ht)⟩
  rw [Nat.cast_sub hl,Nat.cast_add]
  exact rounded _ _ (by exact_mod_cast hb) (by exact_mod_cast hl) (by exact_mod_cast hu) _ _

#print axioms loop_bounds
#print axioms loop_limit
#print axioms stopped
#print axioms exact_loop
#print axioms tail_value
end NativeDrive
