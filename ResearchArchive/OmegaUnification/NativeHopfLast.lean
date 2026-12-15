import NativeHopfSamples
namespace NativeHopfLast
open NativeHopfSamples NativeHopfTruncate NativeHopfLogPhase NativeHopfFinitePhase Real
noncomputable section

theorem lastCut (u v : ℕ → ℝ) (J n : ℕ)
    (h : ∀ i < J, u (2^i*n) = v (2^i*n)) (e : u (2^J*n) ≠ v (2^J*n)) :
    cut u (J+1) n ≠ cut v (J+1) n := by
  induction J generalizing n with
  | zero => simpa [cut] using e
  | succ j ih =>
    have a := h 0 (by omega)
    simp only [pow_zero,one_mul] at a
    rw [cut,cut,a]
    apply fun t => ih (2*n) ?_ ?_ (add_left_cancel t)
    · intro i hi
      simpa only [pow_succ,mul_assoc] using h (i+1) (by omega)
    · simpa only [pow_succ,mul_assoc] using e

def edge (u : ℕ → ℝ × ℝ) (n k : ℕ) : Prop :=
  (∀ i < k, u (2^i*n) = (1,0)) ∧ (u (2^k*n)).2 ≠ 0

def base : ℕ → ℝ × ℝ := fun _ => (1,0)

theorem turnEdge (u : ℕ → ℝ × ℝ) (n k : ℕ) (e : edge u n (k+1)) :
    edge (turn u) n k := by
  have a (i : ℕ) : 2*(2^i*n) = 2^(i+1)*n := by rw [pow_succ',mul_assoc]
  constructor
  · intro i hi
    simp [turn,a,e.1 i (by omega),e.1 (i+1) (by omega)]
  · simp [turn,a,e.1 k (by omega),e.2]

theorem shift (u : ℕ → ℝ × ℝ) (n k j : ℕ) (e : edge u n (k+j)) :
    edge u (2^j*n) k := by
  constructor
  · intro i hi
    simpa only [pow_add,mul_assoc] using e.1 (i+j) (by omega)
  · simpa only [pow_add,mul_assoc] using e.2

def sensitive (F : (ℕ → ℝ × ℝ) → ℕ → ℝ) (k : ℕ) :=
  (∀ u n, (∀ i ≤ k, u (2^i*n) = base (2^i*n)) → F u n = F base n) ∧
  ∀ u n, edge u n k → F u n ≠ F base n

theorem lift (F : (ℕ → ℝ × ℝ) → ℕ → ℝ) (k j : ℕ) (h : sensitive F k) :
    sensitive (fun u => cut (F u) (j+1)) (k+j) := by
  constructor
  · intro u n e
    apply cutEq
    intro i hi
    apply h.1
    intro m hm
    simpa only [pow_add,mul_assoc] using e (m+i) (by omega)
  intro u n e
  apply lastCut
  · intro i hi
    apply h.1
    intro m hm
    simpa only [pow_add,mul_assoc,base] using e.1 (m+i) (by omega)
  exact h.2 _ _ (shift _ _ _ _ e)

theorem reader (d j : ℕ) : sensitive (fun u => finiteRead d u (j+1)) (d*(j+1)) := by
  induction d with
  | zero =>
    constructor
    · intro u n h
      exact readEq _ _ _ _ _ h
    intro u n h
    have a := h.2
    simp only [zero_mul,pow_zero,one_mul] at a
    simp [finiteRead,decode,base,a]
  | succ d ih =>
    have t : sensitive (fun u => finiteRead d (turn u) (j+1)) (d*(j+1)+1) := by
      have b : turn base = base := by funext n; simp [turn,base]
      constructor
      · intro u n h
        apply readEq
        intro i hi
        have a := h i (by omega)
        have c := h (i+1) (by omega)
        rw [pow_succ',mul_assoc] at c
        unfold turn
        rw [a,c]
      intro u n h
      simp only [b]
      exact ih.2 _ _ (turnEdge _ _ _ h)
    rw [Nat.succ_mul,show d*(j+1)+(j+1) = d*(j+1)+1+j by omega]
    simp only [finiteRead]
    exact lift _ _ _ t

theorem finalSite (d j : ℕ) :
    sensitive (fun u => estimate d u (j+1)) (d*(j+1)+j+j) :=
  lift _ _ j (lift _ _ j (reader d j))

theorem necessary (d j n : ℕ) (hn : 0 < n) :
    let m := 2^(d*(j+1)+j+j)*n
    ∃ u : ℕ → ℝ × ℝ, u m = (0,1) ∧ (∀ i, i ≠ m → u i = base i) ∧
      estimate d u (j+1) n ≠ estimate d base (j+1) n := by
  intro m
  let u := fun i => if i = m then ((0,1) : ℝ × ℝ) else base i
  refine ⟨u,by simp [u],fun i hi => by simp [u,hi],?_⟩
  apply (finalSite d j).2
  constructor
  · intro i hi
    have t : 2^i*n < m := Nat.mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) hi) hn
    simp [u,t.ne,base]
  · simp [u,m]

#print axioms necessary
#print axioms finalSite
#print axioms lastCut
end
end NativeHopfLast
