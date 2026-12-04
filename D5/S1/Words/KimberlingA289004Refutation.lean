/- GID: D5/S1/Words/KimberlingA289004Refutation
   generality: I
   mirror-B: D5/B/S1/Words/KimberlingA289004Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/KimberlingA289004Refutation.claim; result=D5/S1/Words/KimberlingA289004Refutation.result; claim=D5/S1/Words/KimberlingA289004Refutation.claim
   digest: Refute the conjectured lengths of the finite Pell word rewrite iterates. -/
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.KimberlingA289004Refutation

/-- One greedy pass with false representing 0 and true representing 1.
An unsupported 11 copies the first 1 and advances one input letter.
A singleton is retained. -/
def rewrite : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: rewrite xs
  | false :: true :: xs => false :: false :: true :: rewrite xs
  | true :: false :: xs => false :: true :: false :: rewrite xs
  | true :: true :: xs => true :: rewrite (true :: xs)
  | [x] => [x]
  | [] => []

private def safe : List Bool → Bool
  | [] => true
  | x :: xs => !(x && xs.headD false) && safe xs

private def ones : List Bool → Int
  | [] => 0
  | x :: xs => (if x then 1 else 0) + ones xs

private def size (xs : List Bool) : Int := xs.length

private theorem safe_tail (x : Bool) (xs : List Bool)
    (h : safe (x :: xs) = true) : safe xs = true := by
  simp [safe] at h
  exact h.2

private theorem head_rewrite (x y : Bool) (xs : List Bool)
    (h : safe (x :: y :: xs) = true) :
    (rewrite (x :: y :: xs)).headD false = false := by
  cases x <;> cases y <;> simp_all [safe, rewrite]

private theorem safe_rewrite (w : List Bool) (h : safe w = true) :
    safe (rewrite w) = true := by
  match w with
  | [] => rfl
  | [x] => simpa [rewrite] using h
  | x :: y :: xs =>
    have hs := safe_tail y xs (safe_tail x (y :: xs) h)
    have ih := safe_rewrite xs hs
    cases x <;> cases y
    · simp [rewrite, safe, ih]
    · have boundary : (rewrite xs).headD false = false := by
        match xs with
        | [] => rfl
        | [z] => cases z <;> simp_all [safe, rewrite]
        | z :: t :: zs => exact head_rewrite z t zs hs
      simp [rewrite, safe, ih, List.headD] at boundary ⊢
      exact boundary
    · simp [rewrite, safe, ih]
    · simp [safe] at h
termination_by w.length

/-- The two count identities, with e and t the size and ones count of
the optional unmatched final letter. -/
private theorem count_step (w : List Bool) (h : safe w = true) :
    ∃ e t : Int, 0 ≤ t ∧ t ≤ e ∧ e ≤ 1 ∧
      2 * ones (rewrite w) = size w - e + 2*t ∧
      size (rewrite w) = 2*size w - ones w - e + t ∧
      2*size (rewrite w) ≥ 3*size w - 1 := by
  match w with
  | [] => exact ⟨0, 0, by decide⟩
  | [x] =>
    cases x
    · exact ⟨1, 0, by decide⟩
    · exact ⟨1, 1, by decide⟩
  | x :: y :: xs =>
    obtain ⟨e,t,ht,hte,he,hc,hl,hg⟩ :=
      count_step xs (safe_tail y xs (safe_tail x (y :: xs) h))
    cases x <;> cases y
    · refine ⟨e,t,ht,hte,he,?_⟩
      simp [rewrite, size, ones] at hc hl hg ⊢
      omega
    · refine ⟨e,t,ht,hte,he,?_⟩
      simp [rewrite, size, ones] at hc hl hg ⊢
      omega
    · refine ⟨e,t,ht,hte,he,?_⟩
      simp [rewrite, size, ones] at hc hl hg ⊢
      omega
    · simp [safe] at h
termination_by w.length

/-- Finite greedy iterates from the initial word 00 at index zero. -/
def word : Nat → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

private theorem word_safe (n : Nat) : safe (word n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact safe_rewrite (word n) ih

private def L (n : Nat) : Int := size (word n)

private def Q (f : Nat → Int) (n : Nat) : Int :=
  2*f (n+2) - 4*f (n+1) + f n

private def P (f : Nat → Int) (n : Nat) : Int :=
  f (n+10) - 2*f (n+9) + f (n+8) - 2*f (n+6) +
    f (n+5) - f (n+3) + f (n+2) + f n

private theorem residual (n : Nat) : -3 ≤ Q L n ∧ Q L n ≤ 1 := by
  obtain ⟨e,t,ht,hte,he,hc,hl,hg⟩ := count_step (word n) (word_safe n)
  obtain ⟨e',t',ht',hte',he',hc',hl',hg'⟩ := count_step (word (n+1)) (word_safe (n+1))
  change 2 * ones (word (n+1)) = size (word n) - e + 2*t at hc
  change size (word (n+1)) = 2*size (word n) - ones (word n) - e + t at hl
  change size (word (n+2)) = 2*size (word (n+1)) - ones (word (n+1)) - e' + t' at hl'
  unfold Q L
  omega

private theorem growth (n : Nat) : 2*L (n+1) ≥ 3*L n - 1 := by
  obtain ⟨_,_,_,_,_,_,_,hg⟩ := count_step (word n) (word_safe n)
  exact hg

private def R (f : Nat → Int) (n : Nat) : Int := 41*f n - 24*f (n+1)

private theorem quotient_identity (f : Nat → Int) (n : Nat) :
    32*P f n = 16*Q f (n+8) + 8*Q f (n+6) + 16*Q f (n+5) -
      4*Q f (n+4) + 2*Q f (n+2) - 12*Q f (n+1) - 9*Q f n + R f n := by
  unfold P Q R
  simp [Nat.add_assoc]
  omega

private theorem bezout_identity (f : Nat → Int) (n : Nat) :
    f n = 288*Q f n + 24*R f (n+1) - 7*R f n := by
  unfold Q R
  simp [Nat.add_assoc]
  omega

private theorem r_bound (n : Nat) (h : P L n = 0) : -201 ≤ R L n ∧ R L n ≤ 201 := by
  have h0 := residual n
  have h1 := residual (n+1)
  have h2 := residual (n+2)
  have h4 := residual (n+4)
  have h5 := residual (n+5)
  have h6 := residual (n+6)
  have h8 := residual (n+8)
  have hp := quotient_identity L n
  omega

private theorem simultaneous_bound (n : Nat) (h : P L n = 0) (h' : P L (n+1) = 0) :
    L n ≤ 7095 := by
  have h0 := residual n
  have hr := r_bound n h
  have hr' := r_bound (n+1) h'
  have hb := bezout_identity L n
  omega

private theorem growth24 : 10001 < L 24 := by
  have h0 : L 0 = 2 := rfl
  have g0 : 2*L 1 ≥ 3*L 0 - 1 := growth 0
  have g1 : 2*L 2 ≥ 3*L 1 - 1 := growth 1
  have g2 : 2*L 3 ≥ 3*L 2 - 1 := growth 2
  have g3 : 2*L 4 ≥ 3*L 3 - 1 := growth 3
  have g4 : 2*L 5 ≥ 3*L 4 - 1 := growth 4
  have g5 : 2*L 6 ≥ 3*L 5 - 1 := growth 5
  have g6 : 2*L 7 ≥ 3*L 6 - 1 := growth 6
  have g7 : 2*L 8 ≥ 3*L 7 - 1 := growth 7
  have g8 : 2*L 9 ≥ 3*L 8 - 1 := growth 8
  have g9 : 2*L 10 ≥ 3*L 9 - 1 := growth 9
  have g10 : 2*L 11 ≥ 3*L 10 - 1 := growth 10
  have g11 : 2*L 12 ≥ 3*L 11 - 1 := growth 11
  have g12 : 2*L 13 ≥ 3*L 12 - 1 := growth 12
  have g13 : 2*L 14 ≥ 3*L 13 - 1 := growth 13
  have g14 : 2*L 15 ≥ 3*L 14 - 1 := growth 14
  have g15 : 2*L 16 ≥ 3*L 15 - 1 := growth 15
  have g16 : 2*L 17 ≥ 3*L 16 - 1 := growth 16
  have g17 : 2*L 18 ≥ 3*L 17 - 1 := growth 17
  have g18 : 2*L 19 ≥ 3*L 18 - 1 := growth 18
  have g19 : 2*L 20 ≥ 3*L 19 - 1 := growth 19
  have g20 : 2*L 21 ≥ 3*L 20 - 1 := growth 20
  have g21 : 2*L 22 ≥ 3*L 21 - 1 := growth 21
  have g22 : 2*L 23 ≥ 3*L 22 - 1 := growth 22
  have g23 : 2*L 24 ≥ 3*L 23 - 1 := growth 23
  omega

/-- The order-ten recurrence with the source's initial vector and offset 0. -/
def a : Nat → Int
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 11
  | 4 => 18
  | 5 => 31
  | 6 => 52
  | 7 => 89
  | 8 => 151
  | 9 => 257
  | n+10 => 2*a (n+9) - a (n+8) + 2*a (n+6) - a (n+5) +
      a (n+3) - a (n+2) - a n
termination_by n => n

private theorem source_rec (n : Nat) : P a n = 0 := by
  unfold P
  rw [a]
  omega

/-- The source asserts equality at every index starting at zero. -/
def claim : Prop := ∀ n : Nat, L n = a n

private theorem vanish_of_agreement (n : Nat)
    (h : ∀ k : Nat, n ≤ k → k ≤ n+10 → L k = a k) : P L n = 0 := by
  unfold P
  rw [h (n+10) (by omega) (by omega), h (n+9) (by omega) (by omega),
      h (n+8) (by omega) (by omega), h (n+6) (by omega) (by omega),
      h (n+5) (by omega) (by omega), h (n+3) (by omega) (by omega),
      h (n+2) (by omega) (by omega), h n (by omega) (by omega)]
  exact source_rec n

private theorem interval_disagreement :
    ∃ i : Nat, 24 ≤ i ∧ i ≤ 35 ∧ L i ≠ a i := by
  classical
  apply Classical.byContradiction
  intro h
  have agree (k : Nat) (hlo : 24 ≤ k) (hhi : k ≤ 35) : L k = a k := by
    apply Classical.byContradiction
    intro hne
    exact h ⟨k,hlo,hhi,hne⟩
  have hp : P L 24 = 0 := vanish_of_agreement 24 (fun k lo hi => agree k lo (by omega))
  have hp' : P L (24+1) = 0 :=
    vanish_of_agreement 25 (fun k lo hi => agree k (by omega) hi)
  have hb := simultaneous_bound 24 hp hp'
  have hg := growth24
  omega

theorem result : ¬ claim := by
  intro h
  obtain ⟨i,_,_,hne⟩ := interval_disagreement
  exact hne (h i)

end D5.S1.Words.KimberlingA289004Refutation
