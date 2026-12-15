import NativeDriveLog

namespace NativeDrive
open NativeWords Filter
open scoped Topology
noncomputable section

def mix (x a b c : ℝ) := x + (64*a-20*b+c)/45
def state (v : ℕ → ℝ) (i : ℕ) := if i = 0 then 0 else v i - bitSign (v i)
abbrev Stream := ℕ → ℕ → ℝ

structure Replay (S : Finset ℕ) (lo hi : Stream) where
  left : Stream
  right : Stream
  lower : ∀ j, 0 < j → Tendsto (fun p => left p j) atTop (𝓝 (primeInput S j))
  upper : ∀ j, 0 < j → Tendsto (fun p => right p j) atTop (𝓝 (primeInput S j))
  first : ∀ p, 0 ≤ lo p 1
  firstHi : ∀ p, 0 ≤ hi p 1
  low : ∀ p j, 0 < j → lo p j = mix (left p j)
    (state (lo p) (j-1)) (state (hi p) (j-4)) (state (lo p) (j-16))
  high : ∀ p j, 0 < j → hi p j = mix (right p j)
    (state (hi p) (j-1)) (state (lo p) (j-4)) (state (hi p) (j-16))

def signal (S : Finset ℕ) := drive (primeInput S) (bitState (primeInput S))

def resolved (v l u : ℝ) : Prop :=
  (0 ≤ v ∧ 0 ≤ l ∧ 0 ≤ u) ∨ (v < 0 ∧ l < 0 ∧ u < 0)

theorem mix_limit {x a b c : ℝ} {X A B C : ℕ → ℝ}
    (hx : Tendsto X atTop (𝓝 x)) (ha : Tendsto A atTop (𝓝 a))
    (hb : Tendsto B atTop (𝓝 b)) (hc : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun p => mix (X p) (A p) (B p) (C p)) atTop (𝓝 (mix x a b c)) :=
  hx.add ((((ha.const_mul 64).sub (hb.const_mul 20)).add hc).div_const 45)

theorem stable_step {S : Finset ℕ} {lo hi : Stream} (R : Replay S lo hi) (j : ℕ) :
    Tendsto (fun p => state (lo p) j) atTop (𝓝 (bitState (primeInput S) j)) ∧
    Tendsto (fun p => state (hi p) j) atTop (𝓝 (bitState (primeInput S) j)) ∧
    (0 < j → ∀ᶠ p in atTop, resolved (signal S j) (lo p j) (hi p j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · subst j
      rw [bitState]
      simp [state]
    have hj : 0 < j := Nat.pos_of_ne_zero hz
    have a := ih (j-1) (by omega)
    have b := ih (j-4) (by omega)
    have c := ih (j-16) (by omega)
    have hl : Tendsto (fun p => lo p j) atTop (𝓝 (signal S j)) := by
      simp only [R.low _ j hj]
      exact mix_limit (R.lower j hj) a.1 b.2.1 c.1
    have hu : Tendsto (fun p => hi p j) atTop (𝓝 (signal S j)) := by
      simp only [R.high _ j hj]
      exact mix_limit (R.upper j hj) a.2.1 b.1 c.2.1
    have hr : ∀ᶠ p in atTop, resolved (signal S j) (lo p j) (hi p j) := by
      by_cases ho : j = 1
      · subst j
        have h0 : bitState (primeInput S) 0 = 0 := by rw [bitState]; simp
        have hp : 0 ≤ primeInput S 1 := div_nonneg (node_bound S 1 (by decide)).1 (by norm_num)
        exact Eventually.of_forall fun p =>
          Or.inl ⟨by simpa [signal,drive,h0] using hp,R.first p,R.firstHi p⟩
      rcases lt_or_gt_of_ne (drive_ne S j (by omega)) with hn|hp
      · filter_upwards [hl.eventually (gt_mem_nhds hn),hu.eventually (gt_mem_nhds hn)]
          with p h1 h2 using Or.inr ⟨hn,h1,h2⟩
      · filter_upwards [hl.eventually (lt_mem_nhds hp),hu.eventually (lt_mem_nhds hp)]
          with p h1 h2 using Or.inl ⟨hp.le,h1.le,h2.le⟩
    have hs : ∀ᶠ p in atTop, bitSign (lo p j) = bitSign (signal S j) ∧
        bitSign (hi p j) = bitSign (signal S j) := by
      filter_upwards [hr] with p h
      rcases h with ⟨v,l,u⟩|⟨v,l,u⟩
      · simp [bitSign,v,l,u]
      · simp [bitSign,not_le.mpr v,not_le.mpr l,not_le.mpr u]
    refine ⟨?_,?_,fun _ => hr⟩
    · rw [bitState_step _ j hj]
      apply (hl.sub_const (bitSign (signal S j))).congr'
      filter_upwards [hs] with p h using by simp [state,hz,h.1]
    · rw [bitState_step _ j hj]
      apply (hu.sub_const (bitSign (signal S j))).congr'
      filter_upwards [hs] with p h using by simp [state,hz,h.2]

theorem finite_prefix {S : Finset ℕ} {lo hi : Stream} (R : Replay S lo hi) (n : ℕ) :
    ∀ᶠ p in atTop, ∀ j, 0 < j → j ≤ n → resolved (signal S j) (lo p j) (hi p j) := by
  induction n with
  | zero => exact Eventually.of_forall fun p j hj h => by omega
  | succ n ih =>
    filter_upwards [ih,(stable_step R (n+1)).2.2 (by omega)] with p hp hs
    intro j hj hn
    rcases Nat.eq_or_lt_of_le hn with he|he
    · subst j; exact hs
    exact hp j hj (by omega)

theorem precision_schedule {S : Finset ℕ} {lo hi : Stream} (R : Replay S lo hi)
    (n : ℕ) (bits : ℕ → ℕ) (h : Tendsto bits atTop atTop) :
    ∃ N, ∀ m ≥ N, ∀ j, 0 < j → j ≤ n →
      resolved (signal S j) (lo (bits m) j) (hi (bits m) j) :=
  eventually_atTop.1 (h.eventually (finite_prefix R n))

#print axioms precision_schedule
#print axioms stable_step
end
end NativeDrive
