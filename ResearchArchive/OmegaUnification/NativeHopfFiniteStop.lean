import NativeHopfOrderWitness
namespace NativeHopfFiniteStop
open NativeWords NativeHopfFinitePhase NativeHopfOrderWitness NativeHopfUnknownOrder
open NativeHopfUnique Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def primitive (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else primitive f (n/2) - f (n/2)
termination_by n
decreasing_by omega

theorem integrate (f : ℕ → ℝ) : delta2 (primitive f) =ᶠ[atTop] f := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have t : primitive f (2*n) = primitive f n - f n := by
    rw [primitive,ite_eq_right (by omega : 2*n ≠ 0),show 2*n/2 = n by omega]
  rw [delta2,t]
  ring

theorem congrDelta {f g : ℕ → ℝ} (h : f =ᶠ[atTop] g) (d : ℕ) :
    (delta2^[d]) f =ᶠ[atTop] (delta2^[d]) g := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    filter_upwards [ih,twice_top.eventually ih] with n a b
    rw [delta2,delta2,a,b]

theorem build (d : ℕ) : ∃ b : ℕ → ℝ, (delta2^[d]) b =ᶠ[atTop] fun _ => 1 := by
  induction d with
  | zero => exact ⟨fun _ => 1,EventuallyEq.rfl⟩
  | succ d ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨primitive b,?_⟩
    rw [Function.iterate_succ_apply]
    exact (congrDelta (integrate b) d).trans h

theorem extend (N m : ℕ) (u : ℕ → ℝ) :
    ∃ b : ℕ → ℝ, (∀ n ≤ N, b n = u n) ∧ phase (m+1) b ∧ ¬ phase m b := by
  obtain ⟨f,h⟩ := build m
  let b := fun n => if n ≤ N then u n else f n
  have e : b =ᶠ[atTop] f := by
    filter_upwards [eventually_gt_atTop N] with n hn
    exact ite_eq_right (not_le.mpr hn)
  have t := (congrDelta e m).trans h
  refine ⟨b,fun n hn => ite_eq_left hn,?_,?_⟩
  · unfold phase
    filter_upwards [t,twice_top.eventually t] with n a c
    refine ⟨0,?_⟩
    rw [Function.iterate_succ_apply',delta2,a,c]
    norm_num
  · intro bad
    obtain ⟨n,a,k,c⟩ := (t.and bad).exists
    have r : (1:ℝ) = 256*(k:ℝ) := a.symm.trans c
    have j : (1:ℤ) = 256*k := by exact_mod_cast r
    omega

theorem noStop (S : Finset ℕ) (g : ℕ → Fin 64) (p : ℕ → Q)
    (hp : ∀ n, normSq (p n) = 1) (rh : RiemannHypothesis)
    (u : ℕ → ℝ) (N m : ℕ) :
    let y := fun b => view (threeScale (observed S blockBase)) b g p
    ∃ b, (∀ n ≤ N, y b n = y u n) ∧ ¬ test m (y b) ∧ test (m+1) (y b) := by
  intro y
  obtain ⟨b,e,h,t⟩ := extend N m u
  have w : ∃ d, phase d b := ⟨m+1,h⟩
  refine ⟨b,?_,fun a => t ((exactOrder S m b w g p hp).mp a).2,
    (exactOrder S (m+1) b w g p hp).mpr ⟨rh,h⟩⟩
  intro n hn
  simp only [y,view,e n hn]

#print axioms noStop
#print axioms extend
end
end NativeHopfFiniteStop
