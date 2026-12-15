import NativeHopfLocalGap
namespace NativeHopfGapFusion
open NativeHopfOrbit NativeHopfConsecutive NativeHopfGap NativeHopfLocalGap
open NativeWords Real Filter
noncomputable section

def fuse (m l j k : ℕ) (u v : (ℝ × ℝ) × (ℝ × ℝ)) :=
  mul (strip l (j+k) v) (invPoint (strip m j u))

theorem phase (m l j k : ℕ) (x e r : ℝ) :
    fuse m l j k (obs m j x e) (obs l (j+k) x r) = point (k*x) := by
  rw [fuse,cancel,cancel,neg,add,Nat.cast_add]
  congr 1
  ring

def decoded (S : Finset ℕ) (m l j : ℕ → ℕ) (k : ℕ) (e r : ℕ → ℝ) (n : ℕ) :=
  let w := fuse (m n) (l n) (j n) k (obs (m n) (j n) (signal S n) (e n))
    (obs (l n) (j n+k) (signal S n) (r n))
  128*arcsin w.2/π/k

theorem identity (S : Finset ℕ) (m l j : ℕ → ℕ) (k : ℕ) (e r : ℕ → ℝ) :
    decoded S m l j k e r = output S m k e := by
  funext n
  simp only [decoded,phase,output,recoverSignal,cancel]

theorem exactEventually (S : Finset ℕ) (m l j : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (e r : ℕ → ℝ) :
    decoded S m l j k e r =ᶠ[atTop] signal S := by
  rw [identity]
  exact eventual S m k hk e

theorem fusionRH (S : Finset ℕ) (m l j : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (e r : ℕ → ℝ) :
    controlled (decoded S m l j k e r) ↔ RiemannHypothesis := by
  rw [identity]
  exact criterion S m k hk e

#print axioms phase
#print axioms identity
#print axioms exactEventually
#print axioms fusionRH
end
end NativeHopfGapFusion
