import NativeCertifiedReadout
import NativePrimeRational

namespace NativeDrive
open NativeWords NativeWords.PlaneFiber Filter
noncomputable section

def rotorAt (S : Finset ℕ) (n p : ℕ) (b : Bool) (q : Quaternion ℚ) : Prop :=
  accepted S p (need n) ∧ Quaternion.normSq (embedQ q) = 1 ∧
    planeHopf (embedQ q) =
      (sU b (adapted (sample S p n)),sW b (adapted (sample S p n)))

theorem sample_agrees (S : Finset ℕ) (n p : ℕ) (hp : accepted S p (need n)) :
    sample S p n = residueQ S n := by
  have h := residue_exact S 0 n
  rw [NativeWords.residual,three_shift] at h
  exact_mod_cast (sample_exact S p n hp).trans h.symm

theorem rotor_exists (S : Finset ℕ) (n : ℕ) (b : Bool) :
    ∀ᶠ p in atTop, ∃ q, rotorAt S n p b q := by
  filter_upwards [eventual_accept S (need n)] with p hp
  obtain ⟨q,hq⟩ := adapted_lift b (sample S p n) (abs_nonneg _)
  exact ⟨q,hp,hq⟩

theorem rotor_deficit {S : Finset ℕ} {n p : ℕ} {b : Bool} {q : Quaternion ℚ}
    (h : rotorAt S n p b q) :
    let r : ℝ := adapted (residueQ S n)
    16-cliffEnergy (embedQ q) = 16*r^4/(1+r^2)^2 := by
  obtain ⟨hp,hu,he⟩ := h
  rw [sample_agrees S n p hp] at he
  have ht := (plane_first _ hu).symm.trans (congrArg Prod.fst he)
  exact (s_deficit _ b (adapted (residueQ S n)) hu ht).2

theorem rotor_invariant {S : Finset ℕ} {n p t : ℕ} {b c : Bool} {q u : Quaternion ℚ}
    (h : rotorAt S n p b q) (g : rotorAt S n t c u) :
    cliffEnergy (embedQ q) = cliffEnergy (embedQ u) := by
  exact sub_right_injective ((rotor_deficit h).trans (rotor_deficit g).symm)

theorem rotor_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p b q, rotorAt S n p b q →
      16-cliffEnergy (embedQ q) ≤ C*windowRate n^4) ↔ RiemannHypothesis := by
  obtain ⟨u,hu⟩ := rational_path S (fun _ => false)
  have ref (n p : ℕ) (hp : accepted S p (need n)) : rotorAt S n p false (u n) := by
    unfold rotorAt
    rw [sample_agrees S n p hp]
    exact ⟨hp,hu n⟩
  rw [← rational_iff_rh S (fun _ => false) u hu]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨p,hp⟩ := (eventual_accept S (need n)).exists
    exact hn p false (u n) (ref n p hp)
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    intro p b q hq
    rw [rotor_invariant hq (ref n p hq.1)]
    exact hn

#print axioms rotor_iff_rh
#print axioms rotor_invariant
#print axioms rotor_exists
end
end NativeDrive
