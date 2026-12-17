/- GID: D5/S3/Quantum/AURICOmega/NativeClock/NativeCircleRadix
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prime onsets and the eventual exactness of powers of the address base. -/

import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset

/-!
Prime onsets and the eventual exactness of powers of the address base.

[Manuscript and proof](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open NativeMomentPopulations NativeMomentInertOnset NativeMomentSplitOnset NativeMomentPopulations

namespace NativeCircleRadix

/-- Exactly the prime factors that have appeared by the given moment order. -/
def onsetReached (p d : ℕ) : Prop :=
  (p=2 ∧ 1≤d) ∨ (p=3 ∧ 2≤d) ∨ (7≤p ∧ p%4=3 ∧ (p+3)/2≤d)

theorem prime_dvd_population_gcd_iff (p d : ℕ) (hp : p.Prime) :
    p ∣ Nat.setGcd (addressCounts d : Set ℕ) ↔ onsetReached p d := by
  rw [Nat.dvd_setGcd_iff]
  by_cases h2 : p=2
  · subst p
    have hsmall := two_onset
    have hform : onsetReached 2 d ↔ 1≤d := by simp [onsetReached]
    rw [hform]
    constructor
    · intro h
      by_contra hd
      have hd0 : d=0 := by omega
      subst d
      exact (by decide : ¬2∣(1:ℕ)) (h 1 hsmall.2)
    · intro hd N hN
      exact hsmall.1 N (addressCounts_anti hd hN)
  · by_cases h3 : p=3
    · subst p
      have hsmall := three_onset
      have hform : onsetReached 3 d ↔ 2≤d := by simp [onsetReached]
      rw [hform]
      constructor
      · intro h
        by_contra hd
        have hd1 : d≤1 := by omega
        exact hsmall.2.2 (h 64 (addressCounts_anti hd1 hsmall.2.1))
      · intro hd N hN
        exact hsmall.1 N (addressCounts_anti hd hN)
    · have hodd := hp.eq_two_or_odd.resolve_left h2
      have hmod : p%4=1 ∨ p%4=3 := by omega
      rcases hmod with hsplit | hinert
      · obtain ⟨N,hN,_,hn⟩ := split_prime_population p d hp hsplit
        have hform : ¬ onsetReached p d := by
          simp [onsetReached,h2,h3,hsplit]
        exact iff_of_false (fun h => hn (h N hN)) hform
      · have h7 : 7≤p := by have := hp.two_le; omega
        have he := sharp_inert_onset p d hp h7 hinert
        have hs : (∀ N ∈ (addressCounts d : Set ℕ), p∣N) ↔
            (∀ N ∈ addressCounts d, 0 < N → p∣N) := by
          refine ⟨fun h n hn _ => h n hn,?_⟩
          intro h n hn
          by_cases hn0 : n=0
          · rw [hn0]
            exact dvd_zero p
          · exact h n hn (Nat.pos_of_ne_zero hn0)
        rw [hs,he]
        simp [onsetReached,h2,h3,h7,hinert]

/-- The complete exact native-circle classification. The positive moments
have the listed prime onsets, and base powers are eventually feasible exactly
when the base contains every prime required at that order. -/
theorem exact_native_circle_radix (d B : ℕ) (hB : 2≤B) :
    (∀ p : ℕ, p.Prime →
      (p ∣ Nat.setGcd (addressCounts d : Set ℕ) ↔ onsetReached p d)) ∧
    ((∃ h : ℕ, 0<h ∧ B^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → onsetReached p d → p∣B) ∧
    ((∃ h₀ : ℕ, ∀ h ≥ h₀, B^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → onsetReached p d → p∣B) := by
  have hp := fun p (h : p.Prime) => prime_dvd_population_gcd_iff p d h
  obtain ⟨N,hN,hpos,_⟩ := split_prime_population 5 d (by decide) (by decide)
  have hR := radix_iff d B hB ⟨N,hN,hpos⟩
  have he : (∀ p : ℕ, p.Prime → p∣Nat.setGcd (addressCounts d : Set ℕ) → p∣B) ↔
      (∀ p : ℕ, p.Prime → onsetReached p d → p∣B) :=
    ⟨fun h p hprime hOn => h p hprime ((hp p hprime).mpr hOn),
     fun h p hprime hDvd => h p hprime ((hp p hprime).mp hDvd)⟩
  exact ⟨hp,hR.1.trans he,hR.2.trans he⟩


end NativeCircleRadix

end

end D5.S3.Quantum.AURICOmega.NativeClock
