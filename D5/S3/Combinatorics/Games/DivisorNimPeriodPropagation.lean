/- GID: D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/DivisorNimPeriodPropagation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded mex recurrences with periodic forcing have positive eventual periods. -/

import D5.S3.Combinatorics.Games.DivisorNimBound
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Games.DivisorNimGrundy

open D5.S0.Certificates.Games.CrimGrundyRefutation (mex mex_spec)

/-- The native one-heap game has exactly all smaller heap values as followers. -/
theorem singleton_grundy : ∀ n, 0 < n → grundy ({n} : Position) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hvals : (moves ({n} : Position)).image grundy = Finset.range n := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨Q, hQ, rfl⟩
        rcases moves_spec hQ with ⟨h, hh, d, hd, rfl⟩
        have he : h = n := by simpa using hh
        subst h
        have herase : ({n} : Position).erase n = 0 := by simp
        by_cases he : n - d = 0
        · simp only [successor, he, if_true, Multiset.erase_singleton,
            Multiset.add_zero, grundy_empty, Finset.mem_range]
          exact hn
        · have hs : successor ({n} : Position) n d = {n - d} := by
            simp [successor, he]
          rw [hs, ih (n - d) (by have := hd.1; omega) (by omega)]
          exact Finset.mem_range.mpr (by have := hd.1; omega)
      · intro hv
        have hvn := Finset.mem_range.mp hv
        have hd : legal ({n} : Position) n (n - v) := by
          exact ⟨by omega, by omega, by simp [dividesAll]⟩
        have hQ := successor_is_move (P := ({n} : Position)) (by simp) hd
        refine Finset.mem_image.mpr ⟨_, hQ, ?_⟩
        by_cases hv0 : v = 0
        · subst v
          simp [successor, grundy_empty]
        · have hs : successor ({n} : Position) n (n - v) = {v} := by
            simp [successor, Nat.sub_sub_self (by omega : v ≤ n), hv0]
          rw [hs, ih v hvn (by omega)]
    rw [grundy_eq, hvals]
    apply le_antisymm
    · by_contra h
      have := (mex_spec (Finset.range n)).2 n (by omega)
      simp at this
    · by_contra h
      exact (mex_spec (Finset.range n)).1 (Finset.mem_range.mpr (by omega))

/-- A bounded mex recurrence with finitely many positive lookbacks and an
actually periodic forcing set has a positive eventual period. The lag bound,
value bound, forcing period and threshold are arbitrary natural numbers. -/
theorem bounded_mex_recurrence_eventually_periodic
    (f : ℕ → ℕ) (L : Finset ℕ) (S : ℕ → Finset ℕ) (N D B T : ℕ)
    (hT : 0 < T) (hL : ∀ d ∈ L, 0 < d ∧ d ≤ D)
    (hbound : ∀ n, N ≤ n → f n ≤ B)
    (hsignal : ∀ n, N ≤ n → S (n + T) = S n)
    (hrec : ∀ n, N + D ≤ n →
      f n = mex ((L.image fun d => f (n - d)) ∪ S n)) :
    ∃ p, 0 < p ∧ ∃ M, ∀ n, M ≤ n → f (n + p) = f n := by
  classical
  have hsignal_mul : ∀ n, N ≤ n → ∀ k, S (n + T * k) = S n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hsignal (n + T * k) (by omega), ih]
  let state (i : ℕ) : Fin D → Fin (B + 1) := fun k =>
    ⟨f (N + T * i + k.val), by have := hbound (N + T * i + k.val) (by omega); omega⟩
  obtain ⟨i, j, hneij, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have collision : ∃ i j, i < j ∧ state i = state j := by
    rcases lt_or_gt_of_ne hneij with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := collision
  have propagate : ∀ t, f (N + T * j + t) = f (N + T * i + t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < D
      · exact congrArg (fun v : Fin (B + 1) => v.val) (congrFun heq ⟨t, ht⟩).symm
      · rw [hrec (N + T * j + t) (by omega), hrec (N + T * i + t) (by omega)]
        have hF : S (N + T * j + t) = S (N + T * i + t) := by
          have h₁ := hsignal_mul (N + t) (by omega) j
          have h₂ := hsignal_mul (N + t) (by omega) i
          simpa only [Nat.add_right_comm] using h₁.trans h₂.symm
        rw [hF]
        congr 2
        apply Finset.image_congr
        intro d hd
        obtain ⟨hd0, hdD⟩ := hL d hd
        have htd : d ≤ t := by omega
        have hstep := ih (t - d) (by omega)
        simpa only [Nat.add_sub_assoc htd] using hstep
  refine ⟨T * (j - i), Nat.mul_pos hT (by omega), N + T * i, ?_⟩
  intro n hn
  have hstep := propagate (n - (N + T * i))
  have he : N + T * j + (n - (N + T * i)) = n + T * (j - i) := by
    have hmul : T * j = T * i + T * (j - i) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : i ≤ j)]
    omega
  have he' : N + T * i + (n - (N + T * i)) = n := Nat.add_sub_of_le hn
  rwa [he, he'] at hstep

end D5.S3.Combinatorics.Games.DivisorNimGrundy
