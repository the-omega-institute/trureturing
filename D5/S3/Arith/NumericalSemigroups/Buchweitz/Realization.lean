/- GID: D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Buchweitz/Realization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every finite Buchweitz set of indices at least two is realized at depth two with unbounded conductor. -/
import D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
import D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
import Mathlib.Data.Set.Finite.Basic

/-!
# Universal realization of Buchweitz sets by depth-two gapsets

The inverse finite differences supply the cap multiplicities. A separated
fringe realizes the resulting square profile, which transfers by reflection
to the signed excess of a numerical-semigroup gapset. This answers Question
4.3 of Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio
(arXiv:2011.09187v2).
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization

open scoped Pointwise

/-- A bounded target is realized with a conductor above any prescribed bound.
The cardinality formula uses the original pointwise iterated sumset. -/
private theorem realizes_target_with_cutoff {N : ℕ} (T : Finset ℕ) (hN : 2 ≤ N)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ N) (B : ℕ) :
    let indicator : ℕ → Bool := fun j => decide (j ∈ T)
    ∃ (S : AddSubmonoid ℕ) (G : Finset ℕ) (L m c : ℕ),
      (G : Set ℕ) = (S : Set ℕ)ᶜ ∧
      IsLeast {x : ℕ | 0 < x ∧ x ∈ S} m ∧
      IsLeast {x : ℕ | ∀ y, x ≤ y → y ∈ S} c ∧
      (c + m - 1) / m = 2 ∧
      B < c ∧
      (∀ n : ℕ, 1 ≤ n →
        ((n • G).card : ℤ) =
          Profile.H N indicator n + (n : ℤ) * ((c : ℤ) - 2) + 1 - L ∧
        GapsetTransfer.beta G n = Profile.beta N indicator n) ∧
      (∀ n : ℕ, N < n → GapsetTransfer.beta G n ≤ 0) ∧
      GapsetTransfer.buchweitzSet G = (T : Set ℕ) := by
  let indicator : ℕ → Bool := fun j => decide (j ∈ T)
  let K : ℕ := (Profile.W N indicator 2).toNat
  let cap : Fin K → ℕ := Profile.cap N indicator
  have hK : (K : ℤ) = Profile.W N indicator 2 :=
    Int.toNat_of_nonneg (Profile.W_nonneg indicator le_rfl)
  have hcap : ∀ h, 2 ≤ cap h ∧ cap h ≤ N := Profile.cap_bounds N indicator
  let R : ℕ := 2 * N - 1
  let b : ℕ := 2 * R + 1
  let a : ℕ := max ((K + 1) * b) (B + 1)
  let d : ℕ :=
    (Profile.slope N - 2 * (Profile.W N indicator 2 + 3)).toNat
  let L : ℕ := (R + 1) * a
  let D : ℕ := L + (L + d) - 2
  let F : Finset ℕ := Fringe.fringe a R b cap
  have hR : 2 ≤ R := by dsimp [R]; omega
  have hb : 2 * R < b := by dsimp [b]; omega
  have ha : (K + 1) * b ≤ a := le_max_left _ _
  have hc : ∀ h, 2 * cap h ≤ R + 1 := by
    intro h
    have := (hcap h).2
    dsimp [R]
    omega
  have hbudget := Profile.depthTwoBudget indicator hN
  have hdCast : (d : ℤ) =
      Profile.slope N - 2 * (Profile.W N indicator 2 + 3) :=
    Int.toNat_of_nonneg (by omega)
  have hd : 2 ≤ d := by omega
  have h0 : 0 ∈ F := Fringe.zero_mem_fringe a R b K cap
  have hend : ∀ x ∈ F, x + 1 < L :=
    fun _ hx => Fringe.fringe_point_lt_cutoff_sub_one hR hb ha
      (fun h => (hcap h).1) hx
  have hF : ∀ x ∈ F, x < L := fun x hx => by have := hend x hx; omega
  have hL := hend 0 h0
  have hmissing : L - 1 ∉ F := fun hx => by have := hend (L - 1) hx; omega
  have hD : 2 * L - 1 ≤ D := by dsimp [D]; omega
  have hBa : B + 1 ≤ a := le_max_right _ _
  have haL : a ≤ L := Nat.le_mul_of_pos_left a (by omega)
  have hBc : B < D + 2 := by omega
  let G : Finset ℕ := GapsetTransfer.reflectedGapset F L D
  let S : AddSubmonoid ℕ := GapsetTransfer.reflectedSemigroup F L D hF hD
  have hfringe : (F.card : ℤ) = 4 + Profile.W N indicator 2 := by
    have hcard : F.card = 4 + K :=
      Fringe.card_fringe cap hR hb ha hc (fun h => (hcap h).1)
    rw [hcard, Int.natCast_add, hK]
    rfl
  have htrunc (n : ℕ) :
      ((GapsetTransfer.truncatedFringe F L n).card : ℤ) =
        Profile.H N indicator n := by
    exact Profile.fringe_profile indicator hN ha n
  have hbeta (n : ℕ) (hn : 1 ≤ n) :
      GapsetTransfer.beta G n = Profile.beta N indicator n := by
    change GapsetTransfer.beta
      (GapsetTransfer.reflectedGapset F L (L + (L + d) - 2)) n = _
    rw [GapsetTransfer.beta_reflectedGapset_construction h0 hF (by omega) hn,
      htrunc n, hfringe, hdCast]
    unfold Profile.beta
    ring
  obtain ⟨hm, hcnd, hdepth⟩ :=
    GapsetTransfer.reflectedSemigroup_depth_two h0 hF hD hmissing
  refine ⟨S, G, L, GapsetTransfer.gapBoundary L D, D + 2,
    GapsetTransfer.reflectedGapset_eq_complement hF hD,
    hm, hcnd, hdepth, hBc, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, hbeta n hn⟩
    have hnD := Nat.le_mul_of_pos_left D hn
    have hnL : L ≤ n * D + 1 := by omega
    change ((n • GapsetTransfer.reflectedGapset F L D).card : ℤ) = _
    rw [GapsetTransfer.card_nsmul_reflectedGapset h0 hF hD hn,
      Int.natCast_add, htrunc n, Int.natCast_sub hnL]
    push_cast
    ring
  · intro n hn
    rw [hbeta n (by omega)]
    exact Profile.beta_tail_nonpos indicator hN hn
  · ext n
    change (2 ≤ n ∧ 0 < GapsetTransfer.beta G n) ↔ n ∈ T
    by_cases hn : 2 ≤ n
    · rw [hbeta n (by omega)]
      exact Profile.finite_target T hN hT n
    · have hnot : n ∉ T := fun ht => hn (hT n ht).1
      simp [hn, hnot]

/-- Every finite subset of the indices at least two is the Buchweitz set of
a depth-two numerical semigroup, with arbitrarily large conductor. -/
theorem exists_gapset_with_buchweitz_set (T : Set ℕ) (hfinite : T.Finite)
    (hT : T ⊆ Set.Ici 2) (B : ℕ) :
    ∃ (S : AddSubmonoid ℕ) (G : Finset ℕ) (m c : ℕ),
      (G : Set ℕ) = (S : Set ℕ)ᶜ ∧
      IsLeast {x : ℕ | 0 < x ∧ x ∈ S} m ∧
      IsLeast {x : ℕ | ∀ y, x ≤ y → y ∈ S} c ∧
      (c + m - 1) / m = 2 ∧ B < c ∧
      GapsetTransfer.buchweitzSet G = T := by
  let target := hfinite.toFinset
  let N := max 2 (target.sup id)
  have hN : 2 ≤ N := le_max_left _ _
  have hbounded (n : ℕ) (hn : n ∈ target) : 2 ≤ n ∧ n ≤ N :=
    ⟨hT (hfinite.mem_toFinset.mp hn), (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩
  obtain ⟨S, G, _, m, c, hG, hm, hc, hdepth, hB, _, _, hsupport⟩ :=
    realizes_target_with_cutoff target hN hbounded B
  exact ⟨S, G, m, c, hG, hm, hc, hdepth, hB, hsupport.trans hfinite.coe_toFinset⟩

end D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization
