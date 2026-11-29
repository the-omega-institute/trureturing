/- GID: D5/S3/Topology/StableCategory/TwoCentreProtectedInterval
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/TwoCentreProtectedInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two centres suffice to select a fold outside protected consecutive links. -/

module

public import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

/-!
# Gap selection outside a protected interval in a capped cycle

The consecutive-path case of the two-centre argument in
`q63-dynamic-trace-lemma.txt`. The two alternatives give the link-index
hypotheses for the long-gap fold and the residue-centre fold.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.TwoCentreProtectedInterval

/-- A neighbouring missing pair propagates along the complementary path if
neither end of a missing pair can be adjacent to a selected vertex. -/
private theorem no_adjacent_missing {P : ℕ → Prop} {k n a : ℕ}
    (hwidth : k + 1 < n) (hka : k ≤ a) (han : a < n) (ha : P a)
    (hbefore : ∀ j, k ≤ j → j + 2 < n → ¬ P (j + 1) → ¬ P (j + 2) → ¬ P j)
    (hafter : ∀ j, k ≤ j → j + 2 < n → ¬ P j → ¬ P (j + 1) → ¬ P (j + 2)) :
    ∀ j, k ≤ j → j + 1 < n → ¬ (¬ P j ∧ ¬ P (j + 1)) := by
  let pair (j : ℕ) := ¬ P j ∧ ¬ P (j + 1)
  have same (j : ℕ) (hj : k ≤ j) : j + 1 < n → (pair k ↔ pair j) := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ j hj ih =>
      intro hjn
      have hjn' : j + 2 < n := by omega
      have step : pair j ↔ pair (j + 1) := by
        constructor
        · rintro ⟨h₀, h₁⟩
          exact ⟨h₁, hafter j hj hjn' h₀ h₁⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨hbefore j hj hjn' h₁ h₂, h₁⟩
      exact (ih (by omega)).trans step
  intro j hj hjn hpair
  have all_pairs (i : ℕ) (hi : k ≤ i) (hin : i + 1 < n) : pair i :=
    (same i hi hin).mp ((same j hj hjn).mpr hpair)
  by_cases han' : a + 1 < n
  · exact (all_pairs a hka han').1 ha
  · have he : a - 1 + 1 = a := by omega
    have hmissing : ¬ P (a - 1 + 1) := (all_pairs (a - 1) (by omega) (by omega)).2
    exact hmissing (by rwa [he])

private theorem retained_or_retained {retained : ZMod 3 → Prop} {x y : ZMod 3}
    (htwo : ∃ a b : ZMod 3, retained a ∧ retained b ∧ a ≠ b)
    (hxy : x ≠ y) : retained x ∨ retained y := by
  have intersect : ∀ x y a b : ZMod 3, x ≠ y → a ≠ b →
      x = a ∨ x = b ∨ y = a ∨ y = b := by decide
  obtain ⟨a, b, ha, hb, hab⟩ := htwo
  rcases intersect x y a b hxy hab with h | h | h | h
  · exact Or.inl (h.symm ▸ ha)
  · exact Or.inl (h.symm ▸ hb)
  · exact Or.inr (h.symm ▸ ha)
  · exact Or.inr (h.symm ▸ hb)

/-- Outside a protected pair or triple, there is a selected endpoint of a
long gap or a selected neighbour of a hole whose residue is retained.
For a protected pair, `hpair` gives the free endpoint's retained residue
when the sole hole is at either end of the complementary path. -/
theorem exists_unprotected_gap_endpoint {n : ℕ} (hn : 6 ≤ n) (h3 : 3 ∣ n)
    {selected : ZMod n → Prop} {retained : ZMod 3 → Prop} {s : ZMod n} {k : ℕ}
    (hk : k = 2 ∨ k = 3)
    (htwo : ∃ a b : ZMod 3, retained a ∧ retained b ∧ a ≠ b)
    (hprotected : ∀ i < k, selected (s + (i : ZMod n)))
    (hmissing : ∃ x, ¬ selected x)
    (hextra : ∃ x, selected x ∧ ∀ i < k, x ≠ s + (i : ZMod n))
    (htriple : k = 3 → retained (ZMod.castHom h3 (ZMod 3) (s + 1)))
    (hpair : k = 2 → ∀ i : ℕ, (i = k ∨ i = n - 1) →
      ¬ selected (s + (i : ZMod n)) →
      (∀ j < n, ¬ selected (s + (j : ZMod n)) → j = i) →
      (i = k → retained (ZMod.castHom h3 (ZMod 3) (s + 3))) ∧
      (i = n - 1 → retained (ZMod.castHom h3 (ZMod 3) (s - 2)))) :
    ∃ x : ZMod n, selected x ∧ (∀ i < k, x ≠ s + (i : ZMod n)) ∧
      (((¬ selected (x - 1) ∧ ¬ selected (x - 2)) ∨
        (¬ selected (x + 1) ∧ ¬ selected (x + 2))) ∨
       (retained (ZMod.castHom h3 (ZMod 3) x) ∧
        (¬ selected (x - 1) ∨ ¬ selected (x + 1)))) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let offset (i : ℕ) : ZMod n := s + (i : ZMod n)
  let P (i : ℕ) : Prop := selected (offset i)
  let r := ZMod.castHom h3 (ZMod 3)
  have hkmax : k ≤ 3 := by rcases hk with h | h <;> omega
  have at_offset (x : ZMod n) : offset (x - s).val = x := by
    change s + ((x - s).val : ZMod n) = x
    rw [ZMod.natCast_zmod_val, add_comm s, sub_add_cancel]
  have unprotected {j : ℕ} (hkj : k ≤ j) (hjn : j < n) :
      ∀ i < k, offset j ≠ offset i := by
    intro i hik he
    change s + (j : ZMod n) = s + (i : ZMod n) at he
    have hv := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt hjn, ZMod.val_natCast_of_lt (show i < n by omega)] at hv
    omega
  have step (j : ℕ) : offset (j + 1) = offset j + 1 := by
    simp only [offset, Nat.cast_add, Nat.cast_one, add_assoc]
  have step_two (j : ℕ) : offset (j + 2) = offset j + 2 := by
    simp only [offset, Nat.cast_add, Nat.cast_ofNat, add_assoc]
  have back (j : ℕ) : offset (j + 1) - 1 = offset j := by
    rw [step, add_sub_cancel_right]
  have back_two (j : ℕ) : offset (j + 2) - 2 = offset j := by
    rw [step_two, add_sub_cancel_right]
  obtain ⟨z, hz, hzfree⟩ := hextra
  let a := (z - s).val
  have han : a < n := ZMod.val_lt _
  have hka : k ≤ a := by
    by_contra h
    exact hzfree a (by omega) (at_offset z).symm
  have ha : P a := by
    change selected (offset a)
    rw [show offset a = z from at_offset z]
    exact hz
  by_contra hno
  have isolated : ∀ j, k ≤ j → j + 1 < n → ¬ (¬ P j ∧ ¬ P (j + 1)) := by
    refine no_adjacent_missing (P := P) (by omega) hka han ha ?_ ?_
    · intro j hkj hjn h₁ h₂ hj
      have hnear : ¬ selected (offset j + 1) := by
        rw [← step j]
        exact h₁
      have hfar : ¬ selected (offset j + 2) := by
        rw [← step_two j]
        exact h₂
      exact hno ⟨offset j, hj, unprotected hkj (by omega), Or.inl (Or.inr ⟨hnear, hfar⟩)⟩
    · intro j hkj hjn h₀ h₁ hj
      have hnear : ¬ selected (offset (j + 2) - 1) := by
        change ¬ selected (offset ((j + 1) + 1) - 1)
        rw [back (j + 1)]
        exact h₁
      have hfar : ¬ selected (offset (j + 2) - 2) := by
        rw [back_two j]
        exact h₀
      exact hno ⟨offset (j + 2), hj, unprotected (by omega) hjn,
        Or.inl (Or.inl ⟨hnear, hfar⟩)⟩
  have residue_absent (j : ℕ) (hkj : k ≤ j) (hjn : j < n) (hj : P j)
      (hgap : ¬ selected (offset j - 1) ∨ ¬ selected (offset j + 1)) :
      ¬ retained (r (offset j)) :=
    fun hr => hno ⟨offset j, hj, unprotected hkj hjn, Or.inr ⟨hr, hgap⟩⟩
  -- An interior hole has two selected, unprotected neighbours two steps apart.
  have hole_at_end (i : ℕ) (hin : i < n) (hi : ¬ P i) : i = k ∨ i = n - 1 := by
    have hki : k ≤ i := by
      by_contra h
      exact hi (hprotected i (by omega))
    by_cases hstart : i = k
    · exact Or.inl hstart
    by_cases hend : i = n - 1
    · exact Or.inr hend
    exfalso
    let j := i - 1
    have hji : j + 1 = i := by
      dsimp only [j]
      omega
    have hkj : k ≤ j := by
      dsimp only [j]
      omega
    have hjn : j + 2 < n := by omega
    have hhole : ¬ P (j + 1) := by rwa [hji]
    have hleft : P j := by
      by_contra h
      exact isolated j hkj (by omega) ⟨h, hhole⟩
    have hright : P (j + 2) := by
      by_contra h
      exact isolated (j + 1) (by omega) (by omega) ⟨hhole, h⟩
    have hl := residue_absent j hkj (by omega) hleft (Or.inr (by
      rw [← step j]
      exact hhole))
    have hr := residue_absent (j + 2) (by omega) hjn hright (Or.inl (by
      change ¬ selected (offset ((j + 1) + 1) - 1)
      rw [back (j + 1)]
      exact hhole))
    have distinct : ∀ u : ZMod 3, u ≠ u + 2 := by decide
    have hne : r (offset j) ≠ r (offset (j + 2)) := by
      simpa only [step_two, map_add, map_ofNat] using distinct (r (offset j))
    exact (retained_or_retained htwo hne).elim hl hr
  have left_absent (hhole : ¬ P k) : ¬ retained (r (offset (k + 1))) := by
    refine residue_absent (k + 1) (by omega) (by omega) ?_ (Or.inl ?_)
    · by_contra h
      exact isolated k le_rfl (by omega) ⟨hhole, h⟩
    · rw [back]
      exact hhole
  have right_offset : offset (n - 2) = s - 2 := by
    simp only [offset, Nat.cast_sub (show 2 ≤ n by omega), ZMod.natCast_self,
      Nat.cast_ofNat, sub_eq_add_neg, zero_add]
  have right_absent (hhole : ¬ P (n - 1)) : ¬ retained (r (s - 2)) := by
    rw [← right_offset]
    have he : n - 2 + 1 = n - 1 := by omega
    have hnext : ¬ P (n - 2 + 1) := by rwa [he]
    refine residue_absent (n - 2) (by omega) (by omega) ?_ (Or.inr ?_)
    · by_contra h
      exact isolated (n - 2) (by omega) (by omega) ⟨h, hnext⟩
    · rw [← step (n - 2)]
      exact hnext
  obtain ⟨x, hx⟩ := hmissing
  let i := (x - s).val
  have hin : i < n := ZMod.val_lt _
  have hi : ¬ P i := by
    change ¬ selected (offset i)
    rw [show offset i = x from at_offset x]
    exact hx
  have hend := hole_at_end i hin hi
  rcases hk with hk2 | hk3
  · have hleft : offset (k + 1) = s + 3 := by
      simp only [offset, show k + 1 = 3 by omega, Nat.cast_ofNat]
    have distinct : ∀ u : ZMod 3, u + 3 ≠ u - 2 := by decide
    have hne : r (s + 3) ≠ r (s - 2) := by
      simpa only [map_add, map_sub, map_ofNat] using distinct (r s)
    have not_both (hl : ¬ P k) (hr : ¬ P (n - 1)) : False := by
      have h := left_absent hl
      rw [hleft] at h
      exact (retained_or_retained htwo hne).elim h (right_absent hr)
    have unique_hole (j : ℕ) (hjn : j < n) (hj : ¬ P j) : j = i := by
      rcases hend with hil | hir <;> rcases hole_at_end j hjn hj with hjl | hjr
      · exact hjl.trans hil.symm
      · exact (not_both (hil ▸ hi) (hjr ▸ hj)).elim
      · exact (not_both (hjl ▸ hj) (hir ▸ hi)).elim
      · exact hjr.trans hir.symm
    obtain ⟨hl, hr⟩ := hpair hk2 i hend hi unique_hole
    rcases hend with hil | hir
    · apply left_absent (hil ▸ hi)
      rw [hleft]
      exact hl hil
    · exact right_absent (hir ▸ hi) (hr hir)
  · have hleft : offset (k + 1) = s + 4 := by
      simp only [offset, show k + 1 = 4 by omega, Nat.cast_ofNat]
    have left_residue : ∀ u : ZMod 3, u + 4 = u + 1 := by decide
    have right_residue : ∀ u : ZMod 3, u - 2 = u + 1 := by decide
    have hl : r (offset (k + 1)) = r (s + 1) := by
      simpa only [hleft, map_add, map_ofNat, map_one] using left_residue (r s)
    have hr : r (s - 2) = r (s + 1) := by
      simpa only [map_add, map_sub, map_ofNat, map_one] using right_residue (r s)
    rcases hend with hil | hir
    · exact left_absent (hil ▸ hi) (hl.symm ▸ htriple hk3)
    · exact right_absent (hir ▸ hi) (hr.symm ▸ htriple hk3)

end D5.S3.Topology.StableCategory.TwoCentreProtectedInterval
