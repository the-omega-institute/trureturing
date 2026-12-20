/- GID: D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/ChairCoherence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A repeated local chair block respects adjoints exactly for fixed scalar matrices. -/

module

public import Init

/-! The off-diagonal slots (g,p) with g = 0 form the central chair. All others
are grouped by g XOR p. The local label is the first nonzero endpoint. -/

public section

namespace ChairCoherence

variable {S : Type u}

/-- Coefficient from the slot (u,v) to the slot (g,p), with common local matrix B. -/
@[expose] def entry (z : S) (B : Nat → Nat → S) (g p u v : Nat) : S :=
  if (if g = 0 then 0 else g ^^^ p) = (if u = 0 then 0 else u ^^^ v) then
    B (if g = 0 then p else g) (if u = 0 then v else u)
  else z

private theorem cancel {g p v : Nat} (h : g ^^^ p = g ^^^ v) : p = v := by
  have he := congrArg (fun x => g ^^^ x) h
  change g ^^^ (g ^^^ p) = g ^^^ (g ^^^ v) at he
  rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.zero_xor] at he
  exact he

private theorem scalar_entry (n : Nat) (z c : S) (B : Nat → Nat → S)
    (hb : ∀ i j, i ≤ n → j ≤ n → i ≠ 0 → j ≠ 0 → B i j = if i = j then c else z)
    (g p u v : Nat) (hg : g ≤ n) (hp : p ≤ n) (hu : u ≤ n) (hv : v ≤ n)
    (hgp : g ≠ p) (huv : u ≠ v) :
    entry z B g p u v = if g = u ∧ p = v then c else z := by
  unfold entry
  by_cases h : g = 0
  · subst g
    by_cases k : u = 0
    · subst u
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_left rfl, ite_eq_left rfl, hb p v hp hv (Ne.symm hgp) (Ne.symm huv)]
      by_cases e : p = v
      · rw [ite_eq_left e, ite_eq_left ⟨rfl, e⟩]
      · rw [ite_eq_right e, ite_eq_right (fun w => e w.2)]
    · have hx : 0 ≠ u ^^^ v := fun w => huv (cancel ((Nat.xor_self u).trans w))
      rw [ite_eq_left rfl, ite_eq_right k, ite_eq_right hx, ite_eq_right (fun w => k w.1.symm)]
  · by_cases k : u = 0
    · subst u
      have hx : g ^^^ p ≠ 0 := fun w => hgp (cancel ((Nat.xor_self g).trans w.symm))
      rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right hx, ite_eq_right (fun w => h w.1)]
    · rw [ite_eq_right h, ite_eq_right k, ite_eq_right h, ite_eq_right k, hb g u hg hu h k]
      by_cases e : g = u
      · subst u
        rw [ite_eq_left rfl]
        by_cases f : p = v
        · subst v
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
        · rw [ite_eq_right (fun q => f (cancel q)), ite_eq_right (fun w => f w.2)]
      · rw [ite_eq_right e, ite_self, ite_eq_right (fun w => e w.1)]

/-- On labels 0 through n, conjugating coefficients and reversing both slots
preserves the repeated rule exactly when its nonzero-label block is scalar
with conjugation-fixed scalar. For the three-bit cube n is seven. -/
theorem adjoint_iff_scalar (n : Nat) (z : S) (conj : S → S) (hz : conj z = z)
    (B : Nat → Nat → S) :
    (∀ g p u v, g ≤ n → p ≤ n → u ≤ n → v ≤ n → g ≠ p → u ≠ v →
      entry z B g p u v = conj (entry z B p g v u)) ↔
    ∃ c, conj c = c ∧ ∀ i j, i ≤ n → j ≤ n → i ≠ 0 → j ≠ 0 →
      B i j = if i = j then c else z := by
  constructor
  · intro h
    have hcentre (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (h0 : i ≠ 0) (k0 : j ≠ 0) :
        B i j = conj (if i = j then B i j else z) := by
      have e := h 0 i 0 j (Nat.zero_le _) hi (Nat.zero_le _) hj (Ne.symm h0) (Ne.symm k0)
      unfold entry at e
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h0, ite_eq_right k0,
        ite_eq_right h0, ite_eq_right k0, Nat.xor_zero, Nat.xor_zero] at e
      exact e
    cases n with
    | zero =>
      exact ⟨z, hz, fun _ _ hi _ h0 _ => False.elim (h0 (Nat.eq_zero_of_le_zero hi))⟩
    | succ m =>
      have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have h11 := hcentre 1 1 h1 h1 Nat.one_ne_zero Nat.one_ne_zero
      rw [ite_eq_left rfl] at h11
      refine ⟨B 1 1, h11.symm, ?_⟩
      intro i j hi hj h0 k0
      by_cases e : i = j
      · subst j
        rw [ite_eq_left rfl]
        by_cases f : i = 1
        · rw [f]
        · have t := h i 1 i 1 hi h1 hi h1 f f
          unfold entry at t
          rw [ite_eq_left rfl, ite_eq_right h0, ite_eq_left rfl, ite_eq_right Nat.one_ne_zero] at t
          exact t.trans h11.symm
      · have t := hcentre i j hi hj h0 k0
        rw [ite_eq_right e, hz] at t
        rw [ite_eq_right e]
        exact t
  · rintro ⟨c, hc, hb⟩ g p u v hg hp hu hv hgp huv
    rw [scalar_entry n z c B hb g p u v hg hp hu hv hgp huv,
        scalar_entry n z c B hb p g v u hp hg hv hu (Ne.symm hgp) (Ne.symm huv)]
    by_cases h : g = u ∧ p = v
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, hc]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ⟨e.2, e.1⟩), hz]

end ChairCoherence
