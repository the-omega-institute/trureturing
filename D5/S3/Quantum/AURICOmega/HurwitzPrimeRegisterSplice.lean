/- GID: D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.register_splice_iff; instance=D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.cycleTriple; result=D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.register_splice_iff
   digest: Exact multiplication of six-prime addresses restricts signed one-step and two-step Hurwitz coincidences to three cyclic transitions on each side. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation

open scoped Quaternion
namespace D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
open HurwitzGateRelation (Spin Gate left right rotor action rel rel_iff_action)

/-- The three positive signs select their corresponding prime factors. -/
def spinAddress (u : Spin) (i j k : ℕ) : ℕ :=
  (if u.val / 4 = 0 then i else 1) * (if u.val / 2 % 2 = 0 then j else 1) *
    (if u.val % 2 = 0 then k else 1)

/-- The ordered inner and outer trigrams use the first six primes. -/
def address (g : Gate) : ℕ := spinAddress (left g) 2 3 5 * spinAddress (right g) 7 11 13

/-- Three chronological cases in the frozen positive-first trigram order. -/
def cycleTriple (first second target : Spin) : Prop :=
  (first, second, target) = (3,6,2) ∨ (first, second, target) = (5,3,1) ∨
    (first, second, target) = (6,5,4)

private instance (a b c : Spin) : Decidable (cycleTriple a b c) := by
  unfold cycleTriple
  infer_instance

private instance (a b : ℍ[ℚ]) : Decidable (a = b) :=
  decidable_of_iff _ Quaternion.ext_iff.symm

private abbrev inner (u : Spin) := spinAddress u 2 3 5
private abbrev outer (u : Spin) := spinAddress u 7 11 13

private theorem coprime : ∀ u v : Spin, (inner u).Coprime (outer v) := by decide +kernel

private theorem inner_pos : ∀ u : Spin, 0 < inner u := by decide +kernel

private theorem split_address (a b c : Gate) :
    address a * address b = address c ↔
      inner (left a) * inner (left b) = inner (left c) ∧
      outer (right a) * outer (right b) = outer (right c) := by
  unfold address
  rw [mul_mul_mul_comm]
  constructor
  · intro h
    have d₁ : inner (left a) * inner (left b) ∣ inner (left c) :=
      ((coprime _ _).mul_left (coprime _ _)).dvd_of_dvd_mul_right
        (h ▸ Nat.dvd_mul_right _ _)
    have d₂ : inner (left c) ∣ inner (left a) * inner (left b) :=
      ((coprime _ _).mul_right (coprime _ _)).dvd_of_dvd_mul_right
        (h.symm ▸ Nat.dvd_mul_right _ _)
    have eq := Nat.dvd_antisymm d₁ d₂
    exact ⟨eq, Nat.mul_left_cancel (inner_pos _) (eq ▸ h)⟩
  · rintro ⟨h₁,h₂⟩
    exact congrArg₂ (· * ·) h₁ h₂

private theorem outer_equiv_inner : ∀ a b c : Spin,
    outer a * outer b = outer c ↔ inner a * inner b = inner c := by decide +kernel

-- Check only a single trigram. The inexpensive address guard excludes repeated primes.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem signed_spin : ∀ a b c : Spin,
    (inner a * inner b = inner c ∧ rotor b * rotor a = rotor c ↔ cycleTriple a b c) ∧
    (inner a * inner b = inner c → rotor b * rotor a ≠ -rotor c) := by decide +kernel

/-- The exact address and signed quaternion constraints jointly select the same three
chronological transitions independently in both spin factors. -/
theorem register_splice_iff (first second target : Gate) :
    (address first * address second = address target ∧
      ∀ q, action second (action first q) = action target q) ↔
    cycleTriple (left first) (left second) (left target) ∧
      cycleTriple (right first) (right second) (right target) := by
  rw [← rel_iff_action, split_address, outer_equiv_inner]
  simp only [HurwitzGateRelation.rel, decide_eq_true_eq]
  change ((_ ∧ _) ∧ ((rotor (left second) * rotor (left first) = rotor (left target) ∧
    rotor (right second) * rotor (right first) = rotor (right target)) ∨
    (rotor (left second) * rotor (left first) = -rotor (left target) ∧
    rotor (right second) * rotor (right first) = -rotor (right target)))) ↔ _
  obtain ⟨lp, ln⟩ := signed_spin (left first) (left second) (left target)
  obtain ⟨rp, _⟩ := signed_spin (right first) (right second) (right target)
  constructor
  · rintro ⟨⟨al, ar⟩, heq | hneg⟩
    · exact ⟨lp.mp ⟨al, heq.1⟩, rp.mp ⟨ar, heq.2⟩⟩
    · exact False.elim (ln al hneg.1)
  · rintro ⟨hl, hr⟩
    obtain ⟨al, rl⟩ := lp.mpr hl
    obtain ⟨ar, rr⟩ := rp.mpr hr
    exact ⟨⟨al, ar⟩, Or.inl ⟨rl, rr⟩⟩

end D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
