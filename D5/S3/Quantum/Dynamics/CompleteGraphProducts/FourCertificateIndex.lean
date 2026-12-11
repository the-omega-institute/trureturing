/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateIndex
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateIndex
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact enumeration and typed coverage of the bounded four-factor domain. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateSupport

/-! Kernel-index coverage for the sorted four-factor box. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

private def dominanceCap (a b c : ℕ) : ℕ :=
  let w := (a+1)*(b+1)*(c+1)
  let n := 2*(a*b*c)
  if w < n then min 1010 (w / (n-w)) else 1010

private theorem le_dominanceCap_iff {a b c d : ℕ} :
    d ≤ dominanceCap a b c ↔ d ≤ 1010 ∧ FourDominanceAdmissible a b c d := by
  let w := (a+1)*(b+1)*(c+1)
  let n := 2*(a*b*c)
  have hd : FourDominanceAdmissible a b c d ↔ n*d ≤ w*d + w := by
    unfold FourDominanceAdmissible
    rw [← Nat.mul_assoc, Nat.mul_succ]
  rw [hd]
  change (d ≤ if w < n then min 1010 (w / (n-w)) else 1010) ↔ _
  split
  · rename_i h
    rw [le_min_iff, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h), Nat.mul_comm d,
      Nat.mul_sub_right_distrib]
    have hm := Nat.mul_le_mul_right d (Nat.le_of_lt h)
    omega
  · rename_i h
    have hm := Nat.mul_le_mul_right d (Nat.le_of_not_gt h)
    omega

private def rowEligible (a b c : ℕ) (floor : ℚ) (d : ℕ) : Bool :=
  decide (c ≤ d) && decide (((a.gcd b).gcd c).gcd d = 1) &&
    decide ((d : ℚ) * floor ≤ 1)

def rowIndices (a b : ℕ) : List (ℕ × ℕ) :=
  if 2 ≤ a ∧ a ≤ b ∧ a ≤ 5 ∧ b ≤ 9 then
    (List.range 31).flatMap fun c =>
      if b ≤ c then
        let floor := selectedTripleFloor a b c
        ((List.range (dominanceCap a b c + 1)).filter (rowEligible a b c floor)).map (c, ·)
      else []
  else []

theorem mem_rowIndices_iff {a b c d : ℕ} :
    (c,d) ∈ rowIndices a b ↔
      IsAdmissibleFour a b c d ∧ ((a.gcd b).gcd c).gcd d = 1 := by
  simp only [rowIndices]
  constructor
  · split
    · rename_i hab
      intro hm
      obtain ⟨k, hkr, hkm⟩ := List.mem_flatMap.mp hm
      split at hkm
      · rename_i hbk
        obtain ⟨e, hem, he⟩ := List.mem_map.mp hkm
        have hk : k = c := congrArg Prod.fst he
        have hd : e = d := congrArg Prod.snd he
        subst k
        subst e
        obtain ⟨hr, hf⟩ := List.mem_filter.mp hem
        have hcap := le_dominanceCap_iff.mp (Nat.le_of_lt_succ (List.mem_range.mp hr))
        simp only [rowEligible, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact ⟨⟨hab.1, hab.2.1, hbk, hf.1.1, hab.2.2.1, hab.2.2.2,
          Nat.le_of_lt_succ (List.mem_range.mp hkr), hcap.1, hcap.2, hf.2⟩, hf.1.2⟩
      · simp at hkm
    · simp
  · rintro ⟨⟨ha, hab, hbc, hcd, ha5, hb9, hc30, hd1010, hdom, hf⟩, hg⟩
    rw [ite_eq_left ⟨ha, hab, ha5, hb9⟩]
    apply List.mem_flatMap.mpr
    refine ⟨c, List.mem_range.mpr (Nat.lt_succ_of_le hc30), ?_⟩
    rw [ite_eq_left hbc]
    apply List.mem_map.mpr
    refine ⟨d, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_range.mpr (Nat.lt_succ_of_le (le_dominanceCap_iff.mpr ⟨hd1010,hdom⟩))
    · simp [rowEligible, hcd, hg, hf]

def EvidenceAt (a b c d : ℕ) : Prop :=
  (∃ p : ℕ, p ∣ d ∧ TripleWitness a b c p) ∨
    (∃ p : ℕ, QuarticWitness a b c d p)

abbrev Entry (a b : ℕ) := {cd : ℕ × ℕ // EvidenceAt a b cd.1 cd.2}

def sieveEntry {a b : ℕ} (c d p : ℕ) (w : TripleWitness a b c p) (hd : p ∣ d) : Entry a b :=
  ⟨(c,d), Or.inl ⟨p, hd, w⟩⟩

def quarticEntry {a b : ℕ} (c d p : ℕ) (w : QuarticWitness a b c d p) : Entry a b :=
  ⟨(c,d), Or.inr ⟨p, w⟩⟩

def rowCovered (a b : ℕ) (entries : List (Entry a b)) : Bool :=
  decide (rowIndices a b = entries.map Subtype.val)

theorem rowCovered_sound {a b c d : ℕ} {entries : List (Entry a b)}
    (h : rowCovered a b entries = true) (hadm : IsAdmissibleFour a b c d)
    (hg : ((a.gcd b).gcd c).gcd d = 1) : EvidenceAt a b c d := by
  have hrow : rowIndices a b = entries.map Subtype.val := of_decide_eq_true h
  have hm : (c,d) ∈ entries.map Subtype.val :=
    hrow ▸ mem_rowIndices_iff.mpr ⟨hadm, hg⟩
  obtain ⟨⟨⟨i,j⟩, proof⟩, _, e⟩ := List.mem_map.mp hm
  cases e
  exact proof

theorem evidenceOfTable (rows : (a b : ℕ) → List (Entry a b))
    (covered : ∀ (a : Fin 6) (b : Fin 10), rowCovered a.val b.val (rows a.val b.val) = true) :
    FourCertificateEvidence := by
  intro a b c d hadm hg
  have ha : a < 6 := Nat.lt_succ_of_le hadm.2.2.2.2.1
  have hb : b < 10 := Nat.lt_succ_of_le hadm.2.2.2.2.2.1
  rcases rowCovered_sound (covered ⟨a,ha⟩ ⟨b,hb⟩) hadm hg with ⟨p, hd, hp, hcop⟩ | ⟨p, hp, hcop⟩
  · exact Or.inl ⟨p, hp, hd, hcop⟩
  · exact Or.inr ⟨p, hp, hcop⟩

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
