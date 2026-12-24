/- GID: D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The high-summand charge separates the remaining mixed lifts. -/
import D5.S3.Arith.NumericalSemigroups.Marashdeh.ConductorCases

set_option autoImplicit false

open ArslanInce (apery)

namespace Marashdeh.Parameters

variable {S : AddSubmonoid ℕ} (P : Parameters S)

/-- Decomposable terminal lifts admitting two first-layer summands with
offsets at least `d`. -/
noncomputable def highLifts (d : ℕ) : Finset ℕ := by
  classical
  exact P.decomposableLifts.filter (fun n =>
    ∃ a b : ℕ, a ∈ apery S P.m ∧ b ∈ apery S P.m ∧
      P.m + d ≤ a ∧ a < 2 * P.m ∧ P.m + d ≤ b ∧ b < 2 * P.m ∧ n = a + b)

noncomputable def remainingLifts (d : ℕ) : Finset ℕ :=
  P.decomposableLifts \ P.highLifts d

/-- Low-offset assignments can use first-layer primitives and gaps below
`m + d`, second-layer primitives above `2 * m`, and pairs whose member is
strictly above `2 * m`. -/
def IsLowTarget (d : ℕ) : (↥P.availablePrimitives ⊕ ↥P.dPrime) → Prop
  | .inl p => p.val < P.m + d ∨ 2 * P.m < p.val
  | .inr pair => (pair.val.1 < P.m + d ∧ pair.val.2 = 2 * P.m) ∨ 2 * P.m < pair.val.2

private theorem summand_ge_conductor_cutoff {x y : ℕ} (hx : x ∈ S) (hm : P.m ≤ x)
    (hy : y < 2 * P.m) (hlift : P.last + P.m < x + y) :
    P.m + (P.conductor - 2 * P.m) ≤ x := by
  by_contra! hlo
  have hxF : x + P.m ≤ P.F := by unfold conductor at hlo; omega
  have := P.le_last hxF (S.add_mem hx P.m_mem)
  omega

private theorem highLifts_max_conductor_offset (d : ℕ) :
    P.highLifts d = P.highLifts (max d (P.conductor - 2 * P.m)) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hdecomp, a, b, ha, hb, had, ha₂, hbd, hb₂, rfl⟩ := Finset.mem_filter.mp hn
    have hband := P.mem_terminalLifts.mp (P.mem_decomposableLifts.mp hdecomp).1
    have haCutoff := P.summand_ge_conductor_cutoff ha.1 (by omega) hb₂ hband.1
    have hbCutoff := P.summand_ge_conductor_cutoff hb.1 (by omega) ha₂ (by omega)
    exact Finset.mem_filter.mpr ⟨hdecomp, a, b, ha, hb, by omega, ha₂, by omega, hb₂, rfl⟩
  · intro hn
    obtain ⟨hdecomp, a, b, ha, hb, had, ha₂, hbd, hb₂, he⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hdecomp, a, b, ha, hb, by omega, ha₂, by omega, hb₂, he⟩

/-- The high+high lifts fit in an interval of size `m - d`. Each value
in `[m + d, 2 * m)` supplies a distinct target, as a primitive if present
and as a gap paired with `2 * m` otherwise. -/
private theorem exists_highCharge {d : ℕ} (hc : P.conductor ≤ 2 * P.m + d)
    (hlast : 2 * P.m < P.last) :
    Nonempty (↥(P.highLifts d) ↪
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // ¬ P.IsLowTarget d t}) := by
  classical
  have hF := P.last_lt_F
  unfold conductor at hc
  have hd : 0 < d := by omega
  let pool := Finset.Ico (P.m + d) (2 * P.m)
  have hband : P.highLifts d ⊆ Finset.Icc (2 * P.m + 2 * d) (P.F + P.m) := by
    intro n hn
    obtain ⟨hterm, a, b, _, _, ha, _, hb, _, he⟩ := Finset.mem_filter.mp hn
    have htop := (P.mem_terminalLifts.mp (P.mem_decomposableLifts.mp hterm).1).2
    exact Finset.mem_Icc.mpr ⟨by omega, htop⟩
  have hcard := Finset.card_le_card hband
  rw [Nat.card_Icc] at hcard
  have hpool : pool.card = P.m - d := by dsimp [pool]; rw [Nat.card_Ico]; omega
  have hsize : (P.highLifts d).card ≤ pool.card := by omega
  obtain ⟨assign⟩ : Nonempty (↥(P.highLifts d) ↪ ↥pool) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simpa only [Fintype.card_coe] using hsize
  have member_two : 2 * P.m ∈ S := by
    simpa only [Nat.two_mul] using S.add_mem P.m_mem P.m_mem
  have primitive_target (p : ↥pool) (hp : p.val ∈ S) : p.val ∈ P.availablePrimitives := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp p.property
    refine P.mem_availablePrimitives.mpr ⟨⟨hp, by omega, ?_⟩, by omega, ?_⟩
    · rintro ⟨a, b, ha, hb, hpa, hpb, he⟩
      have := P.m_le hpa ha
      have := P.m_le hpb hb
      omega
    · intro h
      have := (P.mem_terminalLifts.mp h).1
      omega
  have pair_target (p : ↥pool) (hp : p.val ∉ S) : (p.val, 2 * P.m) ∈ P.dPrime := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp p.property
    exact P.mem_dPrime.mpr ⟨P.isPF_of_gap_of_conductor_le_add_m hp (by unfold conductor; omega),
      member_two, hhi, hlast⟩
  let target (p : ↥pool) : ↥P.availablePrimitives ⊕ ↥P.dPrime :=
    if h : p.val ∈ S then .inl ⟨p, primitive_target p h⟩
    else .inr ⟨(p, 2 * P.m), pair_target p h⟩
  have target_not_low (p : ↥pool) : ¬ P.IsLowTarget d (target p) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp p.property
    by_cases hp : p.val ∈ S
    · simp only [target, dite_eq_left hp, IsLowTarget, not_or]
      omega
    · simp only [target, dite_eq_right hp, IsLowTarget, not_or, and_true, not_lt, le_refl]
      omega
  let targetIndex : (↥P.availablePrimitives ⊕ ↥P.dPrime) → ℕ :=
    Sum.elim Subtype.val (fun p => p.val.1)
  have recover_index (p : ↥pool) : targetIndex (target p) = p.val := by
    by_cases hp : p.val ∈ S <;> simp [target, targetIndex, hp]
  refine ⟨⟨fun n => ⟨target (assign n), target_not_low (assign n)⟩, ?_⟩⟩
  intro a b he
  apply assign.injective
  apply Subtype.ext
  have h := congrArg (fun t => targetIndex t.val) he
  simpa only [recover_index] using h

/-- A terminal lift left after the high+high assignment has a mixed
decomposition. Both offsets fit in the interval ending at the last offset. -/
theorem remainingLift_mixed {d n : ℕ} (hce : P.conductor = 2 * P.m + d)
    (hn : n ∈ P.remainingLifts d) :
    ∃ i p q : ℕ, n = 3 * P.m + i ∧ P.last < 2 * P.m + i ∧ i < d ∧
      i = p + q ∧ P.m + p ∈ S ∧ 2 * P.m + q ∈ S ∧
      2 * P.m + p ≤ P.last ∧ 2 * P.m + q ≤ P.last := by
  classical
  obtain ⟨hdecomp, hnotHigh⟩ := Finset.mem_sdiff.mp hn
  have hterm := P.mem_terminalLifts.mp (P.mem_decomposableLifts.mp hdecomp).1
  have hd : P.conductor - 2 * P.m = d := by omega
  unfold conductor at hce
  obtain ⟨a, b, ha, hb, hapos, hbpos, he, _, _⟩ := P.decomposableLift_summands hdecomp
  have high_mem (ha' : a < 2 * P.m) (hb' : b < 2 * P.m) : n ∈ P.highLifts d := by
    have haCutoff := P.summand_ge_conductor_cutoff ha.1 (P.m_le hapos ha.1) hb' (by omega)
    have hbCutoff := P.summand_ge_conductor_cutoff hb.1 (P.m_le hbpos hb.1) ha' (by omega)
    exact Finset.mem_filter.mpr ⟨hdecomp, a, b, ha, hb, hd ▸ haCutoff, ha',
      hd ▸ hbCutoff, hb', he⟩
  have mixed {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hm : P.m ≤ x)
      (hmy : 2 * P.m ≤ y) (hsum : n = x + y) :
      ∃ i p q : ℕ, n = 3 * P.m + i ∧ P.last < 2 * P.m + i ∧ i < d ∧
        i = p + q ∧ P.m + p ∈ S ∧ 2 * P.m + q ∈ S ∧
        2 * P.m + p ≤ P.last ∧ 2 * P.m + q ≤ P.last := by
    let p := x - P.m
    let q := y - 2 * P.m
    have hp : P.m + p = x := by dsimp [p]; omega
    have hq : 2 * P.m + q = y := by dsimp [q]; omega
    have hp_mem : 2 * P.m + p ∈ S := by
      have := S.add_mem hx P.m_mem
      rwa [show 2 * P.m + p = x + P.m by omega]
    exact ⟨p + q, p, q, by omega, by omega, by omega, rfl, hp ▸ hx, hq ▸ hy,
      P.le_last (by omega) hp_mem, P.le_last (by omega) (hq ▸ hy)⟩
  by_cases hba : 2 * P.m ≤ b
  · exact mixed ha.1 hb.1 (P.m_le hapos ha.1) hba he
  by_cases haa : 2 * P.m ≤ a
  · exact mixed hb.1 ha.1 (P.m_le hbpos hb.1) haa (by omega)
  exact (hnotHigh (high_mem (Nat.lt_of_not_ge haa) (Nat.lt_of_not_ge hba))).elim

/-- Combine the high+high route with a charge on just the remaining lifts,
raising the cutoff to at least the conductor offset,
using the conductor cases when the last element is at most twice the multiplicity. -/
theorem conjecture49_of_remainingCharge {d : ℕ}
    (low : ↥(P.remainingLifts d) ↪
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // P.IsLowTarget d t}) :
    P.Conjecture49 := by
  classical
  by_cases hlo : P.conductor ≤ 2 * P.m
  · exact P.conjecture49_of_conductor_le_two_mul hlo
  have hF : 2 * P.m ≤ P.F := by unfold conductor at hlo; omega
  have hmem : 2 * P.m ∈ S := by
    simpa only [Nat.two_mul] using S.add_mem P.m_mem P.m_mem
  rcases eq_or_lt_of_le (P.le_last hF hmem) with hlast | hlast
  · exact P.conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul hlast.symm
  let D := max d (P.conductor - 2 * P.m)
  have hdD : d ≤ D := Nat.le_max_left _ _
  have hconductorOffset : P.conductor - 2 * P.m ≤ D := Nat.le_max_right _ _
  have hc : P.conductor ≤ 2 * P.m + D := by omega
  have hremaining : P.remainingLifts d = P.remainingLifts D :=
    congrArg (fun lifts => P.decomposableLifts \ lifts) (P.highLifts_max_conductor_offset d)
  have lowAtCutoff : ↥(P.remainingLifts D) ↪
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // P.IsLowTarget D t} := by
    rw [← hremaining]
    refine low.trans (Subtype.impEmbedding _ _ ?_)
    intro t ht
    cases t <;> simp only [IsLowTarget] at ht ⊢ <;> omega
  obtain ⟨high⟩ := P.exists_highCharge hc hlast
  let charge (n : ↥P.decomposableLifts) : ↥P.availablePrimitives ⊕ ↥P.dPrime :=
    if h : n.val ∈ P.highLifts D then (high ⟨n, h⟩).val
    else (lowAtCutoff ⟨n, Finset.mem_sdiff.mpr ⟨n.property, h⟩⟩).val
  apply P.conjecture49_of_decomposableCharge
  refine ⟨charge, ?_⟩
  intro a b he
  by_cases ha : a.val ∈ P.highLifts D <;> by_cases hb : b.val ∈ P.highLifts D
  · simp only [charge, dite_eq_left ha, dite_eq_left hb] at he
    exact Subtype.ext (congrArg (fun n : ↥(P.highLifts D) => n.val)
      (high.injective (Subtype.ext he)))
  · simp only [charge, dite_eq_left ha, dite_eq_right hb] at he
    exact ((high ⟨a, ha⟩).property (he ▸ (lowAtCutoff ⟨b, Finset.mem_sdiff.mpr
      ⟨b.property, hb⟩⟩).property)).elim
  · simp only [charge, dite_eq_right ha, dite_eq_left hb] at he
    exact ((high ⟨b, hb⟩).property (he ▸ (lowAtCutoff ⟨a, Finset.mem_sdiff.mpr
      ⟨a.property, ha⟩⟩).property)).elim
  · simp only [charge, dite_eq_right ha, dite_eq_right hb] at he
    exact Subtype.ext (congrArg (fun n : ↥(P.remainingLifts D) => n.val)
      (lowAtCutoff.injective (Subtype.ext he)))

end Marashdeh.Parameters
