/- GID: D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Marashdeh/Reduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The terminal run and incidence count reduce the type inequality to a charge. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing
import D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent

set_option autoImplicit false

open scoped BigOperators
open ArslanInce (apery)

namespace Marashdeh

def IsDecomposable (S : AddSubmonoid ℕ) (b : ℕ) : Prop :=
  ∃ a d : ℕ, a ∈ S ∧ d ∈ S ∧ 0 < a ∧ 0 < d ∧ b = a + d

/-- A positive element is primitive if it admits no positive decomposition. -/
def IsPrimitive (S : AddSubmonoid ℕ) (p : ℕ) : Prop :=
  p ∈ S ∧ 0 < p ∧ ¬ IsDecomposable S p

/-- Multiplicity and largest-gap data of a proper additive submonoid with finite complement. -/
structure Parameters (S : AddSubmonoid ℕ) where
  m : ℕ
  F : ℕ
  multiplicity : D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent.Multiplicity S m
  frobenius : FrobeniusNumber F (S : Set ℕ)

namespace Parameters

variable {S : AddSubmonoid ℕ} (P : Parameters S)

theorem m_pos : 0 < P.m := P.multiplicity.1

theorem m_mem : P.m ∈ S := P.multiplicity.2.1

theorem m_le {n : ℕ} (hn : 0 < n) (hs : n ∈ S) : P.m ≤ n :=
  P.multiplicity.2.2 n hn hs

private theorem F_gap : P.F ∉ S := by
  simpa only [AddSubmonoid.closure_eq] using (frobeniusNumber_iff.mp P.frobenius).1

theorem mem_of_F_lt {n : ℕ} (hn : P.F < n) : n ∈ S := by
  simpa only [AddSubmonoid.closure_eq] using (frobeniusNumber_iff.mp P.frobenius).2 n hn

def conductor : ℕ := P.F + 1

theorem mem_of_conductor_le {n : ℕ} (hn : P.conductor ≤ n) : n ∈ S :=
  P.mem_of_F_lt (Nat.lt_of_succ_le hn)

private theorem gap_le_F {n : ℕ} (hg : n ∉ S) : n ≤ P.F :=
  le_of_not_gt (fun h => hg (P.mem_of_F_lt h))

/-- The set of semigroup elements at or below the Frobenius number. -/
private noncomputable def left : Finset ℕ := by
  classical
  exact (Finset.Icc 0 P.F).filter (fun n => n ∈ S)

@[simp] private theorem mem_left {n : ℕ} : n ∈ P.left ↔ n ≤ P.F ∧ n ∈ S := by
  classical
  simp [left]

private theorem left_nonempty : P.left.Nonempty := ⟨0, P.mem_left.mpr ⟨Nat.zero_le _, S.zero_mem⟩⟩

/-- The last element of the semigroup below the conductor. -/
noncomputable def last : ℕ := P.left.max' P.left_nonempty

private theorem last_mem : P.last ∈ S :=
  (P.mem_left.mp (P.left.max'_mem P.left_nonempty)).2

theorem last_lt_F : P.last < P.F := by
  have h := (P.mem_left.mp (P.left.max'_mem P.left_nonempty)).1
  exact lt_of_le_of_ne h (fun he => P.F_gap (he ▸ P.last_mem))

theorem le_last {n : ℕ} (hF : n ≤ P.F) (hn : n ∈ S) : n ≤ P.last :=
  P.left.le_max' n (P.mem_left.mpr ⟨hF, hn⟩)

private theorem F_lt_last_add_m : P.F < P.last + P.m := by
  by_contra! h
  have := P.le_last h (S.add_mem P.last_mem P.m_mem)
  have := P.m_pos
  omega

def IsPF (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s : ℕ, 0 < s → s ∈ S → f + s ∈ S

/-- The test uses only the positive summands for which membership is not forced
by the conductor. -/
private theorem isPF_of_bounded {f : ℕ} (hg : f ∉ S)
    (h : ∀ s ∈ Finset.Icc 1 (P.F - f), s ∈ S → f + s ∈ S) : IsPF S f := by
  refine ⟨hg, fun s hs hmem => ?_⟩
  by_cases hF : f + s ≤ P.F
  · exact h s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
  · exact P.mem_of_F_lt (by omega)

noncomputable def pf : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P.F).filter (fun f => f ∉ S ∧
    ∀ s ∈ Finset.Icc 1 (P.F - f), s ∈ S → f + s ∈ S)

@[simp] theorem mem_pf {f : ℕ} : f ∈ P.pf ↔ IsPF S f := by
  classical
  rw [pf, Finset.mem_filter]
  constructor
  · rintro ⟨_, hg, hb⟩
    exact P.isPF_of_bounded hg hb
  · intro hf
    refine ⟨Finset.mem_Icc.mpr ⟨?_, P.gap_le_F hf.1⟩, hf.1, ?_⟩
    · exact Nat.pos_of_ne_zero (fun hz => hf.1 (hz ▸ S.zero_mem))
    · exact fun s hs => hf.2 s (Finset.mem_Icc.mp hs).1

private noncomputable def terminalGaps : Finset ℕ := Finset.Ioc P.last P.F

noncomputable def runLength : ℕ := P.F - P.last

private theorem terminal_isPF {f : ℕ} (hf : f ∈ P.terminalGaps) : IsPF S f := by
  obtain ⟨hl, hF⟩ := Finset.mem_Ioc.mp hf
  refine ⟨fun h => (Nat.not_le_of_gt hl) (P.le_last hF h), fun s hs hmem => ?_⟩
  have := P.m_le hs hmem
  have := P.F_lt_last_add_m
  exact P.mem_of_F_lt (by omega)

theorem isPF_of_gap_of_conductor_le_add_m {f : ℕ} (hg : f ∉ S)
    (h : P.conductor ≤ f + P.m) : IsPF S f := by
  refine ⟨hg, fun s hs hmem => P.mem_of_F_lt ?_⟩
  have := P.m_le hs hmem
  unfold conductor at h
  omega

private def addEmbedding (m : ℕ) : ℕ ↪ ℕ :=
  ⟨fun f => f + m, fun _ _ h => Nat.add_right_cancel h⟩

noncomputable def terminalLifts : Finset ℕ :=
  P.terminalGaps.map (addEmbedding P.m)

@[simp] theorem mem_terminalLifts {b : ℕ} :
    b ∈ P.terminalLifts ↔ P.last + P.m < b ∧ b ≤ P.F + P.m := by
  rw [terminalLifts, Finset.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hl, hF⟩ := Finset.mem_Ioc.mp hf
    change P.last + P.m < f + P.m ∧ f + P.m ≤ P.F + P.m
    omega
  · rintro ⟨hl, hF⟩
    refine ⟨b - P.m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    change b - P.m + P.m = b
    omega

private theorem card_terminalLifts : P.terminalLifts.card = P.runLength := by
  simp [terminalLifts, terminalGaps, runLength]

private theorem pf_lift_mem_apery {f : ℕ} (hf : IsPF S f) : f + P.m ∈ apery S P.m := by
  refine ⟨hf.2 P.m P.m_pos P.m_mem, ?_⟩
  rintro ⟨a, ha, he⟩
  have : a = f := by omega
  exact hf.1 (this ▸ ha)

theorem apery_le {b : ℕ} (hb : b ∈ apery S P.m) : b ≤ P.F + P.m := by
  by_contra! hu
  exact hb.2 ⟨b - P.m, P.mem_of_F_lt (by omega), by omega⟩

/-- Maximality in the Apéry set with the semigroup order. -/
def IsAperyMax (b : ℕ) : Prop :=
  b ∈ apery S P.m ∧ ∀ s : ℕ, 0 < s → s ∈ S → b + s ∉ apery S P.m

private theorem pf_lift_isAperyMax {f : ℕ} (hf : IsPF S f) : P.IsAperyMax (f + P.m) := by
  refine ⟨P.pf_lift_mem_apery hf, fun s hs hmem hAp => hAp.2 ?_⟩
  exact ⟨f + s, hf.2 s hs hmem, by omega⟩

theorem terminalLift_isAperyMax {b : ℕ} (hb : b ∈ P.terminalLifts) :
    P.IsAperyMax b := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hb
  exact P.pf_lift_isAperyMax (P.terminal_isPF hf)

theorem apery_summands {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a + b ∈ apery S P.m) : a ∈ apery S P.m ∧ b ∈ apery S P.m := by
  constructor
  · refine ⟨ha, ?_⟩
    rintro ⟨u, hu, hu_eq⟩
    exact hab.2 ⟨u + b, S.add_mem hu hb, by omega⟩
  · refine ⟨hb, ?_⟩
    rintro ⟨u, hu, hu_eq⟩
    exact hab.2 ⟨a + u, S.add_mem ha hu, by omega⟩

private theorem m_isPrimitive : IsPrimitive S P.m := by
  refine ⟨P.m_mem, P.m_pos, ?_⟩
  rintro ⟨a, b, ha, _, hpa, hpb, he⟩
  have := P.m_le hpa ha
  omega

private theorem primitive_mem_apery_iff {p : ℕ} (hp : IsPrimitive S p) :
    p ∈ apery S P.m ↔ p ≠ P.m := by
  constructor
  · intro h he
    exact h.2 ⟨0, S.zero_mem, by omega⟩
  · intro h
    refine ⟨hp.1, ?_⟩
    rintro ⟨a, ha, he⟩
    exact hp.2.2 ⟨P.m, a, P.m_mem, ha, P.m_pos, by omega, he⟩

private theorem primitive_le {p : ℕ} (hp : IsPrimitive S p) : p ≤ P.F + P.m := by
  by_cases he : p = P.m
  · omega
  · exact P.apery_le ((P.primitive_mem_apery_iff hp).mpr he)

noncomputable def primitives : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (P.F + P.m)).filter (IsPrimitive S)

@[simp] theorem mem_primitives {p : ℕ} : p ∈ P.primitives ↔ IsPrimitive S p := by
  classical
  rw [primitives, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_Icc.mpr ⟨h.2.1, P.primitive_le h⟩, h⟩⟩

noncomputable def primitiveTargets : Finset ℕ := P.primitives.erase P.m

@[simp] theorem mem_primitiveTargets {p : ℕ} :
    p ∈ P.primitiveTargets ↔ IsPrimitive S p ∧ p ∈ apery S P.m := by
  rw [primitiveTargets, Finset.mem_erase, P.mem_primitives]
  exact ⟨fun ⟨hne, hp⟩ => ⟨hp, (P.primitive_mem_apery_iff hp).mpr hne⟩,
    fun ⟨hp, ha⟩ => ⟨(P.primitive_mem_apery_iff hp).mp ha, hp⟩⟩

noncomputable def type : ℕ := P.pf.card

noncomputable def edim : ℕ := P.primitives.card

theorem card_primitiveTargets : P.primitiveTargets.card = P.edim - 1 :=
  Finset.card_erase_of_mem (P.mem_primitives.mpr P.m_isPrimitive)

private noncomputable def rightMembers (f : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc f P.F).filter (fun s => s ∈ S)

@[simp] private theorem mem_rightMembers {f s : ℕ} :
    s ∈ P.rightMembers f ↔ f < s ∧ s ≤ P.F ∧ s ∈ S := by
  classical
  simp [rightMembers, and_assoc]

noncomputable def sigma : ℕ := ∑ f ∈ P.pf, (P.rightMembers f).card

private def sigmaToProd : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ :=
  ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

private noncomputable def incidences : Finset (ℕ × ℕ) :=
  (P.pf.sigma P.rightMembers).map sigmaToProd

@[simp] private theorem mem_incidences {f s : ℕ} :
    (f, s) ∈ P.incidences ↔ IsPF S f ∧ f < s ∧ s ≤ P.F ∧ s ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨g, u⟩, hmem, hpair⟩ := Finset.mem_map.mp h
    change (g, u) = (f, s) at hpair
    cases hpair
    obtain ⟨hg, hu⟩ := Finset.mem_sigma.mp hmem
    exact ⟨P.mem_pf.mp hg, P.mem_rightMembers.mp hu⟩
  · rintro ⟨hf, hs⟩
    exact Finset.mem_map.mpr ⟨⟨f, s⟩,
      Finset.mem_sigma.mpr ⟨P.mem_pf.mpr hf, P.mem_rightMembers.mpr hs⟩, rfl⟩

noncomputable def dPrime : Finset (ℕ × ℕ) :=
  P.incidences.filter (fun x => x.2 < P.last)

@[simp] theorem mem_dPrime {f s : ℕ} :
    (f, s) ∈ P.dPrime ↔ IsPF S f ∧ s ∈ S ∧ f < s ∧ s < P.last := by
  have hlast := P.last_lt_F
  rw [dPrime, Finset.mem_filter, P.mem_incidences]
  exact ⟨fun ⟨⟨hf, hfs, _, hs⟩, hl⟩ => ⟨hf, hs, hfs, hl⟩,
    fun ⟨hf, hs, hfs, hl⟩ => ⟨⟨hf, hfs, by omega, hs⟩, hl⟩⟩

/-- Transport the second-layer pair predicate used in the offset proof. -/
theorem mem_dPrime_of_secondLayer {j s : ℕ}
    (hgap : 2 * P.m + j ∉ S) (hmem : 2 * P.m + s ∈ S)
    (hjs : j < s) (hlast : 2 * P.m + s < P.last)
    (hc : P.conductor ≤ 3 * P.m + j) :
    (2 * P.m + j, 2 * P.m + s) ∈ P.dPrime :=
  P.mem_dPrime.mpr ⟨P.isPF_of_gap_of_conductor_le_add_m hgap (by omega),
    hmem, by omega, hlast⟩

private noncomputable def pfBeforeLast : Finset ℕ := P.pf.filter (· < P.last)

private theorem pf_partition :
    P.pf.card = P.pfBeforeLast.card + P.runLength := by
  have hrest : P.pf.filter (fun f => ¬ f < P.last) = P.terminalGaps := by
    ext f
    rw [Finset.mem_filter, P.mem_pf, terminalGaps, Finset.mem_Ioc]
    constructor
    · rintro ⟨hf, hnlt⟩
      have hne : f ≠ P.last := fun e => hf.1 (e ▸ P.last_mem)
      exact ⟨by omega, P.gap_le_F hf.1⟩
    · intro hf
      have hm : f ∈ P.terminalGaps := Finset.mem_Ioc.mpr hf
      exact ⟨P.terminal_isPF hm, by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := P.pf) (p := (· < P.last))
  rw [hrest, terminalGaps, Nat.card_Ioc] at h
  exact h.symm

private def pairAt (s : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun f => (f, s), fun _ _ h => congrArg Prod.fst h⟩

private theorem sigma_partition :
    P.sigma = P.dPrime.card + P.pfBeforeLast.card := by
  have hrest : P.incidences.filter (fun x => ¬ x.2 < P.last) =
      P.pfBeforeLast.map (pairAt P.last) := by
    ext ⟨f, s⟩
    rw [Finset.mem_filter, P.mem_incidences, Finset.mem_map]
    constructor
    · rintro ⟨⟨hf, hfs, hF, hm⟩, hnlt⟩
      have he : s = P.last := by
        have := P.le_last hF hm
        omega
      subst s
      exact ⟨f, Finset.mem_filter.mpr ⟨P.mem_pf.mpr hf, hfs⟩, rfl⟩
    · rintro ⟨g, hg, hp⟩
      change (g, P.last) = (f, s) at hp
      cases hp
      obtain ⟨hf, hlt⟩ := Finset.mem_filter.mp hg
      exact ⟨⟨P.mem_pf.mp hf, hlt, P.last_lt_F.le, P.last_mem⟩, lt_irrefl _⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := P.incidences) (p := fun x => x.2 < P.last)
  rw [hrest, Finset.card_map, incidences, Finset.card_map, Finset.card_sigma] at h
  exact h.symm

/-- Each PF number before the terminal run uses the incidence at the last member. -/
private theorem sigma_eq : P.sigma = P.type - P.runLength + P.dPrime.card := by
  have ht := P.pf_partition
  have hs := P.sigma_partition
  unfold type
  omega

def Conjecture49 : Prop := P.type ≤ P.edim - 1 + P.sigma

theorem conjecture49_iff_runLength :
    P.Conjecture49 ↔ P.runLength ≤ P.edim - 1 + P.dPrime.card := by
  have ht := P.pf_partition
  have hs : P.sigma = P.dPrime.card + P.pfBeforeLast.card := by
    have h := P.sigma_eq
    change P.sigma = P.pf.card - P.runLength + P.dPrime.card at h
    rw [ht, Nat.add_sub_cancel] at h
    exact h.trans (Nat.add_comm _ _)
  unfold Conjecture49 type
  omega

noncomputable def decomposableLifts : Finset ℕ := by
  classical
  exact P.terminalLifts.filter (IsDecomposable S)

@[simp] theorem mem_decomposableLifts {b : ℕ} :
    b ∈ P.decomposableLifts ↔ b ∈ P.terminalLifts ∧ IsDecomposable S b := by
  classical
  simp [decomposableLifts]

/-- Both summands of a decomposable terminal lift are positive Apéry elements
below the terminal band. -/
theorem decomposableLift_summands {b : ℕ} (hb : b ∈ P.decomposableLifts) :
    ∃ a d : ℕ, a ∈ apery S P.m ∧ d ∈ apery S P.m ∧ 0 < a ∧ 0 < d ∧
      b = a + d ∧ a ≤ P.last + P.m ∧ d ≤ P.last + P.m := by
  obtain ⟨hterm, a, d, ha, hd, hapos, hdpos, rfl⟩ := P.mem_decomposableLifts.mp hb
  have hapery := (P.terminalLift_isAperyMax hterm).1
  obtain ⟨hap, hdp⟩ := P.apery_summands ha hd hapery
  have htop := (P.mem_terminalLifts.mp hterm).2
  have hma := P.m_le hapos ha
  have hmd := P.m_le hdpos hd
  have hlast := P.F_lt_last_add_m
  exact ⟨a, d, hap, hdp, hapos, hdpos, rfl, by omega, by omega⟩

/-- Primitives left after the primitive terminal lifts reserve themselves. -/
noncomputable def availablePrimitives : Finset ℕ :=
  P.primitiveTargets \ P.terminalLifts

@[simp] theorem mem_availablePrimitives {p : ℕ} :
    p ∈ P.availablePrimitives ↔ IsPrimitive S p ∧ p ≠ P.m ∧ p ∉ P.terminalLifts := by
  rw [availablePrimitives, Finset.mem_sdiff, P.mem_primitiveTargets]
  exact ⟨fun ⟨⟨hp, ha⟩, hterm⟩ => ⟨hp, (P.primitive_mem_apery_iff hp).mp ha, hterm⟩,
    fun ⟨hp, hne, hterm⟩ => ⟨⟨hp, (P.primitive_mem_apery_iff hp).mpr hne⟩, hterm⟩⟩

/-- All terminal lifts charge to the disjoint union of primitive and pair targets. -/
private theorem conjecture49_of_charge
    (charge : ↥P.terminalLifts ↪ (↥P.primitiveTargets ⊕ ↥P.dPrime)) : P.Conjecture49 := by
  have h := Fintype.card_le_of_injective charge charge.injective
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    P.card_terminalLifts, P.card_primitiveTargets] at h
  exact P.conjecture49_iff_runLength.mpr h

/-- A charge for just the decomposable lifts extends by reserving each primitive lift. -/
private noncomputable def extendCharge
    (charge : ↥P.decomposableLifts ↪ (↥P.availablePrimitives ⊕ ↥P.dPrime)) :
    ↥P.terminalLifts ↪ (↥P.primitiveTargets ⊕ ↥P.dPrime) := by
  classical
  let includeTargets : (↥P.availablePrimitives ⊕ ↥P.dPrime) ↪
      (↥P.primitiveTargets ⊕ ↥P.dPrime) :=
    Function.Embedding.sumMap
      ⟨fun p => ⟨p, (Finset.mem_sdiff.mp p.property).1⟩,
        fun p q h => by
          apply Subtype.ext
          exact congrArg (fun x : ↥P.primitiveTargets => x.val) h⟩ (Function.Embedding.refl _)
  let reserve (b : ↥P.terminalLifts) (hb : ¬ IsDecomposable S b) : ↥P.primitiveTargets := by
    have ha := P.terminalLift_isAperyMax b.property
    have hpos : 0 < b.val := by
      have := (P.mem_terminalLifts.mp b.property).1
      omega
    exact ⟨b, P.mem_primitiveTargets.mpr ⟨⟨ha.1.1, hpos, hb⟩, ha.1⟩⟩
  refine ⟨fun b => if h : IsDecomposable S b then
    includeTargets (charge ⟨b, P.mem_decomposableLifts.mpr ⟨b.property, h⟩⟩)
    else Sum.inl (reserve b h), ?_⟩
  intro b c h
  dsimp at h
  by_cases hb : IsDecomposable S b <;> by_cases hc : IsDecomposable S c
  · simp only [dite_eq_left hb, dite_eq_left hc] at h
    apply Subtype.ext
    exact congrArg (fun x : ↥P.decomposableLifts => x.val)
      (charge.injective (includeTargets.injective h))
  · simp only [dite_eq_left hb, dite_eq_right hc] at h
    generalize charge ⟨b, P.mem_decomposableLifts.mpr ⟨b.property, hb⟩⟩ = q at h
    cases q with
    | inl p =>
      have he := Sum.inl.inj h
      exact ((Finset.mem_sdiff.mp p.property).2
        ((congrArg Subtype.val he).symm ▸ c.property)).elim
    | inr p => cases h
  · simp only [dite_eq_right hb, dite_eq_left hc] at h
    generalize charge ⟨c, P.mem_decomposableLifts.mpr ⟨c.property, hc⟩⟩ = q at h
    cases q with
    | inl p =>
      have he := Sum.inl.inj h
      exact ((Finset.mem_sdiff.mp p.property).2
        ((congrArg Subtype.val he) ▸ b.property)).elim
    | inr p => cases h
  · simp only [dite_eq_right hb, dite_eq_right hc] at h
    apply Subtype.ext
    exact congrArg (fun x : ↥P.primitiveTargets => x.val) (Sum.inl.inj h)

theorem conjecture49_of_decomposableCharge
    (charge : ↥P.decomposableLifts ↪ (↥P.availablePrimitives ⊕ ↥P.dPrime)) :
    P.Conjecture49 :=
  P.conjecture49_of_charge (P.extendCharge charge)

end Parameters
end Marashdeh
