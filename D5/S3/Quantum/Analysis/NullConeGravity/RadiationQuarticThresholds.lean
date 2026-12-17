/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RadiationQuarticThresholds
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RadiationQuarticThresholds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/Analysis/NullConeGravity/RadiationQuarticThresholds.isolation_sound; instance=D5/S3/Quantum/Analysis/NullConeGravity/RadiationQuarticThresholds.radiationQuarticCertificate
   digest: Disjoint brackets saturating Descartes isolate every positive root with multiplicity. -/

module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Positive root isolation from ordered sign changes, with a radiation quartic example. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial

namespace D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds

noncomputable section

/-- Strictly positive roots with their algebraic multiplicities. -/
@[expose] public def PositiveRoots (p : ℝ[X]) : Multiset ℝ := p.roots.filter (fun x => 0 < x)

/-- Strictly opposite signs at the endpoints of an interval. -/
@[expose] public def Opposite (x y : ℝ) : Prop := (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)

/-- Ordered bracket data and a saturated Descartes upper bound. -/
public structure Certificate (p : ℝ[X]) (n : ℕ) where
  nonzero : p ≠ 0
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  positive (i) : 0 ≤ lower i
  proper (i) : lower i < upper i
  ordered {i j} : i < j → upper i ≤ lower j
  sign_change (i) : Opposite (p.eval (lower i)) (p.eval (upper i))
  budget : p.signVariations ≤ n

/-- One root in each bracket exhausts the entire positive root multiset. -/
@[expose] public def Isolates (roots : Multiset ℝ) {p : ℝ[X]} {n : ℕ} (c : Certificate p n) : Prop :=
  ∃ x : Fin n ↪ ℝ,
    (∀ i, x i ∈ Set.Ioo (c.lower i) (c.upper i)) ∧
    roots = (Finset.univ.map x).val

private theorem has_root {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : Opposite (p.eval a) (p.eval b)) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.uIcc (p.eval a) (p.eval b) := by
    rcases h with h | h
    · rw [Set.uIcc_of_le (h.1.le.trans h.2.le)]
      exact ⟨h.1.le, h.2.le⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le (h.2.le.trans h.1.le)]
      exact ⟨h.2.le, h.1.le⟩
  obtain ⟨x, hx, hv⟩ := intermediate_value_uIcc (a := a) (b := b)
    p.continuous.continuousOn hmem
  rw [Set.uIcc_of_le hab.le] at hx
  refine ⟨x, ⟨?_, ?_⟩, hv⟩
  · refine hx.1.lt_of_ne ?_
    intro he
    subst x
    rcases h with h | h <;> linarith [h.1]
  · refine hx.2.lt_of_ne ?_
    intro he
    subst x
    rcases h with h | h <;> linarith [h.2]

/-- Disjoint sign changes saturating Descartes' upper bound isolate all positive roots. -/
public theorem isolation_sound :
    let roots : ℝ[X] → Multiset ℝ := PositiveRoots
    ∀ (p : ℝ[X]) (n : ℕ) (c : Certificate p n), Isolates (roots p) c := by
  intro _ p n c
  classical
  choose x hinterval hroot using fun i => has_root (c.proper i) (c.sign_change i)
  have hmono : StrictMono x := by
    intro i j hij
    exact (hinterval i).2.trans_le ((c.ordered hij).trans (hinterval j).1.le)
  let embedding : Fin n ↪ ℝ := ⟨x, hmono.injective⟩
  let listed := Finset.univ.map embedding
  let roots := PositiveRoots p
  have hlisted : listed.card = n := by simp [listed]
  have hbudget : roots.card ≤ n := by
    change (p.roots.filter (fun u => 0 < u)).card ≤ n
    rw [← Multiset.countP_eq_card_filter]
    exact p.roots_countP_pos_le_signVariations.trans c.budget
  have hsubset : listed ⊆ roots.toFinset := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ht
    change embedding i ∈ (PositiveRoots p).toFinset
    rw [Multiset.mem_toFinset, PositiveRoots, Multiset.mem_filter]
    exact ⟨(Polynomial.mem_roots c.nonzero).mpr (hroot i),
      (c.positive i).trans_lt (hinterval i).1⟩
  have heq : listed = roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsubset
      (by rw [hlisted]; exact (Multiset.toFinset_card_le _).trans hbudget)
  have hcount : roots.toFinset.card = n := by rw [← heq, hlisted]
  have hsimple : roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm (Multiset.toFinset_card_le _) (hcount ▸ hbudget))
  refine ⟨embedding, hinterval, ?_⟩
  change roots = listed.val
  rw [heq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hsimple]


/-- Discriminant coefficients in ascending powers. -/
@[expose] public def coefficients : List ℝ :=
  [13374150672384, -188584812085248, 179568579649536, 3602784624581376,
    2508310183041792, 2036554793150976, 755143527579264, 305760993362928,
    67586286378384, 14363183103720, 1769387333832, 48744245316, -25441433064,
    -2770951721, -68618388, -1046628]

/-- The primitive degree-fifteen factor of the radiation quartic discriminant. -/
@[expose] public def transition : ℝ[X] := Polynomial.ofCoeffList coefficients

private theorem transition_ne : transition ≠ 0 := by
  intro hz
  have h := congrArg (fun p : ℝ[X] => p.coeff 15) hz
  norm_num [transition, coeff_ofCoeffList, coefficients] at h

private theorem transition_degree : transition.natDegree = 15 := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [transition, coeff_ofCoeffList]
    apply List.getD_eq_default
    simpa [coefficients] using (Nat.succ_le_of_lt hn)
  · apply Polynomial.le_natDegree_of_ne_zero
    norm_num [transition, coeff_ofCoeffList, coefficients]

private theorem transition_coeffList : transition.coeffList = coefficients.reverse := by
  rw [coeffList_of_ne_zero transition_ne, transition_degree]
  norm_num [transition, coeff_ofCoeffList, coefficients, List.range_succ]

private theorem variations : transition.signVariations = 3 := by
  rw [Polynomial.signVariations, transition_coeffList]
  norm_num [coefficients, List.signVariations, sign_pos, sign_neg]
  decide

/-- The degree-fifteen radiation discriminant has three saturated rational brackets. -/
public def radiationQuarticCertificate : Certificate transition 3 where
  nonzero := transition_ne
  lower := ![109821495 / 1000000000, 112300853 / 1000000000, 9324965481 / 1000000000]
  upper := ![109821498 / 1000000000, 112300857 / 1000000000, 9324965484 / 1000000000]
  positive i := by fin_cases i <;> norm_num
  proper i := by fin_cases i <;> norm_num
  ordered {i j} hij := by fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num
  sign_change i := by
    fin_cases i <;>
      norm_num [Opposite, transition, coefficients, ofCoeffList_cons, ofCoeffList_nil]
  budget := variations.le

example : Isolates (PositiveRoots transition) radiationQuarticCertificate :=
  isolation_sound transition 3 radiationQuarticCertificate

end

end D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds
