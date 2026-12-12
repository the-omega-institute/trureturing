/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: Leg ranks force a common tip and normalize the transversal constraints. -/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import D5.S3.Combinatorics.Matroids.Spikes.MoralesCharacteristic

open Module Submodule
open scoped BigOperators

namespace MoralesCommonTip

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The endpoints of one leg span this subspace. -/
def leg (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (a b : V) : Submodule K V :=
  span K ({a, b} : Set V)

/-- The leg ranks and the joins with the fixed anchor legs `p, q`. -/
structure LegRanks (K : Type*) {V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (a b : I → V) (p q : I) : Prop where
  one : ∀ i, finrank K (leg K (a i) (b i)) = 2
  pair : ∀ i j, (i = p ∨ i = q) → i ≠ j →
    finrank K (leg K (a i) (b i) ⊔ leg K (a j) (b j) : Submodule K V) = 3
  triple : ∀ i, i ≠ p → i ≠ q →
    finrank K ((leg K (a p) (b p) ⊔ leg K (a q) (b q)) ⊔ leg K (a i) (b i) :
      Submodule K V) = 4
  endpoint : ∀ i j, (i = p ∧ j = q ∨ i ≠ p ∧ j = p) →
    finrank K (leg K (a j) (b j) ⊔ span K ({a i} : Set V) : Submodule K V) = 3 ∧
    finrank K (leg K (a j) (b j) ⊔ span K ({b i} : Set V) : Submodule K V) = 3

/-- The two anchor legs determine a line contained in every leg. -/
theorem exists_common_tip {L : I → Submodule K V} {p q : I} (hpq : p ≠ q)
    (hOne : ∀ i, finrank K (L i) = 2)
    (hPair : ∀ i j, (i = p ∨ i = q) → i ≠ j → finrank K (L i ⊔ L j : Submodule K V) = 3)
    (hTriple : ∀ i, i ≠ p → i ≠ q → finrank K ((L p ⊔ L q) ⊔ L i : Submodule K V) = 4) :
    ∃ t : V, t ≠ 0 ∧ ∀ i, t ∈ L i := by
  let (i : I) : FiniteDimensional K (L i) := .of_finrank_eq_succ (hOne i)
  have hPairInf (i j : I) (hi : i = p ∨ i = q) (hij : i ≠ j) :
      finrank K (L i ⊓ L j : Submodule K V) = 1 := by
    have hdim := finrank_sup_add_finrank_inf_eq (L i) (L j)
    rw [hPair i j hi hij, hOne i, hOne j] at hdim
    omega
  have hAnchorRank := hPairInf p q (Or.inl rfl) hpq
  have hAnchorNeBot : L p ⊓ L q ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hAnchorRank
    exact Nat.zero_ne_one hAnchorRank
  obtain ⟨t, htAnchor, ht⟩ := (Submodule.ne_bot_iff _).mp hAnchorNeBot
  refine ⟨t, ht, ?_⟩
  intro i
  by_cases hip : i = p
  · simpa only [hip] using (mem_inf.mp htAnchor).1
  by_cases hiq : i = q
  · simpa only [hiq] using (mem_inf.mp htAnchor).2
  have hJoinInf : finrank K ((L p ⊔ L q) ⊓ L i : Submodule K V) = 1 := by
    have hdim := finrank_sup_add_finrank_inf_eq (L p ⊔ L q) (L i)
    rw [hTriple i hip hiq, hPair p q (Or.inl rfl) hpq, hOne i] at hdim
    omega
  have hLeft : L p ⊓ L i = (L p ⊔ L q) ⊓ L i :=
    eq_of_le_of_finrank_eq (inf_le_inf le_sup_left le_rfl)
      ((hPairInf p i (Or.inl rfl) (Ne.symm hip)).trans hJoinInf.symm)
  have hRight : L q ⊓ L i = (L p ⊔ L q) ⊓ L i :=
    eq_of_le_of_finrank_eq (inf_le_inf le_sup_right le_rfl)
      ((hPairInf q i (Or.inr rfl) (Ne.symm hiq)).trans hJoinInf.symm)
  have hLe : L p ⊓ L i ≤ L p ⊓ L q := by
    refine le_inf inf_le_left ?_
    rw [hLeft, ← hRight]
    exact inf_le_left
  have hEq := eq_of_le_of_finrank_eq hLe ((hPairInf p i (Or.inl rfl) (Ne.symm hip)).trans hAnchorRank.symm)
  have htCommon : t ∈ L p ⊓ L i := hEq.symm ▸ htAnchor
  exact (mem_inf.mp htCommon).2

/-- A rank-three endpoint-and-leg union excludes the endpoint from that leg. -/
private theorem not_mem_of_finrank_sup_span_eq_three
    {L : Submodule K V} {v : V} (hLeg : finrank K L = 2)
    (hRank : finrank K (L ⊔ span K ({v} : Set V) : Submodule K V) = 3) : v ∉ L := by
  intro hv
  rw [sup_eq_left.mpr ((span_singleton_le_iff_mem v L).mpr hv), hLeg] at hRank
  exact (by decide : (2 : ℕ) ≠ 3) hRank

/-- Normalize one leg relative to its nonzero tip and its unscaled second endpoint. -/
private theorem rescale_leg {a b t : V} (hRank : finrank K (leg K a b) = 2)
    (ht : t ≠ 0) (htLeg : t ∈ leg K a b)
    (ha : a ∉ span K ({t} : Set V)) (hb : b ∉ span K ({t} : Set V)) :
    ∃ (u : Kˣ) (x : K), (u : K) • a = b + x • t ∧ x ≠ 0 := by
  have : FiniteDimensional K (leg K a b) := .of_finrank_eq_succ hRank
  have haLeg : a ∈ leg K a b := subset_span (by simp)
  have hbLeg : b ∈ leg K a b := subset_span (by simp)
  have hb0 : b ≠ 0 := fun heq => hb (heq ▸ (span K ({t} : Set V)).zero_mem)
  have hSpanRank : finrank K (span K ({b, t} : Set V)) = 2 := by
    rw [span_insert]
    have hdim := finrank_sup_add_finrank_inf_eq (span K ({b} : Set V)) (span K ({t} : Set V))
    have hDisj := (disjoint_span_singleton_of_notMem hb).symm
    rw [hDisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hb0,
      finrank_span_singleton ht] at hdim
    exact hdim
  have hEq : span K ({b, t} : Set V) = leg K a b :=
    eq_of_le_of_finrank_eq
      (span_le.mpr (Set.insert_subset_iff.mpr ⟨hbLeg, Set.singleton_subset_iff.mpr htLeg⟩))
      (hSpanRank.trans hRank.symm)
  obtain ⟨c, d, hcd⟩ := mem_span_pair.mp (hEq.symm ▸ haLeg)
  have hc : c ≠ 0 := by
    intro heq
    apply ha
    refine mem_span_singleton.mpr ⟨d, ?_⟩
    simpa [heq] using hcd
  have hd : d ≠ 0 := by
    intro heq
    have haB : a ∈ span K ({b} : Set V) := by
      refine mem_span_singleton.mpr ⟨c, ?_⟩
      simpa [heq] using hcd
    have hLegB : leg K a b = span K ({b} : Set V) :=
      span_insert_eq_span haB
    rw [hLegB, finrank_span_singleton hb0] at hRank
    omega
  refine ⟨(Units.mk0 c hc)⁻¹, c⁻¹ * d, ?_, mul_ne_zero (inv_ne_zero hc) hd⟩
  change c⁻¹ • a = b + (c⁻¹ * d) • t
  rw [← hcd, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The common tip simultaneously normalizes every first endpoint by a unit. -/
theorem exists_common_tip_rescaling {a b : I → V} {p q : I} (hpq : p ≠ q)
    (hRanks : LegRanks K a b p q) :
    ∃ (t : V) (u : I → Kˣ) (x : I → K),
      t ≠ 0 ∧ ∀ i, (u i : K) • a i = b i + x i • t ∧ x i ≠ 0 := by
  obtain ⟨t, ht, htLeg⟩ :=
    exists_common_tip hpq hRanks.one hRanks.pair hRanks.triple
  have hRescale (i : I) :
      ∃ (u : Kˣ) (x : K), (u : K) • a i = b i + x • t ∧ x ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, i = p ∧ j = q ∨ i ≠ p ∧ j = p := by
      by_cases hip : i = p
      · exact ⟨q, Or.inl ⟨hip, rfl⟩⟩
      · exact ⟨p, Or.inr ⟨hip, rfl⟩⟩
    have htipLe := (span_singleton_le_iff_mem t _).mpr (htLeg j)
    have hEnd := hRanks.endpoint i j hj
    have ha := not_mem_of_finrank_sup_span_eq_three (hRanks.one j) hEnd.1
    have hb := not_mem_of_finrank_sup_span_eq_three (hRanks.one j) hEnd.2
    exact rescale_leg (hRanks.one i) ht (htLeg i)
      (fun h => ha (htipLe h)) (fun h => hb (htipLe h))
  choose u x h using hRescale
  exact ⟨t, u, x, ht, h⟩

/-- Rescaling the selected first endpoints preserves linear independence of a transversal. -/
private theorem linearIndependent_switch_iff
    {a b : I → V} {t : V} {u : I → Kˣ} {x : I → K}
    (h : ∀ i, (u i : K) • a i = b i + x i • t) (s : I → Prop) [DecidablePred s] :
    LinearIndependent K (fun i => if s i then b i + x i • t else b i) ↔
      LinearIndependent K (fun i => if s i then a i else b i) := by
  let v (i : I) := if s i then a i else b i
  let w (i : I) := if s i then u i else 1
  have hFamily : w • v = fun i => if s i then b i + x i • t else b i := by
    funext i
    change ((w i : K) • v i) = _
    by_cases hi : s i <;> simp [v, w, hi, h i]
  rw [← hFamily]
  exact LinearIndependent.units_smul_iff v w

/-- The three whole-pair switches and the all-first-endpoint transversal
remain dependent after a single simultaneous normalization. -/
theorem exists_normalized_switches {a b : (Fin 3 × Bool) → V}
    (hRanks : LegRanks K a b (0, false) (0, true))
    (hPair : ∀ j : Fin 3, ¬ LinearIndependent K
      (fun i : Fin 3 × Bool => if i.1 = j then a i else b i))
    (hAll : ¬ LinearIndependent K a) :
    ∃ (t : V) (x : (Fin 3 × Bool) → K),
      (∀ j : Fin 3, ¬ LinearIndependent K
        (fun i : Fin 3 × Bool => if i.1 = j then b i + x i • t else b i)) ∧
      ¬ LinearIndependent K (fun i => b i + x i • t) := by
  obtain ⟨t, u, x, _, hScale⟩ :=
    exists_common_tip_rescaling (by decide) hRanks
  have h (i : Fin 3 × Bool) := (hScale i).1
  refine ⟨t, x, ?_, ?_⟩
  · exact fun j hIndependent => hPair j ((linearIndependent_switch_iff h (·.1 = j)).mp hIndependent)
  · simpa only [ite_true] using (linearIndependent_switch_iff h (fun _ => True)).not.mpr
      (by simpa only [ite_true] using hAll)

/-- The leg ranks, independent all-second transversal, and four dependent transversals
force characteristic two over an arbitrary field. -/
theorem ringChar_eq_two_of_leg_ranks {a b : (Fin 3 × Bool) → V}
    (hRanks : LegRanks K a b (0, false) (0, true))
    (hb : LinearIndependent K b)
    (hPair : ∀ j : Fin 3, ¬ LinearIndependent K
      (fun i : Fin 3 × Bool => if i.1 = j then a i else b i))
    (hAll : ¬ LinearIndependent K a) :
    ringChar K = 2 := by
  obtain ⟨t, x, hNormalizedPair, hNormalizedAll⟩ :=
    exists_normalized_switches hRanks hPair hAll
  have htSpan : t ∈ span K (Set.range b) := by
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hNormalizedAll
    have hRelation : (∑ j, g j • b j) + (∑ j, g j * x j) • t = 0 := by
      simpa only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul] using hg
    have hCoeff : (∑ j, g j * x j) ≠ 0 := by
      intro hZero
      rw [hZero, zero_smul, add_zero] at hRelation
      exact hi (Fintype.linearIndependent_iff.mp hb g hRelation i)
    apply (Submodule.smul_mem_iff _ hCoeff).mp
    rw [eq_neg_of_add_eq_zero_right hRelation]
    exact neg_mem (sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j)))
  obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun K).mp htSpan
  exact MoralesCharacteristic.ringChar_eq_two_of_allB_switches hb hr x
    hNormalizedPair hNormalizedAll

end MoralesCommonTip
