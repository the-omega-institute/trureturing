/- GID: D5/S3/Topology/StableCategory/ChainOmissions
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ChainOmissions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three choices and two exclusions give disjoint occurrence intervals. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Defs
import Lean.Elab.Tactic.Omega

namespace D5.S3.Topology.StableCategory.ChainOmissions

/-- The first saturated or sensitive block strictly after block i. -/
def IsNextDistinguished {m : ℕ} (saturated sensitive : Finset (Fin m))
    (i j : Fin m) : Prop :=
  i < j ∧ (j ∈ saturated ∨ j ∈ sensitive) ∧
    ∀ k, i < k → (k ∈ saturated ∨ k ∈ sensitive) → j ≤ k

/-- Choose omitted vertices by scanning from the least uncovered saturated block.
The forbidden vertices at the next distinguished block leave an available candidate.
Its occurrence interval can reach that block but cannot pass it. In the capped-cycle
chain, a saturated block has a cap entrance and a sensitive block has a core entrance. -/
theorem exists_omissions {m : ℕ} {V : Type*} [DecidableEq V]
    (saturated sensitive : Finset (Fin m))
    (candidates forbidden : Fin m → Finset V)
    (start finish : V → Fin m) (acceptable : Fin m → V → Prop)
    (hKinds : Disjoint saturated sensitive)
    (hThree : ∀ i ∈ saturated, 3 ≤ (candidates i).card)
    (hCandidate : ∀ i ∈ saturated, ∀ v ∈ candidates i,
      start v = i ∧ i ≤ finish v ∧ acceptable i v)
    (hTwo : ∀ j, j ∈ saturated ∨ j ∈ sensitive → (forbidden j).card ≤ 2)
    (hSurvivor : ∀ i ∈ saturated, ∀ j, IsNextDistinguished saturated sensitive i j →
      ∀ v ∈ candidates i, v ∉ forbidden j →
        finish v ≤ j ∧ (j ∈ saturated → finish v = j → acceptable j v)) :
    ∃ omitted : Finset V,
      (∀ v ∈ omitted, start v ∈ saturated ∧ v ∈ candidates (start v)) ∧
      (omitted : Set V).PairwiseDisjoint (fun v => Set.Icc (start v) (finish v)) ∧
      (∀ k ∈ saturated, ∃! v, v ∈ omitted ∧
        k ∈ Set.Icc (start v) (finish v) ∧ acceptable k v) ∧
      (∀ v ∈ omitted, ∀ k ∈ sensitive,
        k ∈ Set.Icc (start v) (finish v) → v ∉ forbidden k) := by
  have chooseAt (i : Fin m) (hi : i ∈ saturated) :
      ∃ v ∈ candidates i,
        (∀ k ∈ saturated, i < k → k ≤ finish v → acceptable k v) ∧
        (∀ k ∈ sensitive, i < k → k ≤ finish v → v ∉ forbidden k) := by
    let later := (saturated ∪ sensitive).filter (fun k => i < k)
    have memLater (k : Fin m) :
        k ∈ later ↔ i < k ∧ (k ∈ saturated ∨ k ∈ sensitive) := by
      simp [later, and_comm]
    have hCount := hThree i hi
    by_cases hLater : later.Nonempty
    · let j := later.min' hLater
      have hj := (memLater j).mp (later.min'_mem hLater)
      have hNext : IsNextDistinguished saturated sensitive i j :=
        ⟨hj.1, hj.2, fun k hik hk => later.min'_le k ((memLater k).mpr ⟨hik, hk⟩)⟩
      have hForbidden := hTwo j hj.2
      have hAvailable : (candidates i \ forbidden j).Nonempty :=
        Finset.sdiff_nonempty_of_card_lt_card (by omega)
      obtain ⟨v, hv⟩ := hAvailable
      obtain ⟨hvCandidate, hvAllowed⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨hvEnd, hvAccept⟩ := hSurvivor i hi j hNext v hvCandidate hvAllowed
      have eqNext (k : Fin m) (hik : i < k) (hk : k ∈ saturated ∨ k ∈ sensitive)
          (hkEnd : k ≤ finish v) : k = j :=
        le_antisymm (hkEnd.trans hvEnd) (hNext.2.2 k hik hk)
      refine ⟨v, hvCandidate, ?_, ?_⟩
      · intro k hk hik hkEnd
        have hkj := eqNext k hik (Or.inl hk) hkEnd
        subst k
        exact hvAccept hk (le_antisymm hvEnd hkEnd)
      · intro k hk hik hkEnd
        have hkj := eqNext k hik (Or.inr hk) hkEnd
        subst k
        exact hvAllowed
    · have hAvailable : (candidates i).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hAvailable
      have noLater (k : Fin m) (hik : i < k) (hk : k ∈ saturated ∨ k ∈ sensitive) :
          False :=
        hLater ⟨k, (memLater k).mpr ⟨hik, hk⟩⟩
      exact ⟨v, hv, fun k hk hik _ => (noLater k hik (Or.inl hk)).elim,
        fun k hk hik _ => (noLater k hik (Or.inr hk)).elim⟩

  let occurrence (v : V) : Set (Fin m) := Set.Icc (start v) (finish v)
  -- In the suffix starting at the cutoff, every selected interval starts in the suffix.
  have selectSuffix (fuel : ℕ) :
      ∀ cutoff : ℕ, m - cutoff ≤ fuel →
        ∃ omitted : Finset V,
          (∀ v ∈ omitted, cutoff ≤ (start v).val ∧ start v ∈ saturated ∧
            v ∈ candidates (start v)) ∧
          (omitted : Set V).PairwiseDisjoint occurrence ∧
          (∀ k ∈ saturated, cutoff ≤ k.val →
            ∃ v ∈ omitted, k ∈ occurrence v ∧ acceptable k v) ∧
          (∀ v ∈ omitted, ∀ k ∈ sensitive, k ∈ occurrence v → v ∉ forbidden k) := by
    induction fuel using Nat.strong_induction_on with
    | _ fuel ih =>
      intro cutoff hFuel
      let remaining := saturated.filter (fun k => cutoff ≤ k.val)
      have memRemaining (k : Fin m) :
          k ∈ remaining ↔ k ∈ saturated ∧ cutoff ≤ k.val :=
        Finset.mem_filter
      by_cases hRemaining : remaining.Nonempty
      · let i := remaining.min' hRemaining
        obtain ⟨hi, hiCutoff⟩ := (memRemaining i).mp (remaining.min'_mem hRemaining)
        obtain ⟨v, hv, hvSaturated, hvSensitive⟩ := chooseAt i hi
        obtain ⟨hvFirst, hvLast, hvOwn⟩ := hCandidate i hi v hv
        have hStartEnd := Fin.le_iff_val_le_val.mp hvLast
        have hLastBound := (finish v).isLt
        have hLess : m - ((finish v).val + 1) < fuel := by omega
        obtain ⟨rest, hRestStart, hRestDisjoint, hRestCovers, hRestSensitive⟩ :=
          ih _ hLess ((finish v).val + 1) le_rfl
        refine ⟨insert v rest, ?_, ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with hEq | hw
          · subst w
            rw [hvFirst]
            exact ⟨hiCutoff, hi, hv⟩
          · obtain ⟨hwCutoff, hwSat, hwCandidate⟩ := hRestStart w hw
            exact ⟨by omega, hwSat, hwCandidate⟩
        · rw [Finset.coe_insert]
          refine hRestDisjoint.insert ?_
          intro w hw _
          have hwCutoff := (hRestStart w hw).1
          have hBefore : finish v < start w := Fin.lt_iff_val_lt_val.mpr (by omega)
          apply Set.disjoint_left.mpr
          intro k hkV hkW
          exact (not_le_of_gt hBefore) ((Set.mem_Icc.mp hkW).1.trans (Set.mem_Icc.mp hkV).2)
        · intro k hk hkCutoff
          have hik : i ≤ k := remaining.min'_le k ((memRemaining k).mpr ⟨hk, hkCutoff⟩)
          by_cases hkEnd : k ≤ finish v
          · have hkStart : start v ≤ k := by simpa only [hvFirst] using hik
            have hkAllowed : acceptable k v := by
              rcases lt_or_eq_of_le hik with hik | hEq
              · exact hvSaturated k hk hik hkEnd
              · subst k
                exact hvOwn
            exact ⟨v, Finset.mem_insert_self v rest, Set.mem_Icc.mpr ⟨hkStart, hkEnd⟩,
              hkAllowed⟩
          · have hkAfter : (finish v).val + 1 ≤ k.val :=
              Nat.succ_le_of_lt (Fin.lt_iff_val_lt_val.mp (lt_of_not_ge hkEnd))
            obtain ⟨w, hw, hwCovers, hwAccept⟩ := hRestCovers k hk hkAfter
            exact ⟨w, Finset.mem_insert_of_mem hw, hwCovers, hwAccept⟩
        · intro w hw k hk hwCovers
          rcases Finset.mem_insert.mp hw with hEq | hw
          · subst w
            obtain ⟨hkStart, hkEnd⟩ := Set.mem_Icc.mp hwCovers
            have hik : i ≤ k := by simpa only [hvFirst] using hkStart
            have hNe : i ≠ k := by
              intro hEq
              subst k
              exact (Finset.disjoint_left.mp hKinds hi) hk
            exact hvSensitive k hk (lt_of_le_of_ne hik hNe) hkEnd
          · exact hRestSensitive w hw k hk hwCovers
      · refine ⟨∅, by simp, by simp, ?_, by simp⟩
        intro k hk hkCutoff
        exact (hRemaining ⟨k, (memRemaining k).mpr ⟨hk, hkCutoff⟩⟩).elim

  obtain ⟨omitted, hStart, hDisjoint, hCover, hSensitive⟩ :=
    selectSuffix m 0 (Nat.sub_le m 0)
  refine ⟨omitted, fun v hv => (hStart v hv).2, hDisjoint, ?_, hSensitive⟩
  intro k hk
  obtain ⟨v, hv, hkv, hvAccept⟩ := hCover k hk (Nat.zero_le _)
  refine ⟨v, ⟨hv, hkv, hvAccept⟩, ?_⟩
  intro w hw
  by_contra hNe
  exact (Set.disjoint_left.mp (hDisjoint.disjoint_of_ne hw.1 hv hNe)) hw.2.1 hkv

end D5.S3.Topology.StableCategory.ChainOmissions
