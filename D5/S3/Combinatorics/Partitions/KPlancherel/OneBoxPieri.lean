/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The one-box Pieri rule and the exact projected-cover equivalence. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.CoreRealization

/-! The one-box Pieri rule and the exact projected-cover equivalence. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

private theorem sourcePolynomial_pieri_for_finite_alphabet
    (σ : Type*) [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 0 < k) (r : Reduced k) :
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ (liftReduced r) =
      ∑ n ∈ weakCoverTargets (liftReduced r), sourcePolynomial σ n := by
  classical
  let m := liftReduced r
  let A := rows m
  obtain ⟨κ, core, hrows⟩ := exists_core_of_reduced r
  have hlen : (boundedRows k κ).length = A.length := congrArg List.length hrows
  have hsize : A.length = κ.colLen 0 := hlen.symm.trans (boundedRows_length κ hk core)
  have hget (a : Fin A.length) : A.get a = shortHookCount κ k a.val := by
    let b : Fin (boundedRows k κ).length := Fin.cast hlen.symm a
    have hd : (boundedRows k κ).get b = A.get a := by
      have he := congrArg (fun L : List ℕ => L[a.val]?) hrows
      have ha : a.val < (boundedRows k κ).length := b.isLt
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem a.isLt,
        Option.some.injEq] at he
      exact he
    exact hd.symm.trans (boundedRows_get κ hk core b)
  have hw (a : Fin A.length) : A.get a < k := rows_liftReduced_get_lt r a
  let w : Fin A.length → Fin k := fun a => ⟨A.get a, hw a⟩
  let zero : Fin k := ⟨0, hk⟩
  let W := weakRows κ k A
  let T := (weakCoverColumns m).erase zero
  let Y := fun a => evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
    (integerRows A + Pi.single a 1)
  apply (sourcePolynomial_oneBoxPieri_iff_signedSum σ m).mpr
  change raisingPolynomialRows σ k (A ++ [1]) + (∑ a ∈ incomingRows k A 0, Y a) = _
  have hsum := sum_incrementedRows_eq_sum_weakRows (completeAt σ) κ core
    (rows_sortedGE m) hsize hget hw
  change (∑ a ∈ incomingRows k A 0, Y a) = ∑ a ∈ W, Y a at hsum
  rw [hsum, weakCoverTargets, Finset.sum_map]
  change _ = ∑ i ∈ weakCoverColumns m, sourcePolynomial σ (rawColumnTarget m i)
  have hzero : zero ∈ weakCoverColumns m := bottom_mem_weakCoverColumns hk κ core hrows
  have hzeroPoly : sourcePolynomial σ (rawColumnTarget m zero) =
      raisingPolynomialRows σ k (A ++ [1]) := by
    unfold sourcePolynomial
    rw [rows_rawColumnTarget_zero hk m]
  rw [← Finset.sum_erase_add _ _ hzero, hzeroPoly, add_comm (∑ _ ∈ _, _)]
  congr 1
  have hwmem (a : Fin A.length) (ha : a ∈ W) : w a ∈ T := by
    have hp := (rows_mem_pos_le (List.get_mem A a)).1
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ?_, (weakCoverColumns_iff_first_occupied_row hk κ core hrows _).mpr
      ⟨a.val, (hget a).symm, (mem_weakRows_iff κ A hget hw a).mp ha⟩⟩
    have he := congrArg Fin.val h
    change A.get a = 0 at he
    omega
  refine Finset.sum_bij (fun a _ => w a) hwmem ?_ ?_ ?_
  · intro a ha b hb he
    have hv : A.get a = A.get b := congrArg Fin.val he
    have hf (u : Fin A.length) (hu : u ∈ W) (v : Fin A.length) (hvu : v < u) :=
      first_of_mem_weakRows κ core (rows_sortedGE m) hget hw hu v hvu
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hf b hb a hlt).ne hv.symm
    · exact (hf a ha b hlt).ne hv
  · intro i hi
    obtain ⟨hiz, himem⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, hj, ho, hnext⟩ := (weakCoverColumns_iff_first_occupied_row hk κ core hrows i).mp himem
    have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hiz (Fin.ext h))
    have hjlt : j < A.length := by
      rw [hsize]
      exact shortHookCount_pos_lt_height (hj.symm ▸ hipos)
    let a : Fin A.length := ⟨j, hjlt⟩
    exact ⟨a, (mem_weakRows_iff κ A hget hw a).mpr ⟨ho, hnext⟩,
      Fin.ext ((hget a).trans hj)⟩
  · intro a ha
    have hfirst := first_of_mem_weakRows κ core (rows_sortedGE m) hget hw ha
    unfold sourcePolynomial
    rw [rows_rawColumnTarget_set (w a) a rfl hfirst]
    exact (raisingPolynomialRows_set_increase σ k A a).symm

theorem sourcePolynomial_oneBoxPieri {k : ℕ} (hk : 0 < k) (r : Reduced k) :
    let m := liftReduced r
    let σ := Fin (degree m + 1)
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
      ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n :=
  sourcePolynomial_pieri_for_finite_alphabet (Fin (degree (liftReduced r) + 1)) hk r

/-- A legal labelled edge out of a realized reduced shape yields the native
cover in the specified column of that shape. -/
private theorem mem_projectedColumns_of_labelledMove_of_core (m μ : Reduced k) (i : Fin k)
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows (liftReduced m))
    (move : LabelledMove (reducedCycle m) (reducedCycle μ)
      i.castSucc ((reducedCycle m).symm i.castSucc)) :
    i ∈ projectedColumns m μ := by
  classical
  let e := rankedRunner κ k core
  let a := i.castSucc
  let b := (reducedCycle m).symm a
  have hreduce : reduce (liftReduced m) = m := by
    funext l
    exact Fin.ext (Nat.mod_eq_of_lt (m l).isLt)
  have hcycle : reducedCycle m = (residueWord e).formPerm :=
    hreduce ▸ reducedCycle_eq_residueWord κ core (liftReduced m) hm
  have hpred : (residueWord e).formPerm b = a := hcycle ▸ move.2.1
  rw [residueWord_formPerm_apply, e.symm_apply_eq] at hpred
  have hres : e b = runner k (((e a).val : ℤ) - 1) := by
    have h := (runner_pred_iff (e a) (((e b).val : ℤ) + 1)).mpr hpred
    simpa only [add_sub_cancel_right, runner_of_val] using h
  have hlt : tailMin κ k core (e a) < tailMin κ k core (e b) := by
    rw [rankedRunner_spec, rankedRunner_spec]
    exact (sortedTail κ k core).strictMono move.1
  obtain ⟨τ, core', hκτ, same⟩ := exists_sameResidue_core_packet κ
    (Nat.zero_lt_of_lt i.isLt) core (e a) (hres ▸ hlt)
  obtain ⟨col, hcol, hτ, hrescol, j, hj, hresj, hswap⟩ :=
    sameResidue_rawColumnTarget κ τ (Nat.zero_lt_of_lt i.isLt)
      core core' hκτ ((e a).val : ℤ) same hm
  have hcola : col.castSucc = a := e.injective (Fin.ext (by exact_mod_cast hrescol))
  have hcoli : col = i := Fin.ext (congrArg (fun n : Fin (k + 1) => n.val) hcola)
  subst col
  have hjb : j = b := e.injective (hresj.trans hres.symm)
  subst j
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol,
    ⟨κ, τ, core, core', hm, hτ, hκτ, _, same⟩⟩, ?_⟩
  apply reducedCycle_injective
  rw [reducedCycle_eq_residueWord τ core' _ hτ, hswap, residueWord_exchange, ← hcycle]
  exact move.2.2.symm

/-- Native projected edges and labelled moves agree for each raw column.
The predecessor is determined by the source cycle and stays paired with its
own column even if several moves share a reduced target. -/
theorem projectedColumns_iff_labelledMove (m μ : Reduced k) (i : Fin k) :
    i ∈ projectedColumns m μ ↔
      LabelledMove (reducedCycle m) (reducedCycle μ)
        i.castSucc ((reducedCycle m).symm i.castSucc) := by
  refine ⟨labelledMove_of_mem_projectedColumns m μ i, fun move => ?_⟩
  obtain ⟨κ, core, hm⟩ := exists_core_of_reduced m
  exact mem_projectedColumns_of_labelledMove_of_core m μ i κ core hm move

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
