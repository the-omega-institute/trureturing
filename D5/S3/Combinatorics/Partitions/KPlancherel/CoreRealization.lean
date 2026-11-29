/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/CoreRealization
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Realization of reduced multiplicities by cores and the forward labelled move. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.PieriRows

/-! Realization of reduced multiplicities by cores and the forward labelled move. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

/-- Every projected native cover supplies its labelled edge in the same column.
Distinct columns keep their own labels even when their reduced targets coincide. -/
theorem labelledMove_of_mem_projectedColumns (m μ : Reduced k) (i : Fin k)
    (h : i ∈ projectedColumns m μ) :
    LabelledMove (reducedCycle m) (reducedCycle μ)
      i.castSucc ((reducedCycle m).symm i.castSucc) := by
  classical
  obtain ⟨hcol, hred⟩ := Finset.mem_filter.mp h
  obtain ⟨_, hcover⟩ := (Finset.mem_filter.mp hcol).2
  obtain ⟨κ, τ, core, core', hm, hτ, hlt, residue, same⟩ := hcover
  obtain ⟨col, _, htarget, _, j, hlt', hadj, hswap⟩ :=
    sameResidue_rawColumnTarget κ τ (Nat.zero_lt_of_lt i.isLt) core core' hlt residue same hm
  have hi : col = i := rawColumnTarget_injective _
    (rows_injective (htarget.symm.trans hτ))
  subst col
  have hs := reducedCycle_eq_residueWord κ core (liftReduced m) hm
  have ht := reducedCycle_eq_residueWord τ core' _ hτ
  have hreduce : reduce (liftReduced m) = m := by
    funext l
    exact Fin.ext (Nat.mod_eq_of_lt (m l).isLt)
  rw [hreduce] at hs
  rw [hred] at ht
  have hpred : reducedCycle m j = i.castSucc := hs.symm ▸ residueWord_predecessor _ hadj
  have hj : (reducedCycle m).symm i.castSucc = j :=
    ((reducedCycle m).symm_apply_eq).mpr hpred.symm
  rw [hj]
  refine ⟨hlt', hpred, ?_⟩
  rw [ht, hs, hswap, residueWord_exchange]


/-- The insertion word supplies the permutation of labels onto residues. -/
private theorem exists_residueWord_eq_cycleWord (m : Reduced k) :
    ∃ e : Equiv.Perm (Fin (k + 1)), residueWord e = cycleWord k m := by
  let w := cycleWord k m
  have hlen : w.length = k + 1 := cycleWord_length k m
  let f (i : Fin (k + 1)) := w.get (Fin.cast hlen.symm i)
  have hf : Function.Bijective f := by
    refine (Function.Injective.bijective_of_finite (fun a b he => ?_))
    apply (Fin.cast_injective hlen.symm)
    exact (cycleWord_nodup k m).injective_get he
  let e := (Equiv.ofBijective f hf).symm
  refine ⟨e, ?_⟩
  apply List.ext_getElem
  · simp [residueWord, hlen, w]
  · intro i hi hw
    simp [residueWord, e, f, w]

/-- A reduced bounded shape has a charge-zero native core. Consecutive
minima have the least positive gap allowed by their directed residues. -/
theorem exists_core_of_reduced (m : Reduced k) :
    ∃ κ : YoungDiagram, IsCore k κ ∧ boundedRows k κ = rows (liftReduced m) := by
  classical
  obtain ⟨e, hw⟩ := exists_residueWord_eq_cycleWord m
  let N : ℤ := k + 1
  let r (n : ℕ) : ℤ := if hn : n < k + 1 then ((e ⟨n, hn⟩).val : ℤ) else 0
  let d (n : ℕ) := if n < k then (r (n + 1) - r n) % N else 1
  let B (n : ℕ) := r 0 + ∑ j ∈ Finset.range n, d j
  have hN : 0 < N := by dsimp [N]; omega
  have hr (n : ℕ) (hn : n < k + 1) : r n = ((e ⟨n, hn⟩).val : ℤ) := by
    simp only [r, dite_eq_left hn]
  have hresBounds (n : ℕ) (hn : n < k + 1) : 0 ≤ r n ∧ r n < N := by
    rw [hr n hn]
    exact ⟨Int.natCast_nonneg _, by dsimp [N]; have := (e ⟨n, hn⟩).isLt; omega⟩
  have hdiff (n : ℕ) (hn : n < k) : d n = (r (n + 1) - r n) % N := by
    simp [d, hn]
  have dpos (n : ℕ) : 0 < d n := by
    by_cases hn : n < k
    · rw [hdiff n hn]
      apply lt_of_le_of_ne (Int.emod_nonneg _ hN.ne')
      intro he
      have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he.symm
      have hb₁ := hresBounds n (by omega)
      have hb₂ := hresBounds (n + 1) (by omega)
      rw [Int.emod_eq_of_lt hb₁.1 hb₁.2, Int.emod_eq_of_lt hb₂.1 hb₂.2] at h
      have hn₀ : n < k + 1 := by omega
      have hn₁ : n + 1 < k + 1 := by omega
      rw [hr (n + 1) hn₁, hr n hn₀] at h
      have hFin : (⟨n + 1, hn₁⟩ : Fin (k + 1)) = ⟨n, hn₀⟩ :=
        e.injective (Fin.ext (by exact_mod_cast h))
      exact Nat.succ_ne_self n (congrArg (fun l : Fin (k + 1) => l.val) hFin)
    · simp [d, hn]
  have dlt (n : ℕ) (hn : n < k) : d n < N := by
    rw [hdiff n hn]
    exact Int.emod_lt_of_pos _ hN
  have step (n : ℕ) : B (n + 1) = B n + d n := by
    simp [B, Finset.sum_range_succ, add_assoc]
  have strictB : StrictMono B :=
    strictMono_nat_of_lt_succ (fun n => by rw [step]; have := dpos n; omega)
  have nonnegB (n : ℕ) : 0 ≤ B n := by
    have hr0 := (hresBounds 0 (by omega)).1
    have hB0 : B 0 = r 0 := by simp [B]
    exact (hB0 ▸ hr0).trans (strictB.monotone (Nat.zero_le n))
  have residueB (n : ℕ) (hn : n < k + 1) : B n % N = r n := by
    induction n with
    | zero =>
      simpa [B] using Int.emod_eq_of_lt (hresBounds 0 hn).1 (hresBounds 0 hn).2
    | succ n ih =>
      rw [step, Int.add_emod, ih (by omega), hdiff _ (by omega), Int.emod_emod,
        Int.add_emod_emod, show r n + (r (n + 1) - r n) = r (n + 1) by omega]
      exact Int.emod_eq_of_lt (hresBounds _ hn).1 (hresBounds _ hn).2
  have hresB (l : Fin (k + 1)) : runner k (B l.val) = e l := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [runner_val]
    change B l.val % N = _
    rw [residueB _ l.isLt, hr _ l.isLt]
  let occupancy (x : ℤ) := B (e.symm (runner k x)).val ≤ x
  have low (x : ℤ) (hx : x < 0) : ¬ occupancy x := by
    have h := nonnegB (e.symm (runner k x)).val
    change ¬ B (e.symm (runner k x)).val ≤ x
    omega
  have high (x : ℤ) (hx : (B k).toNat ≤ x) : occupancy x := by
    change B (e.symm (runner k x)).val ≤ x
    have hb := strictB.monotone (Nat.le_of_lt_succ (e.symm (runner k x)).isLt)
    have he := Int.toNat_of_nonneg (nonnegB k)
    omega
  obtain ⟨κ, shift, hκ⟩ := exists_abacus_translate occupancy low (B k).toNat high
  have hcore : IsCore k κ := by
    apply (isCore_iff_abacus_closed κ k).mpr
    intro x hx
    rw [hκ] at hx ⊢
    rw [add_right_comm x (k + 1 : ℤ) (shift : ℤ)]
    have he : runner k (x + shift + (k + 1 : ℤ)) = runner k (x + shift) :=
      runner_eq_iff.mpr (Int.add_emod_right _ _)
    change B (e.symm (runner k (x + shift))).val ≤ x + shift at hx
    change B (e.symm (runner k (x + shift + (k + 1 : ℤ)))).val ≤ _
    rw [he]
    omega
  let C (l : Fin (k + 1)) := B l.val - shift
  let runner' (l : Fin (k + 1)) := runner k (C l)
  have htail (l : Fin (k + 1)) :
      tailMin κ k hcore (runner' l) = C l := by
    have htranslate (x : ℤ) (hx : runner k x = runner' l) :
        runner k (x + shift) = e l := by
      rw [← hresB l]
      apply runner_eq_iff.mpr
      have he := runner_eq_iff.mp hx
      change x % N = (B l.val - shift) % N at he
      change (x + shift) % N = B l.val % N
      rw [Int.add_emod, he, ← Int.add_emod, sub_add_cancel]
    have hOn (x : ℤ) (hx : runner k x = runner' l) : Occupied κ x ↔ C l ≤ x := by
      rw [hκ]
      change B (e.symm (runner k (x + shift))).val ≤ x + shift ↔ B l.val - shift ≤ x
      rw [htranslate x hx, Equiv.symm_apply_apply]
      omega
    have hMin := occupied_iff_tailMin κ k hcore (C l)
    change Occupied κ (C l) ↔ tailMin κ k hcore (runner' l) ≤ C l at hMin
    apply le_antisymm
    · exact hMin.mp ((hOn _ rfl).mpr le_rfl)
    · have hR := tailMin_runner κ hcore (runner' l)
      have hocc : Occupied κ (tailMin κ k hcore (runner' l)) := by
        rw [occupied_iff_tailMin κ k hcore, hR]
      exact (hOn _ hR).mp hocc
  have hsort : C = sortedTail κ k hcore := by
    have hc : (Finset.univ.image (tailMin κ k hcore)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (tailMin_injective κ k hcore)]
      simp
    apply Finset.orderEmbOfFin_unique hc
    · intro l
      exact Finset.mem_image.mpr ⟨runner' l, Finset.mem_univ _, htail l⟩
    · intro a b hab
      exact sub_lt_sub_right (strictB hab) _
  let e' := rankedRunner κ k hcore
  have hRunner (l : Fin (k + 1)) : e' l = runner' l := by
    change runner k (sortedTail κ k hcore l) = runner k (C l)
    rw [← hsort]
  have hArc (i : Fin k) : residueArcCount e' i = residueArcCount e i := by
    have hdiffMod (l a : Fin (k + 1)) :
        (((e' l).val : ℤ) - (e' a).val) % N = (((e l).val : ℤ) - (e a).val) % N := by
      rw [hRunner l, hRunner a, runner_val, runner_val, ← Int.sub_emod]
      change ((B l.val - shift) - (B a.val - shift)) % N = _
      rw [show (B l.val - (shift : ℤ)) - (B a.val - shift) = B l.val - B a.val by omega,
        Int.sub_emod, residueB _ l.isLt, residueB _ a.isLt, hr _ l.isLt, hr _ a.isLt]
    unfold residueArcCount
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (_ ∧ 0 < (((e' l).val : ℤ) - (e' i.castSucc).val) % N ∧ _) ↔ _
    rw [hdiffMod l i.castSucc, hdiffMod i.succ i.castSucc]
  refine ⟨κ, hcore, ?_⟩
  let multiplicity : Multiplicities k := fun i => (boundedRows k κ).count (i.val + 1)
  have hrows := boundedRows_eq_rows_of_counts κ hcore multiplicity (fun _ => rfl)
  have heq : multiplicity = liftReduced m := by
    funext i
    have h := (rowMultiplicity_eq_periods_add_arc κ hcore multiplicity hrows i).1
    have hgap : (sortedTail κ k hcore i.succ - sortedTail κ k hcore i.castSucc).toNat <
        k + 1 := by
      rw [← hsort]
      change ((B (i.val + 1) - (shift : ℤ)) - (B i.val - shift)).toNat < k + 1
      rw [step]
      have hh := dlt i.val i.isLt
      have hh' := dpos i.val
      omega
    rw [Nat.div_eq_of_lt hgap, mul_zero, zero_add, hArc] at h
    exact h.trans (residueWord_count_of_rotation e m (by rw [hw]) i).symm
  rwa [heq] at hrows

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
