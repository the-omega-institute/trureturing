/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/CoverColumns
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The paper transition ratio and core geometry of legal columns. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.RectangleProduct

/-! The paper transition ratio and core geometry of legal columns. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

private theorem rawProbability_eq_paperRatio (m : Multiplicities k) (i : Fin k)
    (hi : i ∈ weakCoverColumns m) :
    let n := rawColumnTarget m i
    sourceCoefficient n / sourceCoefficient m =
      (sourceCoefficient n * ((degree n).factorial : ℚ)) /
        (((degree m + 1 : ℕ) : ℚ) * (sourceCoefficient m * ((degree m).factorial : ℚ))) := by
  classical
  dsimp only
  have ha := (Finset.mem_filter.mp hi).2.1
  rw [degree_rawColumnTarget m i ha, Nat.factorial_succ, Nat.cast_mul]
  have hf : ((degree m).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (degree m)
  have hd : ((degree m + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (degree m)
  have heq :
      ((degree m + 1 : ℕ) : ℚ) * (sourceCoefficient m * ((degree m).factorial : ℚ)) =
        sourceCoefficient m * (((degree m + 1 : ℕ) : ℚ) * ((degree m).factorial : ℚ)) := by
    ac_rfl
  rw [heq, mul_div_mul_right _ _ (mul_ne_zero hd hf)]

noncomputable def projectedColumns (m μ : Reduced k) : Finset (Fin k) := by
  classical
  exact (weakCoverColumns (liftReduced m)).filter fun i =>
    reduce (rawColumnTarget (liftReduced m) i) = μ

/-- Successive residues in the native abacus give successive entries of the
residue word, including the wrap from the last runner to the first. -/
theorem residueWord_formPerm_apply (e : Equiv.Perm (Fin (k + 1)))
    (l : Fin (k + 1)) :
    (residueWord e).formPerm l = e.symm (runner k ((e l).val + 1)) := by
  let w := residueWord e
  have hw : w.length = k + 1 := by simp [w, residueWord]
  have hi : (e l).val < w.length := by rw [hw]; exact (e l).isLt
  have hget (i : ℕ) (hlt : i < w.length) :
      w[i]'hlt = e.symm ⟨i, hw ▸ hlt⟩ := by
    simp [w, residueWord]
  have hl : w[(e l).val]'hi = l := (hget _ hi).trans (e.symm_apply_apply l)
  change w.formPerm l = _
  calc
    w.formPerm l = w.formPerm (w[(e l).val]'hi) := congrArg w.formPerm hl.symm
    _ = e.symm (runner k ((e l).val + 1)) := by
      rw [List.formPerm_apply_getElem w (residueWord_nodup e), hget]
      apply congrArg e.symm
      apply Fin.ext
      apply Int.ofNat_inj.mp
      change (((((e l).val + 1) % w.length) : ℕ) : ℤ) =
        ((runner k ((e l).val + 1)).val : ℤ)
      rw [hw, runner_val, Int.natCast_mod, Int.natCast_add, Int.natCast_one]
      rfl

theorem residueWord_exchange (e : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)) :
    (residueWord (e.trans (Equiv.swap (e a) (e b)))).formPerm =
      exchange (residueWord e).formPerm a b := by
  classical
  have hswap (l : Fin (k + 1)) :
      Equiv.swap (e a) (e b) (e l) = e (Equiv.swap a b l) := by
    by_cases ha : l = a
    · subst l
      simp
    · by_cases hb : l = b
      · subst l
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb),
          Equiv.swap_apply_of_ne_of_ne ha hb]
  apply Equiv.ext
  intro l
  rw [residueWord_formPerm_apply]
  simp only [exchange, Equiv.permCongr_apply, Equiv.symm_swap]
  rw [residueWord_formPerm_apply]
  have he : e.trans (Equiv.swap (e a) (e b)) = (Equiv.swap a b).trans e :=
    Equiv.ext hswap
  simp only [he, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap]

theorem residueWord_predecessor (e : Equiv.Perm (Fin (k + 1)))
    {a b : Fin (k + 1)} (h : e b = runner k (((e a).val : ℤ) - 1)) :
    (residueWord e).formPerm b = a := by
  rw [residueWord_formPerm_apply, e.symm_apply_eq, h]
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [runner_val, runner_val, Int.emod_add_emod,
    show ((e a).val : ℤ) - 1 + 1 = (e a).val by omega]
  exact Int.emod_eq_of_lt (by omega) (by have := (e a).isLt; omega)

theorem rows_injective : Function.Injective (@rows k) := by
  intro m n h
  funext i
  rw [← count_rows m i, ← count_rows n i, h]

theorem rawColumnTarget_injective (m : Multiplicities k) :
    Function.Injective (rawColumnTarget m) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have he := congrFun h j
    have hnot : j.val + 1 ≠ i.val := by
      have := Fin.lt_def.mp hlt
      omega
    simp [rawColumnTarget, Ne.symm hne, hnot] at he
  · have he := congrFun h i
    have hnot : i.val + 1 ≠ j.val := by
      have := Fin.lt_def.mp hlt
      omega
    simp [rawColumnTarget, hne, hnot] at he

private theorem weakCoverColumns_iff_tailMin_lt (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) :
    let r := rankedRunner κ k core i.castSucc
    i ∈ weakCoverColumns m ↔
      tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1)) := by
  classical
  let e := rankedRunner κ k core
  change i ∈ weakCoverColumns m ↔
    tailMin κ k core (e i.castSucc) < tailMin κ k core (runner k (((e i.castSucc).val : ℤ) - 1))
  constructor
  · intro hi
    obtain ⟨κ', τ, hκ', core', hm', hτ, hlt, r, hr⟩ := (Finset.mem_filter.mp hi).2.2
    have hκ : κ' = κ := core_eq_of_boundedRows_eq κ' κ hk hκ' core (hm'.trans hm.symm)
    subst κ'
    obtain ⟨c, _, hc, _, j, hj, hresj, _⟩ :=
      sameResidue_rawColumnTarget κ τ hk core core' hlt r hr hm
    have he := rawColumnTarget_injective m (rows_injective (hc.symm.trans hτ))
    subst c
    rw [← hresj, rankedRunner_spec, rankedRunner_spec]
    exact (sortedTail κ k core).strictMono hj
  · intro h
    obtain ⟨τ, core', hlt, hr⟩ := exists_sameResidue_core_packet κ hk core (e i.castSucc) h
    obtain ⟨c, hc, hτ, hres, _⟩ :=
      sameResidue_rawColumnTarget κ τ hk core core' hlt ((e i.castSucc).val : ℤ) hr hm
    have he : c.castSucc = i.castSucc := e.injective (Fin.ext (by exact_mod_cast hres))
    have hci : c = i := Fin.ext (congrArg (fun a : Fin (k + 1) => a.val) he)
    subst c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc,
      ⟨κ, τ, core, core', hm, hτ, hlt, _, hr⟩⟩

private theorem runner_sub_period (k : ℕ) (x : ℤ) :
    runner k (x - (k + 1 : ℤ)) = runner k x := by
  apply runner_eq_iff.mpr
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show x - (k + 1 : ℤ) - x = -(k + 1 : ℤ) by ring]
  exact Int.neg_emod_self _

private theorem tailMin_eq_iff_first_occupied (κ : YoungDiagram) (core : IsCore k κ) (x : ℤ) :
    tailMin κ k core (runner k x) = x ↔
      Occupied κ x ∧ ¬ Occupied κ (x - (k + 1 : ℤ)) := by
  rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin κ k core, runner_sub_period]
  let T := tailMin κ k core (runner k x)
  change T = x ↔ T ≤ x ∧ ¬ T ≤ x - (k + 1 : ℤ)
  have hmod : T % (k + 1 : ℤ) = x % (k + 1 : ℤ) := by
    exact (tailMin_spec κ k core (runner k x)).1.trans (runner_val k x)
  have hmul : (x - T) % (k + 1 : ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod.symm
  constructor
  · intro h
    omega
  · rintro ⟨hle, hnot⟩
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmul
    omega

private theorem shortHookCount_at_tailMin (κ : YoungDiagram) (core : IsCore k κ)
    (i : Fin (k + 1)) (j : ℕ) (hj : abacusHole κ j + 1 = sortedTail κ k core i) :
    shortHookCount κ k j = i.val := by
  have hnot (l : Fin (k + 1)) : sortedTail κ k core l ≠ abacusHole κ j := by
    rw [← rankedRunner_spec]
    intro h
    apply (abacus_not_occupied_iff κ _).mpr ⟨j, rfl⟩
    exact h ▸ (tailMin_spec κ k core _).2 _ (tailMin_spec κ k core _).1 |>.mpr le_rfl
  have hcut (l : Fin (k + 1)) : l.val < shortHookCount κ k j ↔ l.val < i.val := by
    rw [boundedRow_rank_threshold κ k core]
    change sortedTail κ k core l < abacusHole κ j ↔ l < i
    rw [← (sortedTail κ k core).lt_iff_lt, ← hj]
    have hn := hnot l
    omega
  have hle : shortHookCount κ k j ≤ k := by
    classical
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
  apply le_antisymm
  · by_contra! h
    exact (Nat.lt_irrefl i.val) ((hcut i).mp h)
  · by_contra! h
    let l : Fin (k + 1) := ⟨shortHookCount κ k j, by omega⟩
    exact (Nat.lt_irrefl _) ((hcut l).mpr h)

/-- Weak columns are indexed by the first occupied positions immediately after
a vacancy. The column index is the number of short hooks in that vacancy's row. -/
theorem weakCoverColumns_iff_first_occupied_row (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) :
    i ∈ weakCoverColumns m ↔
      ∃ j : ℕ, shortHookCount κ k j = i.val ∧
        Occupied κ (abacusHole κ j + 1) ∧
        ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1) := by
  rw [show _ ↔ _ from weakCoverColumns_iff_tailMin_lt hk κ core hm i]
  let r := rankedRunner κ k core i.castSucc
  let s := runner k ((r.val : ℤ) - 1)
  let T := tailMin κ k core r
  change T < tailMin κ k core s ↔ _
  have hr : runner k T = r := tailMin_runner κ core r
  have hs : runner k (T - 1) = s := (runner_pred_iff r T).mpr hr
  constructor
  · intro hlt
    have hnot : ¬ Occupied κ (T - 1) := by
      rw [occupied_iff_tailMin κ k core, hs]
      omega
    obtain ⟨j, hj⟩ := (abacus_not_occupied_iff κ _).mp hnot
    have he : abacusHole κ j + 1 = T := by omega
    refine ⟨j, shortHookCount_at_tailMin κ core i.castSucc j (he.trans (rankedRunner_spec κ k core _)), ?_⟩
    rw [abacusHole_downRow κ k core j,
      show abacusHole κ j - (k + 1 : ℤ) + 1 = abacusHole κ j + 1 - (k + 1 : ℤ) by ring,
      ← tailMin_eq_iff_first_occupied κ core, he, hr]
  · rintro ⟨j, hlen, hocc, hnext⟩
    let x := abacusHole κ j + 1
    let q := runner k x
    have hx : tailMin κ k core q = x := by
      apply (tailMin_eq_iff_first_occupied κ core x).mpr
      rw [abacusHole_downRow κ k core j,
        show abacusHole κ j - (k + 1 : ℤ) + 1 = x - (k + 1 : ℤ) by dsimp [x]; ring] at hnext
      exact ⟨hocc, hnext⟩
    have hq : (rankedRunner κ k core).symm q = i.castSucc := by
      let a := (rankedRunner κ k core).symm q
      have ha : sortedTail κ k core a = x := by
        rw [← rankedRunner_spec]
        change tailMin κ k core ((rankedRunner κ k core) ((rankedRunner κ k core).symm q)) = x
        rw [Equiv.apply_symm_apply, hx]
      apply Fin.ext
      exact (shortHookCount_at_tailMin κ core a j ha.symm).symm.trans hlen
    have hqr : q = r := (rankedRunner κ k core).symm_apply_eq.mp hq
    have he : x = T := hx.symm.trans (congrArg (tailMin κ k core) hqr)
    have hnot : ¬ Occupied κ (T - 1) := by
      exact (abacus_not_occupied_iff κ _).mpr ⟨j, by dsimp [x] at he; omega⟩
    rw [occupied_iff_tailMin κ k core, hs, not_le] at hnot
    have hne : T ≠ tailMin κ k core s := by
      intro h
      have hb := tailMin_runner κ core s
      rw [← h, hr] at hb
      apply consecutive_residue_ne k hk ((r.val : ℤ) - 1)
      rw [sub_add_cancel]
      apply runner_eq_iff.mp
      rw [runner_of_val]
      exact hb
    omega

theorem occupied_after_hole_of_ge_height (κ : YoungDiagram) {j : ℕ}
    (hj : κ.colLen 0 ≤ j) :
    Occupied κ (abacusHole κ j + 1) ↔ j = κ.colLen 0 := by
  rcases eq_or_lt_of_le hj with h | h
  · subst j
    refine ⟨fun _ => rfl, fun _ => ⟨0, ?_⟩⟩
    rw [abacusHole_of_ge_height κ le_rfl]
    simp [abacusBead]
  · refine iff_of_false ?_ (by omega)
    apply (abacus_not_occupied_iff κ _).mpr
    refine ⟨j - 1, ?_⟩
    rw [abacusHole_of_ge_height κ (by omega), abacusHole_of_ge_height κ hj]
    omega

theorem abacusHole_prev_of_not_occupied (κ : YoungDiagram) {j : ℕ}
    (h : ¬ Occupied κ (abacusHole κ j + 1)) :
    0 < j ∧ abacusHole κ (j - 1) = abacusHole κ j + 1 := by
  obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp h
  have hij : i < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by omega)
  have hi' : i = j - 1 := by
    by_contra! he
    have h₁ := abacusHole_strictAnti κ (show i < j - 1 by omega)
    have h₂ := abacusHole_strictAnti κ (show j - 1 < j by omega)
    omega
  exact ⟨by omega, hi' ▸ hi⟩

/-- When the next same-runner vacancy also has a vacancy immediately after it,
the present vacancy is immediately preceded in row order by an equal short row
exactly when the position after the present vacancy is unoccupied. -/
theorem shortHookCount_prev_eq_iff (κ : YoungDiagram) (core : IsCore k κ)
    {j : ℕ} (hj : 0 < j)
    (hnext : ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)) :
    shortHookCount κ k (j - 1) = shortHookCount κ k j ↔
      ¬ Occupied κ (abacusHole κ j + 1) := by
  constructor
  · intro hlen hocc
    let x := abacusHole κ j + 1
    have hnext' : ¬ Occupied κ (x - (k + 1 : ℤ)) := by
      rw [abacusHole_downRow κ k core j] at hnext
      rw [show x - (k + 1 : ℤ) = abacusHole κ j - (k + 1 : ℤ) + 1 by dsimp [x]; ring]
      exact hnext
    have hx := (tailMin_eq_iff_first_occupied κ core x).mpr ⟨hocc, hnext'⟩
    let r := runner k x
    let i := (rankedRunner κ k core).symm r
    have ht : sortedTail κ k core i = x := by
      rw [← rankedRunner_spec]
      change tailMin κ k core ((rankedRunner κ k core) ((rankedRunner κ k core).symm r)) = x
      rw [Equiv.apply_symm_apply, hx]
    have hlt := abacusHole_strictAnti κ (show j - 1 < j by omega)
    have hne : abacusHole κ (j - 1) ≠ x := fun h =>
      (abacus_not_occupied_iff κ _).mpr ⟨j - 1, h⟩ hocc
    have hrank : i.val < shortHookCount κ k (j - 1) :=
      (boundedRow_rank_threshold κ k core _ i).mpr (by rw [ht]; dsimp [x] at *; omega)
    rw [hlen, boundedRow_rank_threshold κ k core, ht] at hrank
    dsimp [x] at hrank
    omega
  · intro hv
    have hprev := (abacusHole_prev_of_not_occupied κ hv).2
    classical
    rw [shortHookCount_eq_tailRank κ k core, shortHookCount_eq_tailRank κ k core]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev]
    have hn : tailMin κ k core r ≠ abacusHole κ j := by
      intro h
      exact (abacus_not_occupied_iff κ _).mpr ⟨j, h.symm⟩
        ((tailMin_spec κ k core r).2 _ (tailMin_spec κ k core r).1 |>.mpr le_rfl)
    omega

theorem bottom_mem_weakCoverColumns (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) :
    (⟨0, hk⟩ : Fin k) ∈ weakCoverColumns m := by
  apply (weakCoverColumns_iff_first_occupied_row hk κ core hm _).mpr
  let j := κ.colLen 0
  have hj : shortHookCount κ k j = 0 := by
    by_contra! h
    exact (Nat.lt_irrefl _) (shortHookCount_pos_lt_height (Nat.pos_of_ne_zero h))
  refine ⟨j, hj, (occupied_after_hole_of_ge_height κ le_rfl).mpr rfl, ?_⟩
  rw [hj, Nat.sub_zero, occupied_after_hole_of_ge_height κ (by dsimp [j]; omega)]
  dsimp [j]
  omega

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
