/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/PieriRows
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Matching the surviving Pieri rows to raw weak-cover targets. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.CoverColumns

/-! Matching the surviving Pieri rows to raw weak-cover targets. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

private def activeRow (κ : YoungDiagram) (k : ℕ) (A : List ℕ) (a : Fin A.length) : Prop :=
  ¬ Occupied κ (abacusHole κ (raisingBoundary k A a + 1) + 1)

private theorem activeRow_eq (κ : YoungDiagram) (A : List ℕ) (a : Fin A.length)
    (hw : A.get a ≤ k) (hget : A.get a = shortHookCount κ k a.val) :
    activeRow κ k A a ↔
      ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1) := by
  have h : raisingBoundary k A a + 1 = a.val + k + 1 - shortHookCount κ k a.val := by
    unfold raisingBoundary
    omega
  rw [activeRow, h]

private theorem activeRow_of_not_occupied (κ : YoungDiagram) (core : IsCore k κ)
    (A : List ℕ) (a : Fin A.length) (hw : A.get a ≤ k)
    (hget : A.get a = shortHookCount κ k a.val)
    (ha : ¬ Occupied κ (abacusHole κ a.val + 1)) :
    activeRow κ k A a := by
  rw [activeRow_eq κ A a hw hget, abacusHole_downRow κ k core]
  intro h
  apply ha
  have he := (isCore_iff_abacus_closed κ k).mp core _ h
  convert he using 1
  ring

private theorem adjacentRowSuffix_of_active (κ : YoungDiagram) (core : IsCore k κ)
    {A : List ℕ} (hsize : A.length = κ.colLen 0)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) (a b : Fin A.length)
    (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hlive : activeRow κ k A b) :
    AdjacentRowSuffix k A a b := by
  classical
  generalize hd : A.length - b.val = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases h : A.length ≤ raisingBoundary k A b
    · exact .terminal a b hab heq h
    · have hl : raisingBoundary k A b + 1 < A.length := by
        by_contra! hle
        have he : raisingBoundary k A b + 1 = κ.colLen 0 := by omega
        exact hlive ((occupied_after_hole_of_ge_height κ he.ge).mpr he)
      let c : Fin A.length := ⟨raisingBoundary k A b, by omega⟩
      let d : Fin A.length := ⟨raisingBoundary k A b + 1, hl⟩
      have hn : ¬ Occupied κ (abacusHole κ d.val + 1) := hlive
      have hdl := activeRow_of_not_occupied κ core A d (hw d).le (hget d) hn
      have hd' := (activeRow_eq κ A d (hw d).le (hget d)).mp hdl
      have he : A.get c = A.get d := by
        rw [hget c, hget d]
        exact (shortHookCount_prev_eq_iff κ core (j := d.val) (by dsimp [d]; omega) hd').mpr hn
      have hlt : A.length - d.val < n := by
        have hb := b.isLt
        have := hw b
        change A.length - (raisingBoundary k A b + 1) < n
        unfold raisingBoundary
        omega
      exact .step a b c d hab heq rfl (ih _ hlt c d rfl he hdl rfl)

noncomputable def weakRows (κ : YoungDiagram) (k : ℕ) (A : List ℕ) :
    Finset (Fin A.length) :=
  open Classical in
  Finset.univ.filter fun a => activeRow κ k A a ∧ Occupied κ (abacusHole κ a.val + 1)

private theorem incomingRows_eq_filter_boundary (k : ℕ) {A : List ℕ}
    (hw : ∀ a : Fin A.length, A.get a < k) :
    incomingRows k A 0 = Finset.univ.filter fun a => A.length ≤ raisingBoundary k A a := by
  classical
  ext a
  simp only [incomingRows, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold crossThreshold raisingBoundary
  have := hw a
  constructor <;> intro h <;> omega

theorem sum_incrementedRows_eq_sum_weakRows {R : Type*} [CommRing R]
    (f : ℤ → R) (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE)
    (hsize : A.length = κ.colLen 0)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) :
    let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)
    ∑ a ∈ incomingRows k A 0, Y a = ∑ a ∈ weakRows κ k A, Y a := by
  classical
  let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)
  let Active := Finset.univ.filter (activeRow κ k A)
  let Start := incomingRows k A 0
  let W := weakRows κ k A
  let Bad := Active \ W
  let Nonstart := Active \ Start
  change ∑ a ∈ Start, Y a = ∑ a ∈ W, Y a
  -- A predecessor is detected by its boundary at the row immediately above the defect.
  let hasPred (b : Fin A.length) := ∃ a : Fin A.length,
    a.val < b.val - 1 ∧ raisingBoundary k A a + 1 = b.val
  let Parents := Bad.filter hasPred
  have hIncoming (a : Fin A.length) : a ∈ Start ↔ A.length ≤ raisingBoundary k A a := by
    simp [Start, incomingRows_eq_filter_boundary k hw]
  have hStart : Start ⊆ Active := by
    intro a ha
    have h := (hIncoming a).mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold activeRow
    rw [occupied_after_hole_of_ge_height κ (by omega)]
    omega
  have hW : W ⊆ Active := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
  have hBad (b : Fin A.length) :
      b ∈ Bad ↔ activeRow κ k A b ∧ ¬ Occupied κ (abacusHole κ b.val + 1) := by
    simp only [Bad, Active, W, weakRows, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hlocal (b : Fin A.length) (hb : b ∈ Bad) :
      let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
      (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1 := by
    obtain ⟨hactive, hnot⟩ := (hBad b).mp hb
    have hpos := (abacusHole_prev_of_not_occupied κ hnot).1
    let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hab : b.val = a.val + 1 := by dsimp [a]; omega
    have heq : A.get a = A.get b := by
      rw [hget a, hget b]
      exact (shortHookCount_prev_eq_iff κ core hpos
        ((activeRow_eq κ A b (hw b).le (hget b)).mp hactive)).mpr hnot
    exact evalFiniteRoots_incremented_of_adjacentRowSuffix f hs hw
      (adjacentRowSuffix_of_active κ core hsize hget hw a b hab heq hactive)
  have hpair (b : Fin A.length) (hb : b ∈ Bad) (p : Fin A.length) :
      let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
      (p, a) ∈ boundaryInto k A a ↔ p.val < b.val - 1 ∧ raisingBoundary k A p + 1 = b.val := by
    have hpos := (abacusHole_prev_of_not_occupied κ ((hBad b).mp hb).2).1
    simp only [boundaryInto, raisingPairs, raisingBoundary, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def]
    have := hw p
    omega
  have hBadSum : ∑ b ∈ Bad, Y b = ∑ b ∈ Parents, Y b := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hnp
    apply (hlocal b hb).1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ht := (Finset.mem_filter.mp hp).2.1
    exact hnp (Finset.mem_filter.mpr ⟨hb, p.1, (hpair b hb p.1).mp (ht ▸ hp)⟩)
  have hnext (p : Fin A.length) (hp : p ∈ Nonstart) :
      raisingBoundary k A p + 1 < A.length := by
    have hlt : raisingBoundary k A p < A.length :=
      Nat.lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2 ((hIncoming p).mpr h))
    by_contra! h
    have he : raisingBoundary k A p + 1 = κ.colLen 0 := by omega
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      ((occupied_after_hole_of_ge_height κ he.ge).mpr he)
  let next (p : Fin A.length) (hp : p ∈ Nonstart) : Fin A.length :=
    ⟨raisingBoundary k A p + 1, hnext p hp⟩
  have hI (p : Fin A.length) (hp : p ∈ Nonstart) : next p hp ∈ Parents := by
    have hnot : ¬ Occupied κ (abacusHole κ (next p hp).val + 1) :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : p.val < (next p hp).val - 1 := by
      have := hw p
      change p.val < raisingBoundary k A p + 1 - 1
      unfold raisingBoundary
      omega
    apply Finset.mem_filter.mpr
    exact ⟨(hBad _).mpr ⟨activeRow_of_not_occupied κ core A _ (hw _).le (hget _) hnot, hnot⟩,
      p, hlt, rfl⟩
  have hSum : ∑ p ∈ Nonstart, Y p = ∑ b ∈ Parents, Y b := by
    refine Finset.sum_bij next hI ?_ ?_ ?_
    · intro p hp q hq he
      apply (crossThreshold_strictMono k hs).injective
      have he' := congrArg Fin.val he
      have hp' := hw p
      have hq' := hw q
      change raisingBoundary k A p + 1 = raisingBoundary k A q + 1 at he'
      unfold crossThreshold raisingBoundary at *
      omega
    · intro b hb
      obtain ⟨hbad, p, hp, he⟩ := Finset.mem_filter.mp hb
      have hmem : p ∈ Nonstart := by
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold activeRow
          rw [he]
          exact ((hBad b).mp hbad).2
        · intro h
          have hh := (hIncoming p).mp h
          have := b.isLt
          omega
      exact ⟨p, hmem, Fin.ext he⟩
    · intro p hp
      obtain ⟨hb, _⟩ := Finset.mem_filter.mp (hI p hp)
      have hlt : p.val < (next p hp).val - 1 := by
        have := hw p
        change p.val < raisingBoundary k A p + 1 - 1
        unfold raisingBoundary
        omega
      exact ((hlocal _ hb).2 _ ((hpair _ hb p).mpr ⟨hlt, rfl⟩)).symm
  have h₁ := Finset.sum_sdiff hStart (f := Y)
  have h₂ := Finset.sum_sdiff hW (f := Y)
  change (∑ a ∈ Nonstart, Y a) + ∑ a ∈ Start, Y a = ∑ a ∈ Active, Y a at h₁
  change (∑ a ∈ Bad, Y a) + ∑ a ∈ W, Y a = ∑ a ∈ Active, Y a at h₂
  rw [hSum] at h₁
  rw [hBadSum] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

noncomputable def weakCoverTargets (m : Multiplicities k) : Finset (Multiplicities k) :=
  (weakCoverColumns m).map ⟨rawColumnTarget m, rawColumnTarget_injective m⟩

private theorem mem_weakCoverTargets (hk : 0 < k) (m n : Multiplicities k) :
    n ∈ weakCoverTargets m ↔ WeakCover m n := by
  classical
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
    exact (Finset.mem_filter.mp hi).2.2
  · intro h
    obtain ⟨κ, τ, hκ, hτ, hm, hn, hlt, r, hr⟩ := h
    obtain ⟨i, hi, hirows, _⟩ := sameResidue_rawColumnTarget κ τ hk hκ hτ hlt r hr hm
    have heq := rows_injective (hirows.symm.trans hn)
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,
      heq.symm ▸ (show WeakCover m n from ⟨κ, τ, hκ, hτ, hm, hn, hlt, r, hr⟩)⟩, heq⟩

/-- The one-box identity reduces to straightening the appended row and
the terms with one selected incoming edge, at fixed row indices. -/
theorem sourcePolynomial_oneBoxPieri_iff_signedSum
    (σ : Type*) [Fintype σ] [DecidableEq σ] (m : Multiplicities k) :
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
        ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n ↔
      raisingPolynomialRows σ k (rows m ++ [1]) +
          (∑ a ∈ incomingRows k (rows m) 0,
            evalFiniteRoots (completeAt σ) (incrementedRowRoots k (rows m) a)
              (integerRows (rows m) + Pi.single a 1)) =
        ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n := by
  rw [show sourcePolynomial σ m = raisingPolynomialRows σ k (rows m) from rfl,
    raisingPolynomialRows_append_one_eq_incrementedRowRoots]

theorem rows_mem_pos_le {m : Multiplicities k} {p : ℕ} (hp : p ∈ rows m) :
    0 < p ∧ p ≤ k := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  rw [List.eq_of_mem_replicate hi]
  exact ⟨by omega, i.isLt⟩

theorem rows_liftReduced_get_lt (r : Reduced k) (a : Fin (rows (liftReduced r)).length) :
    (rows (liftReduced r)).get a < k := by
  have ha := List.get_mem (rows (liftReduced r)) a
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  have hp := (List.mem_replicate.mp hi).1
  have hw := (r i).isLt
  rw [List.eq_of_mem_replicate hi]
  change (r i).val ≠ 0 at hp
  omega

theorem rows_rawColumnTarget_zero (hk : 0 < k) (m : Multiplicities k) :
    rows (rawColumnTarget m ⟨0, hk⟩) = rows m ++ [1] := by
  classical
  apply List.Perm.eq_of_sortedGE (rows_sortedGE _)
  · apply List.Pairwise.sortedGE
    refine List.pairwise_append.mpr ⟨(rows_sortedGE m).pairwise, by simp, ?_⟩
    intro a ha b hb
    have hp := (rows_mem_pos_le ha).1
    obtain rfl : b = 1 := List.mem_singleton.mp hb
    omega
  · apply List.perm_iff_count.mpr
    intro p
    by_cases hp : 0 < p ∧ p ≤ k
    · let j : Fin k := ⟨p - 1, by omega⟩
      have hj : j.val + 1 = p := by dsimp [j]; omega
      rw [List.count_append, ← hj, count_rows, count_rows]
      by_cases h : j = (⟨0, hk⟩ : Fin k)
      · rw [h]
        simp [rawColumnTarget]
      · have hv : j.val ≠ 0 := fun e => h (Fin.ext e)
        have h1 : 1 ≠ j.val + 1 := by omega
        have hz : ([1] : List ℕ).count (j.val + 1) = 0 :=
          List.count_eq_zero.mpr (fun hm => h1 (List.mem_singleton.mp hm).symm)
        simp [rawColumnTarget, h, hz]
    · have h₁ : p ∉ rows m := fun h => hp (rows_mem_pos_le h)
      have h₂ : p ∉ rows (rawColumnTarget m ⟨0, hk⟩) := fun h => hp (rows_mem_pos_le h)
      have h₃ : p ∉ ([1] : List ℕ) := by
        intro h
        obtain rfl : p = 1 := List.mem_singleton.mp h
        exact hp ⟨by decide, hk⟩
      rw [List.count_append, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂,
        List.count_eq_zero.mpr h₃]

theorem rows_rawColumnTarget_set {m : Multiplicities k} (i : Fin k)
    (a : Fin (rows m).length) (hi : (rows m).get a = i.val)
    (hfirst : ∀ b : Fin (rows m).length, b < a → i.val < (rows m).get b) :
    rows (rawColumnTarget m i) = (rows m).set a.val (i.val + 1) := by
  classical
  let A := rows m
  let B := A.set a.val (i.val + 1)
  have hsize : B.length = A.length := List.length_set
  have hget (j : Fin B.length) : B.get j =
      if j.val = a.val then i.val + 1 else A.get (Fin.cast hsize j) := by
    change (A.set a.val (i.val + 1))[j.val] = _
    rw [List.getElem_set]
    by_cases h : j.val = a.val <;> simp only [h, eq_comm (a := a.val),
      ite_true, ite_false, List.get_eq_getElem, Fin.val_cast]
  apply List.Perm.eq_of_sortedGE (rows_sortedGE _)
  · apply List.Pairwise.sortedGE
    apply List.pairwise_iff_get.mpr
    intro x y hxy
    rw [hget x, hget y]
    have hxy' : x.val < y.val := hxy
    split_ifs with hx hy hy
    · omega
    · let z := Fin.cast hsize y
      have hz : a < z := by change a.val < y.val; omega
      have hle := (rows_sortedGE m).pairwise.rel_get_of_lt hz
      change A.get z ≤ A.get a at hle
      have h : A.get a = i.val := hi
      rw [h] at hle
      exact hle.trans (Nat.le_succ _)
    · have hx' : Fin.cast hsize x < a := by change x.val < a.val; omega
      exact Nat.succ_le_of_lt (hfirst _ hx')
    · exact (rows_sortedGE m).pairwise.rel_get_of_lt (show Fin.cast hsize x < Fin.cast hsize y from hxy)
  · apply List.perm_iff_count.mpr
    intro p
    change (rows (rawColumnTarget m i)).count p = B.count p
    have hupd : B.count p = A.count p - (if i.val = p then 1 else 0) +
        (if i.val + 1 = p then 1 else 0) := by
      have h := List.count_set (a := i.val + 1) (b := p) a.isLt
      change B.count p = A.count p - (if A.get a == p then 1 else 0) +
        (if i.val + 1 == p then 1 else 0) at h
      have hA : A.get a = i.val := hi
      simpa only [hA, beq_iff_eq] using h
    rw [hupd]
    by_cases hp : 0 < p ∧ p ≤ k
    · let j : Fin k := ⟨p - 1, by omega⟩
      have hj : j.val + 1 = p := by dsimp [j]; omega
      change (rows (rawColumnTarget m i)).count p =
        (rows m).count p - (if i.val = p then 1 else 0) + (if i.val + 1 = p then 1 else 0)
      rw [← hj, count_rows, count_rows]
      by_cases he : j = i
      · rw [he]
        simp [rawColumnTarget]
      · have hv : i.val + 1 ≠ j.val + 1 := by
          intro h
          exact he (Fin.ext (by omega))
        rw [rawColumnTarget, ite_eq_right he, ite_eq_right hv, Nat.add_zero]
        by_cases hh : j.val + 1 = i.val
        · rw [ite_eq_left hh, ite_eq_left hh.symm, Nat.add_zero]
        · rw [ite_eq_right hh, ite_eq_right (Ne.symm hh), Nat.sub_zero, Nat.add_zero]
    · have h₁ : p ∉ rows m := fun h => hp (rows_mem_pos_le h)
      have h₂ : p ∉ rows (rawColumnTarget m i) := fun h => hp (rows_mem_pos_le h)
      have h₃ : i.val ≠ p := fun he => h₁ (he ▸ hi ▸ List.get_mem (rows m) a)
      have h₄ : i.val + 1 ≠ p := fun he => hp ⟨by omega, by have := i.isLt; omega⟩
      change (rows (rawColumnTarget m i)).count p = (rows m).count p - _ + _
      simp [h₃, h₄, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]

theorem raisingPolynomialRows_set_increase
    (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) (A : List ℕ) (a : Fin A.length) :
    raisingPolynomialRows σ k (A.set a.val (A.get a + 1)) =
      evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
        (integerRows A + Pi.single a 1) := by
  classical
  let B := A.set a.val (A.get a + 1)
  let d : Fin A.length ≃ Fin B.length := finCongr List.length_set.symm
  let F : (Fin B.length → ℤ) →+ (Fin A.length → ℤ) :=
    { toFun := fun e => e ∘ d
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let base := integerRows A + Pi.single a 1
  let g : (Fin A.length → ℤ) → MvPolynomial σ ℚ :=
    fun e => ∏ u, completeAt σ ((base + e) u)
  have hget (u : Fin A.length) : B.get (d u) = A.get u + if u = a then 1 else 0 := by
    change (A.set a.val (A.get a + 1))[u.val] = A.get u + if u = a then 1 else 0
    rw [List.getElem_set]
    by_cases h : u = a
    · subst u
      simp
    · have he : a.val ≠ u.val := fun e => h (Fin.ext e.symm)
      simp [he, h]
  have hb (u : Fin A.length) : F (Pi.single (d u) 1) = Pi.single u 1 := by
    funext v
    change (Pi.single (d u) 1 : Fin B.length → ℤ) (d v) = (Pi.single u 1 : Fin A.length → ℤ) v
    simp only [Pi.single_apply, d.injective.eq_iff]
  have hg (e : Fin B.length → ℤ) :
      g (F e) = ∏ u : Fin B.length, completeAt σ ((B.get u : ℤ) + e u) := by
    rw [← d.prod_comp]
    refine Finset.prod_congr rfl fun u _ => ?_
    have he : (B.get (d u) : ℤ) = base u := by
      rw [hget, Nat.cast_add]
      simp only [base, integerRows, Pi.add_apply, Pi.single_apply]
      by_cases h : u = a <;> simp [h]
    change completeAt σ (base u + e (d u)) = _
    rw [he]
  have he := raisingPolynomialRows_eq_exteriorEval σ k B d F
    (fun u => Pi.single u 1) g hb hg
  change raisingPolynomialRows σ k B = _
  rw [he]
  unfold evalFiniteRoots finiteRootProduct Omega.RaisingOperatorDeterminant.rootFactors
      incrementedRowRoots raisingPairs
  congr 1
  rw [Finset.filter_filter, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  have hmem : rowEdge k B (d u) (d v) ↔
      (u < v ∧ v.val + A.get u ≤ u.val + k) ∧
        (u ≠ a ∨ v.val + A.get u < u.val + k) := by
    unfold rowEdge
    rw [hget]
    change (u < v ∧ v.val + (A.get u + if u = a then 1 else 0) ≤ u.val + k) ↔ _
    by_cases h : u = a
    · simp [h]
      omega
    · simp [h]
  by_cases h : rowEdge k B (d u) (d v)
  · rw [ite_eq_left h, ite_eq_left ((hmem.mp h) : _)]
    rfl
  · rw [ite_eq_right h, ite_eq_right ((hmem.not.mp h) : _)]

private theorem sourceCoefficient_empty :
    sourceCoefficient (fun _ : Fin k => 0) = 1 := by
  have hrows : rows (fun _ : Fin k => 0) = [] := by
    simp [rows, List.flatMap_eq_nil_iff]
  unfold sourceCoefficient
  rw [hrows]
  dsimp only
  have h : raisingPairs k [] = ∅ := by
    ext ⟨a, _⟩
    exact Fin.elim0 a
  rw [h]
  simp

private theorem pieri_fails_zero (m : Multiplicities 0) :
    (∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i)) ≠ sourceCoefficient m := by
  have hm : m = fun _ => 0 := by
    funext i
    exact Fin.elim0 i
  rw [hm, sourceCoefficient_empty]
  rw [Finset.eq_empty_of_isEmpty (weakCoverColumns _)]
  simp

open Omega.SquarefreeValues in
theorem pieri_of_polynomial {k : ℕ} (_hk : 0 < k) (m : Multiplicities k)
    (h : let σ := Fin (degree m + 1)
         MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
           ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n) :
    ∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i) =
      sourceCoefficient m := by
  classical
  let n := degree m + 1
  let S : Finset (Fin n) := Finset.univ
  have hS : S.card = 1 + degree m := by simp [S, n, Nat.add_comm]
  have left := ((hasValue_hsymm (σ := Fin n) 1).mul (sourcePolynomial_hasValue (Fin n) m)) S
  change MvPolynomial.hsymm (Fin n) ℚ 1 * sourcePolynomial (Fin n) m = _ at h
  rw [weakCoverTargets, Finset.sum_map] at h
  change _ = ∑ i ∈ weakCoverColumns m, sourcePolynomial (Fin n) (rawColumnTarget m i) at h
  rw [h, MvPolynomial.coeff_sum, ite_eq_left hS] at left
  have hcoef (i : Fin k) (hi : i ∈ weakCoverColumns m) :
      (sourcePolynomial (Fin n) (rawColumnTarget m i)).coeff (squarefree S) =
        (n.factorial : ℚ) * sourceCoefficient (rawColumnTarget m i) := by
    have ha := (Finset.mem_filter.mp hi).2.1
    have hv := sourcePolynomial_hasValue (Fin n) (rawColumnTarget m i) S
    rw [degree_rawColumnTarget m i ha, show S.card = n from by simp [S], ite_eq_left rfl] at hv
    exact hv
  rw [Finset.sum_congr rfl hcoef, ← Finset.mul_sum] at left
  rw [Nat.add_comm 1 (degree m)] at left
  norm_num at left
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) left


theorem mem_weakRows_iff (κ : YoungDiagram) (A : List ℕ)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) (a : Fin A.length) :
    a ∈ weakRows κ k A ↔
      Occupied κ (abacusHole κ a.val + 1) ∧
        ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1) := by
  classical
  simp only [weakRows, Finset.mem_filter, Finset.mem_univ, true_and,
    activeRow_eq κ A a (hw a).le (hget a), and_comm]

theorem first_of_mem_weakRows (κ : YoungDiagram) (core : IsCore k κ)
    {A : List ℕ} (hs : A.SortedGE)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) {a : Fin A.length}
    (ha : a ∈ weakRows κ k A) (b : Fin A.length) (hb : b < a) :
    A.get a < A.get b := by
  have hb' : b.val < a.val := hb
  let p : Fin A.length := ⟨a.val - 1, by have := a.isLt; omega⟩
  have hbefore : b ≤ p := by change b.val ≤ a.val - 1; omega
  obtain ⟨hocc, hnext⟩ := (mem_weakRows_iff κ A hget hw a).mp ha
  have hneq : A.get p ≠ A.get a := by
    intro he
    rw [hget p, hget a] at he
    exact (shortHookCount_prev_eq_iff κ core (by omega) hnext).mp he hocc
  have hpa : p < a := by change a.val - 1 < a.val; omega
  exact (lt_of_le_of_ne (hs.pairwise.rel_get_of_lt hpa) hneq.symm).trans_le
    (hs.antitone_get hbefore)

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
