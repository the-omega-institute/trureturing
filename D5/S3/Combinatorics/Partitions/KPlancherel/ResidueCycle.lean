/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduced row multiplicities from open residue arcs. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.BoundedRows

/-! Reduced row multiplicities from open residue arcs. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

noncomputable def residueArcCount (e : Equiv.Perm (Fin (k + 1))) (i : Fin k) : ℕ :=
  let distance (l : Fin (k + 1)) : ℤ :=
    (((e l).val : ℤ) - (e i.castSucc).val) % (k + 1 : ℤ)
  (Finset.univ.filter fun l => i.succ < l ∧ 0 < distance l ∧ distance l < distance i.succ).card

/-- The full periods and the open residue arc determine the native bounded-row multiplicity. -/
theorem rowMultiplicity_eq_periods_add_arc (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    let e := rankedRunner κ k core
    let T := sortedTail κ k core
    m i = (k - i.val) * ((T i.succ - T i.castSucc).toNat / (k + 1)) + residueArcCount e i ∧
      m i % (k - i.val) = residueArcCount e i := by
  classical
  let a := i.castSucc
  let b := i.succ
  let T := sortedTail κ k core
  let e := rankedRunner κ k core
  let A := T a
  let B := T b
  let N := k + 1
  let gap := (B - A).toNat
  let offset (l : Fin (k + 1)) := (((e l).val : ℤ) - (e a).val) % (N : ℤ)
  let lab (t : ℕ) := e.symm (runner k (A + t))
  have hAB : A < B := T.strictMono (show a < b by exact Nat.lt_succ_self _)
  have hgap : (gap : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
  have hT (l : Fin (k + 1)) : T l % (N : ℤ) = (e l).val := by
    rw [← rankedRunner_spec κ k core l]
    exact (tailMin_spec κ k core (e l)).1
  have hoff (l : Fin (k + 1)) : offset l = (T l - A) % (N : ℤ) := by
    dsimp only [offset]
    conv_rhs => rw [Int.sub_emod, hT, show A % (N : ℤ) = (e a).val from hT a]
  have hbounds (l : Fin (k + 1)) :
      0 ≤ offset l ∧ offset l < (N : ℤ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hpos (l : Fin (k + 1)) (hl : a < l) : 0 < offset l := by
    have hlne := e.injective.ne hl.ne
    have h1 := (e l).isLt
    have h2 := (e a).isLt
    have hval : (e l).val ≠ (e a).val := fun h => hlne.symm (Fin.ext h)
    apply lt_of_le_of_ne (hbounds l).1
    intro he
    have hmod : ((e l).val : ℤ) % (N : ℤ) = ((e a).val : ℤ) % (N : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hval (by omega)
  have hlast : offset b = (gap % N : ℕ) := by
    rw [hoff, Int.natCast_mod, hgap]
  have hlab (t : ℕ) (l : Fin (k + 1)) : lab t = l ↔ (t % N : ℕ) = offset l := by
    have hv : ((runner k (A + (t : ℤ))).val : ℤ) = (A + (t : ℤ)) % (N : ℤ) :=
      runner_val k _
    change e.symm (runner k (A + ↑t)) = l ↔ _
    rw [Equiv.symm_apply_eq]
    constructor
    · intro h
      rw [h] at hv
      rw [Int.natCast_mod, ← show A + (t : ℤ) - A = t by omega,
        Int.sub_emod, ← hv, hT a]
    · intro h
      apply Fin.ext
      have hv' : (A + (t : ℤ)) % (N : ℤ) = (e l).val := by
        rw [Int.add_emod, hT a, ← Int.natCast_mod, h]
        dsimp only [offset]
        rw [Int.add_emod_emod]
        have he := (e l).isLt
        rw [show ((e a).val : ℤ) + ((e l).val - (e a).val) = (e l).val by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact_mod_cast hv.trans hv'
  have hclass (t : ℕ) (ht : t < gap) :
      ¬ Occupied κ (A + t) ↔ a < lab t := by
    rw [occupied_iff_tailMin κ k core]
    have hrun : e (lab t) = runner k (A + (t : ℤ)) := e.apply_symm_apply _
    rw [← hrun, rankedRunner_spec, not_le]
    have hlo : A ≤ A + (t : ℤ) := by omega
    have hhi : A + (t : ℤ) < B := by omega
    refine ⟨fun h => T.lt_iff_lt.mp (hlo.trans_lt h), fun h => ?_⟩
    have hnext : b ≤ lab t := by
      change i.val + 1 ≤ (lab t).val
      exact Nat.succ_le_of_lt h
    exact hhi.trans_le (T.monotone hnext)
  let labels := Finset.univ.filter fun l : Fin (k + 1) => a < l
  let holes := (Finset.range gap).filter fun t => a < lab t
  have hcard : m i = holes.card := by
    rw [boundedRows_count κ core m hm i]
    refine Finset.card_bij (fun j _ => (abacusHole κ j - A).toNat) ?_ ?_ ?_
    · intro j hj
      have hb : A < abacusHole κ j ∧ abacusHole κ j < B := (Finset.mem_filter.mp hj).2
      have hcast := Int.toNat_of_nonneg (show 0 ≤ abacusHole κ j - A by omega)
      have ht : (abacusHole κ j - A).toNat < gap := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, (hclass _ ht).mp ?_⟩
      rw [hcast, show A + (abacusHole κ j - A) = abacusHole κ j by omega]
      exact (abacus_not_occupied_iff _ _).mpr ⟨j, rfl⟩
    · intro j hj l hl heq
      have hj' : A < abacusHole κ j := (Finset.mem_filter.mp hj).2.1
      have hl' : A < abacusHole κ l := (Finset.mem_filter.mp hl).2.1
      exact (abacusHole_strictAnti κ).injective (by omega)
    · intro t ht
      obtain ⟨ht, hlt⟩ := Finset.mem_filter.mp ht
      have hlt' := Finset.mem_range.mp ht
      obtain ⟨j, hj⟩ := (abacus_not_occupied_iff _ _).mp ((hclass t hlt').mpr hlt)
      have hoffpos := hpos (lab t) hlt
      have hrem := (hlab t (lab t)).mp rfl
      have htpos : 0 < t := by
        by_contra! h
        have he : t = 0 := by omega
        exact (ne_of_gt hoffpos) (hrem.symm.trans (by simp [he]))
      have hb : A < abacusHole κ j ∧ abacusHole κ j < B := by
        rw [hj]
        omega
      have hlen := (boundedRow_rank_interval κ k core j i).mpr hb
      have hjheight := shortHookCount_pos_lt_height (show 0 < shortHookCount κ k j by omega)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjheight, hb⟩, by omega⟩
  have hlabels : labels.card = k - i.val := by
    have hp (l : Fin (k + 1)) : ¬ a < l ↔ l.val < i.val + 1 := by
      change ¬ i.val < l.val ↔ _
      omega
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 1)))) (fun l => a < l)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have heq : (Finset.univ.filter fun l : Fin (k + 1) => ¬ a < l).card =
        i.val + 1 := by
      simp_rw [hp]
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    change labels.card + _ = _ at h
    rw [heq] at h
    omega
  let arc := labels.filter fun l => offset l < offset b
  have harc : arc = Finset.univ.filter (fun l => b < l ∧ 0 < offset l ∧ offset l < offset b) := by
    ext l
    simp only [arc, labels, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hd⟩
      have hbl : b ≤ l := Nat.succ_le_of_lt hl
      exact ⟨lt_of_le_of_ne hbl (fun he => (ne_of_lt hd) (congrArg offset he.symm)),
        hpos _ hl, hd⟩
    · rintro ⟨hl, _, hd⟩
      exact ⟨lt_trans (Nat.lt_succ_self _) hl, hd⟩
  have harc_lt : arc.card < k - i.val := by
    rw [← hlabels]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => by
        have hbmem : b ∈ labels := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
        have hab := (Finset.mem_filter.mp (he.symm ▸ hbmem : b ∈ arc)).2
        exact (lt_irrefl _) hab⟩
  have hfibres : holes.card = ∑ l ∈ labels, ((Finset.range gap).filter fun t =>
      t % N = (offset l).toNat).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := lab)
      (t := labels) (fun t ht => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have ha := (Finset.mem_filter.mp hl).2
    congr 1
    ext t
    simp only [Finset.mem_filter, hlab]
    have hcast := Int.toNat_of_nonneg (hbounds l).1
    constructor
    · rintro ⟨⟨ht, _⟩, he⟩
      exact ⟨ht, by omega⟩
    · rintro ⟨ht, he⟩
      have hll := (hlab t l).mpr (by omega)
      exact ⟨⟨ht, hll.symm ▸ ha⟩, by omega⟩
  have hterms (l : Fin (k + 1)) :
      ((Finset.range gap).filter fun t => t % N = (offset l).toNat).card =
        gap / N + if offset l < offset b then 1 else 0 := by
    rw [card_range_residue gap N _ (by omega) (by have := (hbounds l).2; omega)]
    congr 1
    have hcmp : (offset l).toNat < gap % N ↔ offset l < offset b := by
      have := Int.toNat_of_nonneg (hbounds l).1
      omega
    simp [hcmp]
  have hfull : m i = labels.card * (gap / N) + arc.card := by
    rw [hcard, hfibres]
    simp_rw [hterms, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter]
    simp [arc]
  have hArc : arc.card = residueArcCount e i := by rw [harc]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hArc, ← hlabels]
    exact hfull
  · rw [hfull, hlabels, Nat.mul_add_mod, Nat.mod_eq_of_lt harc_lt, hArc]

/-- The remainder of a native bounded-row multiplicity counts the larger
labels on the open arc between successive minima. -/
private theorem rowMultiplicity_mod (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    m i % (k - i.val) = residueArcCount (rankedRunner κ k core) i :=
  (rowMultiplicity_eq_periods_add_arc κ core m hm i).2

def residueWord (e : Equiv.Perm (Fin (k + 1))) : List (Fin (k + 1)) :=
  (List.finRange (k + 1)).map e.symm

theorem residueWord_nodup (e : Equiv.Perm (Fin (k + 1))) :
    (residueWord e).Nodup :=
  (List.nodup_finRange _).map e.symm.injective

theorem residueWord_count_of_rotation (e : Equiv.Perm (Fin (k + 1)))
    (μ : Reduced k) (hμ : cycleWord k μ ~r residueWord e) (i : Fin k) :
    (μ i).val = residueArcCount e i := by
  classical
  let w := residueWord e
  have hn : w.Nodup := residueWord_nodup e
  have hall (l : Fin (k + 1)) : l ∈ w :=
    List.mem_map.mpr ⟨e l, List.mem_finRange _, e.symm_apply_apply _⟩
  let a := i.castSucc
  let b := i.succ
  let shift := (e a).val
  let t := w.rotate shift
  let distance (l : Fin (k + 1)) : ℤ := ((e l).val - (e a).val : ℤ) % (k + 1 : ℤ)
  have ht : t.length = k + 1 := by simp [t, w, residueWord]
  have hget (n : ℕ) (hn : n < t.length) (l : Fin (k + 1)) :
      t[n]'hn = l ↔ (n : ℤ) = distance l := by
    have hval : ((e (t[n]'hn)).val : ℤ) = ((n : ℤ) + shift) % (k + 1 : ℤ) := by
      simp only [t, List.getElem_rotate, w, residueWord, List.length_map,
        List.length_finRange, List.getElem_map, List.getElem_finRange, Equiv.apply_symm_apply, Fin.val_cast]
      rw [Int.natCast_mod, Int.natCast_add]
      rfl
    constructor
    · intro he
      rw [he] at hval
      dsimp only [distance]
      rw [hval]
      change (n : ℤ) = (((n : ℤ) + shift) % (k + 1 : ℤ) - shift) % (k + 1 : ℤ)
      rw [Int.emod_sub_emod, Int.add_sub_cancel]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    · intro he
      apply e.injective
      apply Fin.ext
      have hr : ((n : ℤ) + shift) % (k + 1 : ℤ) = (e l).val := by
        rw [he]
        change ((((e l).val : ℤ) - shift) % (k + 1 : ℤ) + shift) % (k + 1 : ℤ) = _
        rw [Int.emod_add_emod, Int.sub_add_cancel]
        exact Int.emod_eq_of_lt (by omega) (by have := (e l).isLt; omega)
      exact_mod_cast hval.trans hr
  have hhead : t[0]'(by omega) = a := (hget 0 (by omega) a).mpr (by simp [distance])
  have ha : a ≠ b := by
    intro he
    have h := congrArg Fin.val he
    simp [a, b] at h
  have htb : b ∈ t := List.mem_rotate.mpr (hall b)
  obtain ⟨tail, htail⟩ : ∃ tail, t = a :: tail := by
    cases h : t with
    | nil => simp [h] at ht
    | cons x tail =>
      have hxa : x = a := (List.getElem_of_eq h (by omega)).symm.trans hhead
      exact ⟨tail, congrArg (fun n => n :: tail) hxa⟩
  have hb : b ∈ tail := by
    rw [htail, List.mem_cons] at htb
    exact htb.resolve_left ha.symm
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hb
  let split := a :: p ++ b :: q
  have hsplit : t = split := htail.trans (congrArg (List.cons a) hpq)
  have hsplitlen : split.length = k + 1 := hsplit ▸ ht
  have hindex : p.length + 1 < t.length := by
    have h := congrArg List.length hsplit
    simp [split] at h
    omega
  have hgetb : t[p.length + 1]'hindex = b := by
    have he := List.getElem_of_eq hsplit hindex
    exact he.trans (by simp [split])
  have hdistb : ((p.length + 1 : ℕ) : ℤ) = distance b := (hget _ hindex b).mp hgetb
  have hbetween (l : Fin (k + 1)) :
      l ∈ p ↔ 0 < distance l ∧ distance l < distance b := by
    constructor
    · intro hl
      obtain ⟨n, hn, hnl⟩ := List.mem_iff_getElem.mp hl
      have hlt : n + 1 < t.length := by omega
      have he := List.getElem_of_eq hsplit hlt
      have hh : t[n + 1]'hlt = l :=
        he.trans (by simpa [split, List.getElem_append_left hn] using hnl)
      have hd := (hget _ hlt l).mp hh
      omega
    · rintro ⟨h₀, hb⟩
      have hcast : ((distance l).toNat : ℤ) = distance l := Int.toNat_of_nonneg h₀.le
      let n := (distance l).toNat - 1
      have hn : n < p.length := by dsimp [n]; omega
      have hlt : n + 1 < t.length := by omega
      have hd : ((n + 1 : ℕ) : ℤ) = distance l := by dsimp [n]; omega
      have he := List.getElem_of_eq hsplit hlt
      have hl := (hget _ hlt l).mpr hd
      exact List.mem_iff_getElem.mpr ⟨n, hn,
        by simpa [split, List.getElem_append_left hn] using he.symm.trans hl⟩
  have hpc : p.Nodup := by
    have hh : t.Nodup := List.nodup_rotate.mpr hn
    rw [hsplit] at hh
    exact (List.nodup_append.mp (List.nodup_cons.mp hh).2).1
  have hdigit := cycleWord_count_arc k μ i p q (hμ.trans ⟨shift, hsplit⟩)
  rw [← hdigit, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hpc.filter _)]
  have hset : (p.filter fun l => decide (b < l)).toFinset =
      Finset.univ.filter fun l => b < l ∧ 0 < distance l ∧ distance l < distance b := by
    ext l
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, hbetween]
    tauto
  rw [hset]
  rfl

/-- The cyclic insertion digits of a bounded diagram are the open arcs of
its native ranked abacus minima. -/
theorem reducedCycle_eq_residueWord (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) :
    reducedCycle (reduce m) = (residueWord (rankedRunner κ k core)).formPerm := by
  classical
  let e := rankedRunner κ k core
  let w := residueWord e
  have hall (l : Fin (k + 1)) : l ∈ w :=
    List.mem_map.mpr ⟨e l, List.mem_finRange _, e.symm_apply_apply _⟩
  obtain ⟨μ, hμ⟩ := cycleWord_represents k w (residueWord_nodup e) hall
  have he : reduce m = μ := by
    funext i
    exact Fin.ext ((rowMultiplicity_mod κ core m hm i).trans
      (residueWord_count_of_rotation e μ hμ i).symm)
  rw [he, reducedCycle, List.formPerm_eq_of_isRotated (cycleWord_nodup _ _) hμ]

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
