/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/WeakCovers
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Realization of core packets and multiplicity updates for raw weak covers. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.CoreCornerPackets

/-! Realization of core packets and multiplicity updates for raw weak covers. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

/-- Moving a bead into its preceding vacancy identifies an actual addable
Young diagram corner of the same integer content. -/
private theorem corner_of_bead_and_hole (κ : YoungDiagram) {x : ℤ}
    (hb : Occupied κ x) (hh : ¬ Occupied κ (x - 1)) :
    ∃ i j : ℕ, i = κ.colLen j ∧ j = κ.rowLen i ∧ content (i, j) = x := by
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp hh
  have hc : (i, j) ∉ κ := by
    rw [← abacusBead_lt_hole_iff, hj, hi]
    omega
  have hcol := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hc)
  have hrow := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hc)
  simp only [abacusBead, abacusHole] at hj hi
  refine ⟨i, j, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold content
    dsimp
    omega

theorem runner_of_val (r : Fin (k + 1)) : runner k (r.val : ℤ) = r := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [runner_val]
  exact Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)

theorem runner_pred_iff (r : Fin (k + 1)) (x : ℤ) :
    runner k (x - 1) = runner k ((r.val : ℤ) - 1) ↔ runner k x = r := by
  conv_rhs => rw [← runner_of_val r]
  simp only [runner_eq_iff]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show x - 1 - ((r.val : ℤ) - 1) = x - r.val by omega]

/-- The full packet of addable native corners on a descending adjacent runner
pair forms a core. In particular this existence statement is about actual
Young diagram inclusion and its skew cells. -/
theorem exists_sameResidue_core_packet (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (r : Fin (k + 1))
    (hdesc : tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1))) :
    ∃ τ : YoungDiagram, IsCore k τ ∧ κ < τ ∧
      ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r.val := by
  classical
  let s := runner k ((r.val : ℤ) - 1)
  let A := tailMin κ k core r
  let B := tailMin κ k core s
  change A < B at hdesc
  have hsr : s ≠ r := fun h => hdesc.ne (congrArg (tailMin κ k core) h.symm)
  let corners :=
    ((Finset.range (κ.colLen 0 + 1)) ×ˢ (Finset.range (κ.rowLen 0 + 1))).filter
      fun c => c.1 = κ.colLen c.2 ∧ c.2 = κ.rowLen c.1 ∧ runner k (content c) = r
  have hcorn (i j : ℕ) :
      (i, j) ∈ corners ↔ i = κ.colLen j ∧ j = κ.rowLen i ∧ runner k (content (i, j)) = r := by
    simp only [corners, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · rw [h.1]
      exact Nat.lt_succ_of_le (κ.colLen_anti 0 j (Nat.zero_le j))
    · rw [h.2.1]
      exact Nat.lt_succ_of_le (κ.rowLen_anti 0 i (Nat.zero_le i))
  let τ : YoungDiagram :=
    { cells := κ.cells ∪ corners
      isLowerSet := by
        rintro ⟨i', j'⟩ ⟨i, j⟩ ⟨hi, hj⟩ hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact Finset.mem_union.mpr (.inl (κ.up_left_mem hi hj hc))
        · obtain ⟨hcol, hrow, _⟩ := (hcorn i' j').mp hc
          rcases lt_or_eq_of_le hi with hi' | rfl
          · have hc' : (i, j') ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr (hcol ▸ hi')
            exact Finset.mem_union.mpr (.inl (κ.up_left_mem le_rfl hj hc'))
          · rcases lt_or_eq_of_le hj with hj' | rfl
            · exact Finset.mem_union.mpr (.inl (YoungDiagram.mem_iff_lt_rowLen.mpr (hrow ▸ hj')))
            · exact Finset.mem_union.mpr (.inr hc) }
  have hle : κ ≤ τ := fun _ hc => Finset.mem_union.mpr (.inl hc)
  have hskew (c : ℕ × ℕ) : c ∈ τ.cells \ κ.cells ↔ c ∈ corners := by
    obtain ⟨i, j⟩ := c
    constructor
    · intro h
      exact (Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_left
        (Finset.mem_sdiff.mp h).2
    · intro h
      have he := ((hcorn i j).mp h).2.1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (.inr h), fun h => by
        have hh := YoungDiagram.mem_iff_lt_rowLen.mp h
        omega⟩
  have hsame (c : ℕ × ℕ) (hc : c ∈ τ.cells \ κ.cells) :
      content c % (k + 1 : ℤ) = r.val := by
    obtain ⟨i, j⟩ := c
    have h := ((hcorn i j).mp ((hskew _).mp hc)).2.2
    rw [← runner_val, h]
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have packet (x : ℤ) : moved x ↔ runner k x = r ∧ A ≤ x ∧ x - 1 < B := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, rfl⟩
      have hres := ((hcorn i j).mp ((hskew _).mp hc)).2.2
      have hres' := (runner_pred_iff r _).mpr hres
      have hb := sameResidue_corner_boundary κ τ k hk r.val hsame hc
      refine ⟨hres, ?_, ?_⟩
      · have h := (occupied_iff_tailMin κ k core _).mp ⟨j, hb.2.1⟩
        rwa [hres] at h
      · have h := (abacus_not_occupied_iff κ _).mpr ⟨i, hb.1⟩
        rw [occupied_iff_tailMin κ k core, hres', not_le] at h
        exact h
    · rintro ⟨hr, hx, hx'⟩
      have hs := (runner_pred_iff r x).mpr hr
      have occupied : Occupied κ x := (occupied_iff_tailMin κ k core _).mpr (hr.symm ▸ hx)
      have vacant : ¬ Occupied κ (x - 1) := by
        rw [occupied_iff_tailMin κ k core, hs, not_le]
        exact hx'
      obtain ⟨i, j, hi, hj, hc⟩ := corner_of_bead_and_hole κ occupied vacant
      exact ⟨_, (hskew _).mpr ((hcorn i j).mpr ⟨hi, hj, hc.symm ▸ hr⟩), hc⟩
  obtain ⟨hremove, hfill⟩ := sameResidue_occupancy_changes κ τ hk hle r.val hsame
  have hstep (x : ℤ) : runner k (x + (k + 1 : ℤ)) = runner k x := by
    apply runner_eq_iff.mpr
    exact Int.add_emod_right _ _
  have hτr (x : ℤ) (hx : runner k x = r) : Occupied τ x ↔ B + 1 ≤ x := by
    have ho : Occupied κ x ↔ A ≤ x := by rw [occupied_iff_tailMin κ k core, hx]
    have hplus : runner k (x + 1) ≠ r := by
      intro he
      have hr := (runner_pred_iff r (x + 1)).mpr he
      rw [add_sub_cancel_right, hx] at hr
      exact hsr hr.symm
    have hf : ¬ moved (x + 1) := fun hh => hplus ((packet _).mp hh).1
    have hd : moved x ↔ A ≤ x ∧ x - 1 < B := by simp [packet, hx]
    constructor
    · intro ht
      have hκ : Occupied κ x := by
        by_contra hκ
        exact hf ((hfill x).mpr ⟨hκ, ht⟩)
      have hlo := ho.mp hκ
      by_contra! hhi
      exact ((hremove x).mp (hd.mpr ⟨hlo, by omega⟩)).2 ht
    · intro hhi
      by_contra ht
      have hκ := ho.mpr (show A ≤ x by omega)
      have hlow := (hd.mp ((hremove x).mpr ⟨hκ, ht⟩)).2
      omega
  have hτs (x : ℤ) (hx : runner k x = s) : Occupied τ x ↔ A - 1 ≤ x := by
    have ho : Occupied κ x ↔ B ≤ x := by rw [occupied_iff_tailMin κ k core, hx]
    have hnot : ¬ moved x := fun hh => hsr (hx.symm.trans ((packet _).mp hh).1)
    have hplus : runner k (x + 1) = r := (runner_pred_iff r (x + 1)).mp (by
      rwa [add_sub_cancel_right])
    have hd : moved (x + 1) ↔ A ≤ x + 1 ∧ x < B := by
      simp [packet, hplus]
    constructor
    · intro ht
      by_cases hκ : Occupied κ x
      · have hlo := ho.mp hκ
        omega
      · have hlo := (hd.mp ((hfill x).mpr ⟨hκ, ht⟩)).1
        omega
    · intro hlo
      by_contra ht
      by_cases hκ : Occupied κ x
      · exact hnot ((hremove x).mpr ⟨hκ, ht⟩)
      · have hhi := not_le.mpr (show x < B by
          exact lt_of_not_ge (mt ho.mpr hκ))
        exact ht ((hfill x).mp (hd.mpr ⟨by omega, by omega⟩)).2
  have hτother (x : ℤ) (hr : runner k x ≠ r) (hs : runner k x ≠ s) :
      Occupied τ x ↔ Occupied κ x := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hh
      have hm := (hfill x).mpr ⟨hh, h⟩
      have hp := (runner_pred_iff r (x + 1)).mpr ((packet _).mp hm).1
      rw [add_sub_cancel_right] at hp
      exact hs hp
    · by_contra hh
      exact hr ((packet _).mp ((hremove x).mpr ⟨h, hh⟩)).1
  have hcore : IsCore k τ := by
    apply (isCore_iff_abacus_closed τ k).mpr
    intro x hx
    by_cases hr : runner k x = r
    · exact (hτr _ (hstep x ▸ hr)).mpr (by have := (hτr _ hr).mp hx; omega)
    · by_cases hs : runner k x = s
      · exact (hτs _ (hstep x ▸ hs)).mpr (by have := (hτs _ hs).mp hx; omega)
      · exact (hτother _ (hstep x ▸ hr) (hstep x ▸ hs)).mpr
          ((isCore_iff_abacus_closed κ k).mp core _ ((hτother _ hr hs).mp hx))
  obtain ⟨c, hc, _⟩ :=
    (packet A).mpr ⟨tailMin_runner κ core r, le_rfl, by omega⟩
  exact ⟨τ, hcore, lt_of_le_not_ge hle (fun h => (Finset.mem_sdiff.mp hc).2
    (h (Finset.mem_sdiff.mp hc).1)), hsame⟩

/-- A weak cover in the paper's core presentation, before rectangle removal. -/
def WeakCover (m n : Multiplicities k) : Prop :=
  ∃ κ τ : YoungDiagram,
    IsCore k κ ∧ IsCore k τ ∧ boundedRows k κ = rows m ∧ boundedRows k τ = rows n ∧ κ < τ ∧
      ∃ r : ℤ, ∀ c ∈ τ.cells \ κ.cells, (content c) % (k + 1 : ℤ) = r

private def columnAddable (m : Multiplicities k) (i : Fin k) : Prop :=
  ∀ j : Fin k, j.val + 1 = i.val → 0 < m j

/-- The raw shape after adding one box in column `i.val + 1`. -/
def rawColumnTarget (m : Multiplicities k) (i : Fin k) : Multiplicities k :=
  fun j => if j = i then m j + 1 else if j.val + 1 = i.val then m j - 1 else m j

noncomputable def weakCoverColumns (m : Multiplicities k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => columnAddable m i ∧ WeakCover m (rawColumnTarget m i)

/-- Replacing the length of one native bounded row gives the exact raw
multiplicities, including the decrease in the preceding positive row length. -/
private theorem boundedRows_rawColumnTarget_counts (κ τ : YoungDiagram)
    {m : Multiplicities k} (hm : boundedRows k κ = rows m)
    (hκτ : κ ≤ τ) (i : Fin k) (row : ℕ) (hrow : shortHookCount κ k row = i.val)
    (update : ∀ j, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0) :
    columnAddable m i ∧ ∀ l : Fin k,
      (boundedRows k τ).count (l.val + 1) = rawColumnTarget m i l := by
  classical
  let height := τ.colLen 0
  have hheight : κ.colLen 0 ≤ height := by
    by_contra! h
    have hc : (height, 0) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (hκτ hc))
  have hnew : shortHookCount τ k row = i.val + 1 := by rw [update, hrow, ite_eq_left rfl]
  have hmem : row ∈ Finset.range height :=
    Finset.mem_range.mpr (shortHookCount_pos_lt_height (by rw [hnew]; omega))
  have cardErase (s : Finset ℕ) :
      s.card = (s.erase row).card + if row ∈ s then 1 else 0 := by
    by_cases h : row ∈ s
    · simpa only [ite_eq_left h] using (Finset.card_erase_add_one h).symm
    · simp [h, Finset.erase_eq_of_notMem]
  have formula (l : Fin k) :
      ∃ n : ℕ, m l = n + (if l.val + 1 = i.val then 1 else 0) ∧
        (boundedRows k τ).count (l.val + 1) = n + if l = i then 1 else 0 := by
    let old := (Finset.range height).filter (fun j => shortHookCount κ k j = l.val + 1)
    let new := (Finset.range height).filter (fun j => shortHookCount τ k j = l.val + 1)
    have hsame : old.erase row = new.erase row := by
      ext j
      simp only [Finset.mem_erase, old, new, Finset.mem_filter]
      by_cases hj : j = row
      · simp [hj]
      · simp [hj, update]
    have holdmem : row ∈ old ↔ l.val + 1 = i.val := by simp [old, hmem, hrow, eq_comm]
    have hnewmem : row ∈ new ↔ l = i := by
      simp [new, hmem, hnew, Fin.ext_iff, eq_comm]
    have hold : m l = old.card := by
      rw [← count_rows m l, ← hm, boundedRows_count_at_height κ height _ (by omega) hheight]
    have hcount : (boundedRows k τ).count (l.val + 1) = new.card :=
      boundedRows_count_at_height τ height _ (by omega) le_rfl
    refine ⟨(old.erase row).card, ?_, ?_⟩
    · rw [hold, cardErase old]
      simp only [holdmem]
    · rw [hcount, cardErase new, ← hsame]
      simp only [hnewmem]
  constructor
  · intro l hl
    obtain ⟨n, hold, _⟩ := formula l
    simp [hl] at hold
    omega
  · intro l
    obtain ⟨n, hold, hnewCount⟩ := formula l
    rw [hnewCount, rawColumnTarget, hold]
    split <;> rename_i h
    · subst l
      simp
    · by_cases h' : l.val + 1 = i.val <;> simp [h']

theorem boundedRows_eq_rows_of_counts (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (counts : ∀ l : Fin k,
      (boundedRows k κ).count (l.val + 1) = m l) :
    boundedRows k κ = rows m := by
  classical
  have hb : (boundedRows k κ).SortedGE := by
    have anti : Antitone (shortHookCount κ k) := by
      intro i j hij
      rw [shortHookCount_eq_tailRank κ k core i, shortHookCount_eq_tailRank κ k core j]
      apply Finset.card_le_card
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hl).2.trans_le ((abacusHole_strictAnti κ).antitone hij)⟩
    apply List.Pairwise.sortedGE
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_le_range.imp (fun hab => anti hab)
  have hm : (rows m).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [rows, List.pairwise_flatMap]
    refine ⟨fun _ _ => List.pairwise_replicate_of_refl, ?_⟩
    rw [List.pairwise_reverse]
    apply (List.pairwise_le_finRange k).imp
    intro a b hab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact Nat.add_le_add_right hab 1
  apply List.Perm.eq_of_sortedGE hb hm
  rw [List.perm_iff_count]
  intro p
  by_cases hp : 0 < p ∧ p ≤ k
  · let i : Fin k := ⟨p - 1, by omega⟩
    have hi : i.val + 1 = p := by dsimp [i]; omega
    rw [← hi, count_rows]
    exact counts i
  · have hb' : p ∉ boundedRows k κ := by
      intro h
      rw [boundedRows, List.mem_filter, List.mem_map] at h
      obtain ⟨⟨j, _, rfl⟩, hj⟩ := h
      have hle : shortHookCount κ k j ≤ k := by
        rw [shortHookCount_eq_abacus]
        exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
      exact hp ⟨of_decide_eq_true hj, hle⟩
    have hm' : p ∉ rows m := by
      intro h
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      have hil := i.isLt
      have he := List.eq_of_mem_replicate hi
      exact hp ⟨by omega, by omega⟩
    rw [List.count_eq_zero.mpr hb', List.count_eq_zero.mpr hm']

/-- The same-residue packet of a native weak cover determines the unique raw
column, before reducing modulo rectangles. -/
theorem sameResidue_rawColumnTarget (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    {m : Multiplicities k} (hm : boundedRows k κ = rows m) :
    ∃ i : Fin k, columnAddable m i ∧
      boundedRows k τ = rows (rawColumnTarget m i) ∧
      (((rankedRunner κ k core) i.castSucc).val : ℤ) = residue ∧
      ∃ j : Fin (k + 1), i.castSucc < j ∧
        (rankedRunner κ k core) j =
          runner k (((rankedRunner κ k core i.castSucc).val : ℤ) - 1) ∧
        rankedRunner τ k core' =
          (rankedRunner κ k core).trans
            (Equiv.swap (rankedRunner κ k core i.castSucc) (rankedRunner κ k core j)) := by
  classical
  obtain ⟨r, s, hs, hres, hmin, minima, packet⟩ :=
    sameResidue_core_packet κ τ hk core core' hlt residue same
  let e := rankedRunner κ k core
  let a := e.symm r
  let b := e.symm s
  have ha : e a = r := e.apply_symm_apply _
  have hb : e b = s := e.apply_symm_apply _
  have hab : a < b := by
    rw [← (sortedTail κ k core).lt_iff_lt, ← rankedRunner_spec κ k core a,
      ← rankedRunner_spec κ k core b]
    change tailMin κ k core (e a) < tailMin κ k core (e b)
    rwa [ha, hb]
  let i : Fin k := ⟨a.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩
  have hi : i.castSucc = a := rfl
  obtain ⟨row, hrow, update⟩ :=
    sameResidue_boundedRow_update κ τ hk core core' hlt residue same hmin minima packet
  obtain ⟨addable, counts⟩ := boundedRows_rawColumnTarget_counts κ τ hm hlt.le i row hrow update
  refine ⟨i, addable, boundedRows_eq_rows_of_counts τ core' _ counts, ?_, b, hi ▸ hab, ?_, ?_⟩
  · change ((e i.castSucc).val : ℤ) = residue
    rw [hi, ha, hres]
  · change e b = runner k ((e i.castSucc).val - 1)
    simpa only [hi, ha, hb] using hs
  · rw [rankedRunner_of_packet κ τ core core' hmin minima]
    change e.trans (Equiv.swap r s) = e.trans (Equiv.swap (e i.castSucc) (e b))
    rw [hi, ha, hb]

theorem degree_rawColumnTarget (m : Multiplicities k) (i : Fin k)
    (ha : columnAddable m i) :
    degree (rawColumnTarget m i) = degree m + 1 := by
  classical
  have update (j : Fin k) :
      rawColumnTarget m i j + (if j.val + 1 = i.val then 1 else 0) =
        m j + (if j = i then 1 else 0) := by
    by_cases hj : j = i
    · subst j
      simp [rawColumnTarget]
    · by_cases hp : j.val + 1 = i.val
      · have hm := ha j hp
        simp only [rawColumnTarget, ite_eq_right hj, ite_eq_left hp, Nat.add_zero]
        omega
      · simp [rawColumnTarget, hj, hp]
  have removed :
      (∑ j : Fin k, if j.val + 1 = i.val then j.val + 1 else 0) = i.val := by
    by_cases hz : i.val = 0
    · simp [hz]
    · let j : Fin k := ⟨i.val - 1, by have hi := i.isLt; omega⟩
      have hj : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro a _ hne
        have h : a.val + 1 ≠ i.val := fun h => hne (Fin.ext (by omega))
        simp [h]
      · simp
  have weighted := congrArg (fun f : Fin k → ℕ => ∑ j, (j.val + 1) * f j)
    (funext update)
  simp only [Nat.mul_add, Finset.sum_add_distrib, mul_ite, Nat.mul_one, Nat.mul_zero] at weighted
  rw [removed, Finset.sum_ite_eq'] at weighted
  simp only [Finset.mem_univ, ite_true] at weighted
  change degree (rawColumnTarget m i) + i.val = degree m + (i.val + 1) at weighted
  omega

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
