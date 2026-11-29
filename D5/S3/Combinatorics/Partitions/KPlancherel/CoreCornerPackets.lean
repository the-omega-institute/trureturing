/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Core updates from packets of corners of the same residue. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.ResidueCycle

/-! Core updates from packets of corners of the same residue. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

theorem consecutive_residue_ne (k : ℕ) (hk : 0 < k) (x : ℤ) :
    (x + 1) % (k + 1 : ℤ) ≠ x % (k + 1 : ℤ) := by
  intro h
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  rw [show x + 1 - x = 1 by omega,
    Int.emod_eq_of_lt (by omega) (show (1 : ℤ) < k + 1 by omega)] at hz
  omega

/-- In a monochromatic skew inclusion every new cell changes exactly one
row boundary step and one column boundary step. Their coordinates exchange. -/
theorem sameResidue_corner_boundary (κ τ : YoungDiagram) (k : ℕ)
    (hk : 0 < k) (r : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r)
    {i j : ℕ} (hc : (i, j) ∈ τ.cells \ κ.cells) :
    abacusHole κ i = content (i, j) - 1 ∧ abacusBead κ j = content (i, j) ∧
      abacusHole τ i = content (i, j) ∧ abacusBead τ j = content (i, j) - 1 := by
  obtain ⟨hτ, hκ⟩ := Finset.mem_sdiff.mp hc
  have hτrow := YoungDiagram.mem_iff_lt_rowLen.mp hτ
  have hτcol := YoungDiagram.mem_iff_lt_colLen.mp hτ
  have hκrow := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hκ)
  have hκcol := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hκ)
  have hres := same (i, j) hc
  have hκrow' : j ≤ κ.rowLen i := by
    by_contra! hlt
    have hprev : j - 1 < j := by omega
    have hpτ : (i, j - 1) ∈ τ := τ.up_left_mem le_rfl hprev.le hτ
    have hpκ : (i, j - 1) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_rowLen.mp hp
      omega
    have hp := same (i, j - 1) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j - 1) + 1 = content (i, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hκcol' : i ≤ κ.colLen j := by
    by_contra! hlt
    have hprev : i - 1 < i := by omega
    have hpτ : (i - 1, j) ∈ τ := τ.up_left_mem hprev.le le_rfl hτ
    have hpκ : (i - 1, j) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_colLen.mp hp
      omega
    have hp := same (i - 1, j) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j) + 1 = content (i - 1, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hτrow' : τ.rowLen i ≤ j + 1 := by
    by_contra! hlt
    have hpτ : (i, j + 1) ∈ τ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have hpκ : (i, j + 1) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_rowLen.mp hp
      omega
    have hp := same (i, j + 1) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j) + 1 = content (i, j + 1) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hτcol' : τ.colLen j ≤ i + 1 := by
    by_contra! hlt
    have hpτ : (i + 1, j) ∈ τ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hpκ : (i + 1, j) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_colLen.mp hp
      omega
    have hp := same (i + 1, j) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i + 1, j) + 1 = content (i, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  unfold abacusHole abacusBead content
  dsimp only
  omega

theorem runner_eq_iff {k : ℕ} {x y : ℤ} :
    runner k x = runner k y ↔ x % (k + 1 : ℤ) = y % (k + 1 : ℤ) := by
  rw [Fin.ext_iff]
  exact ⟨fun h => by rw [← runner_val, ← runner_val, h],
    fun h => by exact_mod_cast (runner_val k x).trans (h.trans (runner_val k y).symm)⟩

theorem tailMin_runner (κ : YoungDiagram) (core : IsCore k κ) (r : Fin (k + 1)) :
    runner k (tailMin κ k core r) = r := by
  apply Fin.ext
  have h := (runner_val k _).trans (tailMin_spec κ k core r).1
  exact_mod_cast h

/-- A changed column indexes the unique new cell at its old lower boundary. -/
private theorem sameResidue_bead_change (κ τ : YoungDiagram) (hk : 0 < k)
    (hle : κ ≤ τ) {residue : ℤ}
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    (j : ℕ) (hne : abacusBead κ j ≠ abacusBead τ j) :
    ∃ c ∈ τ.cells \ κ.cells,
      c.2 = j ∧ abacusBead κ j = content c ∧ abacusBead τ j = content c - 1 := by
  have hlen : κ.colLen j < τ.colLen j := by
    apply lt_of_le_of_ne
    · by_contra! hlt
      have hc : (τ.colLen j, j) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (hle hc))
    · intro h
      exact hne (by simp [abacusBead, h])
  have hc : (κ.colLen j, j) ∈ τ.cells \ κ.cells := Finset.mem_sdiff.mpr
    ⟨YoungDiagram.mem_iff_lt_colLen.mpr hlen,
      mt YoungDiagram.mem_iff_lt_colLen.mp (lt_irrefl _)⟩
  have h := sameResidue_corner_boundary κ τ k hk residue same hc
  exact ⟨_, hc, rfl, h.2.1, h.2.2.2⟩

theorem sameResidue_occupancy_changes (κ τ : YoungDiagram) (hk : 0 < k)
    (hle : κ ≤ τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) :
    (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔ Occupied κ x ∧ ¬ Occupied τ x) ∧
    (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x) := by
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have hremove (x : ℤ) : moved x ↔ Occupied κ x ∧ ¬ Occupied τ x := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, rfl⟩
      have h := sameResidue_corner_boundary κ τ k hk residue same hc
      exact ⟨⟨j, h.2.1⟩, (abacus_not_occupied_iff τ _).mpr ⟨i, h.2.2.1⟩⟩
    · rintro ⟨⟨j, rfl⟩, hx⟩
      have hn : abacusBead κ j ≠ abacusBead τ j := fun h => hx ⟨j, h.symm⟩
      obtain ⟨c, hc, _, h, _⟩ := sameResidue_bead_change κ τ hk hle same j hn
      exact ⟨c, hc, h.symm⟩
  have hfill (x : ℤ) : moved (x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, hx⟩
      have h := sameResidue_corner_boundary κ τ k hk residue same hc
      exact ⟨(abacus_not_occupied_iff κ _).mpr ⟨i, by omega⟩, ⟨j, by omega⟩⟩
    · rintro ⟨hx, ⟨j, rfl⟩⟩
      have hn : abacusBead κ j ≠ abacusBead τ j := fun h => hx ⟨j, h⟩
      obtain ⟨c, hc, _, _, h⟩ := sameResidue_bead_change κ τ hk hle same j hn
      exact ⟨c, hc, by omega⟩
  exact ⟨hremove, hfill⟩

/-- A nonempty same-residue skew between cores exhausts the legal adjacent
abacus exchanges. Its new minima are the two shifted endpoints of the packet. -/
theorem sameResidue_core_packet (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) :
    ∃ r s : Fin (k + 1),
      s = runner k ((r.val : ℤ) - 1) ∧ (r.val : ℤ) = residue ∧
      tailMin κ k core r < tailMin κ k core s ∧
      (∀ t, tailMin τ k core' t =
        if t = r then tailMin κ k core s + 1
        else if t = s then tailMin κ k core r - 1
        else tailMin κ k core t) ∧
      ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔
        runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s := by
  classical
  have hne : ¬ τ.cells ⊆ κ.cells := fun h => hlt.not_ge (YoungDiagram.cells_subset_iff.mp h)
  obtain ⟨⟨i, j⟩, hc⟩ := Finset.sdiff_nonempty.mpr hne
  have hres₀ := same _ hc
  let x₀ := content (i, j)
  let r := runner k x₀
  let s := runner k (x₀ - 1)
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have start : moved x₀ := ⟨_, hc, rfl⟩
  have hs (x : ℤ) : runner k (x - 1) = s ↔ runner k x = r := by
    simp only [s, r, runner_eq_iff]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show x - 1 - (x₀ - 1) = x - x₀ by omega]
  have hrval : s = runner k ((r.val : ℤ) - 1) := by
    symm
    apply (hs _).mpr
    apply runner_eq_iff.mpr
    simp only [r, runner_val, Int.emod_emod]
  have hrs : r ≠ s := by
    intro h
    have he := runner_eq_iff.mp h
    apply consecutive_residue_ne k hk (x₀ - 1)
    rwa [show x₀ - 1 + 1 = x₀ by omega]
  have hr (x : ℤ) (hx : moved x) : runner k x = r := by
    obtain ⟨c, hc, rfl⟩ := hx
    exact runner_eq_iff.mpr ((same c hc).trans hres₀.symm)
  obtain ⟨hremove, hfill⟩ := sameResidue_occupancy_changes κ τ hk hlt.le residue same
  let R := tailMin κ k core r
  let S := tailMin κ k core s
  let R' := tailMin τ k core' r
  let S' := tailMin τ k core' s
  have intervals (x : ℤ) (hx : runner k x = r) :
      (R ≤ x ∧ x < R') ↔ (S' + 1 ≤ x ∧ x < S + 1) := by
    have hsx := (hs x).mpr hx
    have hleft := hremove x
    have hright := hfill (x - 1)
    rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hx, not_le] at hleft
    rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hsx, not_le,
      show x - 1 + 1 = x by omega] at hright
    exact hleft.symm.trans (hright.trans (by omega))
  have hstart₁ : R ≤ x₀ ∧ x₀ < R' := by
    have h := (hremove x₀).mp start
    rwa [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', not_le] at h
  have hstart₂ := (intervals x₀ rfl).mp hstart₁
  have hre : R' = S + 1 := by
    apply le_antisymm
    · by_contra! h
      have hres : runner k (S + 1) = r :=
        (hs _).mp (by rw [show S + 1 - 1 = S by omega]; exact tailMin_runner κ core s)
      have h := (intervals _ hres).mp ⟨by omega, h⟩
      exact (lt_irrefl _) h.2
    · by_contra! h
      have h := (intervals R' (tailMin_runner τ core' r)).mpr ⟨by omega, h⟩
      exact (lt_irrefl _) h.2
  have hse : S' + 1 = R := by
    apply le_antisymm
    · have h := (intervals R (tailMin_runner κ core r)).mp ⟨le_rfl, by omega⟩
      exact h.1
    · have hres : runner k (S' + 1) = r :=
        (hs _).mp (by rw [show S' + 1 - 1 = S' by omega]; exact tailMin_runner τ core' s)
      exact ((intervals _ hres).mpr ⟨le_rfl, by omega⟩).1
  have hRS : R < S := by
    have hne : R ≠ S := (tailMin_injective κ k core).ne hrs
    omega
  refine ⟨r, s, hrval, (runner_val k x₀).trans hres₀, hRS, ?_, ?_⟩
  · intro t
    by_cases htr : t = r
    · subst t
      simpa [R', S] using hre
    · by_cases hts : t = s
      · subst t
        simp only [htr, ite_false, ite_true]
        change S' = R - 1
        omega
      · simp only [htr, hts, ite_false]
        have sameOccupancy (x : ℤ) (hx : runner k x = t) :
            Occupied τ x ↔ Occupied κ x := by
          constructor
          · intro hτ
            by_contra hκ
            have hm := (hfill x).mpr ⟨hκ, hτ⟩
            have hsx := (hs (x + 1)).mpr (hr _ hm)
            rw [add_sub_cancel_right, hx] at hsx
            exact hts hsx
          · intro hκ
            by_contra hτ
            exact htr (hx.symm.trans (hr _ ((hremove x).mpr ⟨hκ, hτ⟩)))
        apply le_antisymm
        all_goals first
          | exact (tailMin_spec τ k core' t).2 _ (tailMin_spec κ k core t).1 |>.mp
              ((sameOccupancy _ (tailMin_runner κ core t)).mpr
                (((tailMin_spec κ k core t).2 _ (tailMin_spec κ k core t).1).mpr le_rfl))
          | exact (tailMin_spec κ k core t).2 _ (tailMin_spec τ k core' t).1 |>.mp
              ((sameOccupancy _ (tailMin_runner τ core' t)).mp
                (((tailMin_spec τ k core' t).2 _ (tailMin_spec τ k core' t).1).mpr le_rfl))
  · intro x
    constructor
    · intro hx
      have hxr := hr x hx
      have h := (hremove x).mp hx
      rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hxr, not_le] at h
      change R ≤ x ∧ x < R' at h
      exact ⟨hxr, h.1, by omega⟩
    · rintro ⟨hxr, hlow, hhigh⟩
      apply (hremove x).mpr
      rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hxr, not_le]
      exact ⟨hlow, by change x < R'; change x - 1 < S at hhigh; omega⟩

/-- Shifting the two endpoints by one exchanges their runners in ranked order. -/
theorem rankedRunner_of_packet (κ τ : YoungDiagram)
    (core : IsCore k κ) (core' : IsCore k τ) {r s : Fin (k + 1)}
    (hlt : tailMin κ k core r < tailMin κ k core s)
    (minima : ∀ t, tailMin τ k core' t =
      if t = r then tailMin κ k core s + 1
      else if t = s then tailMin κ k core r - 1
      else tailMin κ k core t) :
    rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap r s) := by
  classical
  let T := sortedTail κ k core
  let e := rankedRunner κ k core
  let next := e.trans (Equiv.swap r s)
  let f (l : Fin (k + 1)) := tailMin τ k core' (next l)
  have hrs : r ≠ s := fun h => hlt.ne (congrArg _ h)
  have update (l : Fin (k + 1)) :
      f l = T l + (if e l = r then -1 else if e l = s then 1 else 0) := by
    rw [← rankedRunner_spec κ k core l]
    change tailMin τ k core' (Equiv.swap r s (e l)) = _
    by_cases hr : e l = r
    · rw [hr, Equiv.swap_apply_left, minima]
      simp [hrs.symm]
      omega
    · by_cases hs : e l = s
      · rw [hs, Equiv.swap_apply_right, minima]
        simp [hrs.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hr hs, minima]
        simp only [hr, hs, ite_false, add_zero]
        rfl
  have lower (l : Fin (k + 1)) : T l - 1 ≤ f l := by
    rw [update]
    split <;> omega
  have upper (l : Fin (k + 1)) : f l ≤ T l + 1 := by
    rw [update]
    split <;> omega
  have hf : StrictMono f := by
    intro a b hab
    have hTab := T.strictMono hab
    have hle : f a ≤ f b := by
      by_cases ha : e a = s
      · have hb : e b ≠ r := by
          intro hb
          have hs' : T a = tailMin κ k core s := by
            rw [← rankedRunner_spec κ k core a]
            exact congrArg _ ha
          have hr' : T b = tailMin κ k core r := by
            rw [← rankedRunner_spec κ k core b]
            exact congrArg _ hb
          exact (not_lt_of_ge hlt.le) (hs' ▸ hr' ▸ hTab)
        have hf_b : T b ≤ f b := by
          rw [update]
          simp only [hb, ite_false]
          split <;> omega
        have hf_a := upper a
        omega
      · have hf_a : f a ≤ T a := by
          rw [update]
          simp only [ha, ite_false]
          split <;> omega
        have hf_b := lower b
        omega
    exact lt_of_le_of_ne hle (((tailMin_injective τ k core').comp next.injective).ne hab.ne)
  have hc : (Finset.univ.image (tailMin τ k core')).card = k + 1 := by
    rw [Finset.card_image_of_injective _ (tailMin_injective τ k core')]
    simp
  have he : f = sortedTail τ k core' :=
    Finset.orderEmbOfFin_unique hc
      (fun l => Finset.mem_image.mpr ⟨next l, Finset.mem_univ _, rfl⟩) hf
  apply Equiv.ext
  intro l
  apply tailMin_injective τ k core'
  rw [rankedRunner_spec, ← he]

/-- The native weak cover grows one bounded row by one. Its old length is the
rank of the runner that loses beads. Length zero supplies a new positive row. -/
theorem sameResidue_boundedRow_update (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    {r s : Fin (k + 1)} (hrs : tailMin κ k core r < tailMin κ k core s)
    (minima : ∀ t, tailMin τ k core' t =
      if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1
      else tailMin κ k core t)
    (packet : ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔
      runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s) :
    let a := (rankedRunner κ k core).symm r
    ∃ row : ℕ, shortHookCount κ k row = a.val ∧
      ∀ j : ℕ, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0 := by
  classical
  let T := sortedTail κ k core
  let U := sortedTail τ k core'
  let e := rankedRunner κ k core
  let a := e.symm r
  let A := tailMin κ k core r
  let B := tailMin κ k core s
  have hrne : r ≠ s := fun h => hrs.ne (congrArg _ h)
  have update (l : Fin (k + 1)) :
      U l = T l + (if e l = r then -1 else if e l = s then 1 else 0) := by
    change sortedTail τ k core' l = sortedTail κ k core l + _
    rw [← rankedRunner_spec τ k core', rankedRunner_of_packet κ τ core core' hrs minima,
      ← rankedRunner_spec κ k core l]
    change tailMin τ k core' (Equiv.swap r s (e l)) = tailMin κ k core (e l) + _
    by_cases hl : e l = r
    · rw [hl, Equiv.swap_apply_left, minima]
      simp [hrne.symm, sub_eq_add_neg]
    · by_cases hs : e l = s
      · rw [hs, Equiv.swap_apply_right, minima]
        simp [hrne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hl hs, minima]
        simp [hl, hs]
  obtain ⟨⟨row, col⟩, hcell, hx⟩ :=
    (packet A).mpr ⟨tailMin_runner κ core r, le_rfl, by change A < B at hrs; omega⟩
  have hcut := sameResidue_corner_boundary κ τ k hk residue same hcell
  have hrow : abacusHole κ row = A - 1 ∧ abacusHole τ row = A := by
    exact ⟨by omega, by omega⟩
  have step (j : ℕ) : abacusHole κ j ≤ abacusHole τ j ∧
      abacusHole τ j ≤ abacusHole κ j + 1 := by
    have hlen : κ.rowLen j ≤ τ.rowLen j := by
      by_contra! hh
      have hc : (j, τ.rowLen j) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr hh
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (hlt.le hc))
    rcases lt_or_eq_of_le hlen with hh | he
    · have hc : (j, κ.rowLen j) ∈ τ.cells \ κ.cells := Finset.mem_sdiff.mpr
        ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hh,
          mt YoungDiagram.mem_iff_lt_rowLen.mp (lt_irrefl _)⟩
      have hb := sameResidue_corner_boundary κ τ k hk residue same hc
      omega
    · unfold abacusHole
      rw [he]
      omega
  have noHoleAtTail {δ : YoungDiagram} (h : IsCore k δ) (l : Fin (k + 1)) (j : ℕ) :
      abacusHole δ j ≠ tailMin δ k h l := by
    intro he
    exact (abacus_not_occupied_iff δ _).mpr ⟨j, he⟩
      ((tailMin_spec δ k h l).2 _ (tailMin_spec δ k h l).1 |>.mpr le_rfl)
  have compare (j : ℕ) (l : Fin (k + 1)) :
      U l < abacusHole τ j ↔ T l < abacusHole κ j ∨ (j = row ∧ l = a) := by
    obtain ⟨hlo, hhi⟩ := step j
    have hT : T l = tailMin κ k core (e l) := (rankedRunner_spec κ k core l).symm
    have hne : abacusHole κ j ≠ T l := hT ▸ noHoleAtTail core (e l) j
    have hlra : e l = r ↔ l = a := e.eq_symm_apply.symm
    rw [update]
    by_cases hl : e l = r
    · have hla := hlra.mp hl
      rw [hT, hl]
      simp only [ite_true, eq_self]
      change A + -1 < _ ↔ A < _ ∨ (j = row ∧ l = a)
      have hnA : abacusHole κ j ≠ A := noHoleAtTail core r j
      by_cases hj : j = row
      · subst j
        simp [hrow.1, hrow.2, hla]
      · have hne' : abacusHole κ j ≠ A - 1 := fun he =>
          hj ((abacusHole_strictAnti κ).injective (he.trans hrow.1.symm))
        simp only [hj, false_and, or_false]
        omega
    · have hla := mt hlra.mpr hl
      simp only [hl, hla, ite_false, and_false, or_false]
      by_cases hs : e l = s
      · simp only [hs, ite_true]
        have hU : U l = B + 1 := by
          rw [update, hT, hs]
          simp [hrne.symm, B]
        have hne' : abacusHole τ j ≠ U l := by
          rw [← rankedRunner_spec τ k core']
          exact noHoleAtTail core' _ _
        rw [hU] at hne'
        rw [hT, hs] at hne ⊢
        change (B + 1 < abacusHole τ j ↔ B < abacusHole κ j)
        change abacusHole κ j ≠ B at hne
        omega
      · simp only [hs, ite_false, add_zero]
        omega
  have lens (δ : YoungDiagram) (j : ℕ) : shortHookCount δ k j ≤ k := by
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
  have compareLen (j : ℕ) (l : Fin (k + 1)) :
      l.val < shortHookCount τ k j ↔
        l.val < shortHookCount κ k j ∨ (j = row ∧ l = a) := by
    rw [boundedRow_rank_threshold τ k core', boundedRow_rank_threshold κ k core]
    exact compare j l
  have hno : ¬ a.val < shortHookCount κ k row := by
    rw [boundedRow_rank_threshold κ k core, ← rankedRunner_spec κ k core, hrow.1]
    have h : rankedRunner κ k core a = r := e.apply_symm_apply r
    rw [h]
    exact (by change ¬ A < A - 1; omega)
  have hy : a.val < shortHookCount τ k row := (compareLen row a).mpr (Or.inr ⟨rfl, rfl⟩)
  have hbefore : shortHookCount κ k row = a.val := by
    by_contra hne
    let l : Fin (k + 1) := ⟨shortHookCount κ k row, Nat.lt_succ_of_le (lens κ row)⟩
    have hl : l ≠ a := fun h => hne (congrArg Fin.val h)
    have hlt' : l.val < shortHookCount τ k row := by dsimp [l]; omega
    exact ((compareLen row l).mp hlt').elim (lt_irrefl _) (fun h => hl h.2)
  refine ⟨row, hbefore, fun j => ?_⟩
  by_cases hj : j = row
  · subst j
    simp only [ite_true, hbefore]
    by_contra hne
    have hlt' : a.val + 1 < shortHookCount τ k row := by omega
    let l : Fin (k + 1) := ⟨a.val + 1, by have := lens τ row; omega⟩
    have hl : l ≠ a := fun h => by have he := congrArg Fin.val h; dsimp [l] at he; omega
    rcases (compareLen row l).mp hlt' with h | h
    · change a.val + 1 < shortHookCount κ k row at h
      omega
    · exact hl h.2
  · simp only [hj, ite_false, add_zero]
    apply le_antisymm <;> by_contra! h
    · let l : Fin (k + 1) := ⟨shortHookCount κ k j, Nat.lt_succ_of_le (lens κ j)⟩
      exact ((compareLen j l).mp h).elim (lt_irrefl _) (fun hh => hj hh.1)
    · let l : Fin (k + 1) := ⟨shortHookCount τ k j, Nat.lt_succ_of_le (lens τ j)⟩
      exact (lt_irrefl _) ((compareLen j l).mpr (Or.inl h))

/-- Moving a bead into its preceding vacancy identifies an actual addable
Young diagram corner of the same integer content. -/

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
