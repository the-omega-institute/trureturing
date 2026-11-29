/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Beads, holes and runner tails of Young diagram cores. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.SourceCoefficient

/-! Beads, holes and runner tails of Young diagram cores. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

def hookLength (κ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (κ.rowLen c.1 - (c.2 + 1)) + (κ.colLen c.2 - (c.1 + 1)) + 1

def IsCore (k : ℕ) (κ : YoungDiagram) : Prop :=
  ∀ c ∈ κ.cells, hookLength κ c ≠ k + 1

/- The charge-zero convention uses upper occupied tails. The column boundary
steps are occupied and the row boundary steps are vacant. -/
def abacusBead (κ : YoungDiagram) (j : ℕ) : ℤ :=
  (j : ℤ) - κ.colLen j

def abacusHole (κ : YoungDiagram) (i : ℕ) : ℤ :=
  (κ.rowLen i : ℤ) - i - 1

def Occupied (κ : YoungDiagram) (x : ℤ) : Prop :=
  ∃ j : ℕ, abacusBead κ j = x

theorem abacusBead_strictMono (κ : YoungDiagram) :
    StrictMono (abacusBead κ) := by
  intro a b hab
  have h := κ.colLen_anti a b hab.le
  unfold abacusBead
  omega

theorem abacusHole_strictAnti (κ : YoungDiagram) :
    StrictAnti (abacusHole κ) := by
  intro a b hab
  have h := κ.rowLen_anti a b hab.le
  unfold abacusHole
  omega

private theorem abacus_gap_sign (κ : YoungDiagram) (i j : ℕ) :
    (if (i, j) ∈ κ then abacusBead κ j < abacusHole κ i
      else abacusHole κ i < abacusBead κ j) := by
  by_cases hc : (i, j) ∈ κ
  · have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
    simp only [ite_eq_left hc, abacusBead, abacusHole]
    omega
  · have hr := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hc)
    have hl := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hc)
    simp only [ite_eq_right hc, abacusBead, abacusHole]
    omega

theorem abacusBead_lt_hole_iff (κ : YoungDiagram) (i j : ℕ) :
    abacusBead κ j < abacusHole κ i ↔ (i, j) ∈ κ := by
  have h := abacus_gap_sign κ i j
  by_cases hc : (i, j) ∈ κ
  · simpa [hc] using h
  · simp only [ite_eq_right hc] at h
    simp [hc, not_lt.mpr h.le]

theorem abacus_hook_gap (κ : YoungDiagram) {i j : ℕ} (hc : (i, j) ∈ κ) :
    (hookLength κ (i, j) : ℤ) = abacusHole κ i - abacusBead κ j := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
  unfold hookLength abacusHole abacusBead
  dsimp only
  omega

private theorem abacusBead_ne_hole (κ : YoungDiagram) (j i : ℕ) :
    abacusBead κ j ≠ abacusHole κ i := by
  have h := abacus_gap_sign κ i j
  split at h <;> omega

private theorem abacusBead_of_ge_width (κ : YoungDiagram) {j : ℕ}
    (hj : κ.rowLen 0 ≤ j) : abacusBead κ j = j := by
  have hz : κ.colLen j = 0 := by
    have hn : ¬ (0, j) ∈ κ := fun hc => not_lt.mpr hj
      (YoungDiagram.mem_iff_lt_rowLen.mp hc)
    have hn' : ¬ 0 < κ.colLen j := mt YoungDiagram.mem_iff_lt_colLen.mpr hn
    omega
  simp [abacusBead, hz]

theorem abacusHole_of_ge_height (κ : YoungDiagram) {i : ℕ}
    (hi : κ.colLen 0 ≤ i) : abacusHole κ i = -(i : ℤ) - 1 := by
  have hz : κ.rowLen i = 0 := by
    have hn : ¬ (i, 0) ∈ κ := fun hc => not_lt.mpr hi
      (YoungDiagram.mem_iff_lt_colLen.mp hc)
    have hn' : ¬ 0 < κ.rowLen i := mt YoungDiagram.mem_iff_lt_rowLen.mpr hn
    omega
  simp [abacusHole, hz]

private theorem abacus_charge_sign (κ : YoungDiagram) (d : ℕ) :
    abacusBead κ d < 0 ↔ 0 ≤ abacusHole κ d := by
  have h : d < κ.colLen d ↔ d < κ.rowLen d :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  unfold abacusBead abacusHole
  omega

private theorem abacus_occupied_or_hole (κ : YoungDiagram) (x : ℤ) :
    Occupied κ x ∨ ∃ i : ℕ, abacusHole κ i = x := by
  classical
  by_cases h : Occupied κ x
  · exact Or.inl h
  right
  have hex : ∃ j : ℕ, x < abacusBead κ j := by
    let j := κ.rowLen 0 + x.toNat + 1
    have hj : κ.rowLen 0 ≤ j := by dsimp [j]; omega
    refine ⟨j, ?_⟩
    rw [abacusBead_of_ge_width κ hj]
    dsimp [j]
    omega
  let j := Nat.find hex
  have hj : x < abacusBead κ j := Nat.find_spec hex
  let i := ((j : ℤ) - x - 1).toNat
  have hi : (i : ℤ) = (j : ℤ) - x - 1 := by
    apply Int.toNat_of_nonneg
    unfold abacusBead at hj
    omega
  have hcol : κ.colLen j ≤ i := by
    unfold abacusBead at hj
    omega
  have hupper : κ.rowLen i ≤ j := by
    by_contra! hlt
    have hc := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have hlt' := YoungDiagram.mem_iff_lt_colLen.mp hc
    omega
  have hlower : j ≤ κ.rowLen i := by
    by_cases hz : j = 0
    · omega
    have hprev : j - 1 < j := by omega
    have hle : abacusBead κ (j - 1) ≤ x :=
      not_lt.mp (Nat.find_min hex hprev)
    have hne : abacusBead κ (j - 1) ≠ x := fun he => h ⟨_, he⟩
    have hlt := lt_of_le_of_ne hle hne
    unfold abacusBead at hlt
    have hc : i < κ.colLen (j - 1) := by omega
    have hr := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  refine ⟨i, ?_⟩
  unfold abacusHole
  omega

theorem abacus_not_occupied_iff (κ : YoungDiagram) (x : ℤ) :
    ¬ Occupied κ x ↔ ∃ i : ℕ, abacusHole κ i = x := by
  constructor
  · intro h
    exact (abacus_occupied_or_hole κ x).resolve_left h
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact abacusBead_ne_hole κ j i (hj.trans hi.symm)

/-- A finite set of vacancies above zero is realized by a native diagram after
the common translation that puts its boundary at charge zero. -/
theorem exists_abacus_translate (occupied : ℤ → Prop)
    (low : ∀ x < 0, ¬ occupied x) (cutoff : ℕ)
    (high : ∀ x : ℤ, (cutoff : ℤ) ≤ x → occupied x) :
    ∃ κ : YoungDiagram, ∃ shift : ℕ,
      ∀ x : ℤ, Occupied κ x ↔ occupied (x + shift) := by
  classical
  let holes := (Finset.range cutoff).filter fun x : ℕ => ¬ occupied (x : ℤ)
  let h := holes.card
  let ord : Fin h ↪o ℕ := holes.orderEmbOfFin rfl
  have hor (i : Fin h) : ord i ∈ holes := Finset.orderEmbOfFin_mem _ _ _
  have hos (y : ℕ) (hy : y ∈ holes) : ∃ i, ord i = y := by
    have hm : y ∈ Set.range ord := by
      rw [Finset.range_orderEmbOfFin]
      exact hy
    exact hm
  let holeCount (y : ℕ) := ((Finset.range y).filter fun x : ℕ => ¬ occupied (x : ℤ)).card
  let beadCount (y : ℕ) := ((Finset.range y).filter fun x : ℕ => occupied (x : ℤ)).card
  have cardSplit (y : ℕ) : beadCount y + holeCount y = y := by
    simpa [beadCount, holeCount] using
      Finset.card_filter_add_card_filter_not (s := Finset.range y) (fun (x : ℕ) => occupied (x : ℤ))
  have hcount (i : Fin h) : holeCount (ord i) = i.val := by
    have hset : ((Finset.range (ord i)).filter fun x : ℕ => ¬ occupied (x : ℤ)) =
        (holes.filter fun x => x < ord i) := by
      ext y
      simp only [holes, Finset.mem_filter, Finset.mem_range]
      have hbound := Finset.mem_range.mp (Finset.mem_filter.mp (hor i)).1
      exact ⟨fun h => ⟨⟨h.1.trans hbound, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩
    have hbij : (holes.filter fun x => x < ord i).card =
        (Finset.univ.filter fun j : Fin h => j.val < i.val).card := by
      symm
      refine Finset.card_bij (fun j _ => ord j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨hor j, ord.strictMono (Finset.mem_filter.mp hj).2⟩
      · intro a _ b _ hab
        exact ord.injective hab
      · intro y hy
        obtain ⟨j, rfl⟩ := hos y (Finset.mem_filter.mp hy).1
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ord.lt_iff_lt.mp (Finset.mem_filter.mp hy).2⟩, rfl⟩
    unfold holeCount
    rw [hset, hbij, Fin.card_filter_val_lt, min_eq_right i.isLt.le]
  let shape := (List.finRange h).map fun i => beadCount (ord i.rev)
  have hshape : shape.length = h := by simp [shape]
  have hsorted : shape.SortedGE := by
    apply List.Pairwise.sortedGE
    dsimp only [shape]
    rw [List.pairwise_map]
    apply (List.pairwise_le_finRange h).imp
    intro a b hab
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.range_subset_range.mpr
    exact ord.monotone (Fin.rev_le_rev.mpr hab)
  let κ := YoungDiagram.ofRowLens shape hsorted
  have hrow (i : Fin h) : κ.rowLen i.val = beadCount (ord i.rev) := by
    have hi : i.val < shape.length := by omega
    rw [YoungDiagram.rowLen_ofRowLens (w := shape) (hw := hsorted) ⟨i.val, hi⟩]
    simp [shape]
  have hhole (i : Fin h) : abacusHole κ i.val + h = ord i.rev := by
    have hc := cardSplit (ord i.rev)
    rw [hcount] at hc
    have hrv := Fin.val_rev i
    have hi := i.isLt
    rw [abacusHole, hrow i]
    omega
  have htail (i : ℕ) (hi : h ≤ i) : abacusHole κ i = -(i : ℤ) - 1 := by
    have hz : κ.rowLen i = 0 := by
      by_contra! hne
      have hc : (i, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      obtain ⟨hlt, _⟩ := YoungDiagram.mem_ofRowLens.mp hc
      omega
    simp [abacusHole, hz]
  refine ⟨κ, h, fun x => ?_⟩
  rw [← not_iff_not, abacus_not_occupied_iff κ x]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < h
    · have hq := hhole ⟨i, hi⟩
      rw [hq]
      exact (Finset.mem_filter.mp (hor (Fin.rev ⟨i, hi⟩))).2
    · apply low
      rw [htail i (not_lt.mp hi)]
      omega
  · intro hx
    by_cases hlow : x + h < 0
    · let i := (-x - 1).toNat
      have hi : h ≤ i := by dsimp [i]; omega
      exact ⟨i, by rw [htail i hi]; dsimp [i]; omega⟩
    · let y := (x + h).toNat
      have hcast : (y : ℤ) = x + h := Int.toNat_of_nonneg (not_lt.mp hlow)
      have hy : y < cutoff := by
        by_contra! hn
        exact hx (high _ (by omega))
      have hmem : y ∈ holes := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hy, by rw [hcast]; exact hx⟩
      obtain ⟨i, hi⟩ := hos y hmem
      have hq := hhole i.rev
      rw [Fin.rev_rev, hi, hcast] at hq
      exact ⟨i.rev.val, by omega⟩

theorem isCore_iff_abacus_closed (κ : YoungDiagram) (k : ℕ) :
    IsCore k κ ↔ ∀ x : ℤ, Occupied κ x → Occupied κ (x + (k + 1 : ℤ)) := by
  constructor
  · intro core x hx
    by_contra h
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp h
    have hc : (i, j) ∈ κ := (abacusBead_lt_hole_iff κ i j).mp (by omega)
    have hg := abacus_hook_gap κ hc
    exact core (i, j) hc (by omega)
  · intro closed c hc h
    obtain ⟨i, j⟩ := c
    have hg := abacus_hook_gap κ hc
    have hocc := closed (abacusBead κ j) ⟨j, rfl⟩
    exact (abacus_not_occupied_iff κ _).mpr ⟨i, by omega⟩ hocc

private theorem abacus_occupied_of_ge_width (κ : YoungDiagram) {x : ℤ}
    (hx : (κ.rowLen 0 : ℤ) ≤ x) : Occupied κ x := by
  have hj : κ.rowLen 0 ≤ x.toNat := by omega
  refine ⟨x.toNat, ?_⟩
  rw [abacusBead_of_ge_width κ hj]
  omega

private theorem abacus_occupied_ge_neg_height (κ : YoungDiagram) {x : ℤ}
    (hx : Occupied κ x) : -(κ.colLen 0 : ℤ) ≤ x := by
  obtain ⟨j, rfl⟩ := hx
  have hj := κ.colLen_anti 0 j (Nat.zero_le j)
  unfold abacusBead
  omega

private theorem abacus_closed_add_mul (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (x : ℤ) (hx : Occupied κ x) (n : ℕ) :
    Occupied κ (x + (k + 1 : ℤ) * n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hh := (isCore_iff_abacus_closed κ k).mp core _ ih
    simpa [Nat.cast_succ, mul_add, add_assoc] using hh

/-- Every runner of a core is an upper tail, with a unique minimum. -/
theorem abacus_residue_tail (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) :
    ∃! b : ℤ, b % (k + 1 : ℤ) = r.val ∧
      ∀ x : ℤ, x % (k + 1 : ℤ) = r.val →
        (Occupied κ x ↔ b ≤ x) := by
  classical
  let K : ℤ := (k + 1 : ℤ)
  have hK : 0 < K := by dsimp [K]; omega
  let base : ℤ := -(κ.colLen 0 : ℤ)
  let P (n : ℕ) := Occupied κ (base + n) ∧ (base + n) % K = r.val
  let z : ℤ := (r.val : ℤ) + K * ((κ.rowLen 0 : ℤ) + 1)
  have hz : (κ.rowLen 0 : ℤ) ≤ z := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega)
      (show 0 ≤ (κ.rowLen 0 : ℤ) + 1 by omega)
    dsimp [z]
    omega
  have hr : (r.val : ℤ) < K := by dsimp [K]; exact_mod_cast r.isLt
  have hzr : z % K = r.val := by
    dsimp [z]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hr]
  have hbz : base ≤ z := by dsimp [base]; omega
  have hex : ∃ n : ℕ, P n := by
    refine ⟨(z - base).toNat, ?_⟩
    have heq : base + ((z - base).toNat : ℤ) = z := by omega
    simpa only [P, heq] using ⟨abacus_occupied_of_ge_width κ hz, hzr⟩
  let b : ℤ := base + Nat.find hex
  have hspec : Occupied κ b ∧ b % K = r.val := Nat.find_spec hex
  have hleast (x : ℤ) (hx : Occupied κ x) (hrx : x % K = r.val) : b ≤ x := by
    have hbase : base ≤ x := abacus_occupied_ge_neg_height κ hx
    have heq : base + ((x - base).toNat : ℤ) = x := by omega
    have hp : P (x - base).toNat := by simpa only [P, heq] using And.intro hx hrx
    have hn := Nat.find_min' hex hp
    dsimp [b]
    omega
  have htail (x : ℤ) (hrx : x % K = r.val) : Occupied κ x ↔ b ≤ x := by
    refine ⟨fun h => hleast x h hrx, ?_⟩
    intro hbx
    have hmod : Int.ModEq K b x := hspec.2.trans hrx.symm
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hmod
    have ht0 : 0 ≤ t := by
      by_contra! hn
      have hp := mul_neg_of_pos_of_neg hK hn
      omega
    have heq : x = b + K * (t.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg ht0]
      exact ht
    rw [heq]
    exact abacus_closed_add_mul κ k core b hspec.1 t.toNat
  refine ⟨b, ⟨hspec.2, htail⟩, ?_⟩
  intro c hc
  apply le_antisymm
  · exact (hc.2 b hspec.2).mp hspec.1
  · exact hleast c ((hc.2 c hc.1).mpr le_rfl) hc.1

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
