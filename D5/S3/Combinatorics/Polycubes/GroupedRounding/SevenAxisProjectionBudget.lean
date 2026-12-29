/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisProjectionBudget
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An eligible projected row order satisfies the connected-component change bound. -/
import Mathlib.Tactic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! An eligible projected row order satisfies the connected-component change bound. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenBudget

theorem least_bit_division (bits : ℕ) (positive : bits ≠ 0) :
    ∃ k q : ℕ, bits = 2^(k+1) * q + 2^k := by
  let k := Nat.find (Nat.exists_testBit_of_ne_zero positive)
  have hit : bits.testBit k = true := Nat.find_spec (Nat.exists_testBit_of_ne_zero positive)
  have absent (j : ℕ) (before : j < k) : bits.testBit j = false := by
    cases eq : bits.testBit j
    · rfl
    · exact False.elim ((Nat.find_min (Nat.exists_testBit_of_ne_zero positive) before) eq)
  have residue : bits % 2^(k+1) = 2^k := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j k with lt | eq | gt
    · simp [absent j lt, show k ≠ j by omega]
    · subst j
      simp [hit]
    · simp [show ¬j < k+1 by omega, show k ≠ j by omega]
  exact ⟨k, bits / 2^(k+1), by
    have split := Nat.mod_add_div bits (2^(k+1))
    rw [residue] at split
    omega⟩

theorem clear_least_bit (bits : ℕ) (positive : bits ≠ 0) :
    ∃ k : ℕ, bits.testBit k = true ∧
      (∀ j, (bits &&& (bits - 1)).testBit j = (bits.testBit j && decide (j ≠ k))) ∧
      bits &&& (bits ^^^ (bits - 1)) = 2^k := by
  obtain ⟨k, q, equation⟩ := least_bit_division bits positive
  have remLT : (2:ℕ)^k < 2^(k+1) := by simp [Nat.pow_succ]
  have predLT : (2:ℕ)^k-1 < 2^(k+1) := (Nat.sub_le ..).trans_lt remLT
  have splitPred : bits-1 = 2^(k+1)*q + (2^k-1) := by
    have hp := Nat.two_pow_pos k
    omega
  have bitA (j : ℕ) := congrArg (fun n : ℕ => n.testBit j) equation
  have bitB (j : ℕ) := congrArg (fun n : ℕ => n.testBit j) splitPred
  simp only [Nat.testBit_two_pow_mul_add q remLT, Nat.testBit_two_pow] at bitA
  simp only [Nat.testBit_two_pow_mul_add q predLT, Nat.testBit_two_pow_sub_one] at bitB
  have hit : bits.testBit k = true := by simpa using bitA k
  refine ⟨k, hit, ?_, ?_⟩
  · intro j
    rw [Nat.testBit_and, bitA j, bitB j]
    by_cases hi : j < k+1
    · simp only [ite_eq_left hi]
      by_cases eq : j = k
      · subst j
        simp
      · simp [eq, Ne.symm eq]
    · simp [hi, show j ≠ k by omega]
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_xor, bitA j, bitB j, Nat.testBit_two_pow]
    by_cases hi : j < k+1
    · simp only [ite_eq_left hi]
      by_cases eq : j = k
      · subst j
        simp
      · simp [Ne.symm eq]
    · simp [hi, show k ≠ j by omega]


open Finset

def verticesOf (bits : Nat) : Finset (Fin 128) :=
  univ.filter fun a => bits.testBit a.val

theorem mem_vertices (bits : Nat) (a : Fin 128) :
    a ∈ verticesOf bits ↔ bits.testBit a.val = true := by simp [verticesOf]

theorem nonempty_rows (bits : Nat) (bound : bits < 2 ^ 128) (nonzero : bits ≠ 0) :
    (verticesOf bits).Nonempty := by
  obtain ⟨index, hit⟩ := Nat.exists_testBit_of_ne_zero nonzero
  have lt : index < 128 := by
    by_contra b
    have h := Nat.ge_two_pow_of_testBit hit
    exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt b)).trans h)
  exact ⟨⟨index, lt⟩, (mem_vertices bits _).mpr hit⟩

theorem row_count_exact (limit bits : Nat) (bound : bits < 2 ^ 128) :
    rowCount limit bits = min limit (verticesOf bits).card := by
  induction limit generalizing bits with
  | zero => simp [rowCount]
  | succ limit ih =>
    by_cases empty : bits = 0
    · simp [rowCount, empty, verticesOf]
    obtain ⟨index, hit, rest, _⟩ := clear_least_bit bits empty
    have lt : index < 128 := by
      by_contra h
      exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)).trans
        (Nat.ge_two_pow_of_testBit hit))
    let first : Fin 128 := ⟨index, lt⟩
    have member : first ∈ verticesOf bits := (mem_vertices bits first).mpr hit
    have removed : verticesOf (bits &&& (bits-1)) = (verticesOf bits).erase first := by
      ext a
      simp only [mem_vertices, mem_erase, rest, Bool.and_eq_true, decide_eq_true_eq]
      rw [Fin.ne_iff_vne]
      exact and_comm
    have nextBound : bits &&& (bits-1) < 2 ^ 128 := Nat.and_le_left.trans_lt bound
    have reduced : (verticesOf (bits &&& (bits-1))).card + 1 = (verticesOf bits).card := by
      rw [removed, card_erase_add_one member]
    simp only [rowCount, beq_iff_eq, ite_eq_right empty, ih _ nextBound]
    omega


theorem columns_correct : ∀ (g : Fin 7) (a : Fin 128),
    (columnMasks[g.val]!).testBit a.val = a.val.testBit g.val := by
  decide +kernel

theorem full_mask_test (a : Fin 128) : fullMask.testBit a.val = true :=
  (Nat.testBit_two_pow_sub_one 128 a.val).trans (decide_eq_true a.isLt)

def flipped (g : Fin 7) (a : Fin 128) : Nat :=
  a.val ^^^ (1 <<< g.val)

theorem flip_equations : ∀ (g : Fin 7) (a : Fin 128),
    flipped g a < 128 ∧
      (if a.val.testBit g.val then flipped g a + (1 <<< g.val) = a.val
        else flipped g a = a.val + (1 <<< g.val)) := by decide +kernel

theorem read_or_fold (axes : List Nat) (image : Nat → Nat) (acc query : Nat) :
    (axes.foldl (fun prior g => prior ||| image g) acc).testBit query = true ↔
      acc.testBit query = true ∨ ∃ g ∈ axes, (image g).testBit query = true := by
  induction axes generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((accBit | imageBit) | ⟨g', hg', u⟩)
      · exact Or.inl accBit
      · exact Or.inr ⟨g, Or.inl rfl, imageBit⟩
      · exact Or.inr ⟨g', Or.inr hg', u⟩
    · rintro (h | ⟨g', hg', u⟩)
      · exact Or.inl (Or.inl h)
      · rcases hg' with rfl | hg'
        · exact Or.inl (Or.inr u)
        · exact Or.inr ⟨g', hg', u⟩

def shiftedNeighbors (keep rows g : Nat) : Nat :=
  if keep.testBit g then
    let high := columnMasks[g]!
    let low := fullMask ^^^ high
    (((rows &&& low) <<< (1 <<< g)) ||| ((rows &&& high) >>> (1 <<< g)))
  else 0

theorem neighbors_eq_fold (keep rows : Nat) :
    neighbors keep rows =
      (List.range 7).foldl (fun prior g => prior ||| shiftedNeighbors keep rows g) rows := by
  unfold neighbors shiftedNeighbors
  congr 1
  funext prior g
  split <;> simp

theorem neighbors_include (keep reached : Nat) (i : Nat) (h : reached.testBit i = true) :
    (neighbors keep reached).testBit i = true := by
  rw [neighbors_eq_fold, read_or_fold]
  exact Or.inl h

theorem neighbors_toggle (keep reached : Nat) (a : Fin 128) (g : Fin 7)
    (kept : keep.testBit g.val = true) (present : reached.testBit a.val = true) :
    (neighbors keep reached).testBit (flipped g a) = true := by
  rw [neighbors_eq_fold, read_or_fold]
  refine Or.inr ⟨g.val, List.mem_range.mpr g.isLt, ?_⟩
  simp only [shiftedNeighbors, kept, ite_true, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have h := (flip_equations g a).2
  cases side : a.val.testBit g.val with
  | true =>
    have eq : (1 <<< g.val) + flipped g a = a.val := by simpa [side, Nat.add_comm] using h
    exact Or.inr (by rw [eq, Nat.testBit_and, columns_correct g a, present, side]; rfl)
  | false =>
    have eq : flipped g a = a.val + (1 <<< g.val) := by simpa [side] using h
    refine Or.inl ?_
    rw [eq, Nat.add_sub_cancel, Nat.testBit_and, Nat.testBit_xor,
      full_mask_test a, columns_correct g a, side, present]
    simp


def grow (keep whole part : Nat) : Nat :=
  (neighbors keep part) &&& whole

theorem bounded_grow (keep whole part : Nat) (bounded : whole < 2^128) :
    grow keep whole part < 2^128 := Nat.and_le_right.trans_lt bounded

theorem grow_increasing (keep whole part : Nat)
    (included : verticesOf part ⊆ verticesOf whole) :
    verticesOf part ⊆ verticesOf (grow keep whole part) := by
  intro a present
  have hp := (mem_vertices part a).mp present
  have hw := (mem_vertices whole a).mp (included present)
  exact (mem_vertices _ a).mpr (by simp [grow, neighbors_include keep part a.val hp, hw])

theorem grow_in_whole (keep whole part : Nat) :
    verticesOf (grow keep whole part) ⊆ verticesOf whole := by
  intro a h
  exact (mem_vertices whole a).mpr
    ((Bool.and_eq_true_iff.mp (by simpa only [mem_vertices, grow, Nat.testBit_and] using h)).2)

theorem bounded_eq_of_vertices {x y : Nat} (bx : x < 2 ^ 128) (byy : y < 2 ^ 128)
    (same : verticesOf x = verticesOf y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 128
  · have h := Finset.ext_iff.mp same ⟨i, inside⟩
    exact Bool.eq_iff_iff.mpr (by simpa only [mem_vertices] using h)
  · have l : 128 ≤ i := Nat.le_of_not_gt inside
    rw [Nat.testBit_lt_two_pow (bx.trans_le (Nat.pow_le_pow_right (by decide) l)),
      Nat.testBit_lt_two_pow (byy.trans_le (Nat.pow_le_pow_right (by decide) l))]

theorem closure_complete (keep whole : Nat) (bounded : whole < 2^128)
    (budget part : Nat) (boundedPart : part < 2^128)
    (included : verticesOf part ⊆ verticesOf whole)
    (enough : (verticesOf whole).card ≤ (verticesOf part).card + budget) :
    let out := closeComponent keep whole budget part
    out < 2^128 ∧ verticesOf part ⊆ verticesOf out ∧ verticesOf out ⊆ verticesOf whole ∧
      grow keep whole out = out := by
  induction budget generalizing part with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le included (by omega)
    have opt : grow keep whole part = part :=
      bounded_eq_of_vertices (bounded_grow _ _ _ bounded) boundedPart
        (Finset.Subset.antisymm ((grow_in_whole _ _ _).trans (Eq.ge eq))
          (grow_increasing _ _ _ included))
    exact ⟨boundedPart, Finset.Subset.rfl, included, opt⟩
  | succ n ih =>
    let next := grow keep whole part
    have nextBound : next < 2^128 := bounded_grow _ _ _ bounded
    have inc : verticesOf part ⊆ verticesOf next := grow_increasing _ _ _ included
    have safe : verticesOf next ⊆ verticesOf whole := grow_in_whole _ _ _
    have recursion : closeComponent keep whole (n+1) part =
        if part = next then part else closeComponent keep whole n next := by
      simp only [closeComponent, beq_iff_eq, next, grow]
    dsimp only
    rw [recursion]
    by_cases identical : part = next
    · rw [ite_eq_left identical]
      exact ⟨boundedPart, Finset.Subset.rfl, included, identical.symm⟩
    · have diff : verticesOf part ≠ verticesOf next :=
        fun e => identical (bounded_eq_of_vertices boundedPart nextBound e)
      have progress := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc, diff⟩)
      obtain ⟨outBound, outLarger, outSafe, stable⟩ := ih next nextBound safe (by omega)
      rw [ite_eq_right identical]
      exact ⟨outBound, inc.trans outLarger, outSafe, stable⟩

theorem component_contains_adjacent (keep whole part : Nat) (a b : Fin 128)
    (stable : grow keep whole part = part) (inA : a ∈ verticesOf part) (inB : b ∈ verticesOf whole)
    (g : Fin 7) (kept : keep.testBit g.val = true) (adjacent : flipped g a = b.val) :
    b ∈ verticesOf part := by
  have h := neighbors_toggle keep part a g kept ((mem_vertices _ a).mp inA)
  rw [adjacent] at h
  rw [← stable]
  exact (mem_vertices _ b).mpr (by simp [grow, h, (mem_vertices whole b).mp inB])


def edgeAt (keep : Nat) (a b : Fin 128) : Prop :=
  ∃ g : Fin 7, keep.testBit g.val = true ∧ flipped g a = b.val

theorem flipped_symm : ∀ (g : Fin 7) (a b : Fin 128),
    flipped g a = b.val → flipped g b = a.val := by
  intro g a b h
  unfold flipped at *
  rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem edge_symm {keep : Nat} {a b : Fin 128} (h : edgeAt keep a b) :
    edgeAt keep b a := by
  obtain ⟨g, active, eq⟩ := h
  exact ⟨g, active, flipped_symm g a b eq⟩

theorem remainder_exact {whole part : Nat} (incl : verticesOf part ⊆ verticesOf whole) :
    verticesOf (whole ^^^ part) = verticesOf whole \ verticesOf part := by
  ext a
  simp only [mem_vertices, mem_sdiff, Nat.testBit_xor]
  have implication : part.testBit a.val = true → whole.testBit a.val = true :=
    fun h => (mem_vertices _ _).mp (incl ((mem_vertices _ _).mpr h))
  cases a₁ : whole.testBit a.val <;> cases a₂ : part.testBit a.val <;> simp_all

theorem connected_count_labels (keep bound whole : Nat)
    (size : whole < 2 ^ 128) (fuel : (verticesOf whole).card ≤ bound) :
    ∃ label : Fin 128 → Nat,
      (∀ a ∈ verticesOf whole, ∀ b ∈ verticesOf whole, edgeAt keep a b → label a = label b) ∧
      ((verticesOf whole).image label).card = connectedCount keep bound whole := by
  induction bound generalizing whole with
  | zero =>
    have empty : verticesOf whole = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    exact ⟨fun _ => 0, by simp [empty], by simp [empty, connectedCount]⟩
  | succ n ih =>
    by_cases empty : whole = 0
    · exact ⟨fun _ => 0, by simp [empty, verticesOf], by simp [empty, verticesOf, connectedCount]⟩
    obtain ⟨index, bitOn, _, seedEq⟩ := clear_least_bit whole empty
    have indexBound : index < 128 := by
      by_contra lt
      exact (not_le_of_gt size) ((Nat.pow_le_pow_right (by decide) (by omega)).trans
        (Nat.ge_two_pow_of_testBit bitOn))
    let seed := whole &&& (whole ^^^ (whole - 1))
    let part := closeComponent keep whole n seed
    let rest := whole ^^^ part
    have seedBound : seed < 2^128 := Nat.and_le_left.trans_lt size
    have included : verticesOf seed ⊆ verticesOf whole := by
      intro a ha
      simp only [mem_vertices, seed, Nat.testBit_and, Bool.and_eq_true] at ha
      exact (mem_vertices _ a).mpr ha.1
    let first : Fin 128 := ⟨index, indexBound⟩
    have root : first ∈ verticesOf seed := by
      simp [mem_vertices, first, seed, seedEq]
    have positive : 0 < (verticesOf seed).card := Finset.card_pos.mpr ⟨first, root⟩
    obtain ⟨partBound, keepsRoot, partIncluded, stable⟩ :=
      closure_complete keep whole size n seed seedBound included (by omega)
    have remaining : verticesOf rest = verticesOf whole \ verticesOf part :=
      remainder_exact partIncluded
    have restBound : rest < 2^128 := Nat.xor_lt_two_pow size partBound
    have smaller : (verticesOf rest).card ≤ n := by
      rw [remaining, Finset.card_sdiff_of_subset partIncluded]
      have partPos := Finset.card_pos.mpr ⟨first, keepsRoot root⟩
      omega
    obtain ⟨old, agree, counts⟩ := ih rest restBound smaller
    let label (a : Fin 128) : Nat := if a ∈ verticesOf part then 0 else old a + 1
    refine ⟨label, ?_, ?_⟩
    · intro a ha b hb adjacent
      have reaches {a b : Fin 128} (aPart : a ∈ verticesOf part) (bWhole : b ∈ verticesOf whole)
          (h : edgeAt keep a b) : b ∈ verticesOf part := by
        obtain ⟨g, active, eq⟩ := h
        exact component_contains_adjacent keep whole part a b stable aPart bWhole g active eq
      by_cases inA : a ∈ verticesOf part
      · simp [label, inA, reaches inA hb adjacent]
      · have inB : b ∉ verticesOf part := fun h => inA (reaches h ha (edge_symm adjacent))
        have aRest : a ∈ verticesOf rest := remaining ▸ mem_sdiff.mpr ⟨ha, inA⟩
        have bRest : b ∈ verticesOf rest := remaining ▸ mem_sdiff.mpr ⟨hb, inB⟩
        simp [label, inA, inB, agree a aRest b bRest adjacent]
    · have labels :
          (verticesOf whole).image label =
            insert 0 ((verticesOf rest).image old |>.image Nat.succ) := by
        ext value
        simp only [mem_image, mem_insert, label, remaining, mem_sdiff]
        constructor
        · rintro ⟨a, ha, rfl⟩
          by_cases inside : a ∈ verticesOf part
          · exact Or.inl (ite_eq_left inside)
          · exact Or.inr ⟨old a, ⟨a, ⟨ha, inside⟩, rfl⟩, by simp [inside, Nat.succ_eq_add_one]⟩
        · rintro (rfl | ⟨j, ⟨a, ⟨ha, no⟩, rfl⟩, rfl⟩)
          · exact ⟨first, partIncluded (keepsRoot root), ite_eq_left (keepsRoot root)⟩
          · exact ⟨a, ha, by simp [no, Nat.succ_eq_add_one]⟩
      have absent : 0 ∉ ((verticesOf rest).image old).image Nat.succ := by simp
      rw [labels, card_insert_of_notMem absent, card_image_of_injective _ Nat.succ_injective, counts]
      simp only [connectedCount, beq_iff_eq, ite_eq_right empty]
      change connectedCount keep n rest + 1 = 1 + connectedCount keep n rest
      omega

def eraseBit (g : Fin 7) (a : Nat) : Nat :=
  a &&& (127 ^^^ (1 <<< g.val))

def eraseColumn (g : Fin 7) (rows : Nat) : Nat :=
  let high := columnMasks[g.val]!
  (rows &&& (fullMask ^^^ high)) ||| ((rows &&& high) >>> (1 <<< g.val))

theorem erase_source : ∀ (g : Fin 7) (a b : Fin 128),
    eraseBit g b.val = a.val ↔
      a.val.testBit g.val = false ∧ (b.val = a.val ∨ b.val = a.val + (1 <<< g.val)) := by
  decide +kernel

theorem target_bound : ∀ (g : Fin 7) (a : Fin 128),
    a.val.testBit g.val = false → a.val + (1 <<< g.val) < 128 := by decide +kernel

theorem target_bit : ∀ (g : Fin 7) (a : Fin 128),
    (a.val + (1 <<< g.val)).testBit g.val = !a.val.testBit g.val := by decide +kernel

theorem erase_columns_correct (g : Fin 7) (rows : Nat) (size : rows < 2 ^ 128)
    (a : Fin 128) :
    (eraseColumn g rows).testBit a.val = true ↔
      ∃ b : Fin 128, rows.testBit b.val = true ∧ eraseBit g b.val = a.val := by
  simp only [eraseColumn, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, full_mask_test a, columns_correct g a, Bool.true_xor, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', erase_source]
  rw [Nat.add_comm (1 <<< g.val)]
  by_cases bitOff : a.val.testBit g.val = false
  · have bound := target_bound g a bitOff
    let lifted : Fin 128 := ⟨a.val + (1 <<< g.val), bound⟩
    have on : (columnMasks[g.val]!).testBit lifted.val = true := by
      rw [columns_correct, target_bit g a, bitOff]
      rfl
    simp only [bitOff, and_true, true_and, show (columnMasks[g.val]!).testBit
        (a.val + (1 <<< g.val)) = true from on]
    constructor
    · rintro (present | present)
      · exact ⟨a, present, Or.inl rfl⟩
      · exact ⟨lifted, present, Or.inr rfl⟩
    · rintro ⟨b, present, equal | equal⟩
      · exact Or.inl (equal ▸ present)
      · exact Or.inr (equal ▸ present)
  · have bitOn : a.val.testBit g.val = true := by cases h : a.val.testBit g.val <;> simp_all
    have no (hit : rows.testBit (a.val + (1 <<< g.val)) = true) :
        (columnMasks[g.val]!).testBit (a.val + (1 <<< g.val)) = false := by
      have bound : a.val + (1 <<< g.val) < 128 :=
        (Nat.log2_lt (show rows ≠ 0 by intro z; simp [z] at hit)).mpr size
          |>.trans_le (Nat.le_refl _) |> fun _ => by
            by_contra h
            have lower := Nat.ge_two_pow_of_testBit hit
            exact (not_le_of_gt size) ((Nat.pow_le_pow_right (by decide) (by omega)).trans lower)
      simpa [target_bit g a, bitOn] using columns_correct g ⟨_, bound⟩
    simp only [bitOn, Bool.true_eq_false, and_false, false_or, false_and, exists_false, iff_false]
    exact fun ⟨h₁, h₂⟩ => Bool.noConfusion ((no h₁).symm.trans h₂)


def projectFold (keep : Nat) (axes : List (Fin 7)) (rows : Nat) : Nat :=
  axes.foldl (fun bits g => if keep.testBit g.val then bits else eraseColumn g bits) rows

def retainFold (keep : Nat) (axes : List (Fin 7)) (a : Nat) : Nat :=
  axes.foldl (fun bits g => if keep.testBit g.val then bits else eraseBit g bits) a

theorem eraseColumn_bounded (g : Fin 7) (rows : Nat) (bound : rows < 2 ^ 128) :
    eraseColumn g rows < 2 ^ 128 := by
  unfold eraseColumn
  apply Nat.or_lt_two_pow
  · exact Nat.and_le_left.trans_lt bound
  · exact Nat.shiftRight_le _ _ |>.trans_lt (Nat.and_le_left.trans_lt bound)

theorem eraseBit_bounded (g : Fin 7) (a : Fin 128) : eraseBit g a.val < 128 :=
  Nat.and_le_left.trans_lt a.isLt

theorem project_fold_sound (keep : Nat) (axes : List (Fin 7)) (rows : Nat)
    (bound : rows < 2 ^ 128) (a : Fin 128) :
    (projectFold keep axes rows).testBit a.val = true ↔
      ∃ b : Fin 128, rows.testBit b.val = true ∧ retainFold keep axes b.val = a.val := by
  induction axes generalizing rows with
  | nil =>
    simp only [projectFold, retainFold, List.foldl_nil]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, h, eq⟩ => eq ▸ h⟩
  | cons g tail ih =>
    unfold projectFold retainFold
    simp only [List.foldl_cons]
    by_cases kept : keep.testBit g.val = true
    · simpa only [kept, ite_true, projectFold, retainFold] using ih rows bound
    · simp only [kept]
      change (projectFold keep tail (eraseColumn g rows)).testBit a.val = true ↔
        ∃ b : Fin 128, rows.testBit b.val = true ∧
          retainFold keep tail (eraseBit g b.val) = a.val
      rw [ih _ (eraseColumn_bounded g rows bound)]
      constructor
      · rintro ⟨mid, member, endpoint⟩
        obtain ⟨b, start, eq⟩ := (erase_columns_correct g rows bound mid).mp member
        exact ⟨b, start, (congrArg (retainFold keep tail) eq).trans endpoint⟩
      · rintro ⟨b, start, endpoint⟩
        let mid : Fin 128 := ⟨eraseBit g b.val, eraseBit_bounded g b⟩
        exact ⟨mid, (erase_columns_correct g rows bound mid).mpr ⟨b, start, rfl⟩, endpoint⟩

theorem retain_fold_exact : ∀ (keep a : Fin 128),
    retainFold keep.val (List.finRange 7) a.val = a.val &&& keep.val := by
  decide +kernel

theorem project_exact (rows : Nat) (bound : rows < 2 ^ 128) (keep a : Fin 128) :
    (projectFold keep.val (List.finRange 7) rows).testBit a.val = true ↔
      ∃ b : Fin 128, rows.testBit b.val = true ∧ b.val &&& keep.val = a.val := by
  simpa only [retain_fold_exact keep] using project_fold_sound keep.val (List.finRange 7) rows bound a

def readMask (mask : Fin 128) (axis : Fin 7) : Bool :=
  mask.val.testBit axis.val

theorem labels_le_crossings_add_one {n : ℕ} {α : Type*} [DecidableEq α]
    (labels : Fin (n + 1) → α) (crossings : Finset (Fin n))
    (hit : ∀ i, labels i.castSucc ≠ labels i.succ → i ∈ crossings) :
    (univ.image labels).card ≤ crossings.card + 1 := by
  let starts : Finset (Fin (n + 1)) := insert 0 (crossings.image Fin.succ)
  have trace (i : Fin (n + 1)) : labels i ∈ starts.image labels := by
    induction i using Fin.induction with
    | zero => exact mem_image_of_mem labels (mem_insert_self _ _)
    | succ i previous =>
      by_cases same : labels i.castSucc = labels i.succ
      · exact same ▸ previous
      · exact mem_image_of_mem labels (mem_insert_of_mem (mem_image_of_mem Fin.succ (hit i same)))
  have subset : univ.image labels ⊆ starts.image labels := by
    intro a found
    obtain ⟨i, _, rfl⟩ := mem_image.mp found
    exact trace i
  exact (card_le_card subset).trans (card_image_le.trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)))

def hammingStep {n : ℕ} {G : Type*} [Fintype G]
    (bits : Fin (n + 1) → G → Bool) (i : Fin n) : ℕ :=
  ∑ g, if bits i.castSucc g ≠ bits i.succ g then 1 else 0

theorem one_bit_partition_budget {n : ℕ} {G α : Type*}
    [Fintype G] [DecidableEq α] [DecidableEq (G → Bool)]
    (bits : Fin (n + 1) → G → Bool) (labels : Fin (n + 1) → α)
    (limit : G → ℕ)
    (per_column : ∀ g : G, (univ.filter fun i : Fin n => bits i.castSucc g ≠ bits i.succ g).card ≤ limit g)
    (agree : ∀ i, hammingStep bits i ≤ 1 → labels i.castSucc = labels i.succ) :
    ((univ.image bits).card - 1) + ((univ.image labels).card - 1) ≤ ∑ g, limit g := by
  classical
  let cuts (t : Nat) : Finset (Fin n) := univ.filter fun i => t < hammingStep bits i
  have cross (i : Fin n) (different : bits i.castSucc ≠ bits i.succ) : i ∈ cuts 0 := by
    have ⟨g, changed⟩ : ∃ g, bits i.castSucc g ≠ bits i.succ g := by
      by_contra! noChange
      exact different (funext noChange)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold hammingStep
    have term : (if bits i.castSucc g ≠ bits i.succ g then 1 else 0 : ℕ) ≤
        ∑ j, if bits i.castSucc j ≠ bits i.succ j then 1 else 0 :=
      single_le_sum (f := fun j => if bits i.castSucc j ≠ bits i.succ j then 1 else 0)
        (fun j _ => Nat.zero_le _) (mem_univ g)
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [ite_eq_left changed] using term)
  have zero := labels_le_crossings_add_one bits (cuts 0) cross
  have one := labels_le_crossings_add_one labels (cuts 1) (fun i changed =>
    mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge (fun small => changed (agree i small))⟩)
  calc
    _ ≤ (cuts 0).card + (cuts 1).card := by omega
    _ = ∑ i : Fin n, ((if 0 < hammingStep bits i then 1 else 0) +
        (if 1 < hammingStep bits i then 1 else 0)) := by
      rw [sum_add_distrib]
      exact congrArg₂ (· + ·)
        (sum_boole (R := ℕ) (fun i : Fin n => 0 < hammingStep bits i) univ).symm
        (sum_boole (R := ℕ) (fun i : Fin n => 1 < hammingStep bits i) univ).symm
    _ ≤ ∑ i : Fin n, hammingStep bits i := by
      apply sum_le_sum
      intro i _
      split <;> split <;> omega
    _ = ∑ g : G, (univ.filter fun i : Fin n => bits i.castSucc g ≠ bits i.succ g).card := by
      unfold hammingStep
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      exact sum_boole (R := ℕ) (fun i : Fin n => bits i.castSucc g ≠ bits i.succ g) univ
    _ ≤ ∑ g : G, limit g := sum_le_sum (fun g _ => per_column g)


theorem one_bit_or_equal {G : Type*} [Fintype G] [DecidableEq G]
    (x y : G → Bool) (small : (univ.filter fun g => x g ≠ y g).card ≤ 1) :
    x = y ∨ ∃ g, Function.update x g (!(x g)) = y := by
  classical
  by_cases same : x = y
  · exact Or.inl same
  · have ⟨g, hg⟩ : ∃ g, x g ≠ y g := by
      by_contra! eq
      exact same (funext eq)
    let differences := univ.filter fun i => x i ≠ y i
    have found : g ∈ differences := mem_filter.mpr ⟨mem_univ _, hg⟩
    refine Or.inr ⟨g, ?_⟩
    funext i
    by_cases eq : i = g
    · subst i
      rw [Function.update_self]
      cases hx : x g <;> cases hy : y g <;> simp_all
    · rw [Function.update_of_ne eq]
      by_contra changed
      have contained : ({i,g} : Finset G) ⊆ differences := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, changed⟩
        · exact found
      have two := card_le_card contained
      have card : ({i,g} : Finset G).card = 2 := by simp [eq]
      change differences.card ≤ 1 at small
      omega




theorem popFast_correct : ∀ keep : Fin 128,
    popFast keep.val = (univ.filter fun g : Fin 7 => keep.val.testBit g.val = true).card := by
  decide +kernel

theorem flip_bits : ∀ (g x : Fin 7) (a : Fin 128),
    (flipped g a).testBit x.val = if x = g then !a.val.testBit x.val else a.val.testBit x.val := by
  decide +kernel

theorem bits_inj : Function.Injective readMask := by
  have unique : ∀ a b : Fin 128, (∀ g : Fin 7, readMask a g = readMask b g) → a = b := by
    decide +kernel
  intro a b eq
  exact unique a b (congrFun eq)

theorem image_card_bits {n : Nat} (path : Fin (n+1) → Fin 128) :
    (univ.image (readMask ∘ path)).card = (univ.image path).card := by
  rw [← image_image, card_image_of_injective _ bits_inj]

theorem path_bound {n : Nat} (path : Fin (n+1) → Fin 128) (keep : Fin 128)
    (constraint : ∀ g, (univ.filter fun i : Fin n =>
      readMask (path i.castSucc) g ≠ readMask (path i.succ) g).card ≤
      if readMask keep g then 2 else 0) (label : Fin 128 → Nat)
    (nearly : ∀ i, hammingStep (readMask ∘ path) i ≤ 1 → label (path i.castSucc) = label (path i.succ)) :
    ((univ.image path).card - 1) + (((univ.image path).image label).card - 1) ≤
      2 * popFast keep.val := by
  classical
  have h := one_bit_partition_budget (readMask ∘ path) (label ∘ path)
    (fun g => if readMask keep g then 2 else 0) constraint nearly
  rw [image_card_bits, ← image_image] at h
  have num : (∑ g : Fin 7, if readMask keep g then 2 else 0 : Nat) = 2 * popFast keep.val := by
    calc
      _ = ∑ g ∈ univ.filter (fun g : Fin 7 => readMask keep g = true), (2 : Nat) := by rw [sum_filter]
      _ = _ := by simp [popFast_correct, readMask, Nat.mul_comm] <;> rfl
  rwa [num] at h

theorem packed_budget_sound {n : Nat} (path : Fin (n+1) → Fin 128)
    (packed : Nat) (keep : Fin 128)
    (projectionBound : projectedBits packed keep.val < 2 ^ 128)
    (full : univ.image path = verticesOf (projectedBits packed keep.val))
    (regular : ∀ g : Fin 7, readMask keep g = true →
      (univ.filter fun i : Fin n => readMask (path i.castSucc) g ≠ readMask (path i.succ) g).card ≤ 2)
    (inactive : ∀ g : Fin 7, readMask keep g = false → ∀ i, readMask (path i) g = false) :
    axisBudgetPasses packed keep.val = true := by
  let projection := projectedBits packed keep.val
  let limit := 2 * popFast keep.val
  have caps (g : Fin 7) : (univ.filter fun i : Fin n =>
      readMask (path i.castSucc) g ≠ readMask (path i.succ) g).card ≤
      if readMask keep g then 2 else 0 := by
    cases h : readMask keep g with
    | true => simpa only [h, ite_true] using regular g h
    | false =>
      simp [inactive g h]
  have few : (verticesOf projection).card ≤ limit + 1 := by
    have h := path_bound path keep caps (fun _ => 0) (fun _ _ => rfl)
    rw [full] at h
    change (verticesOf projection).card - 1 + _ ≤ limit at h
    omega
  obtain ⟨label, adjacent, count⟩ := connected_count_labels keep.val (limit + 1)
    projection projectionBound few
  have agreement (i : Fin n) (close : hammingStep (readMask ∘ path) i ≤ 1) :
      label (path i.castSucc) = label (path i.succ) := by
    have small : (univ.filter fun g => readMask (path i.castSucc) g ≠
        readMask (path i.succ) g).card ≤ 1 := by
      have sum := sum_boole (R := Nat) (fun g : Fin 7 => readMask (path i.castSucc) g ≠ readMask (path i.succ) g) univ
      simp only [Nat.cast_id] at sum
      rw [← sum]
      exact close
    rcases one_bit_or_equal (readMask (path i.castSucc)) (readMask (path i.succ)) small with same | ⟨g, toggles⟩
    · rw [bits_inj same]
    · have different : readMask (path i.castSucc) g ≠ readMask (path i.succ) g := by
        have h := congrFun toggles g
        rw [Function.update_self] at h
        rw [← h]
        cases readMask (path i.castSucc) g <;> decide
      have kept : readMask keep g = true := by
        cases h : readMask keep g
        · exact False.elim (different ((inactive g h _).trans (inactive g h _).symm))
        · rfl
      let x := path i.castSucc
      let y := path i.succ
      let flippedX : Fin 128 := ⟨flipped g x, (flip_equations g x).1⟩
      have flippedEq : readMask flippedX = Function.update (readMask x) g (!(readMask x g)) := by
        funext coordinate
        change (flipped g x).testBit coordinate.val = _
        rw [flip_bits]
        by_cases equal : coordinate = g
        · simp [equal, readMask]
        · simp [equal, readMask]
      have edge : edgeAt keep.val x y :=
        ⟨g, kept, congrArg Fin.val (bits_inj (flippedEq.trans toggles))⟩
      exact adjacent x (full ▸ mem_image_of_mem path (mem_univ _))
        y (full ▸ mem_image_of_mem path (mem_univ _)) edge
  have cost := path_bound path keep caps label agreement
  rw [full, count] at cost
  unfold axisBudgetPasses
  change (if limit + 1 < rowCount (limit+2) projection then false else decide (limit ≥
    rowCount (limit+2) projection-1 + (connectedCount keep.val (limit+1) projection-1))) = true
  rw [row_count_exact _ _ projectionBound, min_eq_right (by omega : (verticesOf projection).card ≤ limit+2)]
  simp only [show ¬ limit+1 < (verticesOf projection).card by omega, ite_false, ge_iff_le, decide_eq_true_eq]
  exact cost

end SevenBudget
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
