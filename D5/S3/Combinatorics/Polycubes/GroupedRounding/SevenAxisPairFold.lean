/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisPairFold
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The symmetric triangular pair fold returns each selected price minimum. -/
import Mathlib.Tactic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! The symmetric triangular pair fold returns each selected price minimum. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenPairFold
set_option maxHeartbeats 1500000

def rowPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => (a :: rest).map (fun b => (a,b)) ++ rowPairs rest

theorem fold_pairs (ordinary axis : Nat) (rows : List Nat) (state : State) :
    rowsFold ordinary axis rows state =
      (rowPairs rows).foldl (fun acc (a,b) => ingest ordinary axis a b acc) state := by
  induction rows generalizing state with
  | nil => rfl
  | cons a rest ih =>
    rw [rowPairs, rowsFold, List.foldl_append, List.foldl_map, ih]

theorem pair_member_order (rows : List Nat) {a b : Nat} (ha : a ∈ rows) (hb : b ∈ rows) :
    (a,b) ∈ rowPairs rows ∨ (b,a) ∈ rowPairs rows := by
  induction rows with
  | nil => simp at ha
  | cons x tail ih =>
    rcases List.mem_cons.mp ha with rfl | first
    · exact Or.inl (by
        rw [rowPairs]; exact List.mem_append_left _ (List.mem_map_of_mem hb))
    rcases List.mem_cons.mp hb with rfl | second
    · exact Or.inr (by
        rw [rowPairs]; exact List.mem_append_left _ (List.mem_map_of_mem ha))
    rcases ih first second with before | after
    · exact Or.inl (by rw [rowPairs]; exact List.mem_append_right _ before)
    · exact Or.inr (by rw [rowPairs]; exact List.mem_append_right _ after)

theorem actual_rows (rows : List Nat) {a b : Nat} (pair : (a,b) ∈ rowPairs rows) :
    a ∈ rows ∧ b ∈ rows := by
  induction rows with
  | nil => simp [rowPairs] at pair
  | cons x tail ih =>
    rw [rowPairs, List.mem_append] at pair
    rcases pair with first | second
    · obtain ⟨y, present, eq⟩ := List.mem_map.mp first
      cases eq
      exact ⟨by simp, present⟩
    · exact ⟨List.mem_cons_of_mem _ (ih second).1, List.mem_cons_of_mem _ (ih second).2⟩

def classOf (axis a b : Nat) : Nat :=
  ((a >>> axis) &&& 1) + ((b >>> axis) &&& 1)

def entry (ordinary a b : Nat) : Lines :=
  let slope := popFast (ordinary &&& a &&& b)
  let intercept := 10 - popFast (ordinary &&& (127 ^^^ (a ||| b)))
  let parity := popFast a % 2 + popFast b % 2
  let base := 16 * slope + intercept
  (base, base - 1 - parity, base - 3 + parity)

def column (category : Fin 3) (state : State) : Lines :=
  if category.val = 0 then state.1 else if category.val = 1 then state.2.1 else state.2.2

def cell (layer : Fin 3) (line : Lines) : Nat :=
  if layer.val = 0 then line.1 else if layer.val = 1 then line.2.1 else line.2.2

theorem class_bound (axis a b : Nat) : classOf axis a b < 3 := by
  unfold classOf
  have l := Nat.and_le_right (n := a >>> axis) (m := 1)
  have r := Nat.and_le_right (n := b >>> axis) (m := 1)
  omega

theorem update_cell_core (state : State) (value : Lines) (c category layer : Fin 3) :
    cell layer (column category (update state c.val value)) =
      if c.val = category.val then min (cell layer (column category state)) (cell layer value)
      else cell layer (column category state) := by
  fin_cases c <;> fin_cases category <;> fin_cases layer <;> rfl

theorem update_cell (ordinary axis a b : Nat) (state : State) (category layer : Fin 3) :
    cell layer (column category (ingest ordinary axis a b state)) =
      if classOf axis a b = category.val then
        min (cell layer (column category state)) (cell layer (entry ordinary a b))
      else cell layer (column category state) := by
  change cell layer (column category (update state (classOf axis a b) (entry ordinary a b))) = _
  exact update_cell_core state (entry ordinary a b) ⟨_, class_bound axis a b⟩ category layer

theorem fold_cell (ordinary axis : Nat) (pairs : List (Nat × Nat)) (state : State)
    (category layer : Fin 3) :
    cell layer (column category (pairs.foldl (fun acc (a,b) => ingest ordinary axis a b acc) state)) =
      ((pairs.filter (fun (a,b) => classOf axis a b == category.val)).map fun (a,b) =>
        cell layer (entry ordinary a b)).foldl min (cell layer (column category state)) := by
  induction pairs generalizing state with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    simp only [List.foldl_cons, ih, update_cell, List.filter_cons, beq_iff_eq]
    split <;> simp_all

theorem swap_entry (ordinary a b : Nat) : entry ordinary a b = entry ordinary b a := by
  unfold entry
  rw [Nat.and_assoc ordinary a b, Nat.and_assoc ordinary b a, Nat.and_comm a b, Nat.or_comm a b,
    Nat.add_comm (popFast a % 2) (popFast b % 2)]


theorem fold_min_spec (values : List Nat) (initial : Nat) :
    (values.foldl min initial ∈ initial :: values) ∧
      (∀ y ∈ initial :: values, values.foldl min initial ≤ y) := by
  induction values generalizing initial with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨chosen, least⟩ := ih (min initial y)
    rw [List.foldl_cons]
    constructor
    · rcases List.mem_cons.mp chosen with first | rest
      · rcases le_total initial y with h | h
        · exact List.mem_cons.mpr (Or.inl (first.trans (min_eq_left h)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (first.trans (min_eq_right h)))))
      · simp [rest]
    · intro z inside
      have belowMin := least (min initial y) (by simp)
      rcases List.mem_cons.mp inside with rfl | inside
      · exact belowMin.trans (min_le_left ..)
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact belowMin.trans (min_le_right ..)
        · exact least _ (by simp [inside])

theorem fold_min_nonempty (values : List Nat) (initial : Nat)
    (below : ∃ v ∈ values, v < initial) :
    IsLeast {n : Nat | n ∈ values} (values.foldl min initial) := by
  obtain ⟨chosen, least⟩ := fold_min_spec values initial
  obtain ⟨w, mem, lt⟩ := below
  have notInitial : values.foldl min initial ≠ initial :=
    fun eq => (not_le_of_gt lt) (eq ▸ least w (by simp [mem]))
  exact ⟨(List.mem_cons.mp chosen).resolve_left notInitial,
    fun y hy => least y (List.mem_cons_of_mem _ hy)⟩

theorem display_bit : ∀ (a : Fin 128) (g : Fin 7),
    (a.val >>> g.val) &&& 1 = (a.val.testBit g.val).toNat := by decide +kernel

theorem class_swaps (g a b : Nat) : classOf g a b = classOf g b a := by
  simp [classOf, Nat.add_comm]

def inputs (rows : List Nat) (axis : Nat) (category : Fin 3) : List (Nat × Nat) :=
  (rowPairs rows).filter (fun (a,b) => classOf axis a b == category.val)

def cellKey (ordinary axis : Nat) (rows : List Nat) (category layer : Fin 3) : Nat :=
  cell layer (column category (rowsFold ordinary axis rows ((255,255,255),(255,255,255),(255,255,255))))

theorem codes_of_pairs (ordinary axis : Nat) (rows : List Nat) (category layer : Fin 3) :
    cellKey ordinary axis rows category layer =
      ((inputs rows axis category).map fun (a,b) => cell layer (entry ordinary a b)).foldl min 255 := by
  simp only [cellKey, fold_pairs, fold_cell, inputs]
  congr
  fin_cases category <;> fin_cases layer <;> rfl

theorem price_candidates (ordinary axis : Nat) (rows : List Nat) (category layer : Fin 3)
    (value : Nat) :
    value ∈ (inputs rows axis category).map (fun (a,b) => cell layer (entry ordinary a b)) ↔
      ∃ a ∈ rows, ∃ b ∈ rows, classOf axis a b = category.val ∧ value = cell layer (entry ordinary a b) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp h
    simp only [inputs, List.mem_filter, beq_iff_eq] at hp
    have mem := actual_rows rows hp.1
    exact ⟨a, mem.1, b, mem.2, hp.2, rfl⟩
  · rintro ⟨a, ha, b, hb, categoryEq, rfl⟩
    rcases pair_member_order rows ha hb with one | other
    · exact List.mem_map.mpr ⟨(a,b), (List.mem_filter.mpr ⟨one, beq_iff_eq.mpr categoryEq⟩), rfl⟩
    · have hit : (b,a) ∈ inputs rows axis category :=
        List.mem_filter.mpr ⟨other, beq_iff_eq.mpr ((class_swaps axis b a).trans categoryEq)⟩
      exact List.mem_map.mpr ⟨(b,a), hit, congrArg (cell layer) (swap_entry ordinary b a)⟩

theorem price_entry_bounded : ∀ (ordinary a b : Fin 128) (layer : Fin 3),
    cell layer (entry ordinary.val a.val b.val) < 128 := by
  intro ordinary a b layer
  have popBound : ∀ a : Fin 128, popFast a.val ≤ 7 := by decide +kernel
  have slopeBound : popFast (ordinary.val &&& a.val &&& b.val) ≤ 7 :=
    popBound ⟨_, Nat.and_le_right.trans_lt b.isLt⟩
  have parityBound (value : Nat) : value % 2 ≤ 1 := by omega
  fin_cases layer <;> simp only [cell, entry, ite_true, ite_false, zero_ne_one,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;>
    have l := parityBound (popFast a.val) <;>
    have r := parityBound (popFast b.val) <;> omega

theorem cellKey_min (ordinary : Fin 128) (axis : Fin 7) (rows : List Nat) (side layer : Fin 3)
    (bounded : ∀ a ∈ rows, a < 128)
    (both : ∀ bit : Bool, ∃ a ∈ rows, a.testBit axis.val = bit) :
    IsLeast {value : Nat | ∃ a ∈ rows, ∃ b ∈ rows,
      classOf axis.val a b = side.val ∧ value = cell layer (entry ordinary.val a b)}
      (cellKey ordinary.val axis.val rows side layer) := by
  rw [codes_of_pairs]
  let values := (inputs rows axis.val side).map (fun (a,b) => cell layer (entry ordinary.val a b))
  have inhabit : ∃ a ∈ rows, ∃ b ∈ rows, classOf axis.val a b = side.val := by
    obtain ⟨lo, loMem, loBit⟩ := both false
    obtain ⟨hi, hiMem, hiBit⟩ := both true
    have loDigit : (lo >>> axis.val) &&& 1 = 0 := by
      simpa [loBit] using display_bit ⟨lo, bounded lo loMem⟩ axis
    have hiDigit : (hi >>> axis.val) &&& 1 = 1 := by
      simpa [hiBit] using display_bit ⟨hi, bounded hi hiMem⟩ axis
    fin_cases side
    · exact ⟨lo, loMem, lo, loMem, by simp [classOf, loDigit]⟩
    · exact ⟨lo, loMem, hi, hiMem, by simp [classOf, loDigit, hiDigit]⟩
    · exact ⟨hi, hiMem, hi, hiMem, by simp [classOf, hiDigit]⟩
  obtain ⟨a, ha, b, hb, hs⟩ := inhabit
  have bw : cell layer (entry ordinary.val a b) < 128 :=
    price_entry_bounded ordinary ⟨a, bounded a ha⟩ ⟨b, bounded b hb⟩ layer
  have hit : cell layer (entry ordinary.val a b) ∈ values :=
    (price_candidates _ _ _ _ _ _).mpr ⟨a, ha, b, hb, hs, rfl⟩
  have best := fold_min_nonempty values 255 ⟨_, hit, bw.trans (by decide)⟩
  change IsLeast _ (values.foldl min 255)
  exact ⟨(price_candidates _ _ _ _ _ _).mp best.1,
    fun v hv => best.2 ((price_candidates _ _ _ _ _ _).mpr hv)⟩

end SevenPairFold
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
