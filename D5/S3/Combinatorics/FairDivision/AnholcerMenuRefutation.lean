/- GID: D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FairDivision/AnholcerMenuRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.claim; result=D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result; claim=D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.claim
   digest: Two fixed six-turn words cannot guarantee an EFX draft on K4 under positive Borda scores. -/

/-
admission_basis: open-problem-resolution
question_answered: Anholcer et al., arXiv:2612.02800v1, Problem 7.4, first question
preregistration: https://github.com/the-omega-institute/trureturing/issues/39114
-/

import Mathlib.Data.List.MinMax
import Mathlib.Logic.Equiv.Basic

/-!
# Two-word menus for four agents and six goods

We refute the two-word assertion in the first question of Problem 7.4 of
Anholcer, Bartkowiak, Bosek and Grytczuk, arXiv:2612.02800v1.
-/

namespace D5.S3.Combinatorics.FairDivision.AnholcerMenuRefutation

/-- Each agent supplies a strict order of all six goods, best first. -/
def Profile := Fin 4 → {order : List (Fin 6) // order.Perm (List.finRange 6)}

private def score (p : Profile) (i : Fin 4) (g : Fin 6) : Nat :=
  6 - (p i).val.idxOf g

/-- At each turn record the called agent and her highest-scoring remaining good. -/
def draft (p : Profile) : List (Fin 4) → List (Fin 6) → List (Fin 4 × Fin 6)
  | [], _ => []
  | i :: word, remaining =>
    match remaining.argmax (score p i) with
    | none => []
    | some g => (i, g) :: draft p word (remaining.erase g)

private def bundle (p : Profile) (w : List (Fin 4)) (i : Fin 4) : List (Fin 6) :=
  (draft p w (List.finRange 6)).filterMap fun (j, g) => if i = j then some g else none

private def value (p : Profile) (i : Fin 4) (goods : List (Fin 6)) : Nat :=
  (goods.map (score p i)).sum

/-- Every ordered pair of distinct agents passes every single deletion from the target bundle. -/
def EFX (p : Profile) (w : List (Fin 4)) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ g ∈ bundle p w j,
    value p i (bundle p w j |>.erase g) ≤ value p i (bundle p w i)

/-- Two six-letter words fixed in advance would cover every positive Borda profile. -/
def claim : Prop :=
  ∃ left right : List (Fin 4), left.length = 6 ∧ right.length = 6 ∧
    ∀ p : Profile, EFX p left ∨ EFX p right

private def efxCheck (p : Profile) (w : List (Fin 4)) : Bool :=
  let bundles := bundle p w
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      i == j || (bundles j).all fun g =>
        decide (value p i ((bundles j).erase g) ≤ value p i (bundles i))

private theorem efxCheck_eq_true (p : Profile) (w : List (Fin 4)) :
    efxCheck p w = true ↔ EFX p w := by
  simp only [efxCheck, EFX, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [ne_eq, or_iff_not_imp_left]

private def words : Nat → List (List (Fin 4))
  | 0 => [[]]
  | n + 1 => (List.finRange 4).flatMap fun i => (words n).map (i :: ·)

private theorem mem_words {w : List (Fin 4)} : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons i w ih =>
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨w, ih, rfl⟩⟩

private def relabel (s : Equiv.Perm (Fin 4)) (p : Profile) : Profile :=
  fun i => p (s.symm i)

private theorem draft_relabel (s : Equiv.Perm (Fin 4)) (p : Profile) (w : List (Fin 4))
    (remaining : List (Fin 6)) :
    draft (relabel s p) (w.map s) remaining =
      (draft p w remaining).map (fun (i, g) => (s i, g)) := by
  induction w generalizing remaining with
  | nil => rfl
  | cons i w ih =>
    have hs : score (relabel s p) (s i) = score p i := by
      funext g
      change 6 - (p (s.symm (s i))).val.idxOf g = 6 - (p i).val.idxOf g
      rw [s.symm_apply_apply]
    simp only [List.map_cons, draft, hs]
    split <;> simp_all

private theorem bundle_relabel (s : Equiv.Perm (Fin 4)) (p : Profile) (w : List (Fin 4))
    (i : Fin 4) : bundle (relabel s p) (w.map s) (s i) = bundle p w i := by
  simp only [bundle, draft_relabel, List.filterMap_map]
  congr
  funext pair
  rcases pair with ⟨j, g⟩
  simp [s.injective.eq_iff]

private theorem efx_of_relabel (s : Equiv.Perm (Fin 4)) {p : Profile} {w : List (Fin 4)}
    (h : EFX (relabel s p) (w.map s)) : EFX p w := by
  intro i j hij
  have h' := h (s i) (s j) (fun h => hij (s.injective h))
  have hs : score (relabel s p) (s i) = score p i := by
    funext g
    change 6 - (p (s.symm (s i))).val.idxOf g = 6 - (p i).val.idxOf g
    rw [s.symm_apply_apply]
  simpa only [bundle_relabel, value, hs] using h'

private def unanimous : Profile := fun _ => ⟨List.finRange 6, List.Perm.refl _⟩

-- The unanimous profile permits only these shapes, up to agent names.
private def shapes : List (List (Fin 4)) := [[0, 1, 2, 2, 3, 3], [0, 1, 2, 3, 2, 3], [0, 1, 2, 3, 3, 2]]

private def renamings : List (Equiv.Perm (Fin 4)) :=
  (List.finRange 4).flatMap fun i =>
    ([1, 2, 3] : List (Fin 4)).flatMap fun j =>
      ([2, 3] : List (Fin 4)).map fun k =>
        ((Equiv.swap 2 k).trans (Equiv.swap 1 j)).trans (Equiv.swap 0 i)

private def namedShapes : List (List (Fin 4)) :=
  shapes.flatMap fun shape => renamings.map fun s => shape.map s

-- Rankings from the preregistered five-profile certificate, with zero-based goods.
private def panel : List Profile := [
  (fun i => if i = 0 then ⟨[0, 1, 2, 3, 4, 5], by decide⟩ else
    if i = 1 then ⟨[5, 4, 3, 0, 1, 2], by decide⟩ else
    if i = 2 then ⟨[2, 5, 0, 4, 3, 1], by decide⟩ else
    ⟨[2, 5, 0, 3, 4, 1], by decide⟩),
  (fun i => if i = 0 then ⟨[0, 1, 2, 3, 4, 5], by decide⟩ else
    if i = 1 then ⟨[5, 0, 4, 3, 1, 2], by decide⟩ else
    if i = 2 then ⟨[0, 1, 3, 5, 4, 2], by decide⟩ else
    ⟨[1, 0, 5, 4, 2, 3], by decide⟩),
  (fun i => if i = 0 then ⟨[0, 1, 2, 3, 4, 5], by decide⟩ else
    if i = 1 then ⟨[0, 1, 3, 2, 4, 5], by decide⟩ else
    if i = 2 then ⟨[1, 0, 3, 5, 4, 2], by decide⟩ else
    ⟨[3, 0, 1, 5, 4, 2], by decide⟩),
  (fun i => if i = 0 then ⟨[0, 1, 2, 3, 4, 5], by decide⟩ else
    if i = 1 then ⟨[2, 3, 4, 1, 0, 5], by decide⟩ else
    if i = 2 then ⟨[2, 1, 0, 4, 3, 5], by decide⟩ else
    ⟨[1, 0, 2, 4, 3, 5], by decide⟩),
  (fun i => if i = 0 then ⟨[0, 1, 2, 3, 4, 5], by decide⟩ else
    if i = 1 then ⟨[1, 0, 2, 5, 4, 3], by decide⟩ else
    if i = 2 then ⟨[2, 1, 5, 0, 4, 3], by decide⟩ else
    ⟨[2, 1, 0, 5, 4, 3], by decide⟩),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem unanimous_screen :
    ((words 6).all fun w => !efxCheck unanimous w || namedShapes.contains w) = true := by
  decide

private theorem shapes_fail :
    (shapes.all fun w => panel.all fun p => !efxCheck p w) = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem panel_covers :
    ((words 6).all fun w => panel.any fun p => !efxCheck p w) = true := by
  decide

private theorem ordered_pair_fails {left right : List (Fin 4)}
    (hl : left.length = 6) (hr : right.length = 6) (hu : EFX unanimous left) :
    ∃ p : Profile, ¬ EFX p left ∧ ¬ EFX p right := by
  have hlmem : left ∈ words 6 := hl ▸ mem_words
  have screen := List.all_eq_true.mp unanimous_screen left hlmem
  rw [(efxCheck_eq_true _ _).mpr hu] at screen
  have hNamed : left ∈ namedShapes := by simpa using screen
  obtain ⟨shape, hShape, hs⟩ := List.mem_flatMap.mp (show left ∈ namedShapes from hNamed)
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
  let right' := right.map s.symm
  have hRight' : right'.length = 6 := by simpa [right'] using hr
  have hmem : right' ∈ words 6 := hRight' ▸ mem_words
  obtain ⟨p, hp, hpr⟩ := List.any_eq_true.mp (List.all_eq_true.mp panel_covers right' hmem)
  have hpl := List.all_eq_true.mp (List.all_eq_true.mp shapes_fail shape hShape) p hp
  have hRightMap : right'.map s = right := by simp [right', List.map_map, Function.comp_def]
  refine ⟨relabel s p, ?_, ?_⟩
  · intro h
    rw [(efxCheck_eq_true _ _).mpr (efx_of_relabel s h)] at hpl
    contradiction
  · intro h
    rw [← hRightMap] at h
    rw [(efxCheck_eq_true _ _).mpr (efx_of_relabel s h)] at hpr
    contradiction

/-- Every proposed pair of fixed six-turn words misses a positive Borda profile. -/
theorem result : ¬ claim := by
  rintro ⟨left, right, hl, hr, cover⟩
  rcases cover unanimous with h | h
  · obtain ⟨p, hpl, hpr⟩ := ordered_pair_fails hl hr h
    exact (cover p).elim hpl hpr
  · obtain ⟨p, hpr, hpl⟩ := ordered_pair_fails hr hl h
    exact (cover p).elim hpl hpr

end D5.S3.Combinatorics.FairDivision.AnholcerMenuRefutation
