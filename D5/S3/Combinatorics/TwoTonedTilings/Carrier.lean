/- GID: D5/S3/Combinatorics/TwoTonedTilings/Carrier
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TwoTonedTilings/Carrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted two-toned boards with a prescribed terminal white suffix. -/

import Mathlib.SetTheory.Cardinal.Finite

/-! Davis and Simay, Definitions 1.1 and 2.1. -/

namespace D5.S3.Combinatorics.TwoTonedTilings

abbrev White := List Nat

def mass (weight : α → Nat) (xs : List α) : Nat :=
  (xs.map weight).sum

@[simp] theorem mass_nil (weight : α → Nat) : mass weight [] = 0 := rfl

@[simp] theorem mass_cons (weight : α → Nat) (x : α) (xs : List α) :
    mass weight (x :: xs) = weight x + mass weight xs := rfl

@[simp] theorem mass_append (weight : α → Nat) (xs ys : List α) :
    mass weight (xs ++ ys) = mass weight xs + mass weight ys := by
  simp [mass, List.sum_append]

theorem mass_map (weight : β → Nat) (f : α → β) (xs : List α) :
    mass weight (xs.map f) = mass (weight ∘ f) xs := by
  simp [mass, List.map_map]

theorem mass_one (xs : List α) : mass (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

private theorem mass_zero (xs : List α) : mass (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Total physical length of a block of white tiles. -/
def whiteLength (ws : White) : Nat := mass Nat.succ ws

theorem whiteLength_cons (a : Nat) (ws : White) :
    whiteLength (a :: ws) = a + 1 + whiteLength ws := rfl

/-- A first block followed by more blocks, with a separator before each later block. -/
abbrev Sections (α : Type) := List α × List (List α)

def join : List α → List (List α) → List (Option α)
  | first, [] => first.map some
  | first, next :: rest => first.map some ++ none :: join next rest

def split : List (Option α) → Sections α
  | [] => ([], [])
  | some a :: xs => let (first, rest) := split xs; (a :: first, rest)
  | none :: xs => let (first, rest) := split xs; ([], first :: rest)

private theorem join_cons (a : α) (first : List α) (rest : List (List α)) :
    join (a :: first) rest = some a :: join first rest := by
  cases rest <;> rfl

@[simp] theorem join_split (xs : List (Option α)) :
    join (split xs).1 (split xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> cases hs : split xs <;> simp_all [split, join_cons, join]

theorem split_map_append (first : List α) (xs : List (Option α)) :
    split (first.map some ++ xs) = (first ++ (split xs).1, (split xs).2) := by
  induction first with
  | nil => simp
  | cons a first ih => simp [split, ih]

@[simp] theorem split_join (first : List α) (rest : List (List α)) :
    split (join first rest) = (first, rest) := by
  induction rest generalizing first with
  | nil => simpa [join, split] using split_map_append first []
  | cons next rest ih => simp [join, split_map_append, split, ih]

def sectionsEquiv (α : Type) : Sections α ≃ List (Option α) where
  toFun x := join x.1 x.2
  invFun := split
  left_inv := by rintro ⟨first, rest⟩; exact split_join first rest
  right_inv := join_split

def separatedWeight (weight : α → Nat) (separator : Nat) : Option α → Nat
  | none => separator
  | some a => weight a

theorem join_mass (weight : α → Nat) (separator : Nat)
    (first : List α) (rest : List (List α)) :
    mass (separatedWeight weight separator) (join first rest) =
      mass weight first + mass (fun bs => separator + mass weight bs) rest := by
  induction rest generalizing first with
  | nil => simp [join, mass_map, Function.comp_def, separatedWeight]
  | cons next rest ih =>
    simp [join, mass_map, Function.comp_def, separatedWeight, ih, Nat.add_assoc]

def tileWeight : Option Nat → Nat := separatedWeight Nat.succ 1

def redCount (xs : List (Option Nat)) : Nat :=
  mass (separatedWeight (fun _ => 0) 1) xs

def hasWhiteSuffix (s : Nat) (xs : List (Option Nat)) : Prop :=
  ∃ start : List (Option Nat), ∃ tail : White,
    tail.length = s ∧ xs = start ++ tail.map some

/-- Literal two-toned tilings from Definition 2.1. The final `s` tiles are
white, each with its full positive length included in the physical length. -/
def Tiling (s r m : Nat) :=
  {xs : List (Option Nat) //
    redCount xs = r ∧ mass tileWeight xs = m + r + s ∧ hasWhiteSuffix s xs}

def cutSuffix (s : Nat) (xs : List (Option Nat)) : List (Option Nat) × White :=
  (xs.take (xs.length - s), (xs.drop (xs.length - s)).map fun a => a.getD 0)

theorem cutSuffix_append (start : List (Option Nat)) (tail : White) :
    cutSuffix tail.length (start ++ tail.map some) = (start, tail) := by
  simp [cutSuffix, List.map_map, Function.comp_def]

theorem mass_succ (tail : White) : whiteLength tail = tail.length + tail.sum := by
  induction tail with
  | nil => rfl
  | cons a tail ih =>
    simp [whiteLength_cons, ih]
    omega

theorem redCount_append (start : List (Option Nat)) (tail : White) :
    redCount (start ++ tail.map some) = redCount start := by
  simp [redCount, mass_map, separatedWeight, Function.comp_def, mass_zero]

theorem reds_join (first : White) (rest : List White) :
    redCount (join first rest) = rest.length := by
  rw [redCount, join_mass]
  simp [mass_zero, mass_one]

theorem length_append_tail (start : List (Option Nat)) (tail : White) :
    mass tileWeight (start ++ tail.map some) = mass tileWeight start + whiteLength tail := by
  simp [tileWeight, mass_map, separatedWeight, Function.comp_def, whiteLength]


private theorem length_le_tileWeight (xs : List (Option Nat)) :
    xs.length ≤ mass tileWeight xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 1 ≤ tileWeight x := by cases x <;> simp [tileWeight, separatedWeight]
    rw [List.length_cons, mass_cons]
    omega

private theorem tileWeight_get_le (xs : List (Option Nat)) (j : Fin xs.length) :
    tileWeight (xs.get j) ≤ mass tileWeight xs := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Nat.le_add_right _ _
    · exact (ih i).trans (Nat.le_add_left _ _)

private def tileCode (bound : Nat) (x : Option Nat) (h : tileWeight x ≤ bound) :
    Option (Fin bound) :=
  x.pmap (fun a ha => ⟨a, ha⟩) (by
    intro a ha
    cases x <;> simp_all [tileWeight, separatedWeight])

private theorem tileCode_map (bound : Nat) (x : Option Nat) (h : tileWeight x ≤ bound) :
    (tileCode bound x h).map Fin.val = x := by
  cases x <;> rfl

instance (s r m : Nat) : Finite (Tiling s r m) := by
  let bound := m + r + s
  let encode (t : Tiling s r m) :
      Σ len : Fin (bound + 1), Fin len.val → Option (Fin bound) :=
    ⟨⟨t.val.length, by
        have ht := length_le_tileWeight t.val
        rw [t.property.2.1] at ht
        omega⟩, fun j => tileCode bound (t.val.get j) (by
      simpa only [bound, t.property.2.1] using tileWeight_get_le t.val j)⟩
  let decode (code : Σ len : Fin (bound + 1), Fin len.val → Option (Fin bound)) :
      List (Option Nat) := List.ofFn (fun j => (code.2 j).map Fin.val)
  have h (t : Tiling s r m) : decode (encode t) = t.val := by
    simp only [decode, encode, tileCode_map, List.ofFn_get]
  exact Finite.of_injective encode fun t u he => Subtype.ext ((h t).symm.trans
    ((congrArg decode he).trans (h u)))

/-- The count in Definition 2.1. -/
noncomputable def a (s r m : Nat) : Nat := Nat.card (Tiling s r m)

end D5.S3.Combinatorics.TwoTonedTilings
