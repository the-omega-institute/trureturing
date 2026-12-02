/- GID: D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome
   generality: G
   mirror-B: D5/B/S3/Combinatorics/OddIndependence/OddCubeSyndrome
   mirror-E: none(waiver:odd-grid-conjecture-twenty-eight)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite, mathlib/module/Mathlib.Data.Fintype.EquivFin, mathlib/module/Mathlib.SetTheory.Cardinal.Finite, mathlib/module/Mathlib.Data.ZMod.Basic, mathlib/module/Mathlib.GroupTheory.Coset.Basic, mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Odd-independent subsets of even binary cubes from the parity and syndrome checks. -/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.InformationTheory.Hamming

/-! The finite parity and syndrome construction for arXiv:2510.01897v1, Conjecture 28. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit

variable {n r : ℕ}

/-- The binary cube on words, with Mathlib Hamming distance as its adjacency. -/
def cube (n : ℕ) : SimpleGraph (Word n) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => (hammingDist_comm y x).trans h⟩
  loopless := ⟨fun x => by simp⟩

theorem adj_iff_one_coordinate {x y : Word n} :
    (cube n).Adj x y ↔
      ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j := by
  change (univ.filter fun i : Fin n => x i ≠ y i).card = 1 ↔ _
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem (j : Fin n) : x j ≠ y j ↔ j = i := by
      simpa using (Finset.ext_iff.mp hi j)
    exact ⟨i, (hmem i).2 rfl, fun j hj => not_ne_iff.mp (hj ∘ (hmem j).1)⟩
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj, hrest j hj]

private theorem bit_eq_zero_or_one (a : Bit) : a = 0 ∨ a = 1 := by decide +revert

private theorem bit_add_one_ne (a : Bit) : a + 1 ≠ a := by
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero a).symm))

private theorem bit_eq_add_one_of_ne {a b : Bit} (h : a ≠ b) : b = a + 1 := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl <;> (first | contradiction | decide)

/-- Flipping a bit is addition of the binary coordinate vector. -/
private def flip (x : Word n) (i : Fin n) : Word n := x + Pi.single i (1 : Bit)

private theorem adj_iff_flip {x y : Word n} :
    (cube n).Adj x y ↔ ∃ i : Fin n, y = flip x i := by
  rw [adj_iff_one_coordinate]
  constructor
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa [flip] using bit_eq_add_one_of_ne hi
    · simpa [flip, Pi.single_eq_of_ne hj] using (hrest j hj).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · simp [flip, (bit_add_one_ne (x i)).symm]
    · simp [flip, Pi.single_eq_of_ne hj]

/-- Flips enumerate the open neighborhood bijectively, with the flipped coordinate as index. -/
private noncomputable def neighborEquiv (x : Word n) : Fin n ≃ (cube n).neighborSet x :=
  Equiv.ofBijective (fun i => ⟨flip x i, adj_iff_flip.2 ⟨i, rfl⟩⟩) (by
    constructor
    · intro i j h
      by_contra hij
      have hbit := congrArg (fun y : (cube n).neighborSet x => y.val i) h
      simp [flip, Pi.single_eq_of_ne hij] at hbit
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := adj_iff_flip.1 hy
      exact ⟨i, Subtype.ext hi.symm⟩)

@[simp] private theorem neighborEquiv_val (x : Word n) (i : Fin n) :
    (neighborEquiv x i).val = flip x i := rfl

/-- Put each syndrome label at its chosen coordinate and fill the complementary coordinates
with zero. -/
private noncomputable def label (e : Word r ↪ Fin n) : Fin n → Word r :=
  Function.extend e (fun a => a) (fun _ => 0)

@[simp] private theorem label_at (e : Word r ↪ Fin n) (a : Word r) : label e (e a) = a :=
  e.injective.extend_apply _ _ a

private theorem label_outside (e : Word r ↪ Fin n) {i : Fin n} (hi : i ∉ Set.range e) :
    label e i = 0 :=
  Function.extend_apply' _ _ _ hi

private def parity (x : Word n) : Bit := ∑ i, x i

private noncomputable def syndrome (e : Word r ↪ Fin n) (x : Word n) : Word r :=
  fun j => ∑ i, x i * label e i j

/-- The parity and syndrome map, as an additive homomorphism. -/
private noncomputable def checks (e : Word r ↪ Fin n) : Word n →+ (Bit × Word r) where
  toFun x := (parity x, syndrome e x)
  map_zero' := by
    change (parity (0 : Word n), syndrome e 0) = (0, 0)
    congr 1
    · simp [parity]
    · funext j
      simp [syndrome]
  map_add' x y := by
    change (parity (x + y), syndrome e (x + y)) =
      (parity x + parity y, syndrome e x + syndrome e y)
    congr 1
    · simp [parity, Finset.sum_add_distrib]
    · funext j
      simp [syndrome, add_mul, Finset.sum_add_distrib]

private theorem checks_single (e : Word r ↪ Fin n) (i : Fin n) (b : Bit) :
    checks e (Pi.single i b) = (b, fun j => b * label e i j) := by
  change (parity (Pi.single i b), syndrome e (Pi.single i b)) = _
  congr 1
  · simp [parity]
  · funext j
    simp only [syndrome]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp

private theorem checks_surjective (e : Word r ↪ Fin n) : Function.Surjective (checks e) := by
  rintro ⟨p, s⟩
  refine ⟨Pi.single (e s) 1 + Pi.single (e 0) (p - 1), ?_⟩
  rw [map_add, checks_single, checks_single]
  apply Prod.ext
  · change 1 + (p - 1) = p
    rw [add_comm, sub_add_cancel]
  · funext j
    simp

private theorem parity_flip (e : Word r ↪ Fin n) (x : Word n) (i : Fin n) :
    parity (flip x i) = parity x + 1 := by
  have h := congrArg Prod.fst
    ((map_add (checks e) x (Pi.single i 1)).trans (by rw [checks_single]))
  exact h

private theorem syndrome_flip (e : Word r ↪ Fin n) (x : Word n) (i : Fin n) :
    syndrome e (flip x i) = syndrome e x + label e i := by
  have h := congrArg Prod.snd
    ((map_add (checks e) x (Pi.single i 1)).trans (by rw [checks_single]))
  change syndrome e (flip x i) = syndrome e x + (fun j => 1 * label e i j) at h
  simpa only [one_mul] using h

/-- The even vertices with nonzero syndrome. -/
private noncomputable def selected (e : Word r ↪ Fin n) : Finset (Word n) := by
  classical
  exact univ.filter fun x => parity x = 0 ∧ syndrome e x ≠ 0

@[simp] private theorem mem_selected (e : Word r ↪ Fin n) (x : Word n) :
    x ∈ selected e ↔ parity x = 0 ∧ syndrome e x ≠ 0 := by
  classical
  simp [selected]

private theorem selected_independent (e : Word r ↪ Fin n) :
    (cube n).IsIndepSet (selected e : Set (Word n)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy _ hadj
  obtain ⟨i, rfl⟩ := adj_iff_flip.1 hadj
  have hx0 := ((mem_selected e x).1 hx).1
  have hy0 := ((mem_selected e (flip x i)).1 hy).1
  rw [parity_flip e, hx0, zero_add] at hy0
  exact one_ne_zero hy0

private theorem syndrome_add_ne_zero_iff {a b : Word r} : a + b ≠ 0 ↔ b ≠ a := by
  have ha : a + a = 0 := by
    funext j
    change a j + a j = 0
    exact ZModModule.add_self _
  rw [ne_eq, ne_eq, ← add_right_inj a, ← add_assoc, ha, zero_add, add_zero]

private theorem flip_mem_selected_iff (e : Word r ↪ Fin n) (x : Word n) (i : Fin n) :
    flip x i ∈ selected e ↔ parity x = 1 ∧ label e i ≠ syndrome e x := by
  rw [mem_selected, parity_flip e, syndrome_flip, syndrome_add_ne_zero_iff]
  have h11 : (1 : Bit) + 1 = 0 := by decide
  rw [← h11, add_left_inj]

/-- The neighbors of a vertex belonging to the selected set, counted in the cube graph. -/
private noncomputable def selectedNeighbors (e : Word r ↪ Fin n) (x : Word n) : Finset (Word n) := by
  classical
  exact (cube n).neighborFinset x ∩ selected e

@[simp] private theorem mem_selectedNeighbors (e : Word r ↪ Fin n) (x y : Word n) :
    y ∈ selectedNeighbors e x ↔ (cube n).Adj x y ∧ y ∈ selected e := by
  classical
  simp [selectedNeighbors, SimpleGraph.mem_neighborFinset]

private def flipEmbedding (x : Word n) : Fin n ↪ Word n :=
  ⟨flip x, by
    intro i j h
    apply (neighborEquiv x).injective
    exact Subtype.ext h⟩

private theorem selectedNeighbors_eq_map (e : Word r ↪ Fin n) (x : Word n) :
    selectedNeighbors e x =
      (univ.filter fun i => parity x = 1 ∧ label e i ≠ syndrome e x).map
        (flipEmbedding x) := by
  classical
  ext y
  rw [mem_selectedNeighbors, Finset.mem_map]
  constructor
  · rintro ⟨hadj, hy⟩
    obtain ⟨i, rfl⟩ := adj_iff_flip.1 hadj
    exact ⟨i, Finset.mem_filter.2 ⟨mem_univ _, (flip_mem_selected_iff e x i).1 hy⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨adj_iff_flip.2 ⟨i, rfl⟩, (flip_mem_selected_iff e x i).2 (mem_filter.1 hi).2⟩

private theorem label_ne_zero_iff (e : Word r ↪ Fin n) (i : Fin n) :
    label e i ≠ 0 ↔ ∃ a : Word r, a ≠ 0 ∧ e a = i := by
  constructor
  · intro hi
    have hr : i ∈ Set.range e := by
      by_contra h
      exact hi (label_outside e h)
    obtain ⟨a, rfl⟩ := hr
    exact ⟨a, by simpa using hi, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

private theorem label_eq_iff_of_ne_zero (e : Word r ↪ Fin n) (i : Fin n)
    {s : Word r} (hs : s ≠ 0) : label e i = s ↔ i = e s := by
  constructor
  · intro heq
    obtain ⟨a, _, rfl⟩ := (label_ne_zero_iff e i).1 (heq ▸ hs)
    rw [label_at] at heq
    rw [heq]
  · rintro rfl
    exact label_at e s

@[simp] private theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [ZMod.card]

private theorem card_nonzero_labels (e : Word r ↪ Fin n) :
    (univ.filter fun i => label e i ≠ 0).card = 2 ^ r - 1 := by
  classical
  have heq : (univ.filter fun i => label e i ≠ 0) =
      ((univ : Finset (Word r)).erase 0).map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, label_ne_zero_iff, mem_map, mem_erase]
    constructor
    · rintro ⟨a, ha, hai⟩
      exact ⟨a, ⟨ha, trivial⟩, hai⟩
    · rintro ⟨a, ⟨ha, _⟩, hai⟩
      exact ⟨a, ha, hai⟩
  rw [heq, card_map, card_erase_of_mem (mem_univ _), card_univ, card_word]

/-- The zero label occurs at the zero-labelled coordinate and all extra coordinates.
Every other label occurs exactly once. -/
private theorem label_multiplicity (e : Word r ↪ Fin n) (s : Word r) :
    (univ.filter fun i => label e i = s).card =
      if s = 0 then n - 2 ^ r + 1 else 1 := by
  classical
  split_ifs with hs
  · subst s
    have h := (univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i => label e i = 0)
    rw [card_nonzero_labels e, card_univ, Fintype.card_fin] at h
    have hle : 2 ^ r ≤ n := by
      simpa using Fintype.card_le_of_embedding e
    have hpos : 0 < 2 ^ r := pow_pos (by decide) _
    omega
  · have heq : (univ.filter fun i => label e i = s) = {e s} := by
      ext i
      simp [label_eq_iff_of_ne_zero e i hs]
    rw [heq, card_singleton]

/-- Every even vertex has no selected neighbors. The two odd cases depend on the syndrome. -/
private theorem selected_neighbor_count (e : Word r ↪ Fin n) (x : Word n) :
    (selectedNeighbors e x).card =
      if parity x = 0 then 0 else if syndrome e x = 0 then 2 ^ r - 1 else n - 1 := by
  classical
  rw [selectedNeighbors_eq_map, card_map]
  rcases bit_eq_zero_or_one (parity x) with hp | hp
  · simp [hp]
  · simp only [hp, one_ne_zero, ite_false, true_and, eq_self]
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun i => label e i = syndrome e x)
    rw [label_multiplicity, card_univ, Fintype.card_fin] at hcount
    have hfit : 2 ^ r ≤ n := by
      simpa only [card_word, Fintype.card_fin] using Fintype.card_le_of_embedding e
    by_cases hs : syndrome e x = 0 <;> simp [hs] at hcount ⊢ <;> omega

/-- Odd independence, including the allowed case of zero selected neighbors. -/
def IsOddIndependent {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ ∀ x ∉ S, (G.neighborSet x ∩ S).Finite ∧
    ((G.neighborSet x ∩ S).ncard = 0 ∨ Odd (G.neighborSet x ∩ S).ncard)

/-- A finite odd-independent set is independent, and every outside vertex has
zero or an odd number of selected neighbors. -/
private def IsOddIndependentFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) : Prop :=
  G.IsIndepSet (B : Set V) ∧
    ∀ x ∉ B, let k := (G.neighborFinset x ∩ B).card; k = 0 ∨ Odd k

private theorem neighbor_count_zero_or_odd (e : Word r ↪ Fin n) (hn : Even n) (hr : 0 < r)
    (x : Word n) : (selectedNeighbors e x).card = 0 ∨ Odd (selectedNeighbors e x).card := by
  rw [selected_neighbor_count]
  split_ifs
  · exact Or.inl rfl
  · right
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by decide) _
    exact ⟨2 ^ k - 1, by omega⟩
  · obtain ⟨k, hk⟩ := hn
    by_cases hk0 : k = 0
    · left
      omega
    · exact Or.inr ⟨k - 1, by omega⟩

private def nonzeroOutputEquiv :
    { y : Bit × Word r // y.1 = 0 ∧ y.2 ≠ 0 } ≃ { a : Word r // a ≠ 0 } where
  toFun y := ⟨y.val.2, y.property.2⟩
  invFun a := ⟨(0, a.val), rfl, a.property⟩
  left_inv y := Subtype.ext (Prod.ext y.property.1.symm rfl)
  right_inv _ := rfl

/-- The exact fraction of selected vertices, expressed by clearing denominators. -/
private theorem selected_card_identity (e : Word r ↪ Fin n) :
    2 ^ (r + 1) * (selected e).card = (2 ^ r - 1) * 2 ^ n := by
  classical
  let f := checks e
  let output (y : Bit × Word r) : Prop := y.1 = 0 ∧ y.2 ≠ 0
  let K := f.ker
  let fiber (y : Bit × Word r) : Type := {x : Word n // f x = y}
  let fiberEquiv (y : Bit × Word r) : fiber y ≃ K :=
    f.fiberEquivKerOfSurjective (checks_surjective e) y
  have htotal : Nat.card (Word n) = Nat.card (Bit × Word r) * Nat.card K := by
    calc
      _ = Nat.card (Σ y : Bit × Word r, fiber y) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = Nat.card ((Bit × Word r) × K) :=
        Nat.card_congr ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaEquivProd _ _))
      _ = _ := Nat.card_prod _ _
  have hselected : (selected e).card = Nat.card (Subtype output) * Nat.card K := by
    let selectedEquiv :
        (Σ y : Subtype output, fiber y.val) ≃ {x : Word n // x ∈ selected e} :=
      Equiv.sigmaSubtypeFiberEquivSubtype f (mem_selected e)
    calc
      _ = Nat.card (selected e) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card (Σ y : Subtype output, fiber y.val) := Nat.card_congr selectedEquiv.symm
      _ = Nat.card ((Subtype output) × K) :=
        Nat.card_congr
          ((Equiv.sigmaCongrRight fun y : Subtype output => fiberEquiv y.val).trans
            (Equiv.sigmaEquivProd _ _))
      _ = _ := Nat.card_prod _ _
  have houtput : Nat.card (Subtype output) = 2 ^ r - 1 := by
    rw [Nat.card_congr (@nonzeroOutputEquiv r), Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun a : Word r => a = 0)]
    simp
  have hdomain : Nat.card (Word n) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, card_word]
  have hcodomain : Nat.card (Bit × Word r) = 2 ^ (r + 1) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bit), ZMod.card,
      Nat.card_eq_fintype_card (α := Word r), card_word, pow_succ, Nat.mul_comm]
  rw [hcodomain, hdomain] at htotal
  rw [hselected, houtput, htotal]
  ac_rfl

noncomputable instance cubeDecidableAdj : DecidableRel (cube n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = (1 : ℕ)))

private theorem selected_oddIndependent (e : Word r ↪ Fin n) (hn : Even n) (hr : 0 < r) :
    IsOddIndependentFinset (cube n) (selected e) := by
  refine ⟨selected_independent e, fun x _ => ?_⟩
  have h : (cube n).neighborFinset x ∩ selected e = selectedNeighbors e x := by
    ext y
    simp
  simp only [h]
  exact neighbor_count_zero_or_odd e hn hr x

/-- The binary label embedding exists in the full numerical range. -/
private noncomputable def labelEmbedding (h : 2 ^ r ≤ n) : Word r ↪ Fin n :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h)).some

theorem exists_oddIndependent (hn : Even n) (hr : 0 < r) (h : 2 ^ r ≤ n) :
    ∃ B : Finset (Word n), IsOddIndependent (cube n) (B : Set _) ∧
      2 ^ (r + 1) * B.card = (2 ^ r - 1) * 2 ^ n := by
  classical
  let e := labelEmbedding h
  let B := selected e
  have hB := selected_oddIndependent e hn hr
  refine ⟨B, ⟨hB.1, fun x hx => ?_⟩, selected_card_identity e⟩
  have hset : (↑((cube n).neighborFinset x ∩ B) : Set (Word n)) =
      (cube n).neighborSet x ∩ (B : Set _) := by
    rw [Finset.coe_inter, SimpleGraph.coe_neighborFinset]
  rw [← hset, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, hB.2 x hx⟩

end OddCubeSyndrome
