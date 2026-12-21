/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourMasks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourMasks
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourChecker.generator_excluded_by_check; instance=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.card_le_seven_of_generator
   digest: Basis rows and outside masks characterize exact four-adjacency generators. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFour
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Data.Fintype.EquivFin

/-! # Bit masks for four-adjacency generators

The mask of vertices distinguishing a pair counts exactly the selected basis
vertices at unequal adjacency distances. The formulas keep the two endpoints
when they belong to the basis.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
namespace ExactFour

abbrev Mask (t : ℕ) := BitVec t

def encode {t : ℕ} (f : Fin t → Bool) : Mask t :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp] theorem encode_bit {t : ℕ} (f : Fin t → Bool) (i : Fin t) :
    (encode f).getLsbD i = f i := by
  simp only [encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp

def weight {t : ℕ} (b : Mask t) : ℕ := b.cpopNatRec t 0

theorem weight_eq_range {t : ℕ} (b : Mask t) (n : ℕ) :
    b.cpopNatRec n 0 = ((Finset.range n).filter fun i => b.getLsbD i).card := by
  induction n with
  | zero => simp [BitVec.cpopNatRec]
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih]
    rw [show Finset.range (n + 1) = insert n (Finset.range n) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega]
    rw [Finset.filter_insert]
    cases h : b.getLsbD n <;> simp [h, Nat.add_comm]

theorem weight_eq_card {t : ℕ} (b : Mask t) :
    weight b = ((Finset.univ : Finset (Fin t)).filter fun (i : Fin t) => b.getLsbD i).card := by
  rw [weight, weight_eq_range]
  exact Finset.card_bij (fun i hi => (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin t))
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun i hi j hj h => congrArg Fin.val h)
    (fun i hi => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      (Finset.mem_filter.mp hi).2⟩, rfl⟩)

def singleton {t : ℕ} (i : Fin t) : Mask t := BitVec.twoPow t i

@[simp] theorem singleton_bit {t : ℕ} (i j : Fin t) :
    (singleton i).getLsbD j = decide (i = j) := by
  simp [singleton, Fin.ext_iff, eq_comm]

def basisCompatible {t : ℕ} (A : Fin t → Mask t) : Prop :=
  ∀ i j, i ≠ j → 4 ≤ weight (A i ^^^ A j ||| singleton i ||| singleton j)

def maskCompatible {t : ℕ} (A : Fin t → Mask t) (b : Mask t) : Prop :=
  ∀ i, 4 ≤ weight (A i ^^^ b ||| singleton i)

def separated {t : ℕ} (b c : Mask t) : Prop := 4 ≤ weight (b ^^^ c)

theorem separated_ne {t : ℕ} {b c : Mask t} (h : separated b c) : b ≠ c := by
  rintro rfl
  simp [separated, weight, BitVec.cpopNatRec_zero] at h

section Extract

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
variable {S : Finset V} {t : ℕ}

/-- The mask of open neighbors in the selected basis. -/
def neighborMask (e : Fin t ≃ S) (x : V) : Mask t :=
  encode fun i => decide (H.Adj (e i).val x)

def basisRows (e : Fin t ≃ S) : Fin t → Mask t := fun i => neighborMask H e (e i).val

omit [DecidableEq V] in
@[simp] theorem neighborMask_bit (e : Fin t ≃ S) (x : V) (i : Fin t) :
    (neighborMask H e x).getLsbD i = decide (H.Adj (e i).val x) := encode_bit _ _

omit [DecidableEq V] in
theorem basisRows_loopless (e : Fin t ≃ S) (i : Fin t) :
    (basisRows H e i).getLsbD i = false := by
  rw [basisRows, neighborMask_bit]
  simp

omit [DecidableEq V] in
theorem basisRows_symmetric (e : Fin t ≃ S) (i j : Fin t) :
    (basisRows H e i).getLsbD j = (basisRows H e j).getLsbD i := by
  simp only [basisRows, neighborMask_bit, decide_eq_decide]
  exact ⟨H.adj_symm, H.adj_symm⟩

def pairMask (e : Fin t ≃ S) (x y : V) : Mask t :=
  encode fun i => decide ((e i).val = x ∨ (e i).val = y ∨
    (H.Adj (e i).val x ↔ ¬ H.Adj (e i).val y))

theorem pairMask_bit_iff (e : Fin t ≃ S) {x y : V} (hxy : x ≠ y) (i : Fin t) :
    (pairMask H e x y).getLsbD i = true ↔
      adjDistance H (e i).val x ≠ adjDistance H (e i).val y := by
  simp only [pairMask, encode_bit, decide_eq_true_eq]
  by_cases hx : (e i).val = x
  · simp [adjDistance, hx, hxy]
    split <;> omega
  · by_cases hy : (e i).val = y
    · simp [adjDistance, hy, hxy.symm]
      split <;> omega
    · by_cases ha : H.Adj (e i).val x <;> by_cases hb : H.Adj (e i).val y <;>
        simp [adjDistance, hx, hy, ha, hb]

theorem pairMask_weight (e : Fin t ≃ S) {x y : V} (hxy : x ≠ y) :
    weight (pairMask H e x y) = (distinguishers H S x y).card := by
  rw [weight_eq_card]
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(e i).property,
      (pairMask_bit_iff H e hxy i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj h
    exact e.injective (Subtype.ext h)
  · intro z hz
    obtain ⟨hzS, hzx⟩ := Finset.mem_filter.mp hz
    let i := e.symm ⟨z, hzS⟩
    have hei : e i = ⟨z, hzS⟩ := e.apply_symm_apply _
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pairMask_bit_iff H e hxy i).mpr ?_⟩, congrArg Subtype.val hei⟩
    rw [hei]
    exact hzx

theorem pairMask_basis_basis (e : Fin t ≃ S) (i j : Fin t) :
    pairMask H e (e i).val (e j).val =
      basisRows H e i ^^^ basisRows H e j ||| singleton i ||| singleton j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let l : Fin t := ⟨k, hk⟩
  change (pairMask H e (e i).val (e j).val).getLsbD l = _
  change _ = (_ : Mask t).getLsbD l
  simp only [pairMask, encode_bit, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    singleton_bit, basisRows, neighborMask_bit]
  have he (a b : Fin t) : (e a).val = (e b).val ↔ a = b :=
    ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun c => (e c).val) h⟩
  simp only [he]
  by_cases hi : i = l <;> by_cases hj : j = l <;>
    by_cases ha : H.Adj (e l).val (e i).val <;>
    by_cases hb : H.Adj (e l).val (e j).val <;>
    simp [hi, hj, ha, hb, eq_comm (a := l)]

theorem pairMask_basis_outside (e : Fin t ≃ S) (i : Fin t) {x : V} (hx : x ∉ S) :
    pairMask H e (e i).val x = basisRows H e i ^^^ neighborMask H e x ||| singleton i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let l : Fin t := ⟨k, hk⟩
  change (pairMask H e (e i).val x).getLsbD l = _
  change _ = (_ : Mask t).getLsbD l
  simp only [pairMask, encode_bit, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    singleton_bit, basisRows, neighborMask_bit]
  have he : (e l).val = (e i).val ↔ l = i :=
    ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun c => (e c).val) h⟩
  have hne : (e l).val ≠ x := fun h => hx (h ▸ (e l).property)
  simp only [he]
  by_cases hi : i = l <;> by_cases ha : H.Adj (e l).val (e i).val <;>
    by_cases hb : H.Adj (e l).val x <;> simp [hi, hne, ha, hb, eq_comm (a := l)]

theorem pairMask_outside_outside (e : Fin t ≃ S) {x y : V} (hx : x ∉ S) (hy : y ∉ S) :
    pairMask H e x y = neighborMask H e x ^^^ neighborMask H e y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let l : Fin t := ⟨k, hk⟩
  change (pairMask H e x y).getLsbD l = _
  change _ = (_ : Mask t).getLsbD l
  simp only [pairMask, encode_bit, BitVec.getLsbD_xor, neighborMask_bit]
  have hnx : (e l).val ≠ x := fun h => hx (h ▸ (e l).property)
  have hny : (e l).val ≠ y := fun h => hy (h ▸ (e l).property)
  by_cases ha : H.Adj (e l).val x <;> by_cases hb : H.Adj (e l).val y <;>
    simp [hnx, hny, ha, hb]

/-- Exact characterization of the source generator predicate by basis rows
and outside neighborhood masks. No condition on edges between outside vertices
appears in this equivalence. -/
theorem generator_iff_masks (e : Fin t ≃ S) :
    Generator H 4 S ↔
      basisCompatible (basisRows H e) ∧
      (∀ x : V, x ∉ S → maskCompatible (basisRows H e) (neighborMask H e x)) ∧
      (∀ x y : V, x ∉ S → y ∉ S → x ≠ y → separated (neighborMask H e x) (neighborMask H e y)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
      rw [← pairMask_basis_basis, pairMask_weight H e hne]
      exact h _ _ hne
    · intro x hx i
      have hne : (e i).val ≠ x := fun h => hx (h ▸ (e i).property)
      rw [← pairMask_basis_outside H e i hx, pairMask_weight H e hne]
      exact h _ _ hne
    · intro x y hx hy hxy
      rw [separated, ← pairMask_outside_outside H e hx hy, pairMask_weight H e hxy]
      exact h x y hxy
  · rintro ⟨hbb, hbo, hoo⟩ x y hxy
    rw [← pairMask_weight H e hxy]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · let i := e.symm ⟨x, hx⟩
      let j := e.symm ⟨y, hy⟩
      have hi : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
      have hj : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply _)
      have hij : i ≠ j := fun h => hxy (hi.symm.trans ((congrArg (fun a => (e a).val) h).trans hj))
      rw [← hi, ← hj, pairMask_basis_basis]
      exact hbb i j hij
    · let i := e.symm ⟨x, hx⟩
      have hi : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hi, pairMask_basis_outside H e i hy]
      exact hbo y hy i
    · rw [pairMask_weight H e hxy]
      rw [distinguishers_symm, ← pairMask_weight H e hxy.symm]
      let j := e.symm ⟨y, hy⟩
      have hj : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hj, pairMask_basis_outside H e j hx]
      exact hbo x hx j
    · rw [pairMask_outside_outside H e hx hy]
      exact hoo x y hx hy hxy

theorem outsideMask_injective (e : Fin t ≃ S) (hS : Generator H 4 S) :
    Function.Injective (fun x : {x : V // x ∉ S} => neighborMask H e x.val) := by
  intro x y h
  by_contra hxy
  have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
  exact separated_ne ((generator_iff_masks H e).mp hS |>.2.2 x y x.property y.property hne) h

/-- A vertex belonging to no tight distinguisher set can be erased. -/
theorem safe_single_deletion [Fintype V] {v : V} (h : Generator H 4 Finset.univ)
    (hsafe : ∀ x y : V, x ≠ y → (distinguishers H Finset.univ x y).card = 4 →
      v ∉ distinguishers H Finset.univ x y) :
    Generator H 4 (Finset.univ.erase v) := by
  intro x y hxy
  have hcard := h x y hxy
  change 4 ≤ ((Finset.univ.erase v).filter _).card
  rw [Finset.filter_erase]
  change 4 ≤ ((distinguishers H Finset.univ x y).erase v).card
  by_cases hv : v ∈ distinguishers H Finset.univ x y
  · rw [Finset.card_erase_of_mem hv]
    have hne : (distinguishers H Finset.univ x y).card ≠ 4 := fun he => hsafe x y hxy he hv
    omega
  · rw [Finset.erase_eq_of_notMem hv]
    exact hcard

end Extract
end ExactFour
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
