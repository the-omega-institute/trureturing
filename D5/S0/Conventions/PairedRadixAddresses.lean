/- GID: D5/S0/Conventions/PairedRadixAddresses
   generality: G
   mirror-B: D5/B/S0/Conventions/PairedRadixAddresses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Paired radix addresses, adjacency under interleaving, and diagonal coefficient support. -/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

public section

namespace PairedRadixAddresses

/-- The digits of a three-axis word, from least to most significant. -/
abbrev Word (b : ℕ) := Fin b × Fin b × Fin b

def wordIndex (b : ℕ) : Word b ≃ Fin ((b * b) * b) :=
  ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _))).trans
    finProdFinEquiv

/-- The input is the low block and the output is the high block. -/
@[expose] def flat (b : ℕ) : (Word b × Word b) ≃ Fin (((b * b) * b) * ((b * b) * b)) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr (wordIndex b) (wordIndex b))).trans
    finProdFinEquiv

/-- Reorder the six digits so that the input and output share each axis. -/
@[expose] def interleaved (b : ℕ) :
    (Word b × Word b) ≃ Fin (((b * b) * b) * ((b * b) * b)) :=
  (show (Word b × Word b) ≃ (Word b × Word b) from
    { toFun := fun ⟨⟨a, c, e⟩, ⟨d, f, g⟩⟩ => ((a, d, c), (f, e, g))
      invFun := fun ⟨⟨a, d, c⟩, ⟨f, e, g⟩⟩ => ((a, c, e), (d, f, g))
      left_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl
      right_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl }).trans (flat b)

private theorem flat_value (b : ℕ) (i o : Word b) :
    (flat b (i,o)).val =
      i.1.val + b * i.2.1.val + b^2 * i.2.2.val +
        b^3 * (o.1.val + b * o.2.1.val + b^2 * o.2.2.val) := by
  change i.1.val + b * (i.2.1.val + b * i.2.2.val) +
    b * b * b * (o.1.val + b * (o.2.1.val + b * o.2.2.val)) = _
  ring

/-- The positional formulas and the exact fixed points of their digit permutation. -/
theorem address_formulas :
    let blockAddress := fun (b : ℕ) (p : Word b × Word b) => (flat b p).val
    ∀ (b : ℕ) (i o : Word b),
    blockAddress b (i,o) =
      i.1.val + b * i.2.1.val + b^2 * i.2.2.val +
        b^3 * (o.1.val + b * o.2.1.val + b^2 * o.2.2.val) ∧
    (interleaved b (i,o)).val =
      (i.1.val + b * o.1.val) + b^2 * (i.2.1.val + b * o.2.1.val) +
        b^4 * (i.2.2.val + b * o.2.2.val) ∧
    (flat b (i,o) = interleaved b (i,o) ↔
      i.2.1 = i.2.2 ∧ i.2.2 = o.1 ∧ o.1 = o.2.1) := by
  intro blockAddress b i o
  refine ⟨flat_value b i o, ?_, ?_⟩
  · change (flat b ((i.1,o.1,i.2.1),(o.2.1,i.2.2,o.2.2))).val = _
    rw [flat_value]
    ring
  · change flat b (i,o) = flat b ((i.1,o.1,i.2.1),(o.2.1,i.2.2,o.2.2)) ↔ _
    rw [(flat b).injective.eq_iff]
    rcases i with ⟨a,c,e⟩
    rcases o with ⟨d,f,g⟩
    simp only [Prod.mk.injEq, and_true, true_and]
    constructor
    · rintro ⟨⟨hcd, hec⟩, hdf, hfe⟩
      exact ⟨hec.symm, hec.trans hcd, hdf⟩
    · rintro ⟨hce, hed, hdf⟩
      exact ⟨⟨hce.trans hed, hce.symm⟩, hdf, hdf.symm.trans hed.symm⟩

private theorem low_nibbles (a b : Fin 4) (tail : ℕ) :
    let w := (4 * a.val + (3-a.val)) + 16 * (4 * b.val + (3-b.val)) + 256 * tail
    w &&& (w >>> 1) ≠ 0 := by
  intro w h
  have masked := congrArg (fun v : Nat => v % 2^7) h
  change (w &&& (w >>> 1)) % 2^7 = 0 at masked
  rw [Nat.and_mod_two_pow, Nat.shiftRight_eq_div_pow] at masked
  let lo := (4 * a.val + (3-a.val)) + 16 * (4 * b.val + (3-b.val))
  have h₀ : w % 2^7 = lo % 2^7 := by unfold w lo; omega
  have h₁ : w / 2^1 % 2^7 = lo / 2^1 % 2^7 := by unfold w lo; omega
  rw [h₀, h₁] at masked
  have twoDigits : ∀ x y : Fin 4,
      let v := (4 * x.val + (3-x.val)) + 16 * (4 * y.val + (3-y.val))
      (v % 2^7) &&& (v / 2^1 % 2^7) ≠ 0 := by decide
  exact twoDigits a b masked

/-- Two adjacent complementary digit pairs force adjacent ones, regardless of the tail. -/
theorem interleaved_has_adjacent_ones :
    let mask := fun w : ℕ => w &&& (w >>> 1)
    ∀ i o : Word 4, i.1.val + o.1.val = 3 → i.2.1.val + o.2.1.val = 3 → ∀ tail : ℕ,
    let w := (interleaved 4 (i,o)).val + 4096 * tail
    mask w ≠ 0 := by
  intro mask i o hx hy tail w
  change w &&& (w >>> 1) ≠ 0
  have address := (address_formulas 4 i o).2.1
  have decomposition :
      w = (4 * o.1.val + (3-o.1.val)) + 16 * (4 * o.2.1.val + (3-o.2.1.val)) +
        256 * (i.2.2.val + 4 * o.2.2.val + 16 * tail) := by
    unfold w
    rw [address]
    omega
  rw [decomposition]
  exact low_nibbles _ _ _

/-- The matrix-unit coordinates whose row and column agree on all three axes. -/
@[expose] def diagonal (w : Word 4) : Prop :=
  (w.1 = 0 ∨ w.1 = 3) ∧ (w.2.1 = 0 ∨ w.2.1 = 3) ∧ (w.2.2 = 0 ∨ w.2.2 = 3)

instance (w : Word 4) : Decidable (diagonal w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Select one of the four blocks by the input and output diagonal predicates. -/
@[expose] def block (diagonalInput diagonalOutput : Bool) : Finset (Word 4 × Word 4) :=
  Finset.univ.filter fun (i,o) =>
    decide (diagonal i) = diagonalInput ∧ decide (diagonal o) = diagonalOutput

/-- Zero the off-diagonal matrix-unit coordinates. -/
@[expose] def dephase {A : Type} [Zero A] (m : Word 4 → A) (o : Word 4) : A :=
  if diagonal o then m o else 0

/-- The surviving input/output pairs in the matrix of the projection. -/
@[expose] def support : Finset (Word 4 × Word 4) :=
  (Finset.univ.filter diagonal).map
    ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩

private theorem diagonal_count : (Finset.univ.filter diagonal).card = 8 := by
  let ends : Finset (Fin 4) := {0,3}
  have split : Finset.univ.filter diagonal = ends.product (ends.product ends) := by
    ext w
    simp [diagonal, ends]
  rw [split]
  change (ends ×ˢ (ends ×ˢ ends)).card = 8
  rw [Finset.card_product, Finset.card_product]
  decide

private theorem selection_count (d : Bool) :
    (Finset.univ.filter fun w : Word 4 => decide (diagonal w) = d).card =
      if d then 8 else 56 := by
  cases d
  · have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word 4)))
        diagonal
    simp only [diagonal_count, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at total
    simp only [decide_eq_false_iff_not, Bool.false_eq_true, ite_false]
    omega
  · simpa only [decide_eq_true_eq, ite_true] using diagonal_count

set_option maxRecDepth 1024 in
/-- Exact sizes and unique membership in the partition by the two diagonal flags. -/
theorem block_partition :
    let size := fun a b : Bool => (block a b).card
    (∀ p : Word 4 × Word 4, ∃! flags : Bool × Bool, p ∈ block flags.1 flags.2) ∧
    (∀ a b : Bool, size a b = (if a then 8 else 56) * (if b then 8 else 56)) := by
  dsimp only
  constructor
  · rintro ⟨i,o⟩
    refine ⟨(decide (diagonal i), decide (diagonal o)), by simp [block], ?_⟩
    rintro ⟨a,b⟩ h
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Prod.ext h.1.symm h.2.symm
  · intro a b
    have split : block a b =
        (Finset.univ.filter fun i : Word 4 => decide (diagonal i) = a).product
          (Finset.univ.filter fun o : Word 4 => decide (diagonal o) = b) := by
      ext p
      simp [block]
    rw [split]
    change ((Finset.univ.filter fun i : Word 4 => decide (diagonal i) = a) ×ˢ
      (Finset.univ.filter fun o : Word 4 => decide (diagonal o) = b)).card = _
    rw [Finset.card_product, selection_count, selection_count]

private theorem diagonal_same_support (i o : Word 4) :
    (i,o) ∈ support ↔ diagonal i ∧ i = o := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨w, hw, hp⟩
    have hi : w = i := congrArg Prod.fst hp
    have ho : w = o := congrArg Prod.snd hp
    exact ⟨hi ▸ (Finset.mem_filter.mp hw).2, hi.symm.trans ho⟩
  · rintro ⟨hd, rfl⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

set_option maxRecDepth 1024 in
/-- Exactly eight matrix-unit coefficients are retained, each with coefficient one. -/
theorem dephase_support :
    let coefficient := fun (i o : Word 4) =>
      dephase (A := ℕ) (fun w => if i = w then 1 else 0) o
    support.card = 8 ∧ support ⊆ block true true ∧
    ∀ i o : Word 4,
      coefficient i o = if (i,o) ∈ support then 1 else 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold support
    rw [Finset.card_map]
    exact diagonal_count
  · rintro ⟨i,o⟩ h
    change (i,o) ∈ support at h
    rcases (diagonal_same_support i o).mp h with ⟨hi, he⟩
    subst o
    simp [block, hi]
  · intro i o
    by_cases h : i = o
    · subst o
      simp [dephase, diagonal_same_support]
    · simp [dephase, diagonal_same_support, h]

/-- A coordinate projection is idempotent. Any erased coordinate prevents recovery. -/
theorem dephase_projection {A : Type} [Zero A] :
    let project := @dephase A _
    ∀ (a : A), a ≠ 0 →
    (∀ m : Word 4 → A, project (project m) = project m) ∧
    ¬ ∃ recover : (Word 4 → A) → Word 4 → A, ∀ m, recover (project m) = m := by
  dsimp only
  intro a ha
  constructor
  · intro m
    funext o
    by_cases h : diagonal o <;> simp [dephase, h]
  · let off : Word 4 := (1,0,0)
    have notDiagonal : ¬ diagonal off := by decide
    let m : Word 4 → A := fun w => if w = off then a else 0
    let zero : Word 4 → A := fun _ => 0
    have collision : dephase m = dephase zero := by
      funext w
      by_cases h : w = off
      · subst w
        simp [dephase, notDiagonal]
      · simp [dephase, m, zero, h]
    rintro ⟨recover, h⟩
    have same : m = zero := (h m).symm.trans ((congrArg recover collision).trans (h zero))
    exact ha (by simpa [m, zero] using congrFun same off)

end PairedRadixAddresses
