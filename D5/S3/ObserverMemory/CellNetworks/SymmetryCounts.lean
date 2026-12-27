/- GID: D5/S3/ObserverMemory/CellNetworks/SymmetryCounts
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/SymmetryCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orders of the symmetry groups of direction couplings on products of cycles. -/

import D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Directions of length four, and the number of symmetries

A cycle of length `4` is the square, that is, the product of two cycles of length `2`; the Gray code
`0, 1, 2, 3 ↦ 00, 01, 11, 10` is an isomorphism. Replacing every direction of length `4` by two
directions of length `2` with the same coupling therefore gives an isomorphic network without
directions of length `4`, whose symmetries are known. This determines the symmetry group for all
lengths other than `1`, and its order for products of cycles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.ObserverMemory.CellNetworks.SymmetryCounts

open Symmetries HiddenRotations DirectionCouplings
open Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

/-! ## The Gray code -/

/-- The first bit of the Gray code `0, 1, 2, 3 ↦ 00, 01, 11, 10`. -/
def grayHi (z : ZMod 4) : ZMod 2 := if z = 2 ∨ z = 3 then 1 else 0

/-- The second bit of the Gray code `0, 1, 2, 3 ↦ 00, 01, 11, 10`. -/
def grayLo (z : ZMod 4) : ZMod 2 := if z = 1 ∨ z = 2 then 1 else 0

variable {ι : Type*}

/-- The lengths after every direction of length `4` has been replaced by two of length `2`. -/
def splitLength (L : ι → ℕ) : ι ⊕ {e : ι // L e = 4} → ℕ :=
  Sum.elim (fun e => if L e = 4 then 2 else L e) fun _ => 2

/-- The couplings after the replacement: the two new directions carry the old coupling. -/
def splitCoupling (L : ι → ℕ) (s : ι → Perm (ZMod 3)) : ι ⊕ {e : ι // L e = 4} → Perm (ZMod 3) :=
  Sum.elim s fun e => s e.1

variable (L : ι → ℕ)

private lemma splitLength_four {e : ι} (h : L e = 4) : 2 = splitLength L (Sum.inl e) := by
  simp [splitLength, h]

private lemma splitLength_other {e : ι} (h : L e ≠ 4) : L e = splitLength L (Sum.inl e) := by
  simp [splitLength, h]

/-- The Gray code in every direction of length `4`, and the identity in the other directions: the
two halves of a direction of length `4` get the two bits of the coordinate. -/
def grayMap (x : Torus L) : Torus (splitLength L)
  | Sum.inl e =>
    if h : L e = 4 then ZMod.ringEquivCongr (splitLength_four L h)
      (grayHi (ZMod.ringEquivCongr h (x e)))
    else ZMod.ringEquivCongr (splitLength_other L h) (x e)
  | Sum.inr e => grayLo (ZMod.ringEquivCongr e.2 (x e.1))

private lemma grayMap_bijective : Function.Bijective (grayMap L) := by
  constructor
  · intro x y h
    funext e
    have h1 := congrFun h (Sum.inl e)
    by_cases he : L e = 4
    · have h2 : grayLo (ZMod.ringEquivCongr he (x e)) = grayLo (ZMod.ringEquivCongr he (y e)) :=
        congrFun h (Sum.inr ⟨e, he⟩)
      simp only [grayMap, dite_eq_left he, EmbeddingLike.apply_eq_iff_eq] at h1
      have h3 : ∀ z w : ZMod 4, grayHi z = grayHi w → grayLo z = grayLo w → z = w := by decide
      exact (ZMod.ringEquivCongr he).injective (h3 _ _ h1 h2)
    · simpa only [grayMap, dite_eq_right he, EmbeddingLike.apply_eq_iff_eq] using h1
  · intro y
    have h : ∀ u v : ZMod 2, ∃ z, grayHi z = u ∧ grayLo z = v := by decide
    choose f hf using h
    refine ⟨fun e => if h : L e = 4 then (ZMod.ringEquivCongr h).symm
        (f ((ZMod.ringEquivCongr (splitLength_four L h)).symm (y (Sum.inl e))) (y (Sum.inr ⟨e, h⟩)))
      else (ZMod.ringEquivCongr (splitLength_other L h)).symm (y (Sum.inl e)), ?_⟩
    funext i
    rcases i with e | ⟨e, he⟩
    · by_cases he : L e = 4
      · simp only [grayMap, dite_eq_left he, RingEquiv.apply_symm_apply]
        exact (congrArg (ZMod.ringEquivCongr (splitLength_four L he)) (hf _ _).1).trans
          (RingEquiv.apply_symm_apply _ _)
      · simp only [grayMap, dite_eq_right he, RingEquiv.apply_symm_apply]
    · simp only [grayMap, dite_eq_left he, RingEquiv.apply_symm_apply]
      exact (hf _ _).2

/-- The Gray code in the directions of length `4`, `grayMap`, as a bijection of the points. -/
noncomputable def gray : Torus L ≃ Torus (splitLength L) :=
  Equiv.ofBijective (grayMap L) (grayMap_bijective L)

section Steps

variable {L} [DecidableEq ι]

private lemma unit_same (e : ι) : unit L e e = 1 := Pi.single_eq_same e 1

private lemma unit_of_ne {e f : ι} (h : f ≠ e) : unit L e f = 0 := Pi.single_eq_of_ne h 1

private lemma grayMap_other (x : Torus L) {e : ι} (he : L e ≠ 4) :
    grayMap L (x + unit L e) = grayMap L x + unit (splitLength L) (Sum.inl e) := by
  funext i
  rcases i with f | f
  · by_cases hf : f = e
    · subst hf
      rw [Pi.add_apply, unit_same]
      simp only [grayMap, dite_eq_right he, Pi.add_apply, unit_same, map_add, map_one]
    · rw [Pi.add_apply, unit_of_ne (fun h => hf (Sum.inl_injective h))]
      simp only [grayMap, Pi.add_apply, unit_of_ne hf, add_zero]
  · have hf : f.1 ≠ e := fun h => he (h ▸ f.2)
    rw [Pi.add_apply, unit_of_ne Sum.inr_ne_inl, add_zero]
    simp only [grayMap, Pi.add_apply, unit_of_ne hf, add_zero]
    rfl

private lemma grayMap_hi (x y : Torus L) {e : ι} (he : L e = 4) (hxy : ∀ f, f ≠ e → y f = x f)
    (h1 : grayHi (ZMod.ringEquivCongr he (y e)) = grayHi (ZMod.ringEquivCongr he (x e)) + 1)
    (h2 : grayLo (ZMod.ringEquivCongr he (y e)) = grayLo (ZMod.ringEquivCongr he (x e))) :
    grayMap L y = grayMap L x + unit (splitLength L) (Sum.inl e) := by
  funext i
  rcases i with f | f
  · by_cases hf : f = e
    · subst hf
      rw [Pi.add_apply, unit_same]
      simp only [grayMap, dite_eq_left he, h1, map_add, map_one]
    · rw [Pi.add_apply, unit_of_ne (fun h => hf (Sum.inl_injective h))]
      simp only [grayMap, hxy f hf, add_zero]
  · rw [Pi.add_apply, unit_of_ne Sum.inr_ne_inl, add_zero]
    by_cases hf : f.1 = e
    · obtain ⟨f, hf'⟩ := f
      subst hf
      exact h2
    · simp only [grayMap, hxy f.1 hf]
      rfl

private lemma grayMap_lo (x y : Torus L) {e : ι} (he : L e = 4) (hxy : ∀ f, f ≠ e → y f = x f)
    (h1 : grayHi (ZMod.ringEquivCongr he (y e)) = grayHi (ZMod.ringEquivCongr he (x e)))
    (h2 : grayLo (ZMod.ringEquivCongr he (y e)) = grayLo (ZMod.ringEquivCongr he (x e)) + 1) :
    grayMap L y = grayMap L x + unit (splitLength L) (Sum.inr ⟨e, he⟩) := by
  funext i
  rcases i with f | f
  · rw [Pi.add_apply, unit_of_ne Sum.inl_ne_inr, add_zero]
    by_cases hf : f = e
    · subst hf
      simp only [grayMap, dite_eq_left he, h1]
    · simp only [grayMap, hxy f hf]
  · by_cases hf : f.1 = e
    · obtain ⟨f, hf'⟩ := f
      subst hf
      rw [Pi.add_apply, unit_same]
      exact h2
    · rw [Pi.add_apply, unit_of_ne (fun h => hf (congrArg Subtype.val (Sum.inr_injective h))),
        add_zero]
      simp only [grayMap, hxy f.1 hf]
      rfl

/-- A step in a direction of the old product is a step in a new direction with the same coupling. -/
private lemma grayMap_step (s : ι → Perm (ZMod 3)) (x : Torus L) (e : ι) :
    ∃ i, splitCoupling L s i = s e ∧
      grayMap L (x + unit L e) = grayMap L x + unit (splitLength L) i := by
  by_cases he : L e = 4
  · have hxy : ∀ f, f ≠ e → (x + unit L e) f = x f := fun f hf => by
      rw [Pi.add_apply, unit_of_ne hf, add_zero]
    have hz : ZMod.ringEquivCongr he ((x + unit L e) e) = ZMod.ringEquivCongr he (x e) + 1 := by
      rw [Pi.add_apply, unit_same, map_add, map_one]
    have key : ∀ z : ZMod 4, (grayHi (z + 1) = grayHi z + 1 ∧ grayLo (z + 1) = grayLo z) ∨
        (grayHi (z + 1) = grayHi z ∧ grayLo (z + 1) = grayLo z + 1) := by decide
    rcases key (ZMod.ringEquivCongr he (x e)) with h | h
    · exact ⟨Sum.inl e, rfl, grayMap_hi x _ he hxy (hz ▸ h.1) (hz ▸ h.2)⟩
    · exact ⟨Sum.inr ⟨e, he⟩, rfl, grayMap_lo x _ he hxy (hz ▸ h.1) (hz ▸ h.2)⟩
  · exact ⟨Sum.inl e, rfl, grayMap_other x he⟩

/-- Every step in a new direction comes from a step in an old direction. -/
private lemma grayMap_lift (x : Torus L) (i : ι ⊕ {e : ι // L e = 4}) :
    ∃ e y, (x + unit L e = y ∨ x = y + unit L e) ∧
      grayMap L y = grayMap L x + unit (splitLength L) i := by
  have hback : ∀ e (he : L e = 4) (w : ZMod 4), (w = ZMod.ringEquivCongr he (x e) + 1 ∨
      w = ZMod.ringEquivCongr he (x e) - 1) → ∃ y, (x + unit L e = y ∨ x = y + unit L e) ∧
        (∀ f, f ≠ e → y f = x f) ∧ ZMod.ringEquivCongr he (y e) = w := by
    rintro e he w (rfl | rfl)
    · refine ⟨x + unit L e, Or.inl rfl, fun f hf => ?_, ?_⟩
      · rw [Pi.add_apply, unit_of_ne hf, add_zero]
      · rw [Pi.add_apply, unit_same, map_add, map_one]
    · refine ⟨x - unit L e, Or.inr (by rw [sub_add_cancel]), fun f hf => ?_, ?_⟩
      · rw [Pi.sub_apply, unit_of_ne hf, sub_zero]
      · rw [Pi.sub_apply, unit_same, map_sub, map_one]
  have key : ∀ z : ZMod 4,
      (∃ w, (w = z + 1 ∨ w = z - 1) ∧ grayHi w = grayHi z + 1 ∧ grayLo w = grayLo z) ∧
      ∃ w, (w = z + 1 ∨ w = z - 1) ∧ grayHi w = grayHi z ∧ grayLo w = grayLo z + 1 := by decide
  rcases i with e | ⟨e, he⟩
  · by_cases he : L e = 4
    · obtain ⟨w, hw, h1, h2⟩ := (key (ZMod.ringEquivCongr he (x e))).1
      obtain ⟨y, hy, hxy, rfl⟩ := hback e he w hw
      exact ⟨e, y, hy, grayMap_hi x y he hxy h1 h2⟩
    · exact ⟨e, _, Or.inl rfl, grayMap_other x he⟩
  · obtain ⟨w, hw, h1, h2⟩ := (key (ZMod.ringEquivCongr he (x e))).2
    obtain ⟨y, hy, hxy, rfl⟩ := hback e he w hw
    exact ⟨e, y, hy, grayMap_lo x y he hxy h1 h2⟩

end Steps

private lemma splitLength_ne_one {L : ι → ℕ} (hL : ∀ e, L e ≠ 1) (i) : splitLength L i ≠ 1 := by
  rcases i with e | e
  · by_cases he : L e = 4
    · rw [← splitLength_four L he]; decide
    · rw [← splitLength_other L he]; exact hL e
  · change 2 ≠ 1; decide

private lemma splitLength_ne_four (L : ι → ℕ) (i) : splitLength L i ≠ 4 := by
  rcases i with e | e
  · by_cases he : L e = 4
    · rw [← splitLength_four L he]; decide
    · rwa [← splitLength_other L he]
  · change 2 ≠ 4; decide

/-- **Splitting the directions of length four.** The Gray code is an isomorphism from the network
with direction couplings `s` on `∏ ℤ/L_e` to the network in which every direction of length `4` is
replaced by two directions of length `2` with the same coupling: it preserves the adjacency and the
couplings. By `transport_mem_symmetries_iff` it therefore carries the symmetries of the first
network onto the symmetries of the second. -/
theorem gray_isomorphism {ι : Type*} [DecidableEq ι] [Finite ι] {L : ι → ℕ}
    (s : ι → Perm (ZMod 3)) :
    (∀ x y : Torus L,
      (torusGraph (splitLength L)).Adj (gray L x) (gray L y) ↔ (torusGraph L).Adj x y) ∧
    ∀ x y : Torus L, (torusGraph L).Adj x y →
      (directionNetwork (splitLength L) (splitCoupling L s)).label (gray L x) (gray L y) =
        (directionNetwork L s).label x y := by
  have hne1 : ∀ {κ : Type _} [DecidableEq κ] (M : κ → ℕ) (x : Torus M) (e : κ),
      x ≠ x + unit M e → M e ≠ 1 := fun M x e hne h1 => by
    have : unit M e = 0 := by
      have : Subsingleton (ZMod (M e)) := by rw [h1]; infer_instance
      rw [unit, Pi.single_eq_zero_iff]; exact Subsingleton.elim _ _
    exact hne (by rw [this, add_zero])
  have adj : ∀ {κ : Type _} [DecidableEq κ] (M : κ → ℕ) (x y : Torus M), (torusGraph M).Adj x y ↔
      x ≠ y ∧ ∃ e, x + unit M e = y ∨ x = y + unit M e := fun M x y => by
    simp only [torusGraph, SimpleGraph.addCayley_adj', Set.exists_range_iff]
  have h1 : ∀ x y : Torus L, gray L x ≠ gray L y → (∃ i, gray L x + unit (splitLength L) i =
      gray L y) → (torusGraph L).Adj x y := by
    rintro x y hne ⟨i, hi⟩
    obtain ⟨e, z, hz, hz'⟩ := grayMap_lift x i
    obtain rfl : y = z := (grayMap_bijective L).1 (hi.symm.trans hz'.symm)
    exact (adj L x y).2 ⟨fun h => hne (congrArg _ h), e, hz⟩
  have hA : ∀ x y : Torus L,
      (torusGraph (splitLength L)).Adj (gray L x) (gray L y) ↔ (torusGraph L).Adj x y := by
    intro x y
    constructor
    · intro h
      obtain ⟨hne, i, h | h⟩ := (adj _ _ _).1 h
      · exact h1 x y hne ⟨i, h⟩
      · exact (h1 y x hne.symm ⟨i, h.symm⟩).symm
    · intro h
      obtain ⟨hne, e, rfl | rfl⟩ := (adj _ _ _).1 h
      · obtain ⟨i, _, hi⟩ := grayMap_step (fun _ => 1) x e
        exact (adj _ _ _).2 ⟨(gray L).injective.ne hne, i, Or.inl hi.symm⟩
      · obtain ⟨i, _, hi⟩ := grayMap_step (fun _ => 1) y e
        exact (adj _ _ _).2 ⟨(gray L).injective.ne hne, i, Or.inr hi⟩
  refine ⟨hA, fun x y h => ?_⟩
  obtain ⟨hne, e, rfl | rfl⟩ := (adj _ _ _).1 h
  · obtain ⟨i, hs, hi⟩ := grayMap_step s x e
    have h' : splitLength L i ≠ 1 := hne1 _ (gray L x) i fun h0 =>
      hne ((gray L).injective (h0.trans hi.symm))
    rw [(label_step s x (hne1 _ x e hne)).1, ← hs,
      ← (label_step (splitCoupling L s) (gray L x) h').1]
    exact congrArg _ hi
  · obtain ⟨i, hs, hi⟩ := grayMap_step s y e
    have h' : splitLength L i ≠ 1 := hne1 _ (gray L y) i fun h0 =>
      hne.symm ((gray L).injective (h0.trans hi.symm))
    rw [(label_step s y (hne1 _ y e hne.symm)).2, ← hs,
      ← (label_step (splitCoupling L s) (gray L y) h').2]
    exact congrArg (fun z =>
      (directionNetwork (splitLength L) (splitCoupling L s)).label z _) hi

/-! ## The number of symmetries -/

section Count

variable {ι : Type*} [DecidableEq ι] {L : ι → ℕ}

/-- The relabellings with a given cell map and one rotation at all cells are symmetries. -/
private lemma exists_mem [Finite ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) {s : ι → Perm (ZMod 3)}
    (P : {P : Perm ι // ∃ δ, IsCompatible L s P δ}) (hP : ∀ e, L (P.1 e) = L e) (ε : ι → ℤˣ)
    (a : Torus L) : ∃ g ∈ (directionNetwork L s).symmetries, g.cells = affine P.1 hP ε a := by
  have := Fintype.ofFinite ι
  obtain ⟨P, δ, h⟩ := P
  exact ⟨⟨affine P hP ε a, fun x => rotation (2 * δ + directionSign s x • 0)⟩,
    (mem_symmetries_iff_affine hL hL4 s _).2 ⟨P, δ, h, ε, a, 0, Or.inl rfl, rfl, fun _ => rfl⟩, rfl⟩

private lemma card_hiddenSymmetries [Finite ι] (hL : ∀ e, L e ≠ 1) (s : ι → Perm (ZMod 3))
    [Decidable (∀ e, Perm.sign (s e) = -1 → Even (L e))] :
    Nat.card (hiddenSymmetries (directionNetwork L s)) =
      if ∀ e, Perm.sign (s e) = -1 → Even (L e) then 3 else 1 := by
  have := Fintype.ofFinite ι
  let f : {a : ZMod 3 // a = 0 ∨ ∀ e, Perm.sign (s e) = -1 → Even (L e)} →
      hiddenSymmetries (directionNetwork L s) := fun a =>
    ⟨staggered (directionSign s) a.1, (mem_hiddenSymmetries_iff hL s _).2 ⟨a.1, rfl, a.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h1 := congrArg Subtype.val h
      have h2 := DFunLike.congr_fun (congrFun (congrArg Relabelling.axes h1) 0) 0
      simp only [f, staggered, Equiv.coe_addRight, zero_add] at h2
      exact Subtype.ext ((smul_left_cancel_iff _).1 h2)
    · rintro ⟨g, hg⟩
      obtain ⟨a, rfl, ha⟩ := (mem_hiddenSymmetries_iff hL s g).1 hg
      exact ⟨⟨a, ha⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  split_ifs with h
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Or.inr h), Nat.card_zmod]
  · simp only [h, or_false]
    simp

private lemma card_symmetries_of_split [Finite ι] (hL : ∀ e, L e ≠ 1)
    (hL4 : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4)
    (s : ι → Perm (ZMod 3)) [Decidable (∀ e, Perm.sign (s e) = -1 → Even (L e))] :
    Nat.card (directionNetwork L s).symmetries =
      Nat.card (Torus L) * 2 ^ Nat.card {e : ι // L e ≠ 2} *
        Nat.card {P : Perm ι // ∃ δ, IsCompatible L s P δ} *
          if ∀ e, Perm.sign (s e) = -1 → Even (L e) then 3 else 1 := by
  classical
  have := Fintype.ofFinite ι
  have len : ∀ P : {P : Perm ι // ∃ δ, IsCompatible L s P δ}, ∀ e, L (P.1 e) = L e :=
    fun P => P.2.choose_spec.length
  let ext : ({e : ι // L e ≠ 2} → ℤˣ) → ι → ℤˣ := fun ε e => if h : L e ≠ 2 then ε ⟨e, h⟩ else 1
  choose frame hmem hcell using fun (P : {P : Perm ι // ∃ δ, IsCompatible L s P δ})
    (ε : {e : ι // L e ≠ 2} → ℤˣ) (a : Torus L) => exists_mem hL hL4 P (len P) (ext ε) a
  let Φ : {P : Perm ι // ∃ δ, IsCompatible L s P δ} × ({e : ι // L e ≠ 2} → ℤˣ) × Torus L ×
      hiddenSymmetries (directionNetwork L s) → (directionNetwork L s).symmetries := fun q =>
    ⟨frame q.1 q.2.1 q.2.2.1 * q.2.2.2.1, Subgroup.mul_mem _ (hmem _ _ _) q.2.2.2.2.1⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨P, ε, a, h⟩ ⟨P', ε', a', h'⟩ hq
      have h1 : frame P ε a * h.1 = frame P' ε' a' * h'.1 := congrArg Subtype.val hq
      have h2 : (frame P ε a).cells * h.1.cells = (frame P' ε' a').cells * h'.1.cells :=
        congrArg Relabelling.cells h1
      have h3 : h.1.cells = 1 := h.2.2
      have h4 : h'.1.cells = 1 := h'.2.2
      rw [h3, h4, mul_one, mul_one, hcell, hcell] at h2
      obtain ⟨ha, hP⟩ := (affine_eq_affine_iff _ _ _ _ _ _).1 h2
      obtain rfl : P = P' := Subtype.ext (Equiv.ext fun e => (hP e (hL e)).1)
      subst ha
      obtain rfl : ε = ε' := by
        funext e
        have := (hP e.1 (hL e.1)).2 e.2
        simpa only [ext, dite_eq_left e.2] using this
      obtain rfl : h = h' := Subtype.ext (mul_left_cancel h1)
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨P, δ, hP, ε, a, b, _, hc, _⟩ := (mem_symmetries_iff_affine hL hL4 s g).1 hg
      let P' : {P : Perm ι // ∃ δ, IsCompatible L s P δ} := ⟨P, δ, hP⟩
      let ε' : {e : ι // L e ≠ 2} → ℤˣ := fun e => ε e.1
      have h1 : (frame P' ε' a).cells = g.cells := by
        rw [hc, hcell]
        refine (affine_eq_affine_iff _ _ _ _ _ _).2 ⟨rfl, fun e _ => ⟨rfl, fun he => ?_⟩⟩
        simp only [ext, dite_eq_left he, ε']
      refine ⟨⟨P', ε', a, ⟨(frame P' ε' a)⁻¹ * g,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem _ _ _)) hg, ?_⟩⟩, ?_⟩
      · change (frame P' ε' a).cells⁻¹ * g.cells = 1
        rw [h1, inv_mul_cancel]
      · exact Subtype.ext (mul_inv_cancel_left _ _)
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fun, card_hiddenSymmetries hL s]
  have h2 : Nat.card ℤˣ = 2 := by simp
  rw [h2]
  ring

omit [DecidableEq ι] in
private lemma split_even_iff (s : ι → Perm (ZMod 3)) :
    (∀ i, Perm.sign (splitCoupling L s i) = -1 → Even (splitLength L i)) ↔
      ∀ e, Perm.sign (s e) = -1 → Even (L e) := by
  constructor
  · intro h e he
    by_cases h4 : L e = 4
    · rw [h4]; decide
    · rw [splitLength_other L h4]; exact h (Sum.inl e) he
  · rintro h (e | e) he
    · by_cases h4 : L e = 4
      · rw [← splitLength_four L h4]; decide
      · rw [← splitLength_other L h4]; exact h e he
    · change Even 2; decide

/-- **The number of symmetries of a direction coupling** on a finite product of cycles of any
lengths at least `2`. After every direction of length `4` has been split into two of length `2`, the
order of the symmetry group is the product of the number of cells, of a factor `2` for every
direction of length at least `3`, of the number of compatible permutations of the directions, and of
a factor `3` if every direction whose coupling is a transposition has even length. -/
theorem card_symmetries {ι : Type*} [DecidableEq ι] [Fintype ι] {L : ι → ℕ}
    (hL : ∀ e, 2 ≤ L e) (s : ι → Perm (ZMod 3))
    [Decidable (∀ e, Perm.sign (s e) = -1 → Even (L e))] :
    Nat.card (directionNetwork L s).symmetries =
      (∏ e, L e) * 2 ^ Nat.card {i // 3 ≤ splitLength L i} *
        Nat.card {P : Perm (ι ⊕ {e : ι // L e = 4}) //
          ∃ δ, IsCompatible (splitLength L) (splitCoupling L s) P δ} *
          if ∀ e, Perm.sign (s e) = -1 → Even (L e) then 3 else 1 := by
  classical
  have hL1 : ∀ e, L e ≠ 1 := fun e h => by have := hL e; omega
  have h1 : Nat.card (directionNetwork L s).symmetries =
      Nat.card (directionNetwork (splitLength L) (splitCoupling L s)).symmetries :=
    Nat.card_congr ((transport (gray L)).toEquiv.subtypeEquiv fun g =>
      (transport_mem_symmetries_iff _ _ (gray L) (gray_isomorphism s).1 (gray_isomorphism s).2
        g).symm)
  have h2 : Nat.card (Torus (splitLength L)) = ∏ e, L e := by
    rw [← Nat.card_congr (gray L), Nat.card_pi]
    simp
  have h3 : ∀ i, splitLength L i ≠ 2 ↔ 3 ≤ splitLength L i := by
    intro i
    have : 2 ≤ splitLength L i := by
      rcases i with e | e
      · by_cases he : L e = 4
        · rw [← splitLength_four L he]
        · rw [← splitLength_other L he]; exact hL e
      · exact le_rfl
    omega
  rw [h1, card_symmetries_of_split (splitLength_ne_one hL1)
      (fun i _ _ h => absurd h (splitLength_ne_four L i)), h2,
    Nat.card_congr (Equiv.subtypeEquivRight h3)]
  rw [ite_congr (propext (split_even_iff s)) (fun _ => rfl) fun _ => rfl]

end Count

end D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
