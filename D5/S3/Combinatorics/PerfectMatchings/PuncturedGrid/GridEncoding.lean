/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Coordinates and tail assignments for the rectangular board with one even-even hole. -/

import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The Byun–Goddard rectangle with an even white hole

The board uses zero-based indices for the paper's one-based cells
(arXiv:2502.05918v2, Conjecture 2). Each black cell labels one primal edge
and one dual edge. The exterior is the dual vertex `none`.
-/

namespace ByunGridEncoding

abbrev Cell (p q : ℕ) := Fin (2 * p + 1) × Fin (2 * q + 1)
abbrev Primal (p q : ℕ) := Fin (p + 1) × Fin (q + 1)
abbrev FaceCell (p q : ℕ) := Fin p × Fin q
abbrev Dual (p q : ℕ) := Option (FaceCell p q)
abbrev Black (p q : ℕ) := (Fin (p + 1) × Fin q) ⊕ (Fin p × Fin (q + 1))
abbrev White (p q : ℕ) (z : FaceCell p q) := Primal p q ⊕ {f : FaceCell p q // f ≠ z}

variable {p q : ℕ}

private def oddIndex {n : ℕ} (i : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

private def evenIndex {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private theorem evenIndex_mod {n : ℕ} (i : Fin n) : (evenIndex i).val % 2 = 1 := by
  change (2 * i.val + 1) % 2 = 1
  omega

/-- Coordinates on the odd-odd cells, with parity in the paper's one-based convention. -/
private def primalCell (v : Primal p q) : Cell p q := (oddIndex v.1, oddIndex v.2)

/-- Coordinates on the even-even cells, including the cell that can be deleted. -/
def faceCell (f : FaceCell p q) : Cell p q := (evenIndex f.1, evenIndex f.2)

def blackCoord : Black p q → Cell p q
  | .inl (i, j) => (oddIndex i, evenIndex j)
  | .inr (i, j) => (evenIndex i, oddIndex j)

/-- Equal coordinate parities characterize the majority color. Shifting both
indices by one to use the paper's convention preserves equality of parities. -/
private def IsWhite (c : Cell p q) : Prop := c.1.val % 2 = c.2.val % 2

abbrev LiveCell (z : FaceCell p q) := {c : Cell p q // c ≠ faceCell z}
private abbrev WhiteCell (z : FaceCell p q) := {c : Cell p q // IsWhite c ∧ c ≠ faceCell z}
private abbrev BlackCell (p q : ℕ) := {c : Cell p q // ¬ IsWhite c}

private theorem primalCell_white (v : Primal p q) : IsWhite (primalCell v) := by
  change (2 * v.1.val) % 2 = (2 * v.2.val) % 2
  omega

private theorem faceCell_white (f : FaceCell p q) : IsWhite (faceCell f) := by
  change (2 * f.1.val + 1) % 2 = (2 * f.2.val + 1) % 2
  omega

private theorem blackCoord_black (b : Black p q) : ¬ IsWhite (blackCoord b) := by
  cases b with
  | inl b =>
    change (2 * b.1.val) % 2 ≠ (2 * b.2.val + 1) % 2
    omega
  | inr b =>
    change (2 * b.1.val + 1) % 2 ≠ (2 * b.2.val) % 2
    omega

private theorem primalCell_ne_faceCell (v : Primal p q) (f : FaceCell p q) :
    primalCell v ≠ faceCell f := by
  intro h
  have hrow := congrArg (fun c : Cell p q => c.1.val) h
  change 2 * v.1.val = 2 * f.1.val + 1 at hrow
  omega

private theorem faceCell_injective : Function.Injective (@faceCell p q) := by
  intro f g h
  have hrow := congrArg (fun c : Cell p q => c.1.val) h
  have hcol := congrArg (fun c : Cell p q => c.2.val) h
  change 2 * f.1.val + 1 = 2 * g.1.val + 1 at hrow
  change 2 * f.2.val + 1 = 2 * g.2.val + 1 at hcol
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def oddPart {n : ℕ} (i : Fin (2 * n + 1)) : Fin (n + 1) :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

private def evenPart {n : ℕ} (i : Fin (2 * n + 1)) (h : i.val % 2 = 1) : Fin n :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

private theorem oddIndex_part {n : ℕ} (i : Fin (2 * n + 1)) (h : i.val % 2 = 0) :
    oddIndex (oddPart i) = i := Fin.ext (show 2 * (i.val / 2) = i.val by omega)

private theorem evenIndex_part {n : ℕ} (i : Fin (2 * n + 1)) (h : i.val % 2 = 1) :
    evenIndex (evenPart i h) = i := Fin.ext (show 2 * (i.val / 2) + 1 = i.val by omega)

private theorem oddPart_index {n : ℕ} (i : Fin (n + 1)) :
    oddPart (oddIndex i) = i := Fin.ext (show (2 * i.val) / 2 = i.val by omega)

private theorem evenPart_index {n : ℕ} (i : Fin n) (h : (evenIndex i).val % 2 = 1) :
    evenPart (evenIndex i) h = i := Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)

private def whiteCoord {z : FaceCell p q} : White p q z → Cell p q
  | .inl v => primalCell v
  | .inr f => faceCell f.val

private def encodeWhite {z : FaceCell p q} (w : White p q z) : WhiteCell z :=
  ⟨whiteCoord w, by
    cases w with
    | inl v => exact ⟨primalCell_white v, primalCell_ne_faceCell v z⟩
    | inr f => exact ⟨faceCell_white f.val, fun h => f.property (faceCell_injective h)⟩⟩

/-- Parse a surviving majority-color cell into its primal vertex or bounded dual vertex. -/
private def parseWhite {z : FaceCell p q} (c : WhiteCell z) : White p q z := by
  have hc : c.val.1.val % 2 = c.val.2.val % 2 := c.property.1
  by_cases h : c.val.1.val % 2 = 0
  · exact .inl (oddPart c.val.1, oddPart c.val.2)
  · have hi : c.val.1.val % 2 = 1 := by omega
    have hj : c.val.2.val % 2 = 1 := by omega
    let f : FaceCell p q := (evenPart c.val.1 hi, evenPart c.val.2 hj)
    have hf : faceCell f = c.val :=
      Prod.ext (evenIndex_part _ hi) (evenIndex_part _ hj)
    exact .inr ⟨f, fun hfz => c.property.2 (hf.symm.trans (congrArg faceCell hfz))⟩

private theorem parseWhite_encodeWhite {z : FaceCell p q} (w : White p q z) :
    parseWhite (encodeWhite w) = w := by
  cases w with
  | inl v =>
    have hi : (oddIndex v.1).val % 2 = 0 := by change (2 * v.1.val) % 2 = 0; omega
    unfold parseWhite
    split
    · exact congrArg Sum.inl (Prod.ext (oddPart_index v.1) (oddPart_index v.2))
    · next h => exact (h hi).elim
  | inr f =>
    have hi : (evenIndex f.val.1).val % 2 ≠ 0 := by
      change (2 * f.val.1.val + 1) % 2 ≠ 0
      omega
    unfold parseWhite
    split
    · next h => exact (hi h).elim
    · exact congrArg Sum.inr
        (Subtype.ext (Prod.ext (evenPart_index f.val.1 (evenIndex_mod f.val.1))
          (evenPart_index f.val.2 (evenIndex_mod f.val.2))))

private theorem encodeWhite_parseWhite {z : FaceCell p q} (c : WhiteCell z) :
    encodeWhite (parseWhite c) = c := by
  have hc : c.val.1.val % 2 = c.val.2.val % 2 := c.property.1
  apply Subtype.ext
  unfold parseWhite
  split
  · next h =>
    exact Prod.ext (oddIndex_part _ h) (oddIndex_part _ (hc.symm.trans h))
  · next h =>
    exact Prod.ext (evenIndex_part _ (by omega)) (evenIndex_part _ (by omega))

private def encodeBlack (b : Black p q) : BlackCell p q :=
  ⟨blackCoord b, blackCoord_black b⟩

/-- Parse either mixed-parity cell into its physical black label. -/
private def parseBlack (c : BlackCell p q) : Black p q := by
  have hc : c.val.1.val % 2 ≠ c.val.2.val % 2 := c.property
  by_cases h : c.val.1.val % 2 = 0
  · exact .inl (oddPart c.val.1, evenPart c.val.2 (by omega))
  · exact .inr (evenPart c.val.1 (by omega), oddPart c.val.2)

private theorem parseBlack_encodeBlack (b : Black p q) : parseBlack (encodeBlack b) = b := by
  cases b with
  | inl b =>
    have hi : (oddIndex b.1).val % 2 = 0 := by change (2 * b.1.val) % 2 = 0; omega
    unfold parseBlack
    split
    · exact congrArg Sum.inl
        (Prod.ext (oddPart_index b.1) (evenPart_index b.2 (evenIndex_mod b.2)))
    · next h => exact (h hi).elim
  | inr b =>
    have hi : (evenIndex b.1).val % 2 ≠ 0 := by
      change (2 * b.1.val + 1) % 2 ≠ 0
      omega
    unfold parseBlack
    split
    · next h => exact (hi h).elim
    · exact congrArg Sum.inr
        (Prod.ext (evenPart_index b.1 (evenIndex_mod b.1)) (oddPart_index b.2))

private theorem encodeBlack_parseBlack (c : BlackCell p q) : encodeBlack (parseBlack c) = c := by
  have hc : c.val.1.val % 2 ≠ c.val.2.val % 2 := c.property
  apply Subtype.ext
  unfold parseBlack
  split
  · next h => exact Prod.ext (oddIndex_part _ h) (evenIndex_part _ (by omega))
  · next h => exact Prod.ext (evenIndex_part _ (by omega)) (oddIndex_part _ (by omega))

/-- One-based coordinates outside the board are never needed to represent an edge.
A coarse dual coordinate outside its face bounds represents the exterior. -/
def faceAt (p q i j : ℕ) : Dual p q :=
  if h : i < p ∧ j < q then some (⟨i, h.1⟩, ⟨j, h.2⟩) else none

private theorem faceAt_eq_none_iff (i j : ℕ) :
    faceAt p q i j = none ↔ p ≤ i ∨ q ≤ j := by
  unfold faceAt
  split
  · next h => simp [show ¬ (p ≤ i ∨ q ≤ j) by omega]
  · next h => simp [show p ≤ i ∨ q ≤ j by omega]

private theorem faceAt_eq_some_iff (i j : ℕ) (f : FaceCell p q) :
    faceAt p q i j = some f ↔ i = f.1.val ∧ j = f.2.val := by
  unfold faceAt
  split
  · simp [Prod.ext_iff, Fin.ext_iff]
  · next h =>
    constructor
    · intro he
      cases he
    · rintro ⟨rfl, rfl⟩
      exact False.elim (h ⟨f.1.isLt, f.2.isLt⟩)

def primalEnds : Black p q → Primal p q × Primal p q
  | .inl (i, j) => ((i, j.castSucc), (i, j.succ))
  | .inr (i, j) => ((i.castSucc, j), (i.succ, j))

def dualEnds : Black p q → Dual p q × Dual p q
  | .inl (i, j) =>
      (if i.val = 0 then none else faceAt p q (i.val - 1) j.val, faceAt p q i.val j.val)
  | .inr (i, j) =>
      (if j.val = 0 then none else faceAt p q i.val (j.val - 1), faceAt p q i.val j.val)

private theorem dual_inl_first_eq_some (i : Fin (p + 1)) (j : Fin q) (f : FaceCell p q) :
    (dualEnds (Sum.inl (i, j))).1 = some f ↔ f.1.val + 1 = i.val ∧ f.2.val = j.val := by
  change (if i.val = 0 then none else faceAt p q (i.val - 1) j.val) = some f ↔ _
  split
  · next hi => simp [hi]
  · next hi =>
    rw [faceAt_eq_some_iff]
    omega

private theorem dual_inr_first_eq_some (i : Fin p) (j : Fin (q + 1)) (f : FaceCell p q) :
    (dualEnds (Sum.inr (i, j))).1 = some f ↔ f.1.val = i.val ∧ f.2.val + 1 = j.val := by
  change (if j.val = 0 then none else faceAt p q i.val (j.val - 1)) = some f ↔ _
  split
  · next hj => simp [hj]
  · next hj =>
    rw [faceAt_eq_some_iff]
    omega

theorem primalEnds_ne (b : Black p q) : (primalEnds b).1 ≠ (primalEnds b).2 := by
  cases b with
  | inl b =>
    intro h
    have hv := congrArg (fun v : Primal p q => v.2.val) h
    change b.2.val = b.2.val + 1 at hv
    omega
  | inr b =>
    intro h
    have hv := congrArg (fun v : Primal p q => v.1.val) h
    change b.1.val = b.1.val + 1 at hv
    omega

theorem dualEnds_ne (z : FaceCell p q) (b : Black p q) :
    (dualEnds b).1 ≠ (dualEnds b).2 := by
  cases b with
  | inl b =>
    rcases b with ⟨i, j⟩
    intro h
    by_cases hi : i.val < p
    · let f : FaceCell p q := (⟨i.val, hi⟩, j)
      have hr : (dualEnds (Sum.inl (i, j))).2 = some f :=
        (faceAt_eq_some_iff i.val j.val f).2 ⟨rfl, rfl⟩
      have hl := (dual_inl_first_eq_some i j f).1 (h.trans hr)
      have hi' : i.val + 1 = i.val := hl.1
      omega
    · have hi0 : i.val ≠ 0 := by have := z.1.isLt; omega
      have hip : i.val - 1 < p := by have := i.isLt; have := z.1.isLt; omega
      let f : FaceCell p q := (⟨i.val - 1, hip⟩, j)
      have hl : (dualEnds (Sum.inl (i, j))).1 = some f :=
        (dual_inl_first_eq_some i j f).2 ⟨by change i.val - 1 + 1 = i.val; omega, rfl⟩
      have hr : (dualEnds (Sum.inl (i, j))).2 = none :=
        (faceAt_eq_none_iff i.val j.val).2 (Or.inl (by omega))
      exact Option.some_ne_none _ (hl.symm.trans (h.trans hr))
  | inr b =>
    rcases b with ⟨i, j⟩
    intro h
    by_cases hj : j.val < q
    · let f : FaceCell p q := (i, ⟨j.val, hj⟩)
      have hr : (dualEnds (Sum.inr (i, j))).2 = some f :=
        (faceAt_eq_some_iff i.val j.val f).2 ⟨rfl, rfl⟩
      have hl := (dual_inr_first_eq_some i j f).1 (h.trans hr)
      have hj' : j.val + 1 = j.val := hl.2
      omega
    · have hj0 : j.val ≠ 0 := by have := z.2.isLt; omega
      have hjq : j.val - 1 < q := by have := j.isLt; have := z.2.isLt; omega
      let f : FaceCell p q := (i, ⟨j.val - 1, hjq⟩)
      have hl : (dualEnds (Sum.inr (i, j))).1 = some f :=
        (dual_inr_first_eq_some i j f).2 ⟨rfl, by change j.val - 1 + 1 = j.val; omega⟩
      have hr : (dualEnds (Sum.inr (i, j))).2 = none :=
        (faceAt_eq_none_iff i.val j.val).2 (Or.inr (by omega))
      exact Option.some_ne_none _ (hl.symm.trans (h.trans hr))

/-- Manhattan distance one on cells of the actual rectangle. -/
def Adjacent (a b : Cell p q) : Prop :=
  (a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

/-- The side and the direction of a selected edge are determined by its live white tail. -/
def TailIncident {z : FaceCell p q} (b : Black p q) : White p q z → Prop
  | .inl v => (primalEnds b).1 = v ∨ (primalEnds b).2 = v
  | .inr f => (dualEnds b).1 = some f.val ∨ (dualEnds b).2 = some f.val

theorem adjacent_iff_tailIncident {z : FaceCell p q} (b : Black p q) (w : White p q z) :
    Adjacent (blackCoord b) (whiteCoord w) ↔ TailIncident b w := by
  cases b with
  | inl b =>
    rcases b with ⟨i, j⟩
    cases w with
    | inl v =>
      simp only [Adjacent, blackCoord, whiteCoord, primalCell, oddIndex, evenIndex,
        TailIncident, primalEnds, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    | inr f =>
      simp only [TailIncident, dual_inl_first_eq_some]
      change Adjacent (blackCoord (Sum.inl (i, j))) (faceCell f.val) ↔
        (_ ∧ _) ∨ faceAt p q i.val j.val = some f.val
      simp only [Adjacent, blackCoord, faceCell, oddIndex, evenIndex, faceAt_eq_some_iff]
      omega
  | inr b =>
    rcases b with ⟨i, j⟩
    cases w with
    | inl v =>
      simp only [Adjacent, blackCoord, whiteCoord, primalCell, oddIndex, evenIndex,
        TailIncident, primalEnds, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    | inr f =>
      simp only [TailIncident, dual_inr_first_eq_some]
      change Adjacent (blackCoord (Sum.inr (i, j))) (faceCell f.val) ↔
        (_ ∧ _) ∨ faceAt p q i.val j.val = some f.val
      simp only [Adjacent, blackCoord, faceCell, oddIndex, evenIndex, faceAt_eq_some_iff]
      omega


private theorem Adjacent.symm {a b : Cell p q} : Adjacent a b → Adjacent b a := by
  rintro (⟨h, hs⟩ | ⟨h, hs⟩)
  · exact Or.inl ⟨h.symm, hs.elim Or.inr Or.inl⟩
  · exact Or.inr ⟨h.symm, hs.elim Or.inr Or.inl⟩

private theorem Adjacent.white_iff_not_white {a b : Cell p q} (h : Adjacent a b) :
    IsWhite a ↔ ¬ IsWhite b := by
  unfold IsWhite
  rcases h with ⟨h, hs | hs⟩ | ⟨h, hs | hs⟩ <;> omega

private def encodeLive {z : FaceCell p q} : Black p q ⊕ White p q z → LiveCell z
  | .inl b => ⟨blackCoord b, fun h => blackCoord_black b (h ▸ faceCell_white z)⟩
  | .inr w => ⟨whiteCoord w, (encodeWhite w).property.2⟩

private def parseLive {z : FaceCell p q} (c : LiveCell z) : Black p q ⊕ White p q z :=
  letI : Decidable (IsWhite c.val) := inferInstanceAs
    (Decidable (c.val.1.val % 2 = c.val.2.val % 2))
  if h : IsWhite c.val then .inr (parseWhite ⟨c.val, h, c.property⟩)
  else .inl (parseBlack ⟨c.val, h⟩)

/-- All cells of the rectangle except the specified even-even cell. -/
private def liveEquiv (z : FaceCell p q) : (Black p q ⊕ White p q z) ≃ LiveCell z where
  toFun := encodeLive
  invFun := parseLive
  left_inv x := by
    cases x with
    | inl b =>
      unfold parseLive
      split
      · next h => exact (blackCoord_black b h).elim
      · exact congrArg Sum.inl (parseBlack_encodeBlack b)
    | inr w =>
      unfold parseLive
      split
      · exact congrArg Sum.inr (parseWhite_encodeWhite w)
      · next h => exact (h (encodeWhite w).property.1).elim
  right_inv c := by
    unfold parseLive
    split
    · next h =>
      apply Subtype.ext
      exact congrArg (fun x : WhiteCell z => x.val)
        (encodeWhite_parseWhite ⟨c.val, h, c.property⟩)
    · next h =>
      apply Subtype.ext
      exact congrArg (fun x : BlackCell p q => x.val) (encodeBlack_parseBlack ⟨c.val, h⟩)

def boardGraph (z : FaceCell p q) : SimpleGraph (LiveCell z) where
  Adj a b := Adjacent a.val b.val
  symm.symm _ _ h := h.symm
  loopless.irrefl a := by simp [Adjacent]

private def incidenceGraph {B W : Type*} (r : B → W → Prop) : SimpleGraph (B ⊕ W) where
  Adj
    | .inl b, .inr w => r b w
    | .inr w, .inl b => r b w
    | _, _ => False
  symm.symm := by intro a b; cases a <;> cases b <;> exact id
  loopless.irrefl := by intro a; cases a <;> exact id

/-- The graph of labelled tail incidences is the actual punctured board graph. -/
private def boardIso (z : FaceCell p q) :
    incidenceGraph (@TailIncident p q z) ≃g boardGraph z where
  toEquiv := liveEquiv z
  map_rel_iff' := by
    intro x y
    cases x with
    | inl b =>
      cases y with
      | inl b' =>
        change Adjacent (blackCoord b) (blackCoord b') ↔ False
        exact ⟨fun h => blackCoord_black b (h.white_iff_not_white.mpr (blackCoord_black b')),
          False.elim⟩
      | inr w => exact adjacent_iff_tailIncident b w
    | inr w =>
      cases y with
      | inl b =>
        change Adjacent (whiteCoord w) (blackCoord b) ↔ TailIncident b w
        exact ⟨fun h => (adjacent_iff_tailIncident b w).mp h.symm,
          fun h => ((adjacent_iff_tailIncident b w).mpr h).symm⟩
      | inr w' =>
        change Adjacent (whiteCoord w) (whiteCoord w') ↔ False
        exact ⟨fun h => (h.white_iff_not_white.mp (encodeWhite w).property.1)
          (encodeWhite w').property.1, False.elim⟩

private def matchingFromTails {B W : Type*} {r : B → W → Prop}
    (f : B ≃ W) (hf : ∀ b, r b (f b)) :
    (incidenceGraph r).Subgraph :=
  (incidenceGraph r).toSubgraph (incidenceGraph (fun b w => f b = w)) (by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h ▸ hf _
    · exact h ▸ hf _
    · exact h)

private theorem matchingFromTails_perfect {B W : Type*} {r : B → W → Prop}
    (f : B ≃ W) (hf : ∀ b, r b (f b)) : (matchingFromTails f hf).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro x
  cases x with
  | inl b =>
    refine ⟨Sum.inr (f b), rfl, ?_⟩
    intro y hy
    cases y with
    | inl _ => exact False.elim hy
    | inr w => exact congrArg Sum.inr (Eq.symm (show f b = w from hy))
  | inr w =>
    refine ⟨Sum.inl (f.symm w), f.apply_symm_apply w, ?_⟩
    intro y hy
    cases y with
    | inl b =>
      exact congrArg Sum.inl (f.injective ((show f b = w from hy).trans
        (f.apply_symm_apply w).symm))
    | inr _ => exact False.elim hy

private theorem uniqueWhiteMate {B W : Type*} {r : B → W → Prop}
    {M : (incidenceGraph r).Subgraph} (hM : M.IsPerfectMatching) (b : B) :
    ∃! w, M.Adj (.inl b) (.inr w) := by
  obtain ⟨x, hx, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (.inl b)
  cases x with
  | inl _ => exact False.elim (M.adj_sub hx)
  | inr w => exact ⟨w, hx, fun w' hw' => Sum.inr.inj (hu (.inr w') hw')⟩

private theorem uniqueBlackMate {B W : Type*} {r : B → W → Prop}
    {M : (incidenceGraph r).Subgraph} (hM : M.IsPerfectMatching) (w : W) :
    ∃! b, M.Adj (.inl b) (.inr w) := by
  obtain ⟨x, hx, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (.inr w)
  cases x with
  | inl b => exact ⟨b, hx.symm, fun b' hb' => Sum.inl.inj (hu (.inl b') hb'.symm)⟩
  | inr _ => exact False.elim (M.adj_sub hx)

/-- Perfect matchings of an incidence graph are bijections selecting an incident tail. -/
private noncomputable def incidenceMatchingEquiv {B W : Type*} (r : B → W → Prop) :
    {M : (incidenceGraph r).Subgraph // M.IsPerfectMatching} ≃
      {f : B ≃ W // ∀ b, r b (f b)} := by
  let build : {f : B ≃ W // ∀ b, r b (f b)} →
      {M : (incidenceGraph r).Subgraph // M.IsPerfectMatching} :=
    fun f => ⟨matchingFromTails f.val f.property, matchingFromTails_perfect f.val f.property⟩
  refine (Equiv.ofBijective build ⟨?_, ?_⟩).symm
  · intro f g he
    apply Subtype.ext
    apply Equiv.ext
    intro b
    have h : (build f).val.Adj (.inl b) (.inr (f.val b)) := rfl
    rw [he] at h
    exact (show g.val b = f.val b from h).symm
  · rintro ⟨M, hM⟩
    let mate (b : B) : W := (uniqueWhiteMate hM b).exists.choose
    have hmate (b : B) : M.Adj (.inl b) (.inr (mate b)) :=
      (uniqueWhiteMate hM b).exists.choose_spec
    have hmate_iff (b : B) (w : W) : mate b = w ↔ M.Adj (.inl b) (.inr w) := by
      refine ⟨fun h => h ▸ hmate b, fun h => ?_⟩
      obtain ⟨w₀, _, hu⟩ := uniqueWhiteMate hM b
      exact (hu _ (hmate b)).trans (hu _ h).symm
    let f : B ≃ W := Equiv.ofBijective mate ⟨by
      intro a b h
      obtain ⟨b₀, _, hu⟩ := uniqueBlackMate hM (mate b)
      exact (hu _ ((hmate_iff a _).mp h)).trans (hu _ (hmate b)).symm, by
      intro w
      obtain ⟨b, hb, _⟩ := uniqueBlackMate hM w
      exact ⟨b, (hmate_iff b w).mpr hb⟩⟩
    refine ⟨⟨f, fun b => M.adj_sub (hmate b)⟩, ?_⟩
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact hM.2.verts_eq_univ.symm
    · funext x y
      apply propext
      cases x <;> cases y
      · exact ⟨False.elim, M.adj_sub⟩
      · exact hmate_iff _ _
      · exact (hmate_iff _ _).trans ⟨fun h => h.symm, fun h => h.symm⟩
      · exact ⟨False.elim, M.adj_sub⟩

private theorem perfectMatching_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    (M.map e.toHom).IsPerfectMatching := by
  refine ⟨hM.1.map e.toHom e.injective, fun w => ?_⟩
  exact ⟨e.symm w, hM.2 _, e.apply_symm_apply w⟩

private def perfectMatchingCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ {M : H.Subgraph // M.IsPerfectMatching} where
  toFun M := ⟨M.val.map e.toHom, perfectMatching_map e M.property⟩
  invFun M := ⟨M.val.map e.symm.toHom, perfectMatching_map e.symm M.property⟩
  left_inv M := by
    apply Subtype.ext
    change (M.val.map e.toHom).map e.symm.toHom = M.val
    rw [← SimpleGraph.Subgraph.map_comp, SimpleGraph.Iso.symm_toHom_comp_toHom,
      SimpleGraph.Subgraph.map_id]
  right_inv M := by
    apply Subtype.ext
    change (M.val.map e.symm.toHom).map e.toHom = M.val
    rw [← SimpleGraph.Subgraph.map_comp, SimpleGraph.Iso.toHom_comp_symm_toHom,
      SimpleGraph.Subgraph.map_id]

/-- A function selects one tail per physical label. Bijectivity gives each live white
vertex one outgoing labelled edge. The deleted hole and the exterior have no tail. -/
abbrev TailAssignment (z : FaceCell p q) :=
  {f : Black p q ≃ White p q z // ∀ b, TailIncident b (f b)}

/-- The first bridge from the punctured board's perfect matchings to paired edges. -/
noncomputable def boardMatchingEquiv (z : FaceCell p q) :
    {M : (boardGraph z).Subgraph // M.IsPerfectMatching} ≃ TailAssignment z :=
  (perfectMatchingCongr (boardIso z).symm).trans
    (incidenceMatchingEquiv (@TailIncident p q z))

end ByunGridEncoding
