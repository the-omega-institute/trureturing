/- GID: D5/S3/Geometry/Polygons/Roldan/ChordSymmetry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Hexagon isometries normalize ordered two-chord cuts. -/

import D5.S3.Geometry.Polygons.Roldan.Interfaces

/-! Hexagon isometries normalize ordered two-chord cuts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.TwoChord

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect

def half (a : Axis) (k : ℤ) (upper : Bool) : Set Plane :=
  if upper then a.upper k else a.lower k

/-- The two closed cuts in a specified piece order. The Booleans select
the side of each line assigned to the first and second pieces, respectively. -/
def OrderedCuts (n : ℤ) (p : Pieces) (a b : Axis) (k l : ℤ) (u v : Bool) : Prop :=
  let H := (hex n).region
  realization p.first = H ∩ half a k u ∧
  realization p.second = H ∩ half a k (!u) ∩ half b l v ∧
  realization p.third = H ∩ half a k (!u) ∩ half b l (!v)

/-- The normalized proof uses the total area, positive piece areas, and
noncongruence, all preserved by reordering and the lattice symmetries. -/
structure AreaData (n : ℤ) (p : Pieces) : Prop where
  total : (p.first.card : ℤ) + p.second.card + p.third.card = 6*n^2
  first : p.first.Nonempty
  second : p.second.Nonempty
  third : p.third.Nonempty
  noncongruent : p.Noncongruent

theorem AreaData.of_partitions {n : ℤ} (hn : 0 ≤ n) {p : Pieces}
    (hp : p.Partitions n) (hnc : p.Noncongruent) : AreaData n p :=
  ⟨(Pieces.card_sum hp).trans (hex_area hn), hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hnc⟩

theorem congruent_symm {s t : Set Plane} (h : Congruent s t) : Congruent t s := by
  obtain ⟨f, hf, hd⟩ := h
  refine ⟨f.symm, ?_, ?_⟩
  · rw [← hf, ← Set.image_comp]
    simp
  · intro x y
    simpa using (hd (f.symm x) (f.symm y)).symm

theorem congruent_trans {s t u : Set Plane} (h₁ : Congruent s t)
    (h₂ : Congruent t u) : Congruent s u := by
  obtain ⟨f, hf, df⟩ := h₁
  obtain ⟨g, hg, dg⟩ := h₂
  refine ⟨f.trans g, ?_, fun x y => (dg (f x) (f y)).trans (df x y)⟩
  change (g ∘ f) '' s = u
  rwa [Set.image_comp, hf]

private def permute (p : Pieces) (σ : Equiv.Perm (Fin 3)) : Pieces :=
  let s (i : Fin 3) := ![p.first, p.second, p.third] i
  ⟨s (σ 0), s (σ 1), s (σ 2)⟩

theorem permute_realizations (p : Pieces) (σ : Equiv.Perm (Fin 3)) :
    realization (permute p σ).first = piece p (σ 0) ∧
    realization (permute p σ).second = piece p (σ 1) ∧
    realization (permute p σ).third = piece p (σ 2) := ⟨rfl, rfl, rfl⟩

theorem permute_data {n : ℤ} {p : Pieces} (hp : AreaData n p)
    (σ : Equiv.Perm (Fin 3)) :
    AreaData n (permute p σ) ∧ doubledDefect (permute p σ) = doubledDefect p := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  obtain ⟨ht, h₀, h₁, h₂, hnc₀₁, hnc₀₂, hnc₁₂⟩ := hp
  have hnc₁₀ := fun h => hnc₀₁ (congruent_symm h)
  have hnc₂₀ := fun h => hnc₀₂ (congruent_symm h)
  have hnc₂₁ := fun h => hnc₁₂ (congruent_symm h)
  unfold permute
  generalize e₀ : σ 0 = i at h01 h02 ⊢
  generalize e₁ : σ 1 = j at h01 h12 ⊢
  generalize e₂ : σ 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals
    constructor
    · constructor
      · simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one]
        omega
      · first | exact h₀ | exact h₁ | exact h₂
      · first | exact h₀ | exact h₁ | exact h₂
      · first | exact h₀ | exact h₁ | exact h₂
      · exact ⟨by assumption, by assumption, by assumption⟩
    · simp only [doubledDefect, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one, spread]
      all_goals omega

inductive Symmetry where
  | swap | mirror | negate

def Symmetry.plane : Symmetry → Plane ≃ Plane
  | .swap => Equiv.prodComm ℝ ℝ
  | .mirror => (show Function.Involutive (fun p : Plane => (-p.1-p.2, p.2)) by
      intro p
      apply Prod.ext
      · change -(-p.1-p.2)-p.2 = p.1
        ring
      · rfl).toPerm _
  | .negate => (show Function.Involutive (fun p : Plane => (-p.1, -p.2)) by
      intro p
      simp).toPerm _

private def mirrorCell (c : Cell) : Cell := ⟨-c.x-c.y-c.bit-1, c.y, c.upper⟩

def Symmetry.cell : Symmetry → Cell ≃ Cell
  | .swap => (show Function.Involutive Cell.swap by rintro ⟨x,y,u⟩; rfl).toPerm _
  | .mirror => (show Function.Involutive mirrorCell by
      rintro ⟨x,y,_|_⟩ <;> simp [mirrorCell, Cell.bit] <;> ring).toPerm _
  | .negate => (show Function.Involutive Cell.reflect by
      rintro ⟨x,y,u⟩
      simp [Cell.reflect]).toPerm _

private theorem Symmetry.distance (g : Symmetry) (x y : Plane) :
    normSq (g.plane x - g.plane y) = normSq (x-y) := by
  cases g <;> simp [Symmetry.plane, Equiv.prodComm, normSq] <;> ring

private theorem Symmetry.mem_cell (g : Symmetry) (c : Cell) (z : Plane) :
    g.plane z ∈ (g.cell c).region ↔ z ∈ c.region := by
  obtain ⟨x,y,u⟩ := c
  cases g <;> cases u <;>
    simp [Symmetry.plane, Symmetry.cell, Equiv.prodComm, Cell.swap, Cell.reflect,
      mirrorCell, Cell.region, Cell.bounds, Cell.bit, Bounds.region, between] <;>
    (constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩)

theorem Symmetry.mem_hex (g : Symmetry) (n : ℤ) (z : Plane) :
    g.plane z ∈ (hex n).region ↔ z ∈ (hex n).region := by
  cases g <;> simp [Symmetry.plane, Equiv.prodComm, hex, Bounds.region, between] <;>
    (constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩)

def Symmetry.axis : Symmetry → Axis → Axis
  | .swap, .x => .y
  | .swap, .y => .x
  | .mirror, .x => .sum
  | .mirror, .sum => .x
  | _, a => a

private def Symmetry.flips : Symmetry → Axis → Bool
  | .negate, _ | .mirror, .x | .mirror, .sum => true
  | _, _ => false

def Symmetry.level (g : Symmetry) (a : Axis) (k : ℤ) : ℤ :=
  if g.flips a then -k else k

def Symmetry.side (g : Symmetry) (a : Axis) (u : Bool) : Bool :=
  if g.flips a then !u else u

theorem Symmetry.mem_half (g : Symmetry) (a : Axis) (k : ℤ) (u : Bool) (z : Plane) :
    g.plane z ∈ half (g.axis a) (g.level a k) (g.side a u) ↔ z ∈ half a k u := by
  cases g <;> cases a <;> cases u <;>
    simp [Symmetry.plane, Symmetry.axis, Symmetry.flips, Symmetry.level, Symmetry.side,
      Equiv.prodComm, half, Axis.upper, Axis.lower, Axis.coord] <;>
    (constructor <;> intro h <;> linarith)

theorem image_eq_of_mem (f : Plane ≃ Plane) {s t : Set Plane}
    (h : ∀ z, f z ∈ t ↔ z ∈ s) : f '' s = t := by
  ext z
  rw [Set.mem_image_equiv]
  simpa using (h (f.symm z)).symm

theorem Symmetry.realization_map (g : Symmetry) (s : Finset Cell) :
    realization (s.map g.cell.toEmbedding) = g.plane '' realization s := by
  symm
  apply image_eq_of_mem
  intro z
  simp only [realization, Set.mem_iUnion, exists_prop, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨d, ⟨c, hc, rfl⟩, hz⟩
    exact ⟨c, hc, (g.mem_cell c z).1 hz⟩
  · rintro ⟨c, hc, hz⟩
    exact ⟨g.cell c, ⟨c, hc, rfl⟩, (g.mem_cell c z).2 hz⟩

def Symmetry.pieces (g : Symmetry) (p : Pieces) : Pieces :=
  ⟨p.first.map g.cell.toEmbedding, p.second.map g.cell.toEmbedding,
    p.third.map g.cell.toEmbedding⟩

theorem Symmetry.congruent_image (g : Symmetry) (s : Set Plane) :
    Congruent s (g.plane '' s) := ⟨g.plane, rfl, g.distance⟩

theorem Symmetry.areaData (g : Symmetry) {n : ℤ} {p : Pieces} (hp : AreaData n p) :
    AreaData n (g.pieces p) := by
  refine ⟨?_, hp.first.map, hp.second.map, hp.third.map, ?_⟩
  · simpa only [Symmetry.pieces, Finset.card_map] using hp.total
  · have nc {s t : Finset Cell} (h : ¬ Congruent (realization s) (realization t)) :
        ¬ Congruent (g.plane '' realization s) (g.plane '' realization t) :=
      fun hc => h (congruent_trans (g.congruent_image _)
        (congruent_trans hc (congruent_symm (g.congruent_image _))))
    simpa only [Pieces.Noncongruent, Symmetry.pieces, g.realization_map] using
      (And.intro (nc hp.noncongruent.1)
        (And.intro (nc hp.noncongruent.2.1) (nc hp.noncongruent.2.2)))

theorem Symmetry.defect (g : Symmetry) (p : Pieces) :
    doubledDefect (g.pieces p) = doubledDefect p := by
  simp only [doubledDefect, Symmetry.pieces, Finset.card_map]

theorem OrderedCuts.map {n : ℤ} {p : Pieces} {a b : Axis} {k l : ℤ} {u v : Bool}
    (h : OrderedCuts n p a b k l u v) (g : Symmetry) :
    OrderedCuts n (g.pieces p) (g.axis a) (g.axis b)
      (g.level a k) (g.level b l) (g.side a u) (g.side b v) := by
  have hh : g.plane '' (hex n).region = (hex n).region :=
    image_eq_of_mem g.plane (g.mem_hex n)
  have hc (d : Axis) (j : ℤ) (s : Bool) :
      g.plane '' half d j s = half (g.axis d) (g.level d j) (g.side d s) :=
    image_eq_of_mem g.plane (g.mem_half d j s)
  have hf (d : Axis) (s : Bool) : g.side d (!s) = !(g.side d s) := by
    cases s <;> simp [Symmetry.side]
  obtain ⟨h₀,h₁,h₂⟩ := h
  unfold OrderedCuts
  simp only [Symmetry.pieces, g.realization_map, h₀, h₁, h₂,
    Set.image_inter g.plane.injective, hh, hc, hf, and_self]

end D5.S3.Geometry.Polygons.Roldan.TwoChord
