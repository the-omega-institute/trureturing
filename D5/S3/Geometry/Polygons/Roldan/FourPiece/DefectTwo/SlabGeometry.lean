/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SlabGeometry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Convex pieces in the side-two hexagon and their enclosing axial slabs. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry

/-! Convex pieces in the side-two hexagon and their enclosing axial slabs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification (mem_real)
private theorem cell_center_mem (c : Cell) : c.center ∈ c.region := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := c.center_strict
  exact ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,h₅.le,h₆.le⟩

def lowerAdjacent (c d : Cell) : Prop :=
  c.upper = false ∧ d.upper = true ∧
    ((d.x = c.x ∧ d.y = c.y) ∨
      (d.x = c.x-1 ∧ d.y = c.y) ∨ (d.x = c.x ∧ d.y = c.y-1))

instance (c d : Cell) : Decidable (lowerAdjacent c d) := by unfold lowerAdjacent; infer_instance

def adjacent (c d : Cell) : Prop := lowerAdjacent c d ∨ lowerAdjacent d c

instance (c d : Cell) : Decidable (adjacent c d) := by unfold adjacent; infer_instance

private theorem off_lattice_x {z : Plane} {x : ℤ} (h : z.1 = (x:ℝ)+1/2) :
    ¬ IsLatticePoint z := by
  rintro ⟨i,j,e⟩
  have e' : z.1 = (i : ℝ) := congrArg Prod.fst e
  have hR : ((2*i : ℤ) : ℝ) = ((2*x+1 : ℤ) : ℝ) := by push_cast; linarith
  have hZ : 2*i = 2*x+1 := by exact_mod_cast hR
  omega

private theorem off_lattice_y {z : Plane} {y : ℤ} (h : z.2 = (y:ℝ)+1/2) :
    ¬ IsLatticePoint z := by
  rintro ⟨i,j,e⟩
  have e' : z.2 = (j : ℝ) := congrArg Prod.snd e
  have hR : ((2*j : ℤ) : ℝ) = ((2*y+1 : ℤ) : ℝ) := by push_cast; linarith
  have hZ : 2*j = 2*y+1 := by exact_mod_cast hR
  omega

private theorem lowerAdjacent_contact {c d : Cell} (h : lowerAdjacent c d) :
    ∃ z ∈ c.region ∩ d.region, ¬ IsLatticePoint z := by
  obtain ⟨x,y,u⟩ := c
  obtain ⟨a,b,v⟩ := d
  obtain ⟨hu,hv,hh⟩ := h
  change u = false at hu
  change v = true at hv
  subst u
  subst v
  change (a = x ∧ b = y) ∨ (a = x-1 ∧ b = y) ∨ (a = x ∧ b = y-1) at hh
  rcases hh with h|h|h <;> obtain ⟨ha,hb⟩ := h <;> subst a <;> subst b
  · refine ⟨((x:ℝ)+1/2,(y:ℝ)+1/2), ?_, off_lattice_x rfl⟩
    simp only [Set.mem_inter_iff, Cell.region, Cell.bounds, Bounds.region, between,
      Set.mem_ofPred_eq, Cell.bit, Bool.false_eq_true, ↓reduceIte, Int.cast_add,
      Int.cast_zero, Int.cast_one]
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩⟩
  · refine ⟨((x:ℝ),(y:ℝ)+1/2), ?_, off_lattice_y rfl⟩
    simp only [Set.mem_inter_iff, Cell.region, Cell.bounds, Bounds.region, between,
      Set.mem_ofPred_eq, Cell.bit, Bool.false_eq_true, ↓reduceIte, Int.cast_add,
      Int.cast_sub, Int.cast_zero, Int.cast_one]
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩⟩
  · refine ⟨((x:ℝ)+1/2,(y:ℝ)), ?_, off_lattice_x rfl⟩
    simp only [Set.mem_inter_iff, Cell.region, Cell.bounds, Bounds.region, between,
      Set.mem_ofPred_eq, Cell.bit, Bool.false_eq_true, ↓reduceIte, Int.cast_add,
      Int.cast_sub, Int.cast_zero, Int.cast_one]
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩⟩

theorem adjacent_contact {c d : Cell} (h : adjacent c d) :
    ∃ z ∈ c.region ∩ d.region, ¬ IsLatticePoint z := by
  rcases h with h | h
  · exact lowerAdjacent_contact h
  · simpa only [Set.inter_comm] using lowerAdjacent_contact h

private theorem center_coord (a : Axis) (c : Cell) :
    ((a.lo c : ℤ) : ℝ) < a.coord c.center ∧ a.coord c.center < ((a.lo c+1 : ℤ) : ℝ) := by
  have h := c.center_strict
  cases a
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩

private theorem lower_of_center {a : Axis} {k : ℤ} {c : Cell}
    (h : c.center ∈ a.lower k) : a.lo c+1 ≤ k := by
  change a.coord c.center ≤ (k:ℝ) at h
  by_contra! e
  have ee : (k : ℝ) ≤ (a.lo c : ℝ) := by exact_mod_cast (show k ≤ a.lo c by omega)
  linarith [(center_coord a c).1]

private theorem upper_of_center {a : Axis} {k : ℤ} {c : Cell}
    (h : c.center ∈ a.upper k) : k ≤ a.lo c := by
  change (k:ℝ) ≤ a.coord c.center at h
  by_contra! e
  have ee : ((a.lo c+1 : ℤ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast (show a.lo c+1 ≤ k by omega)
  linarith [(center_coord a c).2]

def tight (s : Finset Cell) (hs : s.Nonempty) : Bounds :=
  ⟨s.inf' hs (Axis.x.lo), s.sup' hs (fun c => Axis.x.lo c+1),
   s.inf' hs (Axis.y.lo), s.sup' hs (fun c => Axis.y.lo c+1),
   s.inf' hs (Axis.sum.lo), s.sup' hs (fun c => Axis.sum.lo c+1)⟩

theorem subset_tight (s : Finset Cell) (hs : s.Nonempty) : s ⊆ (tight s hs).cells := by
  intro c hc
  rw [Bounds.mem_cells]
  exact ⟨Finset.inf'_le Axis.x.lo hc, Finset.le_sup' (fun d => Axis.x.lo d+1) hc,
    Finset.inf'_le Axis.y.lo hc, Finset.le_sup' (fun d => Axis.y.lo d+1) hc, Finset.inf'_le Axis.sum.lo hc, Finset.le_sup' (fun d => Axis.sum.lo d+1) hc⟩

private theorem tight_lower {s : Finset Cell} (hs : s.Nonempty) {a : Axis} {k : ℤ}
    (h : realization s ⊆ a.lower k) {c : Cell} (hc : c ∈ (tight s hs).cells) :
    c.center ∈ a.lower k := by
  have hmax := Finset.sup'_le hs (fun d => a.lo d+1) (fun d hd =>
    lower_of_center (h (mem_real.mpr ⟨d,hd,cell_center_mem d⟩)))
  have hb := (Bounds.mem_cells _ _).mp hc
  have hhi : a.lo c+1 ≤ s.sup' hs (fun d => a.lo d+1) := by
    cases a
    · exact hb.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2.2
  change a.coord c.center ≤ (k:ℝ)
  exact (center_coord a c).2.le.trans (by exact_mod_cast hhi.trans hmax)

private theorem tight_upper {s : Finset Cell} (hs : s.Nonempty) {a : Axis} {k : ℤ}
    (h : realization s ⊆ a.upper k) {c : Cell} (hc : c ∈ (tight s hs).cells) :
    c.center ∈ a.upper k := by
  have hmin := Finset.le_inf' hs a.lo (fun d hd =>
    upper_of_center (h (mem_real.mpr ⟨d,hd,cell_center_mem d⟩)))
  have hb := (Bounds.mem_cells _ _).mp hc
  have hlo : s.inf' hs a.lo ≤ a.lo c := by
    cases a
    · exact hb.1
    · exact hb.2.2.1
    · exact hb.2.2.2.2.1
  change (k:ℝ) ≤ a.coord c.center
  exact (show (k:ℝ) ≤ (a.lo c:ℝ) by exact_mod_cast hmin.trans hlo).trans (center_coord a c).1.le

/-- Edge neighbors in the tight slab have the same membership in the convex piece. -/
theorem tight_edge {s : Finset Cell} (hs : s.Nonempty) (hv : Convex ℝ (realization s))
    {c d : Cell} (hc : c ∈ (tight s hs).cells) (hd : d ∈ (tight s hs).cells)
    (he : adjacent c d) : c ∈ s ↔ d ∈ s := by
  have step {e f : Cell} (hf : f ∈ (tight s hs).cells) (hen : adjacent e f) (hes : e ∈ s) :
      f ∈ s := by
    by_contra hfs
    obtain ⟨z,hz,hnz⟩ := adjacent_contact hen
    have H : Disjoint s ({f} : Finset Cell) := by simpa using hfs
    have E : realization ({f} : Finset Cell) = f.region := by simp [realization]
    obtain ⟨a,k,_,hl|hu⟩ := separatingLine_of_nonvertex H hv
      (show Convex ℝ (realization ({f} : Finset Cell)) by rw [E]; exact f.bounds.convex)
      (show z ∈ realization s ∩ realization ({f} : Finset Cell) from
        ⟨mem_real.mpr ⟨e,hes,hz.1⟩, E.symm ▸ hz.2⟩) hnz
    · have hu := hl.2 (show f.center ∈ realization ({f} : Finset Cell) from E.symm ▸ cell_center_mem f)
      have h₁ := upper_of_center hu
      have h₂ := lower_of_center (tight_lower hs hl.1 hf)
      omega
    · have hl := hu.2 (show f.center ∈ realization ({f} : Finset Cell) from E.symm ▸ cell_center_mem f)
      have h₁ := lower_of_center hl
      have h₂ := upper_of_center (tight_upper hs hu.1 hf)
      omega
  exact ⟨step hd he, step hc (he.elim Or.inr Or.inl)⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
