/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/OffCenter
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The three pieces remaining after removal of a cap. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.ThreeBoundsY
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapArithmetic
import D5.S3.Geometry.Polygons.Roldan.FourPiece.Cap

/-! The three pieces remaining after removal of a cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry center_mem_iff cells_eq_of_region_eq)
open Set


def capComplement (n k : ℤ) : Bounds := {hex n with yhi := k}

theorem capComplement_region {n k : ℤ} (hk : k ≤ n) :
    (capComplement n k).region = (hex n).region ∩ Axis.lower .y k := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  ext z
  simp only [capComplement, hex, Bounds.region, between, Axis.lower, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg]
  constructor
  · rintro ⟨hx,⟨hy₀,hy₁⟩,hs⟩
    exact ⟨⟨hx,⟨hy₀,hy₁.trans hk'⟩,hs⟩,hy₁⟩
  · rintro ⟨⟨hx,⟨hy₀,_⟩,hs⟩,hy₁⟩
    exact ⟨hx,⟨hy₀,hy₁⟩,hs⟩

def complementPieces (p : Pieces4) (i : Fin 4) : Pieces :=
  ⟨p (i.succAbove 0),p (i.succAbove 1),p (i.succAbove 2)⟩

@[simp] theorem complementPieces_cell (p : Pieces4) (i : Fin 4) (j : Fin 3) :
    cells (complementPieces p i) j = p (i.succAbove j) := by
  fin_cases j <;> rfl

private theorem cap_forces_chord {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 0 < n) (hk : -n < k) (hkn : k < n) (hp : Partitions n p)
    (hcap : piece p i = (hex n).region ∩ Axis.upper .y k) :
    ChordInNetwork n p .y k := by
  intro z hz
  obtain ⟨w,hwh,hws⟩ := sideBounds_nonempty hk hkn false
  have hpcover := hp.realization_cover hn
  let V := ⋃ j : {j : Fin 4 // j ≠ i}, piece p j
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun j => closed_real (p j))
  have hzV : z ∈ V := by
    apply close_openSegment hV (z := w)
    intro u hu
    have hh := (hex n).convex.openSegment_subset hwh hz.1 hu
    have hz' : z ∈ side .y k false := le_of_eq (show z.2 = (k : ℝ) from hz.2)
    have hbelow := openSegment_side hws hz' hu
    rw [← hpcover] at hh
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
    refine Set.mem_iUnion.mpr ⟨⟨j,?_⟩,hj⟩
    intro he
    subst j
    rw [hcap] at hj
    exact Set.disjoint_left.mp (strictSide_excludes .y k false) hbelow hj.2
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hzV
  exact ⟨i,j,j.property.symm,hcap.symm ▸ ⟨hz.1,(show z.2 = (k : ℝ) from hz.2).ge⟩,hj⟩

/-- Deleting a genuine cap leaves an actual three-piece partition of the
truncated hexagon. The labels are the three elements other than the cap label. -/
theorem Partitions.cap_complement_partitions {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 0 < n) (hk : 0 < k) (hkn : k < n) (hp : Partitions n p)
    (hcap : piece p i = (top n (n-k)).region) :
    ThreeBounds.Partitions (capComplement n k) (complementPieces p i) := by
  have hcap' := hcap.trans (upper_cap_region (by omega)).symm
  have hC := cap_forces_chord hn (by omega) hkn hp hcap'
  have hs := hp.separated_by_chord hn hC
  have his : piece p i ⊆ side .y k true := hcap' ▸ Set.inter_subset_right
  have onlyCap (j : Fin 4) : piece p j ⊆ side .y k true → j = i := by
    intro hj
    by_contra hjne
    obtain ⟨c,hc⟩ := hp.nonempty j
    have hz := interior_subset (center_interior hc)
    have hh : c.center ∈ piece p i := hcap'.symm ▸ ⟨hp.piece_subset_hex hn j hz,hj hz⟩
    exact Finset.disjoint_left.mp (hp.disjoint hjne) hc (center_mem_iff.mp hh)
  have hlabel (j : Fin 4) : piece p j ⊆ side .y k false ↔ j ≠ i := by
    constructor
    · intro h he
      subst j
      exact side_opposite_excluded hp i true his h
    · intro h
      rcases hs j with hsub | hsub
      · exact hsub
      · exact (h (onlyCap j hsub)).elim
  have hside := side_union (b := false) hn hp hs (sideBounds_nonempty (by omega) hkn false)
  let j₀ := i.succAbove (0 : Fin 3)
  let j₁ := i.succAbove (1 : Fin 3)
  let j₂ := i.succAbove (2 : Fin 3)
  have hcov : realization (p j₀ ∪ p j₁ ∪ p j₂) = (capComplement n k).region := by
    rw [realization_union, realization_union, capComplement_region hkn.le]
    change _ = (hex n).region ∩ side .y k false
    rw [← hside]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨⟨j₀,(hlabel _).2 (Fin.succAbove_ne _ _)⟩,h⟩
      · exact ⟨⟨j₁,(hlabel _).2 (Fin.succAbove_ne _ _)⟩,h⟩
      · exact ⟨⟨j₂,(hlabel _).2 (Fin.succAbove_ne _ _)⟩,h⟩
    · rintro ⟨⟨j,hj⟩,hz⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ((hlabel _).1 hj)
      fin_cases l
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
  have inj : Function.Injective i.succAbove := Fin.succAbove_right_injective
  exact ⟨cells_eq_of_region_eq hcov,hp.disjoint (inj.ne (by decide)),
    hp.disjoint (inj.ne (by decide)),hp.disjoint (inj.ne (by decide)),
    hp.nonempty _,hp.nonempty _,hp.nonempty _,hp.convex _,hp.convex _,hp.convex _⟩

/-- An actual defect-two partition on side at least three either yields the
positive Pell equation directly from its cap or has a classified cap complement. -/
theorem Partitions.pell_or_classified_cap_complement {n : ℤ} {p : Pieces4}
    (hn : 3 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) :
    (∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2 - 10*m^2 = 1) ∨
    ∃ (i : Fin 4) (k : ℤ) (g : List Symmetry), 0 < k ∧ k < n ∧
      let q := oriented p g
      piece q i = (top n (n-k)).region ∧
      (3*n^2-8*n*k+2*k^2 = -3 ∨ 3*n^2-8*n*k+2*k^2 = -2 ∨
        3*n^2-8*n*k+2*k^2 = 3) ∧
      (ThreeBounds.TwoChordForm (capComplement n k) (complementPieces q i) ∨
        ThreeBounds.YForm (capComplement n k) (complementPieces q i)) := by
  obtain ⟨i,k,g,hk,hkn,hcap⟩ := hp.cap_piece_of_small_defect (by omega) hnc (by omega)
  have hq := oriented_partitions hp g
  have hdq := (oriented_defect p g).trans hd
  rcases hq.cap_discrepancy_cases (by omega) hdq hk hkn hcap with hc | hPell
  · exact Or.inr ⟨i,k,g,hk,hkn,hcap,hc,
      ThreeBounds.classify (hq.cap_complement_partitions (by omega) hk hkn hcap)⟩
  · exact Or.inl hPell

end D5.S3.Geometry.Polygons.Roldan.FourPiece
