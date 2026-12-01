/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/Certificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: The checked thin-ring count for radii one through six. -/

module

public import D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RadiiOneToFour
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RadiusFive
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RadiusSixRows
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RadiusSix

/-! The checked thin-ring count for radii one through six. -/

namespace MehrdadSixBases

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

public def width (n : Nat) : Nat :=
  match n with
  | 1 => 3
  | 2 => 12
  | 3 => 33
  | 4 => 66
  | 5 => 129
  | 6 => 192
  | _ => 0

/-- The lower bound holds at every lattice shell center at each of the six radii. -/
theorem six_bases (n : Nat) (hn : 1 ≤ n) (hN : n ≤ 6) : BaseBound n (width n) := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with h | h | h | h | h | h <;> subst n
  · exact base1
  · exact base2
  · exact base3
  · exact base4
  · exact base5
  · exact base6

/-- The four bounding halfplanes have their exact normalized zonotope supports. -/
theorem axis_support_six (n : Nat) (hn : 1 ≤ n) (hN : n ≤ 6) :
    support (generators n) (-1, 0) = 0 ∧
    support (generators n) (0, -1) = 0 ∧
    support (generators n) (1, 0) = width n ∧
    support (generators n) (0, 1) = width n := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with h | h | h | h | h | h <;> subst n
  · rw [gens1_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [gens2_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [gens3_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [gens4_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [gens5_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [gens6_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A lattice membership bridge suffices to transport the bound and the exact neighbor list. -/
public theorem six_bases_for_lattice_hull (n : Nat) (hn : 1 ≤ n) (hN : n ≤ 6)
    {K : Point → Prop} (hK : ∀ q, K q ↔ Poly (facets n (width n)) q)
    (p : Point) (hp : LatticeShell K n p) :
    ∃ neighbors : List Point, neighbors.Nodup ∧ threshold n ≤ neighbors.length ∧
      ∀ q, q ∈ neighbors ↔ InBox n p q ∧ LatticeShell K n q := by
  let hs := facets n (width n)
  refine ⟨shellNeighbors hs n p, shellNeighbors_nodup hs n p,
    six_bases n hn hN p ((shell_iff_latticeShell hK n p).mp hp), ?_⟩
  intro q
  rw [mem_shellNeighbors, shell_iff_latticeShell hK]

end MehrdadSixBases
