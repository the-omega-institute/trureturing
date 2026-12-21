/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Marked packing paths of positive kissing grade correspond to native Schroeder pairs. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.ContactGeometry

/-!
At each positive kissing grade the two marked copies of packing paths
correspond to native Schroeder pairs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

/-- The translated arc carrier, graded by distinct real - plane contacts. -/
def GeometricPacking (n : Nat) :=
  {w : List Arc // w ≠ [] ∧ ∃ x : Int, PaperEndpointWalk (0, 0) w (x, 0) ∧
    (geometricContacts x w).ncard = n}

private theorem axis_walk_iff_trace (w : List Arc) (x : Int) :
    PaperEndpointWalk (0, 0) w (x, 0) ↔ ∃ vs, ArcTrace origin w vs ⟨x, 0, .X⟩ := by
  constructor
  · intro h
    obtain ⟨⟨y, k, p⟩, vs, ht, hz⟩ := (paperEndpointWalk_iff_arcTrace origin_paperPort).1 h
    have hxk : y = x ∧ (k : Int) = 0 := Prod.mk.inj hz
    obtain ⟨rfl, hk⟩ := hxk
    have hk' : k = 0 := by omega
    subst k
    have hv := ht.vertex_paperPort origin_paperPort _
      (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
    cases p <;> simp [PaperPort] at hv
    exact ⟨vs, ht⟩
  · rintro ⟨vs, ht⟩
    exact (paperEndpointWalk_iff_arcTrace origin_paperPort).2 ⟨_, vs, ht, rfl⟩

/-- The grade comparison acts by the identity on arc words. -/
def geometricPackingEquiv (n : Nat) : GeometricPacking n ≃ ArcPacking n :=
  Equiv.subtypeEquivRight fun w => by
    constructor
    · rintro ⟨hw, x, hpath, hgrade⟩
      obtain ⟨vs, ht⟩ := (axis_walk_iff_trace w x).1 hpath
      exact ⟨hw, x, vs, ht, (geometricContacts_ncard hw ht).symm.trans hgrade⟩
    · rintro ⟨hw, x, vs, ht, hgrade⟩
      exact ⟨hw, x, (axis_walk_iff_trace w x).2 ⟨vs, ht⟩,
        (geometricContacts_ncard hw ht).trans hgrade⟩

noncomputable def geometricPackingPathsEquiv (n : Nat) (hn : 0 < n) :
    (Bool × GeometricPacking n) ≃ (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) :=
  (Equiv.prodCongr (Equiv.refl Bool) (geometricPackingEquiv n)).trans
    (checkedArcPackingPathsEquiv n hn)

/-- A nonempty packing path has at least one geometric kissing contact. -/
theorem geometricPacking_grade_pos {n : Nat} (path : GeometricPacking n) : 0 < n := by
  obtain ⟨w, hw, x, hwalk, hk⟩ := path
  obtain ⟨vs, ht⟩ := (axis_walk_iff_trace w x).1 hwalk
  obtain ⟨p, hp, _⟩ := arcParseComplete w ((arcValid_iff_paperEndpointWalk w).2 ⟨hw, x, hwalk⟩)
  have hgrade := arcGradeCorrect p x vs (hp.symm ▸ ht)
  have hpos := (grammarMotzkinEquiv (false, p)).positive
  rw [grammarMotzkinEquiv_grade] at hpos
  rw [← hk, geometricContacts_ncard hw ht, ← hgrade]
  exact hpos

/-- The direct bijection exists at every positive kissing grade. -/
theorem result (n : Nat) (hn : 0 < n) :
    Nonempty ((Bool × GeometricPacking n) ≃ (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val))) :=
  ⟨geometricPackingPathsEquiv n hn⟩

end D5.S3.Combinatorics.HexagonalCirclePacking
