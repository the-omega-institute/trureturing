/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PartialAssignments
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Partial assignments for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.CensusDefinition

namespace CompatibleTriangulations

universe u

namespace FiniteAssignments

variable {K : Type u} [DecidableEq K]

abbrev PartialTable (K : Type u) := K → Option Bool

def setBit (key : K) (value : Bool) (table : PartialTable K) : PartialTable K :=
  fun i => if i = key then some value else table i

def Consistent (full : K → Bool) (prefixTable : PartialTable K) : Prop :=
  ∀ i b, prefixTable i = some b → full i = b

theorem consistent_setBit {full : K → Bool} {prefixTable : PartialTable K}
    (h : Consistent full prefixTable) (key : K) :
    Consistent full (setBit key (full key) prefixTable) := by
  intro i b hb
  by_cases hi : i = key
  · subst i
    simpa [setBit] using hb
  · apply h i b
    simpa [setBit, hi] using hb

def enumerate (allowed : PartialTable K → Bool) :
    List K → PartialTable K → List (PartialTable K)
  | [], table => if allowed table then [table] else []
  | key :: rest, table =>
      if allowed table then
        enumerate allowed rest (setBit key false table) ++
        enumerate allowed rest (setBit key true table)
      else []

theorem enumerate_complete (allowed : PartialTable K → Bool) (full : K → Bool)
    (hallowed : ∀ prefixTable, Consistent full prefixTable → allowed prefixTable = true) :
    ∀ (keys : List K) (prefixTable : PartialTable K), Consistent full prefixTable →
      ∃ leaf ∈ enumerate allowed keys prefixTable, Consistent full leaf ∧
        ∀ key, key ∈ keys ∨ (prefixTable key).isSome = true → leaf key = some (full key) := by
  intro keys
  induction keys with
  | nil =>
      intro prefixTable hc
      refine ⟨prefixTable, by simp [enumerate, hallowed _ hc], hc, ?_⟩
      intro i hi
      have hSome : (prefixTable i).isSome = true := by simpa using hi
      cases hbit : prefixTable i with
      | none => simp [hbit] at hSome
      | some b => rw [← hc i b hbit]
  | cons key rest ih =>
      intro prefixTable hc
      let next := setBit key (full key) prefixTable
      obtain ⟨leaf, hmem, hc', hkeys⟩ := ih next (consistent_setBit hc key)
      refine ⟨leaf, ?_, hc', ?_⟩
      · cases h : full key <;> simp [enumerate, hallowed _ hc, next, h] at hmem ⊢
        · exact Or.inl hmem
        · exact Or.inr hmem
      · intro i hi
        apply hkeys
        rcases hi with hi | hi
        · rcases List.mem_cons.mp hi with e | hi
          · subst i
            right
            simp [next, setBit]
          · exact Or.inl hi
        · right
          by_cases equality : i = key
          · simp [next, setBit, equality]
          · simpa [next, setBit, equality] using hi

end FiniteAssignments

end CompatibleTriangulations
