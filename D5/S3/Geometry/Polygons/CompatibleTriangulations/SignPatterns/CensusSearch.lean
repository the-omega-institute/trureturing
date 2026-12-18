/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/CensusSearch
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Census search for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PartialAssignments

namespace CompatibleTriangulations

open FiniteAssignments

abbrev SignKey (n : ℕ) := Fin n × Fin n × Fin n

private def fullCode {n : ℕ} (s : TripleCode n) (t : SignKey n) : Bool :=
  s t.1 t.2.1 t.2.2

private def permits {n : ℕ} (p : PartialTable (SignKey n)) (a b c d : Fin n) : Bool :=
  match p (a,b,c), p (a,b,d), p (a,c,d), p (b,c,d) with
  | some w, some x, some y, some z => oneSignChange w x y z
  | _, _, _, _ => true

def signPrefixAllowed {n : ℕ} (p : PartialTable (SignKey n)) : Bool :=
  decide (∀ a b c d, a < b → b < c → c < d → permits p a b c d)

theorem signPrefixAllowed_of_valid {n : ℕ} {s : TripleCode n} (hs : validSignTable s)
    {p : PartialTable (SignKey n)} (hp : Consistent (fullCode s) p) :
    signPrefixAllowed p = true := by
  apply decide_eq_true
  intro a b c d hab hbc hcd
  unfold permits
  cases h₁ : p (a,b,c) with
  | none => simp
  | some u =>
    cases h₂ : p (a,b,d) with
    | none => simp
    | some v =>
      cases h₃ : p (a,c,d) with
      | none => simp
      | some w =>
        cases h₄ : p (b,c,d) with
        | none => simp
        | some z =>
          have hu : s a b c = u := hp _ _ h₁
          have hv : s a b d = v := hp _ _ h₂
          have hw : s a c d = w := hp _ _ h₃
          have hz : s b c d = z := hp _ _ h₄
          simpa [h₁,h₂,h₃,h₄,hu,hv,hw,hz] using hs a b c d hab hbc hcd

/-- Keys are ordered with the largest index first, so an added point extends
one complete table for the smaller ground set. -/
def signKeys (n : ℕ) : List (SignKey n) :=
  (List.ofFn (fun (c : Fin n) => c)).flatMap fun c =>
    (List.ofFn (fun (a : Fin n) => a)).flatMap fun a =>
      ((List.ofFn (fun (b : Fin n) => b)).filter (fun b => a < b && b < c)).map
        fun b => (a,b,c)

private theorem increasing_mem_signKeys {n : ℕ} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) : (a,b,c) ∈ signKeys n := by
  unfold signKeys
  refine List.mem_flatMap.mpr ⟨c, by simp, List.mem_flatMap.mpr ⟨a, by simp, ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨b, by simp [hab,hbc], rfl⟩

def enumeratedPrefixes (n : ℕ) : List (PartialTable (SignKey n)) :=
  enumerate signPrefixAllowed (signKeys n) (fun _ => none)

theorem enumeratedPrefixes_cover {n : ℕ} {s : TripleCode n} (hs : validSignTable s) :
    ∃ leaf ∈ enumeratedPrefixes n,
      ∀ a b c, a < b → b < c → leaf (a,b,c) = some (s a b c) := by
  obtain ⟨leaf, hleaf, _, hread⟩ := enumerate_complete signPrefixAllowed (fullCode s)
    (fun _ hp => signPrefixAllowed_of_valid hs hp) (signKeys n) (fun _ => none)
    (by simp [Consistent])
  exact ⟨leaf, hleaf, fun a b c hab hbc => hread _ (Or.inl (increasing_mem_signKeys hab hbc))⟩

theorem enumeratedPrefixes_cover_real {n : ℕ} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ leaf ∈ enumeratedPrefixes n,
      ∀ a b c, a < b → b < c → leaf (a,b,c) = some (coordinatesSignTable p a b c) :=
  enumeratedPrefixes_cover (coordinatesSignTable_valid hp hx)

end CompatibleTriangulations
