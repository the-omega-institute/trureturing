/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/CensusDefinition
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Census definition for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignExtension

namespace CompatibleTriangulations

abbrev IncreasingTriples (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
abbrev IncreasingPairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def signsOnIncreasing {n : ℕ} (s : TripleCode n) : IncreasingTriples n → Bool :=
  fun t => s t.val.1 t.val.2.1 t.val.2.2

private def threeSignCode (v : IncreasingTriples n → Bool) : TripleCode n :=
  fun a b c => if h : a < b ∧ b < c then v ⟨(a,b,c),h⟩ else false

private theorem increasing_unchanged {n : ℕ} (s : TripleCode n) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) :
    threeSignCode (signsOnIncreasing s) a b c = s a b c := by
  simp [threeSignCode, signsOnIncreasing, hab, hbc]

private theorem valid_readout {n : ℕ} (s : TripleCode n) :
    validSignTable (threeSignCode (signsOnIncreasing s)) ↔ validSignTable s := by
  simp only [validSignTable]
  constructor <;> intro h a b c d hab hbc hcd
  · simpa only [increasing_unchanged s hab hbc, increasing_unchanged s hab (hbc.trans hcd),
      increasing_unchanged s (hab.trans hbc) hcd, increasing_unchanged s hbc hcd] using
      h a b c d hab hbc hcd
  · simpa only [increasing_unchanged s hab hbc, increasing_unchanged s hab (hbc.trans hcd),
      increasing_unchanged s (hab.trans hbc) hcd, increasing_unchanged s hbc hcd] using
      h a b c d hab hbc hcd

instance decidableValidSignTable {n : ℕ} (s : TripleCode n) : Decidable (validSignTable s) := by
  unfold validSignTable
  infer_instance

def signTableCensus (n : ℕ) : Finset (IncreasingTriples n → Bool) :=
  Finset.univ.filter fun v => validSignTable (threeSignCode v)

theorem signTableCensus_iff {n : ℕ} (s : TripleCode n) :
    signsOnIncreasing s ∈ signTableCensus n ↔ validSignTable s := by
  rw [signTableCensus, Finset.mem_filter, valid_readout]
  simp

theorem signTableCensus_covers_real {n : ℕ} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hs : StrictMono (fun i => (p i).1)) :
    signsOnIncreasing (coordinatesSignTable p) ∈ signTableCensus n :=
  (signTableCensus_iff _).mpr (coordinatesSignTable_valid hp hs)

end CompatibleTriangulations
