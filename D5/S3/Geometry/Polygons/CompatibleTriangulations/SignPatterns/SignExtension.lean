/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/SignExtension
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Sign extension for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignTable

namespace CompatibleTriangulations

open Finset

def restrictSigns {n : ℕ} (s : TripleCode (n+1)) : TripleCode n :=
  fun a b c => s a.castSucc b.castSucc c.castSucc

def lastSigns {n : ℕ} (s : TripleCode (n+1)) : Fin n → Fin n → Bool :=
  fun a b => s a.castSucc b.castSucc (Fin.last n)

def validLastSigns {n : ℕ} (s : TripleCode n) (r : Fin n → Fin n → Bool) : Prop :=
  ∀ a b c, a < b → b < c → oneSignChange (s a b c) (r a b) (r a c) (r b c)

theorem validSignTable_iff_extension {n : ℕ} (s : TripleCode (n+1)) :
    validSignTable s ↔ validSignTable (restrictSigns s) ∧ validLastSigns (restrictSigns s) (lastSigns s) := by
  constructor
  · intro h
    exact ⟨fun a b c d hab hbc hcd => h _ _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab)
      (Fin.castSucc_lt_castSucc_iff.mpr hbc) (Fin.castSucc_lt_castSucc_iff.mpr hcd),
      fun a b c hab hbc => h _ _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab)
        (Fin.castSucc_lt_castSucc_iff.mpr hbc) (Fin.castSucc_lt_last c)⟩
  · rintro ⟨ha,hb⟩ a b c d hab hbc hcd
    have ha' := Fin.ne_last_of_lt hab
    have hb' := Fin.ne_last_of_lt hbc
    have hc' := Fin.ne_last_of_lt hcd
    let a' := a.castPred ha'
    let b' := b.castPred hb'
    let c' := c.castPred hc'
    have ea : a'.castSucc = a := Fin.castSucc_castPred _ _
    have eb : b'.castSucc = b := Fin.castSucc_castPred _ _
    have ec : c'.castSucc = c := Fin.castSucc_castPred _ _
    have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp (by rwa [ea, eb])
    have hbc' : b' < c' := Fin.castSucc_lt_castSucc_iff.mp (by rwa [eb, ec])
    by_cases hd : d = Fin.last n
    · simpa only [restrictSigns,lastSigns,ea,eb,ec,hd] using hb a' b' c' hab' hbc'
    · let d' := d.castPred hd
      have ed : d'.castSucc = d := Fin.castSucc_castPred _ _
      have hcd' : c' < d' := Fin.castSucc_lt_castSucc_iff.mp (by rwa [ec,ed])
      simpa only [restrictSigns,ea,eb,ec,ed] using ha a' b' c' d' hab' hbc' hcd'

end CompatibleTriangulations
