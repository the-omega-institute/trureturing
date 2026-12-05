/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15EmptyFirst
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate15EmptyFirst.check15_4_size3_second11
   digest: Length-fifteen checker rejections for the designated first-group shards. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards

/-! Certificates for prefixes that do not extend to a balanced first group. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private def balancedFirst (n size b : ℕ) : Bool :=
  ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2)).any fun tail =>
    !(splitsOfRest n 1 (b :: tail)).isEmpty

private theorem reject {n size b : ℕ} (none : balancedFirst n size b = false) :
    hasWitness15InFirstGroup n size b = false := by
  apply List.any_eq_false.mpr
  intro tail ht hit
  have empty := List.any_eq_false.mp none tail ht
  obtain ⟨s, hs, _⟩ := List.any_eq_true.mp hit
  have nil : splitsOfRest n 1 (b :: tail) = [] :=
    List.isEmpty_iff.mp (by simpa using empty)
  simp [nil] at hs

theorem check15_4_size3_second11 : hasWitness15InFirstGroup 4 3 11 = false :=
  reject (by decide +kernel)

theorem check15_4_size4_second8to11 (i : Fin 4) :
    hasWitness15InFirstGroup 4 4 (i.val + 8) = false :=
  reject ((show ∀ j : Fin 4, balancedFirst 4 4 (j.val + 8) = false by decide +kernel) i)

theorem check15_4_size6_second10to11 (i : Fin 2) :
    hasWitness15InFirstGroup 4 6 (i.val + 10) = false :=
  reject ((show ∀ j : Fin 2, balancedFirst 4 6 (j.val + 10) = false by decide +kernel) i)

theorem check15_6_size3_second9to10 (i : Fin 2) :
    hasWitness15InFirstGroup 6 3 (i.val + 9) = false :=
  reject ((show ∀ j : Fin 2, balancedFirst 6 3 (j.val + 9) = false by decide +kernel) i)

theorem check15_6_size4_second8to10 (i : Fin 3) :
    hasWitness15InFirstGroup 6 4 (i.val + 8) = false :=
  reject ((show ∀ j : Fin 3, balancedFirst 6 4 (j.val + 8) = false by decide +kernel) i)

theorem check15_6_size6_second10 : hasWitness15InFirstGroup 6 6 10 = false :=
  reject (by decide +kernel)

theorem check15_8_size4_second8 : hasWitness15InFirstGroup 8 4 8 = false :=
  reject (by decide +kernel)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
