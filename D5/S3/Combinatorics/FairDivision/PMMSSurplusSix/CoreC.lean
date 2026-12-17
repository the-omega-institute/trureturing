/- GID: D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/CoreC
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.all_allocations_obstructed; instance=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/CoreC.upperC00_checked
   digest: Checked C-core cut trees obstruct every assignment of the old goods. -/

import D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreC

open D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core (UpperTree)

open private Allocation checkUpper seed coreRows CoreObstructed agent_cases upper_from_shards rowC from
  D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core

private def upperC00 : UpperTree :=
  .split 7
    (.witness 1 0 432)
    (.split 5
      (.witness 1 0 416)
      (.witness 2 0 282)
      (.split 2
        (.witness 1 0 408)
        (.witness 2 0 296)
        (.witness 1 0 384)))
    (.split 5
      (.witness 1 0 346)
      (.split 2
        (.witness 1 0 344)
        (.witness 2 0 386)
        (.witness 1 0 304))
      (.witness 1 0 284))

private theorem upperC00_checked :
    checkUpper (coreRows rowC) (seed 0 0) upperC00 = true := by
  decide +kernel

private def upperC01 : UpperTree :=
  .split 7
    (.split 5
      (.witness 1 0 410)
      (.witness 2 0 282)
      (.split 2
        (.witness 1 0 408)
        (.witness 2 0 290)
        (.witness 1 0 283)))
    (.split 5
      (.witness 2 0 262)
      (.witness 0 1 392)
      (.split 2
        (.witness 2 1 168)
        (.witness 2 1 210)
        (.split 4
          (.witness 2 1 161)
          (.witness 0 1 384)
          (.split 0
            (.split 3
              (.witness 2 0 262)
              (.witness 0 1 267)
              (.witness 0 2 272))
            (.witness 0 1 267)
            (.split 3
              (.split 1
                (.witness 2 1 161)
                (.witness 0 1 266)
                (.witness 0 2 265))
              (.witness 0 1 266)
              (.witness 0 2 273))))))
    (.split 5
      (.split 2
        (.witness 1 0 322)
        (.split 4
          (.witness 2 0 386)
          (.witness 2 1 154)
          (.split 0
            (.witness 1 0 320)
            (.witness 2 1 150)
            (.split 3
              (.witness 1 0 290)
              (.witness 2 1 148)
              (.witness 1 0 262))))
        (.split 4
          (.witness 1 0 296)
          (.split 0
            (.witness 1 0 320)
            (.split 3
              (.witness 1 0 290)
              (.witness 2 0 262)
              (.witness 1 0 275))
            (.witness 1 0 282))
          (.witness 1 0 267)))
      (.split 2
        (.split 4
          (.witness 2 0 282)
          (.witness 2 1 194)
          (.split 0
            (.witness 2 0 282)
            (.witness 2 1 194)
            (.split 3
              (.witness 2 0 282)
              (.witness 0 1 268)
              (.witness 0 2 272))))
        (.witness 2 1 166)
        (.split 4
          (.split 0
            (.witness 2 0 280)
            (.witness 2 1 194)
            (.split 3
              (.split 1
                (.witness 2 0 280)
                (.witness 2 0 265)
                (.witness 1 2 162))
              (.witness 2 1 192)
              (.witness 1 2 170)))
          (.witness 0 1 288)
          (.split 0
            (.split 3
              (.split 1
                (.witness 2 0 280)
                (.witness 0 1 266)
                (.witness 0 2 272))
              (.witness 0 1 267)
              (.witness 0 2 274))
            (.split 3
              (.witness 2 1 194)
              (.witness 0 1 267)
              (.witness 0 1 259))
            (.witness 1 2 178))))
      (.split 2
        (.split 4
          (.witness 1 0 275)
          (.split 0
            (.witness 1 0 282)
            (.split 3
              (.witness 1 0 275)
              (.witness 2 1 194)
              (.witness 0 2 270))
            (.witness 1 2 192))
          (.witness 0 2 289))
        (.split 4
          (.split 0
            (.split 3
              (.witness 1 0 276)
              (.witness 2 0 288)
              (.witness 0 2 280))
            (.split 3
              (.witness 2 0 288)
              (.witness 2 1 194)
              (.witness 0 2 280))
            (.witness 1 2 192))
          (.split 0
            (.split 3
              (.witness 2 1 150)
              (.witness 0 1 273)
              (.witness 0 2 267))
            (.witness 2 1 194)
            (.witness 0 2 267))
          (.witness 0 2 289))
        (.witness 1 2 194)))

private theorem upperC01_checked :
    checkUpper (coreRows rowC) (seed 0 1) upperC01 = true := by
  decide +kernel

private def upperC02 : UpperTree :=
  .split 7
    (.split 5
      (.witness 1 0 410)
      (.split 2
        (.witness 1 0 408)
        (.split 4
          (.witness 1 0 392)
          (.witness 2 0 267)
          (.witness 1 0 296))
        (.witness 1 0 296))
      (.witness 1 0 284))
    (.split 5
      (.split 2
        (.witness 1 0 392)
        (.split 4
          (.witness 2 0 296)
          (.witness 2 1 140)
          (.split 0
            (.witness 1 0 384)
            (.witness 2 1 140)
            (.split 3
              (.witness 1 0 290)
              (.split 1
                (.witness 1 0 288)
                (.witness 2 1 140)
                (.witness 1 0 268))
              (.witness 1 0 262))))
        (.split 4
          (.witness 1 0 296)
          (.split 0
            (.witness 1 0 384)
            (.split 3
              (.witness 1 0 290)
              (.witness 2 0 262)
              (.witness 1 0 275))
            (.witness 1 0 282))
          (.witness 1 0 267)))
      (.split 2
        (.split 4
          (.witness 2 0 282)
          (.witness 0 1 289)
          (.split 0
            (.witness 2 0 282)
            (.witness 2 1 168)
            (.split 3
              (.witness 2 0 282)
              (.witness 0 1 270)
              (.split 1
                (.witness 1 2 153)
                (.witness 0 1 262)
                (.witness 0 2 273)))))
        (.split 4
          (.witness 2 1 194)
          (.witness 0 1 386)
          (.witness 0 1 270))
        (.split 4
          (.split 0
            (.split 3
              (.witness 2 0 282)
              (.witness 0 1 280)
              (.split 1
                (.witness 2 0 282)
                (.witness 0 1 274)
                (.witness 1 2 142)))
            (.split 3
              (.witness 2 0 262)
              (.witness 0 1 288)
              (.split 1
                (.witness 2 1 168)
                (.witness 0 1 275)
                (.witness 0 1 273)))
            (.split 3
              (.witness 1 2 133)
              (.witness 0 1 280)
              (.witness 1 2 192)))
          (.witness 0 1 289)
          (.split 0
            (.split 3
              (.split 1
                (.witness 1 2 148)
                (.witness 0 1 267)
                (.witness 1 2 162))
              (.witness 0 1 267)
              (.witness 0 2 273))
            (.witness 0 1 267)
            (.witness 1 2 194))))
      (.split 2
        (.split 4
          (.witness 1 0 275)
          (.split 0
            (.witness 1 0 282)
            (.split 3
              (.witness 1 0 275)
              (.witness 0 1 272)
              (.witness 0 2 268))
            (.witness 1 2 192))
          (.witness 1 2 176))
        (.split 4
          (.split 0
            (.split 3
              (.witness 1 0 282)
              (.witness 2 0 288)
              (.witness 1 0 262))
            (.split 3
              (.witness 2 0 288)
              (.witness 2 1 194)
              (.witness 1 2 168))
            (.witness 1 2 192))
          (.split 0
            (.split 3
              (.split 1
                (.witness 2 0 288)
                (.witness 0 1 272)
                (.witness 0 2 266))
              (.witness 0 1 274)
              (.witness 0 1 261))
            (.witness 2 1 164)
            (.witness 1 2 178))
          (.witness 0 2 288))
        (.witness 1 2 200)))
    (.split 5
      (.witness 1 0 282)
      (.split 2
        (.witness 1 2 176)
        (.split 4
          (.witness 1 2 170)
          (.split 0
            (.witness 1 2 176)
            (.split 3
              (.witness 1 2 176)
              (.witness 0 1 273)
              (.witness 0 1 260))
            (.witness 0 2 267))
          (.witness 0 2 384))
        (.witness 1 2 216))
      (.witness 0 2 392))

private theorem upperC02_checked :
    checkUpper (coreRows rowC) (seed 0 2) upperC02 = true := by
  decide +kernel

private def upperC10 : UpperTree :=
  .split 7
    (.split 5
      (.witness 1 0 410)
      (.witness 2 0 154)
      (.split 2
        (.witness 1 0 402)
        (.witness 2 0 168)
        (.split 4
          (.witness 1 0 392)
          (.witness 2 0 161)
          (.split 0
            (.witness 1 0 394)
            (.split 3
              (.witness 1 0 386)
              (.witness 2 0 162)
              (.witness 1 2 282))
            (.witness 1 2 288)))))
    (.split 5
      (.witness 2 1 282)
      (.witness 0 1 408)
      (.witness 0 1 320))
    (.split 5
      (.split 2
        (.witness 1 0 322)
        (.split 4
          (.witness 2 0 194)
          (.witness 2 1 282)
          (.split 0
            (.witness 1 0 298)
            (.witness 2 1 282)
            (.split 3
              (.witness 1 0 290)
              (.witness 2 1 282)
              (.witness 1 2 275))))
        (.split 4
          (.witness 1 0 296)
          (.split 0
            (.witness 1 0 304)
            (.witness 2 1 280)
            (.witness 1 2 275))
          (.witness 1 2 275)))
      (.split 2
        (.split 4
          (.witness 2 0 154)
          (.witness 0 1 328)
          (.witness 0 1 270))
        (.witness 0 1 321)
        (.witness 0 1 280))
      (.split 2
        (.split 4
          (.witness 1 0 275)
          (.split 0
            (.witness 1 0 276)
            (.witness 0 1 272)
            (.witness 0 1 262))
          (.witness 0 2 200))
        (.split 4
          (.split 0
            (.split 3
              (.witness 1 0 275)
              (.witness 0 1 272)
              (.witness 0 2 194))
            (.split 3
              (.witness 2 0 154)
              (.witness 0 1 274)
              (.witness 0 1 260))
            (.witness 0 2 153))
          (.witness 0 1 274)
          (.witness 0 2 200))
        (.witness 0 2 193)))

private theorem upperC10_checked :
    checkUpper (coreRows rowC) (seed 1 0) upperC10 = true := by
  decide +kernel

private def upperC11 : UpperTree :=
  .split 7
    (.split 5
      (.witness 2 1 282)
      (.witness 0 1 402)
      (.split 2
        (.witness 2 1 296)
        (.witness 0 1 385)
        (.witness 0 1 281)))
    (.witness 0 1 416)
    (.witness 0 1 288)

private theorem upperC11_checked :
    checkUpper (coreRows rowC) (seed 1 1) upperC11 = true := by
  decide +kernel

private def upperC12 : UpperTree :=
  .split 7
    (.split 5
      (.split 2
        (.witness 1 0 386)
        (.split 4
          (.witness 2 0 168)
          (.witness 2 1 282)
          (.split 0
            (.witness 1 0 296)
            (.witness 2 1 282)
            (.split 3
              (.witness 1 0 290)
              (.witness 2 1 282)
              (.witness 1 2 275))))
        (.split 4
          (.witness 1 0 290)
          (.split 0
            (.witness 1 0 296)
            (.split 3
              (.witness 1 0 290)
              (.witness 0 1 288)
              (.split 1
                (.witness 1 0 275)
                (.witness 0 1 274)
                (.witness 1 2 275)))
            (.witness 1 2 276))
          (.witness 1 2 275)))
      (.split 2
        (.split 4
          (.witness 2 0 140)
          (.witness 0 1 386)
          (.witness 0 1 270))
        (.witness 0 1 384)
        (.witness 0 1 280))
      (.split 2
        (.split 4
          (.witness 1 0 275)
          (.split 0
            (.witness 1 0 275)
            (.witness 0 1 272)
            (.witness 1 2 304))
          (.witness 0 2 194))
        (.split 4
          (.split 0
            (.split 3
              (.witness 1 0 275)
              (.witness 0 1 272)
              (.witness 0 2 192))
            (.split 3
              (.witness 2 1 290)
              (.witness 0 1 274)
              (.witness 0 2 192))
            (.witness 1 2 298))
          (.witness 0 1 274)
          (.witness 0 2 194))
        (.witness 1 2 322)))
    (.witness 0 1 290)
    (.split 5
      (.split 2
        (.split 4
          (.split 0
            (.witness 1 0 288)
            (.split 3
              (.witness 1 0 282)
              (.witness 0 2 160)
              (.witness 0 2 196))
            (.witness 1 0 274))
          (.witness 0 1 265)
          (.witness 0 2 201))
        (.witness 0 2 153)
        (.witness 0 2 194))
      (.witness 0 1 280)
      (.witness 0 2 216))

private theorem upperC12_checked :
    checkUpper (coreRows rowC) (seed 1 2) upperC12 = true := by
  decide +kernel

private def upperC20 : UpperTree :=
  .split 7
    (.split 5
      (.witness 1 0 218)
      (.split 2
        (.witness 1 0 216)
        (.split 4
          (.witness 1 0 200)
          (.split 0
            (.witness 1 0 208)
            (.witness 2 1 290)
            (.witness 1 0 176))
          (.witness 1 0 170))
        (.witness 1 0 176))
      (.witness 1 0 156))
    (.split 5
      (.split 2
        (.witness 1 0 200)
        (.split 4
          (.witness 2 0 282)
          (.split 0
            (.witness 1 0 178)
            (.witness 2 1 386)
            (.split 3
              (.witness 1 0 168)
              (.witness 0 1 192)
              (.split 1
                (.witness 1 0 162)
                (.witness 0 1 160)
                (.witness 0 2 266))))
          (.split 0
            (.witness 1 0 192)
            (.split 3
              (.witness 1 0 168)
              (.witness 2 1 384)
              (.witness 0 2 274))
            (.split 3
              (.witness 1 0 168)
              (.split 1
                (.witness 1 0 162)
                (.witness 0 2 272)
                (.witness 0 2 274))
              (.witness 0 2 288))))
        (.split 4
          (.witness 1 0 176)
          (.split 0
            (.witness 1 0 192)
            (.split 3
              (.witness 1 0 168)
              (.witness 2 1 282)
              (.witness 1 0 160))
            (.witness 1 0 160))
          (.witness 1 0 160)))
      (.split 2
        (.split 4
          (.witness 2 0 282)
          (.witness 0 1 200)
          (.split 0
            (.split 3
              (.witness 1 0 192)
              (.witness 0 1 194)
              (.witness 0 1 135))
            (.witness 0 1 160)
            (.witness 0 1 142)))
        (.witness 0 1 193)
        (.split 4
          (.split 0
            (.split 3
              (.witness 2 0 282)
              (.witness 0 1 194)
              (.witness 0 1 147))
            (.witness 0 1 153)
            (.split 3
              (.witness 1 2 290)
              (.witness 0 1 194)
              (.witness 0 1 146)))
          (.witness 0 1 200)
          (.witness 0 1 139)))
      (.split 2
        (.split 4
          (.witness 1 0 148)
          (.witness 0 2 270)
          (.witness 0 2 328))
        (.witness 0 2 280)
        (.witness 0 2 321)))
    (.split 5
      (.witness 1 0 90)
      (.witness 0 2 320)
      (.witness 0 2 408))

private theorem upperC20_checked :
    checkUpper (coreRows rowC) (seed 2 0) upperC20 = true := by
  decide +kernel

private def upperC21 : UpperTree :=
  .split 7
    (.split 5
      (.split 2
        (.witness 1 0 194)
        (.split 4
          (.witness 2 0 282)
          (.witness 2 1 282)
          (.split 0
            (.witness 1 0 192)
            (.split 3
              (.witness 2 0 290)
              (.witness 2 1 320)
              (.split 1
                (.witness 2 1 273)
                (.witness 2 1 282)
                (.witness 0 2 288)))
            (.split 3
              (.witness 1 0 162)
              (.split 1
                (.witness 1 0 142)
                (.witness 2 1 282)
                (.witness 0 2 274))
              (.witness 0 2 288))))
        (.split 4
          (.witness 1 0 168)
          (.split 0
            (.witness 1 0 192)
            (.split 3
              (.witness 1 0 162)
              (.witness 2 1 282)
              (.witness 1 2 275))
            (.witness 1 2 282))
          (.witness 1 2 275)))
      (.split 2
        (.split 4
          (.split 0
            (.witness 1 0 178)
            (.witness 2 0 274)
            (.split 3
              (.witness 1 0 168)
              (.witness 0 1 192)
              (.split 1
                (.witness 1 0 162)
                (.witness 0 1 160)
                (.witness 0 2 272))))
          (.witness 0 1 194)
          (.split 0
            (.split 3
              (.witness 1 0 170)
              (.witness 0 1 192)
              (.witness 0 2 276))
            (.witness 2 1 275)
            (.witness 0 2 272)))
        (.split 4
          (.witness 2 1 320)
          (.witness 0 1 208)
          (.witness 0 1 192))
        (.split 4
          (.split 0
            (.split 3
              (.witness 2 0 282)
              (.witness 0 1 192)
              (.witness 0 2 272))
            (.split 3
              (.witness 2 1 290)
              (.witness 0 1 194)
              (.witness 0 1 147))
            (.split 3
              (.witness 1 2 290)
              (.witness 0 1 192)
              (.witness 0 2 274)))
          (.witness 0 1 194)
          (.witness 0 2 274)))
      (.split 2
        (.split 4
          (.witness 1 0 147)
          (.witness 0 2 270)
          (.witness 0 2 386))
        (.witness 0 2 280)
        (.witness 0 2 384)))
    (.split 5
      (.split 2
        (.split 4
          (.split 0
            (.witness 2 0 290)
            (.witness 2 1 386)
            (.split 3
              (.witness 2 0 288)
              (.witness 0 1 196)
              (.witness 0 1 160)))
          (.witness 0 1 201)
          (.witness 0 1 160))
        (.witness 0 1 194)
        (.witness 0 1 153))
      (.witness 0 1 216)
      (.witness 0 1 153))
    (.witness 0 2 290)

private theorem upperC21_checked :
    checkUpper (coreRows rowC) (seed 2 1) upperC21 = true := by
  decide +kernel

private def upperC22 : UpperTree :=
  .split 7
    (.split 5
      (.witness 1 0 154)
      (.split 2
        (.witness 1 2 304)
        (.witness 0 2 281)
        (.witness 0 2 385))
      (.witness 0 2 402))
    (.witness 0 2 288)
    (.witness 0 2 416)

private theorem upperC22_checked :
    checkUpper (coreRows rowC) (seed 2 2) upperC22 = true := by
  decide +kernel

-- Core C: 417 leaves covering 19683 allocations.
private theorem upper_C (f : Allocation) : CoreObstructed (coreRows rowC) f := by
  apply upper_from_shards _ _ f
  intro i j
  rcases agent_cases i with rfl | rfl | rfl <;> rcases agent_cases j with rfl | rfl | rfl
  · exact ⟨upperC00, upperC00_checked⟩
  · exact ⟨upperC01, upperC01_checked⟩
  · exact ⟨upperC02, upperC02_checked⟩
  · exact ⟨upperC10, upperC10_checked⟩
  · exact ⟨upperC11, upperC11_checked⟩
  · exact ⟨upperC12, upperC12_checked⟩
  · exact ⟨upperC20, upperC20_checked⟩
  · exact ⟨upperC21, upperC21_checked⟩
  · exact ⟨upperC22, upperC22_checked⟩

end D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreC
