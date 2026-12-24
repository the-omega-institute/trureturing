/- GID: D5/S3/Quantum/Tomography/MUB/BoundarySphereCover
   generality: G
   mirror-B: D5/B/S3/Quantum/Tomography/MUB/BoundarySphereCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Tomography/MUB/BoundarySphereCover.sphereCovered; instance=D5/S3/Quantum/Tomography/MUB/BoundarySphereCover.actual_2762_certificate
   digest: Directed ridge certificates imply four-dimensional spherical cap coverage. -/

import OmegaMath.Geometry.DirectedSphereCover

/-! Specialize the directed-ridge cover theorem to the pinned atlas chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Tomography.MUB.BoundarySphereCover
namespace S3Cover

open Omega.DirectedSphereCover.S3Cover
open Lean.Grind Std Omega.DirectedSphereCover.MUB.DualGreedy

section
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Ring.intCast

theorem sphereCovered {caps : List Cap} {fs : List Facet}
    (h : certificate caps fs = true) (w : Vec4 R) (r : R)
    (hr : 0 < r) (hw : dot4 w w = r*r) :
    ∃ c ∈ caps, (c.h : R) * r ≤ dot4 (cast4 c.v : Vec4 R) w :=
  Omega.DirectedSphereCover.S3Cover.sphereCovered h w r hr hw

end

/- First concrete consumer: seed 2762 from the pinned NoFourMUBS atlas. -/

def caps2762 : List Cap := [
  ⟨(222129108180818460672, -112631379325588865024, 156947954970757431296, 21271038426378928128), 8854437156573355⟩,
  ⟨(-6622273876262912, -14666911333744640, -6325135338373120, 5053554905579520), 1220997118212435⟩,
  ⟨(-32481980444573696, 4356795095056384, 13479066019561472, -6506018540355584), 1004384221135735⟩,
  ⟨(-2404147403948032, 26738512577429504, 13724731203125248, 65446165927165952), 4901580642816267⟩,
  ⟨(-5884607639584768, 9651424954679296, -44238473728622592, -55744736882851840), 5839463122471863⟩
]
def faces2762 : List Facet := [
  ⟨(0, 1, 2, 3), (-6818510185602764662585416188222265074077699215, -6451850505951285517142973207221168769894967780, 3258677780052944782563038398637586036972041801, 13060424378181885761879545786056927307327401783), 151656995849373318450715611008852196838575439872⟩,
  ⟨(0, 1, 2, 4), (-7132559356693033687534341016167825637775850245, -24219598281390951774264592612645126081965918735, -3772337970569450521184752880918529577723891793, -25825340769134742760778178729901209953011059679), 242270213657574970168319120880831889990202949632⟩,
  ⟨(0, 1, 3, 4), (14776784730191335594498244584137670027331583640, 780333661527651131055060696917493522352454578, -21614816795149510521578503738298568194429238409, 9330907990001398016875104936163041925299736947), 61072951081773579940383023055312724916260831232⟩,
  ⟨(0, 2, 3, 4), (5659791942212791670157081180484893435402424196, 19542431235093907487371066427999598985704171270, 6896729988519810518864615781243182972782910814, -6497995020132304224674650647009413146628018387), 36379177912982356651825692359631405167954362368⟩,
  ⟨(1, 2, 3, 4), (-6471609873634330173615880467812688137818885, 4513362035415997323725154353714529993913151, -10866244154685481966976963748865427224679141, 4320534531128688427817601156190678470449973), 55056817565727189836086445590614993279123456⟩
]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem actual_2762_certificate : certificate caps2762 faces2762 = true := by decide

set_option maxRecDepth 100000 in
example {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] (w : Vec4 R) (r : R)
    (hr : 0 < r) (hw : dot4 w w = r * r) :
    letI : IntCast R := Ring.intCast
    ∃ c ∈ caps2762, (c.h : R) * r ≤ dot4 (cast4 c.v : Vec4 R) w := by
  exact sphereCovered actual_2762_certificate w r hr hw

end S3Cover
end D5.S3.Quantum.Tomography.MUB.BoundarySphereCover
