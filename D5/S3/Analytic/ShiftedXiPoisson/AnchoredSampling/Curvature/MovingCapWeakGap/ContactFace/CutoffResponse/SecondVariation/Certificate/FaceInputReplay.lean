/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/FaceInputReplay
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Face Input Replay for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetTableExpression
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayChartInputBounds

open Real NymanTaylor
namespace NymanTaylor.FaceInputReplay
noncomputable section
set_option linter.unusedVariables false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev Environment := String → TaylorExpression (Fin 3)
def keys : List String := ["rho","e","k","slope","depth0","depth1","ratio","base0","direction0","ratio0","base1","direction1","ratio1"]

def inputTable (key : String) : JetBounds (Fin 3) :=
  if key = "rho" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2134681547874129074925144945934367/2596148429267413814265248164610048), (1067340773937064537462702280388647/1298074214633706907132624082305024)⟩)] else
  if key = "e" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/2596148429267413814265248164610048), (917877079650896116428511394324995/1298074214633706907132624082305024)⟩)] else
  if key = "k" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩)] else
  if key = "slope" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2381204386788118888337646579299749/649037107316853453566312041152512), (9524817547152475605273554902547273/2596148429267413814265248164610048)⟩)] else
  if key = "depth0" then lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(-166066547621117088973960510814907/649037107316853453566312041152512), (-332133095242234173724064432902807/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-2649868829446042748877709169366619/1298074214633706907132624082305024), (-10599475317784170331936204557135641/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(243699742646609272463145264567045/2596148429267413814265248164610048), (487399485293224683705325594593031/5192296858534827628530496329220096)⟩)] else
  if key = "depth1" then lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(19156007763120071015471321583569415/5192296858534827628530496329220096), (19156007763120071905117432393535885/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-13451675406087836521151301080527/1298074214633706907132624082305024), (-53806701624348488110455983249589/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1536763012912517848522056397676655/5192296858534827628530496329220096), (1536763012912596261476569298966889/5192296858534827628530496329220096)⟩)] else
  if key = "ratio" then lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(2626429993007010006237650177260167/5192296858534827628530496329220096), (1313214996503505456980008287989783/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-53186334407565433600874329687521/2596148429267413814265248164610048), (-106372668815109346788580037774535/5192296858534827628530496329220096)⟩)] else
  if key = "base0" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1191212869637464680893966197682915/5192296858534827628530496329220096), (1191212869637464752082215589300337/5192296858534827628530496329220096)⟩)] else
  if key = "direction0" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩)] else
  if key = "ratio0" then lookupCoefficient [] else
  if key = "base1" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-4001083988897362947636530131537181/5192296858534827628530496329220096), (-4001083988897362876448280739919759/5192296858534827628530496329220096)⟩)] else
  if key = "direction1" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩)] else
  if key = "ratio1" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨-1, -1⟩)] else
  JetBounds.constant (constantBounds 0)

abbrev Inputs (env : Environment) : Prop :=
  ∀ key ∈ keys, (inputTable key).Encloses (env key).series 5

end
end NymanTaylor.FaceInputReplay
