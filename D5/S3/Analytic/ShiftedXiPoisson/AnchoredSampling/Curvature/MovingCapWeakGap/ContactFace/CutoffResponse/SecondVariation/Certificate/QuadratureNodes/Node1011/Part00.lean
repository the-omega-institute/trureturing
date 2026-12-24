/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/QuadratureNodes/Node1011/Part00
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Taylor coefficient enclosures in the QuadratureNodes/Node1011 replay. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeReplayShape
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetTableExpression
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayChartExpression
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Checks00
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Checks06
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Checks07
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Checks08
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Checks09

open Real NymanTaylor
namespace NymanTaylor.NodeReplay1011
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
  if key = "base0" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(507318148291291727404500798497189/5192296858534827628530496329220096), (507318148291291748750796215251435/5192296858534827628530496329220096)⟩)] else
  if key = "direction0" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(30824492484117539862629433477287/2596148429267413814265248164610048), (15412246242058770025299895194793/1298074214633706907132624082305024)⟩)] else
  if key = "ratio0" then lookupCoefficient [] else
  if key = "base1" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-2571860292767398558380607271540391/5192296858534827628530496329220096), (-2571860292767398413170545574026705/5192296858534827628530496329220096)⟩)] else
  if key = "direction1" then lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-156265429359507523126410955904603/2596148429267413814265248164610048), (-312530858719015039851426891708383/5192296858534827628530496329220096)⟩)] else
  if key = "ratio1" then lookupCoefficient [] else
  JetBounds.constant (constantBounds 0)

abbrev Inputs (env : Environment) : Prop :=
  ∀ key ∈ keys, (inputTable key).Encloses (env key).series 5

private def intervals0 : JetBounds (Fin 3) := JetBounds.coordinate 0
theorem bound0 (env : Environment) (input : Inputs env) :
    intervals0.Encloses (NodeReplayShape.term0 env).series 5 :=
  JetBounds.coordinate_sound 0 5

private def intervals1 : JetBounds (Fin 3) := JetBounds.coordinate 1
private theorem bound1 (env : Environment) (input : Inputs env) :
    intervals1.Encloses (NodeReplayShape.term1 env).series 5 :=
  JetBounds.coordinate_sound 1 5

private def intervals2 : JetBounds (Fin 3) := JetBounds.coordinate 2
theorem bound2 (env : Environment) (input : Inputs env) :
    intervals2.Encloses (NodeReplayShape.term2 env).series 5 :=
  JetBounds.coordinate_sound 2 5

private def intervals3 : JetBounds (Fin 3) := inputTable "rho"
theorem bound3 (env : Environment) (input : Inputs env) :
    intervals3.Encloses (NodeReplayShape.term3 env).series 5 :=
  input "rho" (by decide)

private def intervals4 : JetBounds (Fin 3) := inputTable "e"
theorem bound4 (env : Environment) (input : Inputs env) :
    intervals4.Encloses (NodeReplayShape.term4 env).series 5 :=
  input "e" (by decide)

private def intervals5 : JetBounds (Fin 3) := inputTable "k"
private theorem bound5 (env : Environment) (input : Inputs env) :
    intervals5.Encloses (NodeReplayShape.term5 env).series 5 :=
  input "k" (by decide)

private def intervals6 : JetBounds (Fin 3) := inputTable "slope"
private theorem bound6 (env : Environment) (input : Inputs env) :
    intervals6.Encloses (NodeReplayShape.term6 env).series 5 :=
  input "slope" (by decide)

private def intervals7 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(2381204386788118888337646579299749/649037107316853453566312041152512), (9524817547152475605273554902547273/2596148429267413814265248164610048)⟩)]
private theorem bound7 (env : Environment) (input : Inputs env) :
    intervals7.Encloses (NodeReplayShape.term7 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound6 env input) (bound0 env input)) SharedQuadrature.check0

private def intervals8 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(2381204386788118888337646579299749/649037107316853453566312041152512), (9524817547152475605273554902547273/2596148429267413814265248164610048)⟩)]
theorem bound8 (env : Environment) (input : Inputs env) :
    intervals8.Encloses (NodeReplayShape.term8 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound5 env input) (bound7 env input)) SharedQuadrature.check1

private def intervals9 : JetBounds (Fin 3) := inputTable "depth0"
private theorem bound9 (env : Environment) (input : Inputs env) :
    intervals9.Encloses (NodeReplayShape.term9 env).series 5 :=
  input "depth0" (by decide)

private def intervals10 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-166066547621117088973960510814907/649037107316853453566312041152512), (-332133095242234173724064432902807/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-2649868829446042748877709169366619/1298074214633706907132624082305024), (-10599475317784170331936204557135641/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(243699742646609272463145264567045/2596148429267413814265248164610048), (487399485293224683705325594593031/5192296858534827628530496329220096)⟩)]
theorem bound10 (env : Environment) (input : Inputs env) :
    intervals10.Encloses (NodeReplayShape.term10 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound5 env input) (bound9 env input)) SharedQuadrature.check2

private def intervals11 : JetBounds (Fin 3) := inputTable "depth1"
private theorem bound11 (env : Environment) (input : Inputs env) :
    intervals11.Encloses (NodeReplayShape.term11 env).series 5 :=
  input "depth1" (by decide)

private def intervals12 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(19156007763120071015471321583569415/5192296858534827628530496329220096), (19156007763120071905117432393535885/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-13451675406087836521151301080527/1298074214633706907132624082305024), (-53806701624348488110455983249589/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1536763012912517848522056397676655/5192296858534827628530496329220096), (1536763012912596261476569298966889/5192296858534827628530496329220096)⟩)]
theorem bound12 (env : Environment) (input : Inputs env) :
    intervals12.Encloses (NodeReplayShape.term12 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound5 env input) (bound11 env input)) SharedQuadrature.check3

private def intervals13 : JetBounds (Fin 3) := inputTable "ratio"
private theorem bound13 (env : Environment) (input : Inputs env) :
    intervals13.Encloses (NodeReplayShape.term13 env).series 5 :=
  input "ratio" (by decide)

private def intervals14 : JetBounds (Fin 3) := inputTable "base0"
private theorem bound14 (env : Environment) (input : Inputs env) :
    intervals14.Encloses (NodeReplayShape.term14 env).series 5 :=
  input "base0" (by decide)

private def intervals15 : JetBounds (Fin 3) := inputTable "direction0"
private theorem bound15 (env : Environment) (input : Inputs env) :
    intervals15.Encloses (NodeReplayShape.term15 env).series 5 :=
  input "direction0" (by decide)

private def intervals16 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,1,0], ⟨(30824492484117539862629433477287/2596148429267413814265248164610048), (15412246242058770025299895194793/1298074214633706907132624082305024)⟩)]
private theorem bound16 (env : Environment) (input : Inputs env) :
    intervals16.Encloses (NodeReplayShape.term16 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound15 env input) (bound1 env input)) SharedQuadrature.check872

private def intervals17 : JetBounds (Fin 3) := inputTable "ratio0"
private theorem bound17 (env : Environment) (input : Inputs env) :
    intervals17.Encloses (NodeReplayShape.term17 env).series 5 :=
  input "ratio0" (by decide)

private def intervals18 : JetBounds (Fin 3) := lookupCoefficient []
private theorem bound18 (env : Environment) (input : Inputs env) :
    intervals18.Encloses (NodeReplayShape.term18 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound17 env input) (bound13 env input)) SharedQuadrature.check5

private def intervals19 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,1,0], ⟨(30824492484117539862629433477287/2596148429267413814265248164610048), (15412246242058770025299895194793/1298074214633706907132624082305024)⟩)]
private theorem bound19 (env : Environment) (input : Inputs env) :
    intervals19.Encloses (NodeReplayShape.term19 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound16 env input) (bound18 env input)) SharedQuadrature.check873

private def intervals20 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(507318148291291727404500798497189/5192296858534827628530496329220096), (507318148291291748750796215251435/5192296858534827628530496329220096)⟩), (ofCoordinates ![0,1,0], ⟨(30824492484117539862629433477287/2596148429267413814265248164610048), (15412246242058770025299895194793/1298074214633706907132624082305024)⟩)]
theorem bound20 (env : Environment) (input : Inputs env) :
    intervals20.Encloses (NodeReplayShape.term20 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound14 env input) (bound19 env input)) SharedQuadrature.check990

private def intervals21 : JetBounds (Fin 3) := inputTable "base1"
private theorem bound21 (env : Environment) (input : Inputs env) :
    intervals21.Encloses (NodeReplayShape.term21 env).series 5 :=
  input "base1" (by decide)

private def intervals22 : JetBounds (Fin 3) := inputTable "direction1"
private theorem bound22 (env : Environment) (input : Inputs env) :
    intervals22.Encloses (NodeReplayShape.term22 env).series 5 :=
  input "direction1" (by decide)

private def intervals23 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,1,0], ⟨(-156265429359507523126410955904603/2596148429267413814265248164610048), (-312530858719015039851426891708383/5192296858534827628530496329220096)⟩)]
private theorem bound23 (env : Environment) (input : Inputs env) :
    intervals23.Encloses (NodeReplayShape.term23 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound22 env input) (bound1 env input)) SharedQuadrature.check1079

private def intervals24 : JetBounds (Fin 3) := inputTable "ratio1"
private theorem bound24 (env : Environment) (input : Inputs env) :
    intervals24.Encloses (NodeReplayShape.term24 env).series 5 :=
  input "ratio1" (by decide)

private def intervals25 : JetBounds (Fin 3) := lookupCoefficient []
private theorem bound25 (env : Environment) (input : Inputs env) :
    intervals25.Encloses (NodeReplayShape.term25 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound24 env input) (bound13 env input)) SharedQuadrature.check5

private def intervals26 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,1,0], ⟨(-156265429359507523126410955904603/2596148429267413814265248164610048), (-312530858719015039851426891708383/5192296858534827628530496329220096)⟩)]
private theorem bound26 (env : Environment) (input : Inputs env) :
    intervals26.Encloses (NodeReplayShape.term26 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound23 env input) (bound25 env input)) SharedQuadrature.check1080

private def intervals27 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-2571860292767398558380607271540391/5192296858534827628530496329220096), (-2571860292767398413170545574026705/5192296858534827628530496329220096)⟩), (ofCoordinates ![0,1,0], ⟨(-156265429359507523126410955904603/2596148429267413814265248164610048), (-312530858719015039851426891708383/5192296858534827628530496329220096)⟩)]
theorem bound27 (env : Environment) (input : Inputs env) :
    intervals27.Encloses (NodeReplayShape.term27 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound21 env input) (bound26 env input)) SharedQuadrature.check1173

private def intervals28 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(2381204386788118888337646579299749/649037107316853453566312041152512), (9524817547152475605273554902547273/2596148429267413814265248164610048)⟩)]
private theorem bound28 (env : Environment) (input : Inputs env) :
    intervals28.Encloses (NodeReplayShape.term28 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound0 env input) (bound8 env input)) SharedQuadrature.check11

private def intervals29 : JetBounds (Fin 3) := JetBounds.constant (constantBounds 1)
theorem bound29 (env : Environment) (input : Inputs env) :
    intervals29.Encloses (NodeReplayShape.term29 env).series 5 :=
  JetBounds.constant_sound (by norm_num [constantBounds, Bounds.Holds] : (constantBounds 1).Holds ((1 : ℕ) : ℝ)) 5

private def intervals30 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-1313214996503505216404206894848419/2596148429267413814265248164610048), (-656607498251752608176141963131535/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-9524817547152475605273554902547273/2596148429267413814265248164610048), (-2381204386788118888337646579299749/649037107316853453566312041152512)⟩)]
private theorem bound30 (env : Environment) (input : Inputs env) :
    intervals30.Encloses (NodeReplayShape.term30 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound29 env input) (bound28 env input)) SharedQuadrature.check12

private def intervals31 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(5094541868818471952863974254001683/1298074214633706907132624082305024), (20378167475273887915406891386423569/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(19943844901102574554902249557684881/5192296858534827628530496329220096), (311622576579727729075017916009307/81129638414606681695789005144064)⟩), (ofCoordinates ![4,0,0], ⟨(42426095687743477485234301903907225/2596148429267413814265248164610048), (2651630980483967369168000669265443/162259276829213363391578010288128)⟩)]
private theorem bound31 (env : Environment) (input : Inputs env) :
    intervals31.Encloses (NodeReplayShape.term31 env).series 5 :=
  replayReciprocal_expression_sound (bound30 env input) (by decide) SharedQuadrature.check13

private def intervals32 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2134681547874129074925144945934367/2596148429267413814265248164610048), (1067340773937064537462702280388647/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(2159580546185227902239244240193637/5192296858534827628530496329220096), (2159580546185227902324894145107905/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(2094492055931441068276399646624469/649037107316853453566312041152512), (8377968223725764315843440063277929/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(8199407480731127891170026107339849/2596148429267413814265248164610048), (16398814961462255869417353604149611/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(69769665395074738280227199009363801/5192296858534827628530496329220096), (69769665395074738973315821962853587/5192296858534827628530496329220096)⟩)]
theorem bound32 (env : Environment) (input : Inputs env) :
    intervals32.Encloses (NodeReplayShape.term32 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound3 env input) (bound31 env input)) SharedQuadrature.check14

private def intervals33 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(19156007763120071015471321583569415/5192296858534827628530496329220096), (19156007763120071905117432393535885/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-13451675406087836521151301080527/1298074214633706907132624082305024), (-53806701624348488110455983249589/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1536763012912517848522056397676655/5192296858534827628530496329220096), (1536763012912596261476569298966889/5192296858534827628530496329220096)⟩)]
private theorem bound33 (env : Environment) (input : Inputs env) :
    intervals33.Encloses (NodeReplayShape.term33 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound0 env input) (bound12 env input)) SharedQuadrature.check15

private def intervals34 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-1313214996503505216404206894848419/2596148429267413814265248164610048), (-656607498251752608176141963131535/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-19156007763120071905117432393535885/5192296858534827628530496329220096), (-19156007763120071015471321583569415/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(53806701624348488110455983249589/5192296858534827628530496329220096), (13451675406087836521151301080527/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-1536763012912596261476569298966889/5192296858534827628530496329220096), (-1536763012912517848522056397676655/5192296858534827628530496329220096)⟩)]
theorem bound34 (env : Environment) (input : Inputs env) :
    intervals34.Encloses (NodeReplayShape.term34 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound29 env input) (bound33 env input)) SharedQuadrature.check16

private def intervals35 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-166066547621117088973960510814907/649037107316853453566312041152512), (-332133095242234173724064432902807/1298074214633706907132624082305024)⟩), (ofCoordinates ![3,0,0], ⟨(-2649868829446042748877709169366619/1298074214633706907132624082305024), (-10599475317784170331936204557135641/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(243699742646609272463145264567045/2596148429267413814265248164610048), (487399485293224683705325594593031/5192296858534827628530496329220096)⟩)]
theorem bound35 (env : Environment) (input : Inputs env) :
    intervals35.Encloses (NodeReplayShape.term35 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound0 env input) (bound10 env input)) SharedQuadrature.check17

private def intervals36 : JetBounds (Fin 3) := JetBounds.constant (constantBounds 0)
theorem bound36 (env : Environment) (input : Inputs env) :
    intervals36.Encloses (NodeReplayShape.term36 env).series 5 :=
  JetBounds.constant_sound (by norm_num [constantBounds, Bounds.Holds] : (constantBounds 0).Holds ((0 : ℕ) : ℝ)) 5

private def intervals37 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-917877079650896116428511394324995/1298074214633706907132624082305024), (-1835754159301792232856996827165697/2596148429267413814265248164610048)⟩)]
private theorem bound37 (env : Environment) (input : Inputs env) :
    intervals37.Encloses (NodeReplayShape.term37 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound36 env input) (bound4 env input)) SharedQuadrature.check18

private def intervals38 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-1313214996503505216404206894848419/1298074214633706907132624082305024), (-656607498251752608176141963131535/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(-17827475382151135210221174661924657/5192296858534827628530496329220096), (-17827475382151134303679637497050159/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(5326641009704259410023330270192615/2596148429267413814265248164610048), (1331660252426065292699430235223573/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(-126510156137863809073868430847495/324518553658426726783156020576256), (-2024162498205736393448346926810745/5192296858534827628530496329220096)⟩)]
private theorem bound38 (env : Environment) (input : Inputs env) :
    intervals38.Encloses (NodeReplayShape.term38 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound34 env input) (bound35 env input)) SharedQuadrature.check19

private def intervals39 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-51922968585349/2596148429267413814265248164610048), (51922968585349/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-20484540144089008616909116480055141/5192296858534827628530496329220096), (-20484540144089007710367579315180643/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-10545668616159822507400380694216887/5192296858534827628530496329220096), (-10545668616159818985851599352813533/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-1049363527619377716550278769832799/5192296858534827628530496329220096), (-131170440952411645602091350385453/649037107316853453566312041152512)⟩)]
private theorem bound39 (env : Environment) (input : Inputs env) :
    intervals39.Encloses (NodeReplayShape.term39 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound34 env input) (bound35 env input)) SharedQuadrature.check20

private def intervals40 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-51922968585349/1298074214633706907132624082305024), (51922968585349/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-40969080288178017233818232960110283/5192296858534827628530496329220096), (-40969080288178015420735158630361285/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-10545668616159822507810071497098673/2596148429267413814265248164610048), (-10545668616159818985441908549931747/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(78716449031053480940148024021674253/5192296858534827628530496329220096), (39358224515526828598697954734380631/2596148429267413814265248164610048)⟩)]
private theorem bound40 (env : Environment) (input : Inputs env) :
    intervals40.Encloses (NodeReplayShape.term40 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound39 env input) (bound39 env input)) SharedQuadrature.check21

private def intervals41 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2134681547874129074925144945934367/2596148429267413814265248164610048), (1067340773937064537462702280388647/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(1079790273092613951076928489139335/2596148429267413814265248164610048), (269947568273153487801285175877859/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(-87464865551558518910690324301839/5192296858534827628530496329220096), (-87464865551557687943319875112035/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-396143316391077166819311498603131/2596148429267413814265248164610048), (-792286632782150972911839615350973/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-792247948328127312420510367317927/2596148429267413814265248164610048), (-1584495896656179680930120228789107/5192296858534827628530496329220096)⟩)]
private theorem bound41 (env : Environment) (input : Inputs env) :
    intervals41.Encloses (NodeReplayShape.term41 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound32 env input) (bound39 env input)) SharedQuadrature.check22

private def intervals42 : JetBounds (Fin 3) := JetBounds.constant (constantBounds 2)
theorem bound42 (env : Environment) (input : Inputs env) :
    intervals42.Encloses (NodeReplayShape.term42 env).series 5 :=
  JetBounds.constant_sound (by norm_num [constantBounds, Bounds.Holds] : (constantBounds 2).Holds ((2 : ℕ) : ℝ)) 5

private def intervals43 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1528807655330349276802545884221401/1298074214633706907132624082305024), (3057615310660698553605351383285729/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-269947568273153487801285175877859/649037107316853453566312041152512), (-1079790273092613951076928489139335/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(87464865551557687943319875112035/5192296858534827628530496329220096), (87464865551558518910690324301839/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(792286632782150972911839615350973/5192296858534827628530496329220096), (396143316391077166819311498603131/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(1584495896656179680930120228789107/5192296858534827628530496329220096), (792247948328127312420510367317927/2596148429267413814265248164610048)⟩)]
private theorem bound43 (env : Environment) (input : Inputs env) :
    intervals43.Encloses (NodeReplayShape.term43 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound42 env input) (bound41 env input)) SharedQuadrature.check23

private def intervals44 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1528807655330349276802545884221401/1298074214633706907132624082305024), (3057615310660698553605351383285729/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-539895136546306975663722657968933/1298074214633706907132624082305024), (-1079790273092613950954623876712905/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-24081946542399151324813117201118497/2596148429267413814265248164610048), (-12040973271199574920780590895340325/1298074214633706907132624082305024)⟩), (ofCoordinates ![3,0,0], ⟨(-7008184643368319581820414329652267/5192296858534827628530496329220096), (-7008184643368307168021306383139087/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(102375020833019686857485568625953097/5192296858534827628530496329220096), (102375020833019978906803580341101435/5192296858534827628530496329220096)⟩)]
private theorem bound44 (env : Environment) (input : Inputs env) :
    intervals44.Encloses (NodeReplayShape.term44 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound40 env input) (bound43 env input)) SharedQuadrature.check24

private def intervals45 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2134681547874129074925144945934367/2596148429267413814265248164610048), (1067340773937064537462702280388647/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-2159580546185227902410544050022173/5192296858534827628530496329220096), (-2159580546185227902153594335279369/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-5466554096972407585015475908627/324518553658426726783156020576256), (-87464865551557690306493943500817/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(792286632782150749425762698386647/5192296858534827628530496329220096), (198071658195538549145350317851329/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-1584495896656254444697598630116075/5192296858534827628530496329220096), (-1584495896656179456432498725189351/5192296858534827628530496329220096)⟩)]
private theorem bound45 (env : Environment) (input : Inputs env) :
    intervals45.Encloses (NodeReplayShape.term45 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound32 env input) (bound38 env input)) SharedQuadrature.check25

private def intervals46 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1528807655330349276802545884221401/1298074214633706907132624082305024), (3057615310660698553605351383285729/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(2159580546185227902153594335279369/5192296858534827628530496329220096), (2159580546185227902410544050022173/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(87464865551557690306493943500817/5192296858534827628530496329220096), (5466554096972407585015475908627/324518553658426726783156020576256)⟩), (ofCoordinates ![3,0,0], ⟨(-198071658195538549145350317851329/1298074214633706907132624082305024), (-792286632782150749425762698386647/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1584495896656179456432498725189351/5192296858534827628530496329220096), (1584495896656254444697598630116075/5192296858534827628530496329220096)⟩)]
private theorem bound46 (env : Environment) (input : Inputs env) :
    intervals46.Encloses (NodeReplayShape.term46 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound42 env input) (bound45 env input)) SharedQuadrature.check26

private def intervals47 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(230733440696642369669921801916377/649037107316853453566312041152512), (461466881393284739340103218675681/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-256687071743503/5192296858534827628530496329220096), (256687071743503/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(43732432775778844562453454653213/1298074214633706907132624082305024), (174929731103117040270937938839871/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-3223669561656054343/5192296858534827628530496329220096), (3584212860298819615/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1584495896656179568681309476989229/2596148429267413814265248164610048), (3168991793312509069538619364751929/5192296858534827628530496329220096)⟩)]
private theorem bound47 (env : Environment) (input : Inputs env) :
    intervals47.Encloses (NodeReplayShape.term47 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound46 env input) (bound41 env input)) SharedQuadrature.check27

private def intervals48 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(8492076341366893115950904218793/20282409603651670423947251286016), (271746442923740579710604889110979/649037107316853453566312041152512)⟩), (ofCoordinates ![1,0,0], ⟨(-191933344128347675805995375576055/1298074214633706907132624082305024), (-767733376513390702353845988637917/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-8458147992617843293701577219473035/2596148429267413814265248164610048), (-4229073996308920893784523469426869/1298074214633706907132624082305024)⟩), (ofCoordinates ![3,0,0], ⟨(-160260907328142363051382978712257/324518553658426726783156020576256), (-1282087258625132340829102930745171/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(38504066816575774239833575590869567/5192296858534827628530496329220096), (38504066816576072995556084363654841/5192296858534827628530496329220096)⟩)]
private theorem bound48 (env : Environment) (input : Inputs env) :
    intervals48.Encloses (NodeReplayShape.term48 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound44 env input) (bound47 env input)) SharedQuadrature.check28

private def intervals49 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(230733440696642369669921801916377/1298074214633706907132624082305024), (461466881393284739340103218675681/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(2159580546185227902153594335279369/5192296858534827628530496329220096), (2159580546185227902410544050022173/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(87464865551557690306493943500817/5192296858534827628530496329220096), (5466554096972407585015475908627/324518553658426726783156020576256)⟩), (ofCoordinates ![3,0,0], ⟨(-198071658195538549145350317851329/1298074214633706907132624082305024), (-792286632782150749425762698386647/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1584495896656179456432498725189351/5192296858534827628530496329220096), (1584495896656254444697598630116075/5192296858534827628530496329220096)⟩)]
theorem bound49 (env : Environment) (input : Inputs env) :
    intervals49.Encloses (NodeReplayShape.term49 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound29 env input) (bound45 env input)) SharedQuadrature.check29

private def intervals50 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(230733440696642369669921801916377/1298074214633706907132624082305024), (461466881393284739340103218675681/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(2159580546185227902153594335279369/5192296858534827628530496329220096), (2159580546185227902410544050022173/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(87464865551557690306493943500817/5192296858534827628530496329220096), (5466554096972407585015475908627/324518553658426726783156020576256)⟩), (ofCoordinates ![3,0,0], ⟨(-198071658195538549145350317851329/1298074214633706907132624082305024), (-792286632782150749425762698386647/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1584495896656179456432498725189351/5192296858534827628530496329220096), (1584495896656254444697598630116075/5192296858534827628530496329220096)⟩)]
private theorem bound50 (env : Environment) (input : Inputs env) :
    intervals50.Encloses (NodeReplayShape.term50 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound49 env input)) SharedQuadrature.check30

private def intervals51 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(41013002227098210040507133084999/1298074214633706907132624082305024), (82026004454196420081106559546277/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(383866688256695351371512413674855/2596148429267413814265248164610048), (383866688256695351417401331796213/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(929306783082029513025272587715621/5192296858534827628530496329220096), (929306783082029808679599713290083/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-104451011923136235729146659162061/2596148429267413814265248164610048), (-26112752980783819334722007416605/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(-47146184907130650519841932167895/2596148429267413814265248164610048), (-47146184907115873532619123333517/2596148429267413814265248164610048)⟩)]
private theorem bound51 (env : Environment) (input : Inputs env) :
    intervals51.Encloses (NodeReplayShape.term51 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound50 env input) (bound49 env input)) SharedQuadrature.check31

private def intervals52 : JetBounds (Fin 3) := JetBounds.constant (constantBounds 3)
theorem bound52 (env : Environment) (input : Inputs env) :
    intervals52.Encloses (NodeReplayShape.term52 env).series 5 :=
  JetBounds.constant_sound (by norm_num [constantBounds, Bounds.Holds] : (constantBounds 3).Holds ((3 : ℕ) : ℝ)) 5

private def intervals53 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(3935235646128218931438379380000071/1298074214633706907132624082305024), (7870471292256437862876851053376421/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(383866688256695351371512413674855/2596148429267413814265248164610048), (383866688256695351417401331796213/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(929306783082029513025272587715621/5192296858534827628530496329220096), (929306783082029808679599713290083/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-104451011923136235729146659162061/2596148429267413814265248164610048), (-26112752980783819334722007416605/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(-47146184907130650519841932167895/2596148429267413814265248164610048), (-47146184907115873532619123333517/2596148429267413814265248164610048)⟩)]
theorem bound53 (env : Environment) (input : Inputs env) :
    intervals53.Encloses (NodeReplayShape.term53 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound51 env input) (bound52 env input)) SharedQuadrature.check32

private def intervals54 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨-2, -2⟩)]
private theorem bound54 (env : Environment) (input : Inputs env) :
    intervals54.Encloses (NodeReplayShape.term54 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound36 env input) (bound42 env input)) SharedQuadrature.check33

private def intervals55 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1067340773937064537462702280388647/649037107316853453566312041152512), (-2134681547874129074925144945934367/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-2159580546185227902324894145107905/2596148429267413814265248164610048), (-2159580546185227902239244240193637/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-8377968223725764315843440063277929/1298074214633706907132624082305024), (-2094492055931441068276399646624469/324518553658426726783156020576256)⟩), (ofCoordinates ![3,0,0], ⟨(-16398814961462255869417353604149611/2596148429267413814265248164610048), (-8199407480731127891170026107339849/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-69769665395074738973315821962853587/2596148429267413814265248164610048), (-69769665395074738280227199009363801/2596148429267413814265248164610048)⟩)]
theorem bound55 (env : Environment) (input : Inputs env) :
    intervals55.Encloses (NodeReplayShape.term55 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound54 env input) (bound32 env input)) SharedQuadrature.check34

private def intervals56 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(6037791192702369445955596211646525/5192296858534827628530496329220096), (6037791192702369445956415900572163/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(1527054048726122736338842863227445/2596148429267413814265248164610048), (3054108097452245472798856175211539/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(23696472574247608934261795410121627/5192296858534827628530496329220096), (11848236287123804527571500307439027/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(23191426525346746146834702387393661/5192296858534827628530496329220096), (23191426525346746269980930963530801/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(98669207043947499594950155076487559/5192296858534827628530496329220096), (24667301760986875143781720244278291/1298074214633706907132624082305024)⟩)]
theorem bound56 (env : Environment) (input : Inputs env) :
    intervals56.Encloses (NodeReplayShape.term56 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound55 env input) (bound37 env input)) SharedQuadrature.check35

private def intervals57 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1073220868571998523020996776137123/5192296858534827628530496329220096), (268305217142999630755436563858981/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(763527024363061368144445874588197/1298074214633706907132624082305024), (381763512181530684112344800414205/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(5584033890158469041369331369373839/5192296858534827628530496329220096), (5584033890158470029439413854808023/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(13108275487123248609860458290520205/5192296858534827628530496329220096), (3277068871780813295126792147412193/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(14479972478871815296871486217280405/2596148429267413814265248164610048), (28959944957743723841835485790913899/5192296858534827628530496329220096)⟩)]
private theorem bound57 (env : Environment) (input : Inputs env) :
    intervals57.Encloses (NodeReplayShape.term57 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound56 env input) (bound49 env input)) SharedQuadrature.check36

private def intervals58 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1509447798175592361489103975143041/2596148429267413814265248164610048), (-1509447798175592361488899052911631/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-763527024363061368199714043802885/2596148429267413814265248164610048), (-1527054048726122736338842863227445/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-11848236287123804527571500307439027/5192296858534827628530496329220096), (-11848236287123804467130897705060813/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-11595713262673373134990465481765401/5192296858534827628530496329220096), (-5797856631336686536708675596848415/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-24667301760986875143781720244278291/2596148429267413814265248164610048), (-49334603521973749797475077538243779/5192296858534827628530496329220096)⟩)]
private theorem bound58 (env : Environment) (input : Inputs env) :
    intervals58.Encloses (NodeReplayShape.term58 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound32 env input) (bound37 env input)) SharedQuadrature.check37

private def intervals59 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1509447798175592361489103975143041/2596148429267413814265248164610048), (-1509447798175592361488899052911631/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-763527024363061368199714043802885/2596148429267413814265248164610048), (-1527054048726122736338842863227445/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-11848236287123804527571500307439027/5192296858534827628530496329220096), (-11848236287123804467130897705060813/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-11595713262673373134990465481765401/5192296858534827628530496329220096), (-5797856631336686536708675596848415/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-24667301760986875143781720244278291/2596148429267413814265248164610048), (-49334603521973749797475077538243779/5192296858534827628530496329220096)⟩)]
private theorem bound59 (env : Environment) (input : Inputs env) :
    intervals59.Encloses (NodeReplayShape.term59 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound58 env input)) SharedQuadrature.check38

private def intervals60 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1755240670935040755666126630828677/5192296858534827628530496329220096), (1755240670935040755666603212841497/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(110982116120533284428266852491849/324518553658426726783156020576256), (887856928964266275461480703794323/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(14226665536228236706750949493339335/5192296858534827628530496329220096), (14226665536228236777070981978871527/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(10226523317993698760068157587799281/2596148429267413814265248164610048), (10226523317993698813782623185747321/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(91225003583650873707326106710790137/5192296858534827628530496329220096), (91225003583650874589551613447047797/5192296858534827628530496329220096)⟩)]
private theorem bound60 (env : Environment) (input : Inputs env) :
    intervals60.Encloses (NodeReplayShape.term60 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound59 env input) (bound58 env input)) SharedQuadrature.check39

private def intervals61 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1755240670935040755666126630828677/2596148429267413814265248164610048), (1755240670935040755666603212841497/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(110982116120533284428266852491849/162259276829213363391578010288128), (887856928964266275461480703794323/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(14226665536228236706750949493339335/2596148429267413814265248164610048), (14226665536228236777070981978871527/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(10226523317993698760068157587799281/1298074214633706907132624082305024), (10226523317993698813782623185747321/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(91225003583650873707326106710790137/2596148429267413814265248164610048), (91225003583650874589551613447047797/2596148429267413814265248164610048)⟩)]
theorem bound61 (env : Environment) (input : Inputs env) :
    intervals61.Encloses (NodeReplayShape.term61 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound42 env input) (bound60 env input)) SharedQuadrature.check40

private def intervals62 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨1, 1⟩), (ofCoordinates ![1,0,0], ⟨(-51922968585349/2596148429267413814265248164610048), (51922968585349/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(10242270072044503855183789657590321/2596148429267413814265248164610048), (10242270072044504308454558240027571/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(10545668616159818985032217747049961/5192296858534827628530496329220096), (10545668616159822508219762299980459/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(81864539613911529538065312364423471/5192296858534827628530496329220096), (2558266862934738163861864057648791/162259276829213363391578010288128)⟩)]
theorem bound62 (env : Environment) (input : Inputs env) :
    intervals62.Encloses (NodeReplayShape.term62 env).series 5 :=
  replayReciprocal_expression_sound (bound39 env input) (by decide) SharedQuadrature.check41

private def intervals63 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/2596148429267413814265248164610048), (917877079650896116428511394324995/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-73430166372073/5192296858534827628530496329220096), (73430166372073/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(14484757245373394671931630031662185/5192296858534827628530496329220096), (14484757245373395312953503233622983/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(466057111914547659846566568778439/324518553658426726783156020576256), (7456913790632765048814974702499871/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(57886971099711591671637473842986217/5192296858534827628530496329220096), (28943485549855828258614676360444191/2596148429267413814265248164610048)⟩)]
private theorem bound63 (env : Environment) (input : Inputs env) :
    intervals63.Encloses (NodeReplayShape.term63 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound4 env input) (bound62 env input)) SharedQuadrature.check42

private def intervals64 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/1298074214633706907132624082305024), (917877079650896116428511394324995/649037107316853453566312041152512)⟩), (ofCoordinates ![1,0,0], ⟨(-73430166372073/2596148429267413814265248164610048), (73430166372073/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(14484757245373394671931630031662185/2596148429267413814265248164610048), (14484757245373395312953503233622983/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(466057111914547659846566568778439/162259276829213363391578010288128), (7456913790632765048814974702499871/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(57886971099711591671637473842986217/2596148429267413814265248164610048), (28943485549855828258614676360444191/1298074214633706907132624082305024)⟩)]
private theorem bound64 (env : Environment) (input : Inputs env) :
    intervals64.Encloses (NodeReplayShape.term64 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound63 env input) (bound63 env input)) SharedQuadrature.check43

private def intervals65 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1067340773937064537462702280388647/1298074214633706907132624082305024), (-2134681547874129074925144945934367/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-2159580546185227902324894145107905/5192296858534827628530496329220096), (-2159580546185227902239244240193637/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-8377968223725764315843440063277929/2596148429267413814265248164610048), (-2094492055931441068276399646624469/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(-16398814961462255869417353604149611/5192296858534827628530496329220096), (-8199407480731127891170026107339849/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-69769665395074738973315821962853587/5192296858534827628530496329220096), (-69769665395074738280227199009363801/5192296858534827628530496329220096)⟩)]
theorem bound65 (env : Environment) (input : Inputs env) :
    intervals65.Encloses (NodeReplayShape.term65 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound36 env input) (bound32 env input)) SharedQuadrature.check44

private def intervals66 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1509447798175592361489103975143041/2596148429267413814265248164610048), (-1509447798175592361488899052911631/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-763527024363061368199714043802885/2596148429267413814265248164610048), (-1527054048726122736338842863227445/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-11848236287123804527571500307439027/5192296858534827628530496329220096), (-11848236287123804467130897705060813/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-11595713262673373134990465481765401/5192296858534827628530496329220096), (-5797856631336686536708675596848415/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-24667301760986875143781720244278291/2596148429267413814265248164610048), (-49334603521973749797475077538243779/5192296858534827628530496329220096)⟩)]
theorem bound66 (env : Environment) (input : Inputs env) :
    intervals66.Encloses (NodeReplayShape.term66 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound65 env input) (bound4 env input)) SharedQuadrature.check45

private def intervals67 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1102163938558258937515575769028873/1298074214633706907132624082305024), (4408655754233035750062677404588785/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(1556907301005752487759481929649045/5192296858534827628530496329220096), (389226825251438121986152621565749/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(121690596029208636982997294199955/1298074214633706907132624082305024), (486762384116835147132349848672239/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-105388140474789372700299240698313/1298074214633706907132624082305024), (-421552561899154644761418042168159/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-1499855963206899384641814830933439/5192296858534827628530496329220096), (-1499855963206843419844047523600625/5192296858534827628530496329220096)⟩)]
theorem bound67 (env : Environment) (input : Inputs env) :
    intervals67.Encloses (NodeReplayShape.term67 env).series 5 :=
  replayReciprocal_expression_sound (bound43 env input) (by decide) SharedQuadrature.check46

private def intervals68 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-2563272440866961234230905152824417/5192296858534827628530496329220096), (-2563272440866961234230339522274203/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-2201799420440025813863708461645331/5192296858534827628530496329220096), (-137612463777501613356524806599249/324518553658426726783156020576256)⟩), (ofCoordinates ![2,0,0], ⟨(-10800954380705053062188975221378263/5192296858534827628530496329220096), (-5400477190352526331205415520776275/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-13296389778367258849202300243762297/5192296858534827628530496329220096), (-3324097444591814236851506355319421/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-45480521319698192908686175753730135/5192296858534827628530496329220096), (-22740260659849078862368228244079005/2596148429267413814265248164610048)⟩)]
private theorem bound68 (env : Environment) (input : Inputs env) :
    intervals68.Encloses (NodeReplayShape.term68 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound66 env input) (bound67 env input)) SharedQuadrature.check47

private def intervals69 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4779744196340207697197082155838371/5192296858534827628530496329220096), (4779744196340207697197751632325757/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-2201799420440025814010568794389477/5192296858534827628530496329220096), (-1100899710220012906778768286421919/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(18168560110041736281674284841946107/5192296858534827628530496329220096), (2271070013755217245437021928211677/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(1617437802898266265887829957147751/5192296858534827628530496329220096), (808718901449136575111961991861029/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(70293420879724990434588771932242299/5192296858534827628530496329220096), (35146710439862577654861124476809377/2596148429267413814265248164610048)⟩)]
private theorem bound69 (env : Environment) (input : Inputs env) :
    intervals69.Encloses (NodeReplayShape.term69 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound64 env input) (bound68 env input)) SharedQuadrature.check48

private def intervals70 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1509447798175592361488899052911631/2596148429267413814265248164610048), (1509447798175592361489103975143041/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(1527054048726122736338842863227445/5192296858534827628530496329220096), (763527024363061368199714043802885/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(11848236287123804467130897705060813/5192296858534827628530496329220096), (11848236287123804527571500307439027/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(5797856631336686536708675596848415/2596148429267413814265248164610048), (11595713262673373134990465481765401/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(49334603521973749797475077538243779/5192296858534827628530496329220096), (24667301760986875143781720244278291/2596148429267413814265248164610048)⟩)]
private theorem bound70 (env : Environment) (input : Inputs env) :
    intervals70.Encloses (NodeReplayShape.term70 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound65 env input) (bound37 env input)) SharedQuadrature.check49

private def intervals71 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1509447798175592361488899052911631/2596148429267413814265248164610048), (1509447798175592361489103975143041/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(1527054048726122736338842863227445/5192296858534827628530496329220096), (763527024363061368199714043802885/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(11848236287123804467130897705060813/5192296858534827628530496329220096), (11848236287123804527571500307439027/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(5797856631336686536708675596848415/2596148429267413814265248164610048), (11595713262673373134990465481765401/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(49334603521973749797475077538243779/5192296858534827628530496329220096), (24667301760986875143781720244278291/2596148429267413814265248164610048)⟩)]
private theorem bound71 (env : Environment) (input : Inputs env) :
    intervals71.Encloses (NodeReplayShape.term71 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound32 env input) (bound4 env input)) SharedQuadrature.check50

private def intervals72 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-102461115705/1298074214633706907132624082305024), (102461115705/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-60585224378325/5192296858534827628530496329220096), (60585224378325/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-30220301301189107/2596148429267413814265248164610048), (30220301301189107/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-61573114288068571/5192296858534827628530496329220096), (61573114288068571/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-490088362950312803/5192296858534827628530496329220096), (490088362950312803/5192296858534827628530496329220096)⟩)]
theorem bound72 (env : Environment) (input : Inputs env) :
    intervals72.Encloses (NodeReplayShape.term72 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound70 env input) (bound71 env input)) SharedQuadrature.check51

private def intervals73 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(14605569627094240604801424062165493/5192296858534827628530496329220096), (912848101693390037800602559518679/324518553658426726783156020576256)⟩), (ofCoordinates ![1,0,0], ⟨(-126941019831603/324518553658426726783156020576256), (126941019831603/324518553658426726783156020576256)⟩), (ofCoordinates ![2,0,0], ⟨(-346036258301112574546856673375367/1298074214633706907132624082305024), (-1384145033204437147315119506180123/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-1772546659917985133/324518553658426726783156020576256), (12753959904886232905/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-6235929925707115613358079688015461/1298074214633706907132624082305024), (-12471859851413636805444238149690625/2596148429267413814265248164610048)⟩)]
theorem bound73 (env : Environment) (input : Inputs env) :
    intervals73.Encloses (NodeReplayShape.term73 env).series 5 :=
  replayReciprocal_expression_sound (bound47 env input) (by decide) SharedQuadrature.check52

private def intervals74 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-576431972313/2596148429267413814265248164610048), (576431972313/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-85211009418331/2596148429267413814265248164610048), (85211009418331/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-170015317103007033/5192296858534827628530496329220096), (170015317103007033/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-43304258747766321/1298074214633706907132624082305024), (43304258747766321/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-697349235679512825/2596148429267413814265248164610048), (697349235679512825/2596148429267413814265248164610048)⟩)]
private theorem bound74 (env : Environment) (input : Inputs env) :
    intervals74.Encloses (NodeReplayShape.term74 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound72 env input) (bound73 env input)) SharedQuadrature.check53

private def intervals75 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4779744196340207697195929291893745/5192296858534827628530496329220096), (4779744196340207697198904496270383/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-2201799420440025814180990813226139/5192296858534827628530496329220096), (-275224927555003226673389319250897/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(9084280055020868055829483869469537/2596148429267413814265248164610048), (18168560110041738133511492528700449/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1617437802898266092670794966082467/5192296858534827628530496329220096), (808718901449136661720479487393671/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(70293420879724989039890300573216649/5192296858534827628530496329220096), (17573355219931289176105180078161101/1298074214633706907132624082305024)⟩)]
private theorem bound75 (env : Environment) (input : Inputs env) :
    intervals75.Encloses (NodeReplayShape.term75 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound69 env input) (bound74 env input)) SharedQuadrature.check54

private def intervals76 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/2596148429267413814265248164610048), (917877079650896116428511394324995/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-73430166372073/5192296858534827628530496329220096), (73430166372073/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(14484757245373394671931630031662185/5192296858534827628530496329220096), (14484757245373395312953503233622983/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(466057111914547659846566568778439/324518553658426726783156020576256), (7456913790632765048814974702499871/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(57886971099711591671637473842986217/5192296858534827628530496329220096), (28943485549855828258614676360444191/2596148429267413814265248164610048)⟩)]
private theorem bound76 (env : Environment) (input : Inputs env) :
    intervals76.Encloses (NodeReplayShape.term76 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound63 env input)) SharedQuadrature.check55

private def intervals77 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2596148429267413814265216133601567/5192296858534827628530496329220096), (2596148429267413814265289563767941/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-25961484292675/1298074214633706907132624082305024), (25961484292675/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(20484540144089007710367326579061365/5192296858534827628530496329220096), (20484540144089008616909443134225693/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(2636417154039954746155599208202237/1298074214633706907132624082305024), (82388036063748613348668916156677/40564819207303340847894502572032)⟩), (ofCoordinates ![4,0,0], ⟨(1910501994641525745698251477567785/81129638414606681695789005144064), (61136063828528871503548142589747565/2596148429267413814265248164610048)⟩)]
private theorem bound77 (env : Environment) (input : Inputs env) :
    intervals77.Encloses (NodeReplayShape.term77 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound76 env input) (bound63 env input)) SharedQuadrature.check56

private def intervals78 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2596148429267413814265216133601567/2596148429267413814265248164610048), (2596148429267413814265289563767941/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-25961484292675/649037107316853453566312041152512), (25961484292675/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(20484540144089007710367326579061365/2596148429267413814265248164610048), (20484540144089008616909443134225693/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(2636417154039954746155599208202237/649037107316853453566312041152512), (82388036063748613348668916156677/20282409603651670423947251286016)⟩), (ofCoordinates ![4,0,0], ⟨(1910501994641525745698251477567785/40564819207303340847894502572032), (61136063828528871503548142589747565/1298074214633706907132624082305024)⟩)]
private theorem bound78 (env : Environment) (input : Inputs env) :
    intervals78.Encloses (NodeReplayShape.term78 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound77 env input) (bound77 env input)) SharedQuadrature.check57

private def intervals79 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-2563272440866961234230905152824417/5192296858534827628530496329220096), (-2563272440866961234230339522274203/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-2201799420440025813863708461645331/5192296858534827628530496329220096), (-137612463777501613356524806599249/324518553658426726783156020576256)⟩), (ofCoordinates ![2,0,0], ⟨(-10800954380705053062188975221378263/5192296858534827628530496329220096), (-5400477190352526331205415520776275/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-13296389778367258849202300243762297/5192296858534827628530496329220096), (-3324097444591814236851506355319421/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-45480521319698192908686175753730135/5192296858534827628530496329220096), (-22740260659849078862368228244079005/2596148429267413814265248164610048)⟩)]
private theorem bound79 (env : Environment) (input : Inputs env) :
    intervals79.Encloses (NodeReplayShape.term79 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound68 env input)) SharedQuadrature.check58

private def intervals80 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(632703193318776052573007880689833/2596148429267413814265248164610048), (632703193318776052573287114570441/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(1086958609743925024378726934360905/2596148429267413814265248164610048), (1086958609743925024457613858073249/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(11597853459998041024770949517461957/5192296858534827628530496329220096), (5798926729999020709812010414844327/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(2786040848301844572063530965729281/649037107316853453566312041152512), (1393020424150922424621238987892485/324518553658426726783156020576256)⟩), (ofCoordinates ![4,0,0], ⟨(19662325126346059906048254307126967/1298074214633706907132624082305024), (39324650252692138819783239992328919/2596148429267413814265248164610048)⟩)]
private theorem bound80 (env : Environment) (input : Inputs env) :
    intervals80.Encloses (NodeReplayShape.term80 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound79 env input) (bound68 env input)) SharedQuadrature.check59

private def intervals81 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(403606452823273733354778001786425/324518553658426726783156020576256), (1614425811293094933419288339169191/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(1086958609743925024274880997190205/2596148429267413814265248164610048), (1086958609743925024561459795243949/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(52566933748176056445505602675584687/5192296858534827628530496329220096), (6570866718522007331680363387267505/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(2711229001170899659109565086965759/324518553658426726783156020576256), (2711229001170900238199941646399317/324518553658426726783156020576256)⟩), (ofCoordinates ![4,0,0], ⟨(80798388954874883768392301589296087/1298074214633706907132624082305024), (161596777909749881826879525171824049/2596148429267413814265248164610048)⟩)]
private theorem bound81 (env : Environment) (input : Inputs env) :
    intervals81.Encloses (NodeReplayShape.term81 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound78 env input) (bound80 env input)) SharedQuadrature.check60

private def intervals82 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-576431972313/2596148429267413814265248164610048), (576431972313/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-85211009418331/2596148429267413814265248164610048), (85211009418331/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-170015317103007033/5192296858534827628530496329220096), (170015317103007033/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-43304258747766321/1298074214633706907132624082305024), (43304258747766321/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-697349235679512825/2596148429267413814265248164610048), (697349235679512825/2596148429267413814265248164610048)⟩)]
private theorem bound82 (env : Environment) (input : Inputs env) :
    intervals82.Encloses (NodeReplayShape.term82 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound74 env input)) SharedQuadrature.check61

private def intervals83 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1/5192296858534827628530496329220096), (1/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-1/2596148429267413814265248164610048), (1/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-3/5192296858534827628530496329220096), (3/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-1/1298074214633706907132624082305024), (1/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-5/2596148429267413814265248164610048), (5/2596148429267413814265248164610048)⟩)]
private theorem bound83 (env : Environment) (input : Inputs env) :
    intervals83.Encloses (NodeReplayShape.term83 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound82 env input) (bound74 env input)) SharedQuadrature.check62

private def intervals84 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(6457703245172379733676448028582799/5192296858534827628530496329220096), (6457703245172379733677153356676765/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(271739652435981256068720249297551/649037107316853453566312041152512), (543479304871962512280729897621975/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(13141733437044014111376400668896171/1298074214633706907132624082305024), (52566933748176058653442907098140043/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(10844916004683598636438260347863035/1298074214633706907132624082305024), (10844916004683600952799766585597269/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(161596777909749767536784603178592169/2596148429267413814265248164610048), (80798388954874940913439762585912027/1298074214633706907132624082305024)⟩)]
private theorem bound84 (env : Environment) (input : Inputs env) :
    intervals84.Encloses (NodeReplayShape.term84 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound81 env input) (bound83 env input)) SharedQuadrature.check63

private def intervals85 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(7245124943075824140637506253305329/2596148429267413814265248164610048), (3622562471537912070321050510644235/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-1492057848064666936382420549467507/1298074214633706907132624082305024), (-5968231392258667743037966848207829/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(55609631575747745344370750121586543/5192296858534827628530496329220096), (27804815787873875873064980670422663/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(3501721993885420242744808331020541/2596148429267413814265248164610048), (7003443987770864595528640782360113/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(108296956709112975484313774899368861/2596148429267413814265248164610048), (216593913418226489743815659671458189/5192296858534827628530496329220096)⟩)]
private theorem bound85 (env : Environment) (input : Inputs env) :
    intervals85.Encloses (NodeReplayShape.term85 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound53 env input) (bound75 env input)) SharedQuadrature.check64

private def intervals86 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-13417029017579649758263205266439817/5192296858534827628530496329220096), (-6708514508789824879126633125587367/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(9022339489710913215615750346560617/5192296858534827628530496329220096), (2255584872427728304607110150295917/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-50025597685589282704760629971471487/5192296858534827628530496329220096), (-6253199710698659414366417033347315/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(1526207874838096003582954377040023/1298074214633706907132624082305024), (3052415749676206347508775963803845/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-187633968460482859150072687236897379/5192296858534827628530496329220096), (-187633968460482227126792064007823823/5192296858534827628530496329220096)⟩)]
private theorem bound86 (env : Environment) (input : Inputs env) :
    intervals86.Encloses (NodeReplayShape.term86 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound57 env input) (bound85 env input)) SharedQuadrature.check65

private def intervals87 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(12401241749977722729770272524107745/5192296858534827628530496329220096), (12401241749977722729778302250004475/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(4379471861358013750876589450384017/5192296858534827628530496329220096), (4379471861358013755845877236240549/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(98044219297456189901307061101785739/5192296858534827628530496329220096), (98044219297456207088158936054969415/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(83329154157037398835785687280253723/5192296858534827628530496329220096), (83329154157037485934301461978256851/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(288929976838028048273541288173238053/2596148429267413814265248164610048), (577859953676058127603954956314799947/5192296858534827628530496329220096)⟩)]
theorem bound87 (env : Environment) (input : Inputs env) :
    intervals87.Encloses (NodeReplayShape.term87 env).series 5 :=
  replayReciprocal_expression_sound (bound48 env input) (by decide) SharedQuadrature.check66

private def intervals88 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-2002820535722689047756942875307405/324518553658426726783156020576256), (-8011282142890756191016649679677807/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(2558054439310005604559459017546195/1298074214633706907132624082305024), (1279027219655002804727343434644387/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(-182609800214921922635486082560035267/2596148429267413814265248164610048), (-182609800214921891599310039033876873/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-72572825522472679494158087178350345/5192296858534827628530496329220096), (-72572825522472349729917674149379941/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-342002276906867434881057843833517457/649037107316853453566312041152512), (-2736018215254932240509008400935373681/5192296858534827628530496329220096)⟩)]
private theorem bound88 (env : Environment) (input : Inputs env) :
    intervals88.Encloses (NodeReplayShape.term88 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound86 env input) (bound87 env input)) SharedQuadrature.check67

private def intervals89 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1073220868571998523020996776137123/2596148429267413814265248164610048), (268305217142999630755436563858981/649037107316853453566312041152512)⟩), (ofCoordinates ![1,0,0], ⟨(763527024363061368144445874588197/649037107316853453566312041152512), (381763512181530684112344800414205/324518553658426726783156020576256)⟩), (ofCoordinates ![2,0,0], ⟨(5584033890158469041369331369373839/2596148429267413814265248164610048), (5584033890158470029439413854808023/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(13108275487123248609860458290520205/2596148429267413814265248164610048), (3277068871780813295126792147412193/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(14479972478871815296871486217280405/1298074214633706907132624082305024), (28959944957743723841835485790913899/2596148429267413814265248164610048)⟩)]
private theorem bound89 (env : Environment) (input : Inputs env) :
    intervals89.Encloses (NodeReplayShape.term89 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound42 env input) (bound57 env input)) SharedQuadrature.check68

private def intervals90 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1975896740001002718081393235892925/5192296858534827628530496329220096), (123493546250062669880250188361051/324518553658426726783156020576256)⟩), (ofCoordinates ![1,0,0], ⟨(73635754926406299156822494207283/81129638414606681695789005144064), (4712688315290003146959899362591727/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(15201210206944209645155913543399831/5192296858534827628530496329220096), (15201210206944212301313020837723273/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(41439809235294684060239769022580831/5192296858534827628530496329220096), (41439809235294698684799864864265451/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(112240649908473670839845226061059041/5192296858534827628530496329220096), (112240649908473935479286975325452449/5192296858534827628530496329220096)⟩)]
private theorem bound90 (env : Environment) (input : Inputs env) :
    intervals90.Encloses (NodeReplayShape.term90 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound89 env input) (bound75 env input)) SharedQuadrature.check69

private def intervals91 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(767292300934539396624125123940269/2596148429267413814265248164610048), (1534584601869078793251813189790069/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-1161260599432938045255360082852559/5192296858534827628530496329220096), (-290315149858234511047679203522205/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(13252120865512261112188878148955397/5192296858534827628530496329220096), (13252120865512263908986050414343223/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-533715963319903644527234513068327/5192296858534827628530496329220096), (-533715963319888805109276279591547/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(70209357258827811935365238096127825/5192296858534827628530496329220096), (70209357258828078339258000833036553/5192296858534827628530496329220096)⟩)]
private theorem bound91 (env : Environment) (input : Inputs env) :
    intervals91.Encloses (NodeReplayShape.term91 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound61 env input) (bound90 env input)) SharedQuadrature.check70

private def intervals92 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4779744196340207697195929291893745/5192296858534827628530496329220096), (4779744196340207697198904496270383/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-2201799420440025814180990813226139/5192296858534827628530496329220096), (-275224927555003226673389319250897/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(9084280055020868055829483869469537/2596148429267413814265248164610048), (18168560110041738133511492528700449/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1617437802898266092670794966082467/5192296858534827628530496329220096), (808718901449136661720479487393671/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(70293420879724989039890300573216649/5192296858534827628530496329220096), (17573355219931289176105180078161101/1298074214633706907132624082305024)⟩)]
private theorem bound92 (env : Environment) (input : Inputs env) :
    intervals92.Encloses (NodeReplayShape.term92 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound75 env input)) SharedQuadrature.check71

private def intervals93 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4399970803844719619015586195989413/5192296858534827628530496329220096), (2199985401922359809510531908243737/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-2026855992267579951651957965906231/2596148429267413814265248164610048), (-63339249758361873466246790925659/81129638414606681695789005144064)⟩), (ofCoordinates ![2,0,0], ⟨(34383638885756693479064236256519079/5192296858534827628530496329220096), (8595909721439174300542952800340477/1298074214633706907132624082305024)⟩), (ofCoordinates ![3,0,0], ⟨(-3107737004301615308728576767994831/1298074214633706907132624082305024), (-3107737004301611550529179869081467/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(95809542224483534570155942952202041/2596148429267413814265248164610048), (191619084448967398108372589718228959/5192296858534827628530496329220096)⟩)]
private theorem bound93 (env : Environment) (input : Inputs env) :
    intervals93.Encloses (NodeReplayShape.term93 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound92 env input) (bound75 env input)) SharedQuadrature.check72

private def intervals94 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2714418512254274838173008556143053/1298074214633706907132624082305024), (10857674049017099352698217173164239/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-939897382523654927377076968716027/2596148429267413814265248164610048), (-469948691261827463179218757188569/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(86950572633932749924569838932103763/5192296858534827628530496329220096), (86950572633932755855614718299501951/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1934294750095495831927420894967051/324518553658426726783156020576256), (3868589500190994701135293358257901/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(128703160067116651053470273065397105/1298074214633706907132624082305024), (514812640268467161762131640061877067/5192296858534827628530496329220096)⟩)]
private theorem bound94 (env : Environment) (input : Inputs env) :
    intervals94.Encloses (NodeReplayShape.term94 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound93 env input) (bound84 env input)) SharedQuadrature.check73

private def intervals95 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1028627289517839949780847661146101/162259276829213363391578010288128), (16458036632285439196503127672966197/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-2046680234933768613597744517824931/2596148429267413814265248164610048), (-4093360469867537220826385168286277/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(132632141228345825935072967154281337/2596148429267413814265248164610048), (132632141228345835234629239149162493/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(105907219335794500358459866862208187/5192296858534827628530496329220096), (52953609667897289507503892088648991/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(98795020924199799222199698149854509/324518553658426726783156020576256), (1580720334787198549916406817141068497/5192296858534827628530496329220096)⟩)]
private theorem bound95 (env : Environment) (input : Inputs env) :
    intervals95.Encloses (NodeReplayShape.term95 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound53 env input) (bound94 env input)) SharedQuadrature.check74

private def intervals96 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(17225328933219978593117687702277885/2596148429267413814265248164610048), (34450657866439957186258068535722463/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-5254621069300475272450849118502421/5192296858534827628530496329220096), (-5254621069300475265017101982375097/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(278516403322203912982334812457518071/5192296858534827628530496329220096), (278516403322203934378244528712668209/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(26343375843118649178483158087284965/1298074214633706907132624082305024), (105373503372474690209898507897706435/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1650929692046024599490560408493799969/5192296858534827628530496329220096), (825464846023013314127832408987052525/2596148429267413814265248164610048)⟩)]
private theorem bound96 (env : Environment) (input : Inputs env) :
    intervals96.Encloses (NodeReplayShape.term96 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound91 env input) (bound95 env input)) SharedQuadrature.check75

private def intervals97 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(82281685405801413759266029551165895/5192296858534827628530496329220096), (80353208404102943124388189964257/5070602400912917605986812821504)⟩), (ofCoordinates ![1,0,0], ⟨(8253751940775069432873201178477733/2596148429267413814265248164610048), (16507503881550138916499376035038271/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(655646703580233383054269201151052217/2596148429267413814265248164610048), (1311293407160466931256517208458621569/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(117531704498363714924328930489658845/649037107316853453566312041152512), (940253635986910556441537900756359507/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(6520406682822979193793992509820333865/2596148429267413814265248164610048), (13040813365645978202194557840852489485/5192296858534827628530496329220096)⟩)]
private theorem bound97 (env : Environment) (input : Inputs env) :
    intervals97.Encloses (NodeReplayShape.term97 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound96 env input) (bound87 env input)) SharedQuadrature.check76

private def intervals98 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/1298074214633706907132624082305024), (917877079650896116428511394324995/649037107316853453566312041152512)⟩)]
private theorem bound98 (env : Environment) (input : Inputs env) :
    intervals98.Encloses (NodeReplayShape.term98 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound4 env input) (bound37 env input)) SharedQuadrature.check77

private def intervals99 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1/2), (1/2)⟩)]
theorem bound99 (env : Environment) (input : Inputs env) :
    intervals99.Encloses (NodeReplayShape.term99 env).series 5 :=
  replayReciprocal_expression_sound (bound42 env input) (by decide) SharedQuadrature.check78

private def intervals100 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/2596148429267413814265248164610048), (917877079650896116428511394324995/1298074214633706907132624082305024)⟩)]
theorem bound100 (env : Environment) (input : Inputs env) :
    intervals100.Encloses (NodeReplayShape.term100 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound98 env input) (bound99 env input)) SharedQuadrature.check79

private def intervals101 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(656607498251752608176141963131535/1298074214633706907132624082305024), (1313214996503505216404206894848419/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-166066547621117088973960510814907/649037107316853453566312041152512), (-332133095242234173724064432902807/1298074214633706907132624082305024)⟩), (ofCoordinates ![3,0,0], ⟨(-2649868829446042748877709169366619/1298074214633706907132624082305024), (-10599475317784170331936204557135641/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(243699742646609272463145264567045/2596148429267413814265248164610048), (487399485293224683705325594593031/5192296858534827628530496329220096)⟩)]
private theorem bound101 (env : Environment) (input : Inputs env) :
    intervals101.Encloses (NodeReplayShape.term101 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound35 env input)) SharedQuadrature.check80

private def intervals102 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![2,0,0], ⟨(332133095242234176188681095402185/1298074214633706907132624082305024), (1328532380968936704859781581329023/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-672014213964347182509595105414803/2596148429267413814265248164610048), (-168003553491086793484194216498491/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(-10383181653728072621200829941650971/5192296858534827628530496329220096), (-10383181653728071940816330374137955/5192296858534827628530496329220096)⟩)]
private theorem bound102 (env : Environment) (input : Inputs env) :
    intervals102.Encloses (NodeReplayShape.term102 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound101 env input) (bound35 env input)) SharedQuadrature.check81

private def intervals103 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![2,0,0], ⟨(332133095242234176188681095402185/2596148429267413814265248164610048), (10379159226319818006717043604133/81129638414606681695789005144064)⟩), (ofCoordinates ![3,0,0], ⟨(-672014213964347182509595105414803/5192296858534827628530496329220096), (-168003553491086793484194216498491/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-2595795413432018155300207485412743/2596148429267413814265248164610048), (-5191590826864035970408165187068977/5192296858534827628530496329220096)⟩)]
theorem bound103 (env : Environment) (input : Inputs env) :
    intervals103.Encloses (NodeReplayShape.term103 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound102 env input) (bound99 env input)) SharedQuadrature.check82

private def intervals104 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![2,0,0], ⟨(2631636017753440965322992035631701/1298074214633706907132624082305024), (10526544071013763862138132213478905/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-266795978203332373748289689200009/162259276829213363391578010288128), (-8537471302506635817418989261979599/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(20837683570294790954223827701536075/1298074214633706907132624082305024), (20837683570294797595738898650351451/1298074214633706907132624082305024)⟩)]
private theorem bound104 (env : Environment) (input : Inputs env) :
    intervals104.Encloses (NodeReplayShape.term104 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound103 env input) (bound97 env input)) SharedQuadrature.check83

private def intervals105 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(1857166458366993670710717407455977/5192296858534827628530496329220096), (1857166458366993670784173838127981/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-234853563902261231505966136599099/1298074214633706907132624082305024), (-469707127804522457038490357239603/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-7494960874224623085869783120359003/5192296858534827628530496329220096), (-1873740218556155654162888732487819/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(344643481197667773808026721558609/5192296858534827628530496329220096), (172321740598836057290157748075145/2596148429267413814265248164610048)⟩)]
private theorem bound105 (env : Environment) (input : Inputs env) :
    intervals105.Encloses (NodeReplayShape.term105 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound35 env input) (bound100 env input)) SharedQuadrature.check84

private def intervals106 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(-11461813443763343295225028990047035/5192296858534827628530496329220096), (-2865453360940835823688942062756129/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(2364395928927170464084948484863453/1298074214633706907132624082305024), (9457583715708681937228438395016133/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-86225597347128928014472069978480683/5192296858534827628530496329220096), (-43112798673564451442214123062849933/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(23222567698683617133445971210268393/5192296858534827628530496329220096), (5805641924670943724279980770155399/1298074214633706907132624082305024)⟩)]
private theorem bound106 (env : Environment) (input : Inputs env) :
    intervals106.Encloses (NodeReplayShape.term106 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound105 env input) (bound88 env input)) SharedQuadrature.check85

private def intervals107 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(2865453360940835823688942062756129/1298074214633706907132624082305024), (11461813443763343295225028990047035/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(1068960355305081924063529747510671/5192296858534827628530496329220096), (1068960355305082005798338274025093/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(38844063022311133462241488035649789/2596148429267413814265248164610048), (19422031511155573049263270179125271/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(3758010411405961807485961732845169/324518553658426726783156020576256), (60128166582495573249509623391137411/5192296858534827628530496329220096)⟩)]
private theorem bound107 (env : Environment) (input : Inputs env) :
    intervals107.Encloses (NodeReplayShape.term107 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound104 env input) (bound106 env input)) SharedQuadrature.check86

private def intervals108 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1835754159301792232856996827165697/2596148429267413814265248164610048), (917877079650896116428511394324995/1298074214633706907132624082305024)⟩)]
private theorem bound108 (env : Environment) (input : Inputs env) :
    intervals108.Encloses (NodeReplayShape.term108 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound100 env input)) SharedQuadrature.check87

private def intervals109 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2596148429267413814265216133601567/5192296858534827628530496329220096), (2596148429267413814265289563767941/5192296858534827628530496329220096)⟩)]
theorem bound109 (env : Environment) (input : Inputs env) :
    intervals109.Encloses (NodeReplayShape.term109 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound108 env input) (bound100 env input)) SharedQuadrature.check88

private def intervals110 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(2349721612630254008034029583331257/324518553658426726783156020576256), (18797772901042032064284628538952253/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(7555217320907846368904616296573187/2596148429267413814265248164610048), (3777608660453923188273661592679425/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(150048744703389501546879827038367553/2596148429267413814265248164610048), (300097489406779055904294069656765167/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(66850495886799755352160742314757307/1298074214633706907132624082305024), (267401983547199292827361109658984027/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(1781304904670574362979214175392635589/5192296858534827628530496329220096), (1781304904670580614063705883007771017/5192296858534827628530496329220096)⟩)]
theorem bound110 (env : Environment) (input : Inputs env) :
    intervals110.Encloses (NodeReplayShape.term110 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound53 env input) (bound87 env input)) SharedQuadrature.check89

private def intervals111 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4699443225260508016068001185422263/1298074214633706907132624082305024), (18797772901042032064284928295298845/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(1888804330226961592226130770272517/1298074214633706907132624082305024), (922267739368633590887139119103/633825300114114700748351602688)⟩), (ofCoordinates ![2,0,0], ⟨(150048744703389501546877975752609013/5192296858534827628530496329220096), (18756093087923690994018678445252461/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(133700991773599510704319835040626267/5192296858534827628530496329220096), (66850495886799823206841343437860573/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(445326226167643590744798049459638433/2596148429267413814265248164610048), (890652452335290307031867144182394311/5192296858534827628530496329220096)⟩)]
private theorem bound111 (env : Environment) (input : Inputs env) :
    intervals111.Encloses (NodeReplayShape.term111 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound109 env input) (bound110 env input)) SharedQuadrature.check90

private def intervals112 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(4699443225260508016068001185422263/1298074214633706907132624082305024), (18797772901042032064284928295298845/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(2377128845583898707957536416514323/649037107316853453566312041152512), (19017030764671189671772472653738811/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(37779426264673645867735376375029921/1298074214633706907132624082305024), (151117705058694609957947765836044781/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(211389117818221777628802811111925845/5192296858534827628530496329220096), (105694558909110969305367883796111115/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(475390309458891285204685743322399785/2596148429267413814265248164610048), (475390309458892940140688383786765861/2596148429267413814265248164610048)⟩)]
theorem bound112 (env : Environment) (input : Inputs env) :
    intervals112.Encloses (NodeReplayShape.term112 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound107 env input) (bound111 env input)) SharedQuadrature.check91

private def intervals113 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-6037791192702369445956415900572163/5192296858534827628530496329220096), (-6037791192702369445955596211646525/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-3054108097452245472798856175211539/5192296858534827628530496329220096), (-1527054048726122736338842863227445/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-11848236287123804527571500307439027/2596148429267413814265248164610048), (-23696472574247608934261795410121627/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-23191426525346746269980930963530801/5192296858534827628530496329220096), (-23191426525346746146834702387393661/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-24667301760986875143781720244278291/1298074214633706907132624082305024), (-98669207043947499594950155076487559/5192296858534827628530496329220096)⟩)]
theorem bound113 (env : Environment) (input : Inputs env) :
    intervals113.Encloses (NodeReplayShape.term113 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound55 env input) (bound4 env input)) SharedQuadrature.check92

private def intervals114 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-268305217142999630755436563858981/1298074214633706907132624082305024), (-1073220868571998523020996776137123/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-381763512181530684112344800414205/649037107316853453566312041152512), (-763527024363061368144445874588197/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-5584033890158470029439413854808023/5192296858534827628530496329220096), (-5584033890158469041369331369373839/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-3277068871780813295126792147412193/1298074214633706907132624082305024), (-13108275487123248609860458290520205/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-28959944957743723841835485790913899/5192296858534827628530496329220096), (-14479972478871815296871486217280405/2596148429267413814265248164610048)⟩)]
private theorem bound114 (env : Environment) (input : Inputs env) :
    intervals114.Encloses (NodeReplayShape.term114 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound113 env input) (bound49 env input)) SharedQuadrature.check93

private def intervals115 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1509447798175592361488899052911631/2596148429267413814265248164610048), (1509447798175592361489103975143041/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(1527054048726122736338842863227445/5192296858534827628530496329220096), (763527024363061368199714043802885/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(11848236287123804467130897705060813/5192296858534827628530496329220096), (11848236287123804527571500307439027/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(5797856631336686536708675596848415/2596148429267413814265248164610048), (11595713262673373134990465481765401/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(49334603521973749797475077538243779/5192296858534827628530496329220096), (24667301760986875143781720244278291/2596148429267413814265248164610048)⟩)]
private theorem bound115 (env : Environment) (input : Inputs env) :
    intervals115.Encloses (NodeReplayShape.term115 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound71 env input)) SharedQuadrature.check94

private def intervals116 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1755240670935040755666126630828677/5192296858534827628530496329220096), (1755240670935040755666603212841497/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(110982116120533284428266852491849/324518553658426726783156020576256), (887856928964266275461480703794323/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(14226665536228236706750949493339335/5192296858534827628530496329220096), (14226665536228236777070981978871527/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(10226523317993698760068157587799281/2596148429267413814265248164610048), (10226523317993698813782623185747321/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(91225003583650873707326106710790137/5192296858534827628530496329220096), (91225003583650874589551613447047797/5192296858534827628530496329220096)⟩)]
private theorem bound116 (env : Environment) (input : Inputs env) :
    intervals116.Encloses (NodeReplayShape.term116 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound115 env input) (bound71 env input)) SharedQuadrature.check95

private def intervals117 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(1755240670935040755666126630828677/2596148429267413814265248164610048), (1755240670935040755666603212841497/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(110982116120533284428266852491849/162259276829213363391578010288128), (887856928964266275461480703794323/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(14226665536228236706750949493339335/2596148429267413814265248164610048), (14226665536228236777070981978871527/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(10226523317993698760068157587799281/1298074214633706907132624082305024), (10226523317993698813782623185747321/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(91225003583650873707326106710790137/2596148429267413814265248164610048), (91225003583650874589551613447047797/2596148429267413814265248164610048)⟩)]
theorem bound117 (env : Environment) (input : Inputs env) :
    intervals117.Encloses (NodeReplayShape.term117 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound42 env input) (bound116 env input)) SharedQuadrature.check40

private def intervals118 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1509447798175592361489103975143041/1298074214633706907132624082305024), (-1509447798175592361488899052911631/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(-763527024363061368199714043802885/1298074214633706907132624082305024), (-1527054048726122736338842863227445/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-11848236287123804527571500307439027/2596148429267413814265248164610048), (-11848236287123804467130897705060813/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-11595713262673373134990465481765401/2596148429267413814265248164610048), (-5797856631336686536708675596848415/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-24667301760986875143781720244278291/1298074214633706907132624082305024), (-49334603521973749797475077538243779/2596148429267413814265248164610048)⟩)]
theorem bound118 (env : Environment) (input : Inputs env) :
    intervals118.Encloses (NodeReplayShape.term118 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound66 env input) (bound71 env input)) SharedQuadrature.check96

private def intervals119 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-16983886334217638962496184054808129/5192296858534827628530496329220096), (-8491943167108819481242161714458509/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-2147748370390670414193174900822751/1298074214633706907132624082305024), (-8590993481562681651703450424575489/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-8130874221242598836645131672649591/649037107316853453566312041152512), (-65046993769940775058392079137293051/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-64421714595113355818525670442760151/5192296858534827628530496329220096), (-64421714595113285077735648856579789/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-242227222719384414985450031278967709/5192296858534827628530496329220096), (-121113611359691469022674218216819423/2596148429267413814265248164610048)⟩)]
private theorem bound119 (env : Environment) (input : Inputs env) :
    intervals119.Encloses (NodeReplayShape.term119 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound118 env input) (bound73 env input)) SharedQuadrature.check97

private def intervals120 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-6102071068938715632649550949484879/2596148429267413814265248164610048), (-12204142137877431265286571796591261/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-10792792902002707470783268397680481/5192296858534827628530496329220096), (-10792792902002707465260986997419327/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-46878433659899054411486768539250621/5192296858534827628530496329220096), (-46878433659899037094895903711599635/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-3925267299513443097039865030350775/324518553658426726783156020576256), (-62804276792215011927511724872857731/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-85966900919829712275430629673362705/2596148429267413814265248164610048), (-42983450459914445683906546870005023/1298074214633706907132624082305024)⟩)]
private theorem bound120 (env : Environment) (input : Inputs env) :
    intervals120.Encloses (NodeReplayShape.term120 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound69 env input) (bound119 env input)) SharedQuadrature.check98

private def intervals121 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-16983886334217638962496184054808129/5192296858534827628530496329220096), (-8491943167108819481242161714458509/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-2147748370390670414193174900822751/1298074214633706907132624082305024), (-8590993481562681651703450424575489/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-8130874221242598836645131672649591/649037107316853453566312041152512), (-65046993769940775058392079137293051/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-64421714595113355818525670442760151/5192296858534827628530496329220096), (-64421714595113285077735648856579789/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-242227222719384414985450031278967709/5192296858534827628530496329220096), (-121113611359691469022674218216819423/2596148429267413814265248164610048)⟩)]
private theorem bound121 (env : Environment) (input : Inputs env) :
    intervals121.Encloses (NodeReplayShape.term121 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound119 env input)) SharedQuadrature.check99

private def intervals122 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(27776955254347757493380707260395437/2596148429267413814265248164610048), (13888477627173878746709751550566639/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(28100946606900664642923790077880867/2596148429267413814265248164610048), (28100946606900664659524814395117533/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(439748868054326623671444782291814045/5192296858534827628530496329220096), (54968608506790840746309080801555743/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(159173235144923469932207542462489723/1298074214633706907132624082305024), (318346470289847197188346124852279221/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(2612701866604875238243936013051762501/5192296858534827628530496329220096), (653175466651221381567300701032609691/1298074214633706907132624082305024)⟩)]
private theorem bound122 (env : Environment) (input : Inputs env) :
    intervals122.Encloses (NodeReplayShape.term122 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound121 env input) (bound119 env input)) SharedQuadrature.check100

private def intervals123 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(31005806876933947360218931274686837/2596148429267413814265248164610048), (7751451719233486840064519944867915/649037107316853453566312041152512)⟩), (ofCoordinates ![1,0,0], ⟨(912122038020143427099958471095971/81129638414606681695789005144064), (14593952608322294842043137095180741/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(123078950450625670029237596241849683/1298074214633706907132624082305024), (3846217201582053004874340261801453/40564819207303340847894502572032)⟩), (ofCoordinates ![3,0,0], ⟨(170018151149607068568645802810352759/1298074214633706907132624082305024), (340036302299214399093945658023473757/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(2935895422424374773317505219408946849/5192296858534827628530496329220096), (1467947711212192644961480927237043431/2596148429267413814265248164610048)⟩)]
private theorem bound123 (env : Environment) (input : Inputs env) :
    intervals123.Encloses (NodeReplayShape.term123 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound81 env input) (bound122 env input)) SharedQuadrature.check101

private def intervals124 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-36998019550787267867721049737754761/5192296858534827628530496329220096), (-36998019550787267867682629680019605/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-34523885196061026456199522885890843/5192296858534827628530496329220096), (-34523885196061026439240246750647813/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-145896533410692045081272169664085791/5192296858534827628530496329220096), (-72948266705345995944225286684813971/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-99384629479663194938981082301343911/2596148429267413814265248164610048), (-49692314739831536716982606733349181/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(-134563574239733972262228381616155207/1298074214633706907132624082305024), (-67281787119866352629145445377733187/649037107316853453566312041152512)⟩)]
private theorem bound124 (env : Environment) (input : Inputs env) :
    intervals124.Encloses (NodeReplayShape.term124 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound53 env input) (bound120 env input)) SharedQuadrature.check102

private def intervals125 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(35924798682215269344660883424583681/5192296858534827628530496329220096), (17962399341107634672350026480808819/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(31469777098608780966341488347334173/5192296858534827628530496329220096), (31469777098608780983621739387538055/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(140312499520533521859011159514819919/5192296858534827628530496329220096), (8769531220033348502493927393419497/324518553658426726783156020576256)⟩), (ofCoordinates ![3,0,0], ⟨(11603811467012680855463953646484247/324518553658426726783156020576256), (185660983472203141268101706312167617/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(509294352001187097191328077230951597/5192296858534827628530496329220096), (254647176000596129227585277015030009/2596148429267413814265248164610048)⟩)]
private theorem bound125 (env : Environment) (input : Inputs env) :
    intervals125.Encloses (NodeReplayShape.term125 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound114 env input) (bound124 env input)) SharedQuadrature.check103

private def intervals126 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(85802511954824582998746761472070471/5192296858534827628530496329220096), (2681328498588268218715495946185685/162259276829213363391578010288128)⟩), (ofCoordinates ![1,0,0], ⟨(13182893175477907207116084410000605/649037107316853453566312041152512), (105463145403823257732664227432375579/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(1040019324342757647544937466450848199/5192296858534827628530496329220096), (1040019324342757895909311159115034197/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1732553904884359217190862589789035871/5192296858534827628530496329220096), (866276952442180280730615943983938319/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(8525641449756131994594172270636683965/5192296858534827628530496329220096), (8525641449756160599021092210563543761/5192296858534827628530496329220096)⟩)]
private theorem bound126 (env : Environment) (input : Inputs env) :
    intervals126.Encloses (NodeReplayShape.term126 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound125 env input) (bound87 env input)) SharedQuadrature.check104

private def intervals127 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-268305217142999630755436563858981/649037107316853453566312041152512), (-1073220868571998523020996776137123/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-381763512181530684112344800414205/324518553658426726783156020576256), (-763527024363061368144445874588197/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(-5584033890158470029439413854808023/2596148429267413814265248164610048), (-5584033890158469041369331369373839/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-3277068871780813295126792147412193/649037107316853453566312041152512), (-13108275487123248609860458290520205/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-28959944957743723841835485790913899/2596148429267413814265248164610048), (-14479972478871815296871486217280405/1298074214633706907132624082305024)⟩)]
private theorem bound127 (env : Environment) (input : Inputs env) :
    intervals127.Encloses (NodeReplayShape.term127 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound42 env input) (bound114 env input)) SharedQuadrature.check105

private def intervals128 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(630633242967395038072301256862979/649037107316853453566312041152512), (5045065943739160304587113070107123/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(2352322162495775388793681281615647/649037107316853453566312041152512), (4704644324991550778539754975989491/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(58325483657669871930651502868857045/5192296858534827628530496329220096), (7290685457208735467725710753392977/649037107316853453566312041152512)⟩), (ofCoordinates ![3,0,0], ⟨(165944765726924612308772308185528153/5192296858534827628530496329220096), (10371547857932793148800630857150395/324518553658426726783156020576256)⟩), (ofCoordinates ![4,0,0], ⟨(436419940847313700306975310859490825/5192296858534827628530496329220096), (436419940847314982805897864334491917/5192296858534827628530496329220096)⟩)]
private theorem bound128 (env : Environment) (input : Inputs env) :
    intervals128.Encloses (NodeReplayShape.term128 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound127 env input) (bound120 env input)) SharedQuadrature.check106

private def intervals129 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1534584601869078793254859808449769/5192296858534827628530496329220096), (-767292300934539396622601814610419/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(-3816787396027284503113620156054699/1298074214633706907132624082305024), (-3816787396027284502125881859436971/1298074214633706907132624082305024)⟩), (ofCoordinates ![2,0,0], ⟨(-14936076292606705164151893520232573/2596148429267413814265248164610048), (-29872152585213398376509538911113991/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-31259668113737473835134365840802299/1298074214633706907132624082305024), (-125038672454949817053641815442538869/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-253969933680013235391245650912911643/5192296858534827628530496329220096), (-253969933680011951127872083965395231/5192296858534827628530496329220096)⟩)]
private theorem bound129 (env : Environment) (input : Inputs env) :
    intervals129.Encloses (NodeReplayShape.term129 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound117 env input) (bound128 env input)) SharedQuadrature.check107

private def intervals130 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-6102071068938715632649550949484879/2596148429267413814265248164610048), (-12204142137877431265286571796591261/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(-10792792902002707470783268397680481/5192296858534827628530496329220096), (-10792792902002707465260986997419327/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-46878433659899054411486768539250621/5192296858534827628530496329220096), (-46878433659899037094895903711599635/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-3925267299513443097039865030350775/324518553658426726783156020576256), (-62804276792215011927511724872857731/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-85966900919829712275430629673362705/2596148429267413814265248164610048), (-42983450459914445683906546870005023/1298074214633706907132624082305024)⟩)]
private theorem bound130 (env : Environment) (input : Inputs env) :
    intervals130.Encloses (NodeReplayShape.term130 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound120 env input)) SharedQuadrature.check108

private def intervals131 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(28685009617024093281519490805918893/5192296858534827628530496329220096), (7171252404256023320394598280023829/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(25367728816237941985724377934008309/2596148429267413814265248164610048), (25367728816237941998730171665380533/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(242803242600847703623493829192494235/5192296858534827628530496329220096), (242803242600847785049625750529089983/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(122529737952945776049952623234519627/1298074214633706907132624082305024), (61264868976472942649266164182802197/649037107316853453566312041152512)⟩), (ofCoordinates ![4,0,0], ⟨(746284734003340593990310226989071367/2596148429267413814265248164610048), (1492569468006689541456019600228989719/5192296858534827628530496329220096)⟩)]
private theorem bound131 (env : Environment) (input : Inputs env) :
    intervals131.Encloses (NodeReplayShape.term131 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound130 env input) (bound120 env input)) SharedQuadrature.check109

private def intervals132 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(90696623370891988001957353355292567/5192296858534827628530496329220096), (22674155842722997000523638169759659/1298074214633706907132624082305024)⟩), (ofCoordinates ![1,0,0], ⟨(54555634032882531652923049009079381/2596148429267413814265248164610048), (54555634032882531682816445855742015/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(735119044403350383740444214159892967/5192296858534827628530496329220096), (735119044403350569673541304039675967/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(146273944551276422309299213022436193/649037107316853453566312041152512), (585095778205106169691010314754682545/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(4428464890431055961298125673387089583/5192296858534827628530496329220096), (4428464890431074831378981454703076581/5192296858534827628530496329220096)⟩)]
private theorem bound132 (env : Environment) (input : Inputs env) :
    intervals132.Encloses (NodeReplayShape.term132 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound131 env input) (bound123 env input)) SharedQuadrature.check110

private def intervals133 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(34369431775258140561633871804929839/649037107316853453566312041152512), (274955454202065124493490131535458645/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(172095806493409871162130810539893677/2596148429267413814265248164610048), (172095806493409871253569139814167015/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(565237328494965119875934867465234579/1298074214633706907132624082305024), (2260949313979861048352808193521239015/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(1836060724305376504399526555451914695/2596148429267413814265248164610048), (229507590538172249318263662214294181/324518553658426726783156020576256)⟩), (ofCoordinates ![4,0,0], ⟨(6861935496379352999074829878563068239/2596148429267413814265248164610048), (13723870992758763978351321891202538939/5192296858534827628530496329220096)⟩)]
private theorem bound133 (env : Environment) (input : Inputs env) :
    intervals133.Encloses (NodeReplayShape.term133 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound53 env input) (bound132 env input)) SharedQuadrature.check111

private def intervals134 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(273420869600196045699816114630988943/5192296858534827628530496329220096), (273420869600196045700244927906237807/5192296858534827628530496329220096)⟩), (ofCoordinates ![1,0,0], ⟨(164462231701355302155903570227784279/2596148429267413814265248164610048), (164462231701355302249317376095293073/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(1115538580697323534587717841410236585/2596148429267413814265248164610048), (69721161293582739061759332956566407/162259276829213363391578010288128)⟩), (ofCoordinates ![3,0,0], ⟨(1773541388077901556729257823770310097/2596148429267413814265248164610048), (3547082776155806172038576779986168027/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(13469901059078692762758414106213224835/5192296858534827628530496329220096), (3367475264769688006805862451809285927/1298074214633706907132624082305024)⟩)]
private theorem bound134 (env : Environment) (input : Inputs env) :
    intervals134.Encloses (NodeReplayShape.term134 env).series 5 :=
  jetTableRefines_sound (JetBounds.add_sound (bound129 env input) (bound133 env input)) SharedQuadrature.check112

private def intervals135 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(326518147534998285577830227074303057/2596148429267413814265248164610048), (326518147534998285578553732676351411/2596148429267413814265248164610048)⟩), (ofCoordinates ![1,0,0], ⟨(1016219013785307264939867303725805353/5192296858534827628530496329220096), (127027376723163408206079091709152217/649037107316853453566312041152512)⟩), (ofCoordinates ![2,0,0], ⟨(10769025711803159620275531039483028869/5192296858534827628530496329220096), (5384512855901580956490613226078934943/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(10476311894525924997046989987748524109/2596148429267413814265248164610048), (1309538986815741466876007425630771013/324518553658426726783156020576256)⟩), (ofCoordinates ![4,0,0], ⟨(113000094450498507326461734242960271179/5192296858534827628530496329220096), (113000094450498782282428545532824744085/5192296858534827628530496329220096)⟩)]
private theorem bound135 (env : Environment) (input : Inputs env) :
    intervals135.Encloses (NodeReplayShape.term135 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound134 env input) (bound87 env input)) SharedQuadrature.check113

private def intervals136 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-25961484293/2596148429267413814265248164610048), (25961484293/2596148429267413814265248164610048)⟩)]
private theorem bound136 (env : Environment) (input : Inputs env) :
    intervals136.Encloses (NodeReplayShape.term136 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound4 env input) (bound4 env input)) SharedQuadrature.check114

private def intervals137 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-25961484293/5192296858534827628530496329220096), (25961484293/5192296858534827628530496329220096)⟩)]
theorem bound137 (env : Environment) (input : Inputs env) :
    intervals137.Encloses (NodeReplayShape.term137 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound136 env input) (bound99 env input)) SharedQuadrature.check115

private def intervals138 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![2,0,0], ⟨(83544901956288667530711115923485195/5192296858534827628530496329220096), (652694546533505215136740388717535/40564819207303340847894502572032)⟩), (ofCoordinates ![3,0,0], ⟨(45488589519907548930018199163231331/5192296858534827628530496329220096), (45488589519907550109365897177630363/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(593242048340577587749068559214483465/5192296858534827628530496329220096), (593242048340577925727841323728239931/5192296858534827628530496329220096)⟩)]
private theorem bound138 (env : Environment) (input : Inputs env) :
    intervals138.Encloses (NodeReplayShape.term138 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound103 env input) (bound135 env input)) SharedQuadrature.check116

private def intervals139 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(-6566074983/2596148429267413814265248164610048), (6566074983/2596148429267413814265248164610048)⟩), (ofCoordinates ![2,0,0], ⟨(-6642661905/5192296858534827628530496329220096), (6642661905/5192296858534827628530496329220096)⟩), (ofCoordinates ![3,0,0], ⟨(-26498688295/2596148429267413814265248164610048), (26498688295/2596148429267413814265248164610048)⟩), (ofCoordinates ![4,0,0], ⟨(-2436997427/5192296858534827628530496329220096), (2436997427/5192296858534827628530496329220096)⟩)]
private theorem bound139 (env : Environment) (input : Inputs env) :
    intervals139.Encloses (NodeReplayShape.term139 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound35 env input) (bound137 env input)) SharedQuadrature.check117

private def intervals140 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(-217008288461/5192296858534827628530496329220096), (217008288461/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(-188251459047/2596148429267413814265248164610048), (188251459047/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(-3641077216249/5192296858534827628530496329220096), (3641077216249/5192296858534827628530496329220096)⟩), (ofCoordinates ![4,0,0], ⟨(-6829159801471/5192296858534827628530496329220096), (6829159801471/5192296858534827628530496329220096)⟩)]
private theorem bound140 (env : Environment) (input : Inputs env) :
    intervals140.Encloses (NodeReplayShape.term140 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound139 env input) (bound126 env input)) SharedQuadrature.check118

private def intervals141 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![1,0,0], ⟨(-217008288461/5192296858534827628530496329220096), (217008288461/5192296858534827628530496329220096)⟩), (ofCoordinates ![2,0,0], ⟨(83544901956288667530710739420567101/5192296858534827628530496329220096), (41772450978144333768751573129381287/2596148429267413814265248164610048)⟩), (ofCoordinates ![3,0,0], ⟨(22744294759953774465007279043007541/2596148429267413814265248164610048), (11372147379976887527342384563711653/1298074214633706907132624082305024)⟩), (ofCoordinates ![4,0,0], ⟨(296621024170288793874530865027340997/2596148429267413814265248164610048), (296621024170288962863924076444020701/2596148429267413814265248164610048)⟩)]
theorem bound141 (env : Environment) (input : Inputs env) :
    intervals141.Encloses (NodeReplayShape.term141 env).series 5 :=
  jetTableRefines_sound (JetBounds.sub_sound (bound138 env input) (bound140 env input)) SharedQuadrature.check119

private def intervals142 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-25961484293/5192296858534827628530496329220096), (25961484293/5192296858534827628530496329220096)⟩)]
private theorem bound142 (env : Environment) (input : Inputs env) :
    intervals142.Encloses (NodeReplayShape.term142 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound29 env input) (bound137 env input)) SharedQuadrature.check120

private def intervals143 : JetBounds (Fin 3) := lookupCoefficient [(ofCoordinates ![0,0,0], ⟨(-1/5192296858534827628530496329220096), (1/5192296858534827628530496329220096)⟩)]
theorem bound143 (env : Environment) (input : Inputs env) :
    intervals143.Encloses (NodeReplayShape.term143 env).series 5 :=
  jetTableRefines_sound (JetBounds.mul_sound (bound142 env input) (bound137 env input)) SharedQuadrature.check121

end
end NymanTaylor.NodeReplay1011
