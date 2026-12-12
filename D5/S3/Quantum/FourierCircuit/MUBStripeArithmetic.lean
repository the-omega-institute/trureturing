/- GID: D5/S3/Quantum/FourierCircuit/MUBStripeArithmetic
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBStripeArithmetic
   mirror-E: none(waiver:strict-signed-plus-stripe-chart)
   anchors: []
   utility: none
   digest: Exact Sturm-free pressure elimination forces a Born value beyond the physical range in the stripe chart. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic

def f (x : ℝ) : ℝ := 33*x^0+1016*x^1+9422*x^2+29388*x^3+40897*x^4+22348*x^5+4728*x^6+1224*x^7

private theorem homogPos (s t : ℝ) (hs : 0≤s) (ht : 0≤t) (hst : 0<s+t)
    (a b c d e g j k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (he : 0<e) (hg : 0<g) (hj : 0<j) (hk : 0<k) :
    0 < a*t^7+b*s*t^6+c*s^2*t^5+d*s^3*t^4+e*s^4*t^3+g*s^5*t^2+j*s^6*t+k*s^7 := by
  have hmid : 0 ≤ b*s*t^6+c*s^2*t^5+d*s^3*t^4+e*s^4*t^3+g*s^5*t^2+j*s^6*t := by positivity
  by_cases h : 0<t
  · have h0 : 0 < a*t^7 := by positivity
    have h1 : 0 ≤ k*s^7 := by positivity
    linarith only [hmid,h0,h1]
  · have h' : 0<s := by linarith
    have h0 : 0 ≤ a*t^7 := by positivity
    have h1 : 0 < k*s^7 := by positivity
    linarith only [hmid,h0,h1]

theorem band_0 (x : ℝ) (ha : (-1000000:ℝ)/1000000≤x) (hb : x≤(-99252:ℝ)/1000000) :
    0 < f x := by
  let s : ℝ := 1000000*x - (-1000000:ℝ)
  let t : ℝ := (-99252:ℝ) - 1000000*x
  have hs : 0≤s := by dsimp [s]; linarith
  have ht : 0≤t := by dsimp [t]; linarith
  have hst : 0<s+t := by dsimp [s,t]; linarith
  have hp := homogPos s t hs ht hst 1104000000000000000000000000000000000000000000 6546218624000000000000000000000000000000000000 6662214686725504000000000000000000000000000000 1207361388166365739520000000000000000000000000 2341477233086893416835777792000000000000000000 3064717265835905826360524024410112000000000000 121755630165432012492748912005928714240000000 114568043014400179177490939822695907328
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : (481086472706278718098183413313009075535872000000000000000000000000000000000000000000:ℝ)*(f x) =
    1104000000000000000000000000000000000000000000*t^7+6546218624000000000000000000000000000000000000*s*t^6+6662214686725504000000000000000000000000000000*s^2*t^5+1207361388166365739520000000000000000000000000*s^3*t^4+2341477233086893416835777792000000000000000000*s^4*t^3+3064717265835905826360524024410112000000000000*s^5*t^2+121755630165432012492748912005928714240000000*s^6*t+114568043014400179177490939822695907328*s^7 := by
    unfold f s t
    ring
  have hm : 0 < (481086472706278718098183413313009075535872000000000000000000000000000000000000000000:ℝ)*(f x) := by rw [he]; exact hp
  exact pos_of_mul_pos_right hm (by norm_num)

theorem band_2 (x : ℝ) (ha : (-99250:ℝ)/1000000≤x) (hb : x≤(-60753:ℝ)/1000000) :
    0 < -f x := by
  let s : ℝ := 1000000*x - (-99250:ℝ)
  let t : ℝ := (-60753:ℝ) - 1000000*x
  have hs : 0≤s := by dsimp [s]; linarith
  have ht : 0≤t := by dsimp [t]; linarith
  have hst : 0<s+t := by dsimp [s,t]; linarith
  have hp := homogPos s t hs ht hst 155762050112277330561035156250000000000 5204317621088905919669074076171875000000000 26958838637235306741823462454445312500000000 55863961945229717293873669440957343750000000 57881452674216317799025447459124076875000000 29985806451320769984314814915735997490500000 6213712244944738232134856851806752824646000 73147426766186099937702696260710050888
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : (125310715413690221948505649713313000000000000000000000000000000000000000000:ℝ)*(-f x) =
    155762050112277330561035156250000000000*t^7+5204317621088905919669074076171875000000000*s*t^6+26958838637235306741823462454445312500000000*s^2*t^5+55863961945229717293873669440957343750000000*s^3*t^4+57881452674216317799025447459124076875000000*s^4*t^3+29985806451320769984314814915735997490500000*s^5*t^2+6213712244944738232134856851806752824646000*s^6*t+73147426766186099937702696260710050888*s^7 := by
    unfold f s t
    ring
  have hm : 0 < (125310715413690221948505649713313000000000000000000000000000000000000000000:ℝ)*(-f x) := by rw [he]; exact hp
  exact pos_of_mul_pos_right hm (by norm_num)

theorem band_4 (x : ℝ) (ha : (-60752:ℝ)/1000000≤x) (hb : x≤(0:ℝ)/1000000) :
    0 < f x := by
  let s : ℝ := 1000000*x - (-60752:ℝ)
  let t : ℝ := (0:ℝ) - 1000000*x
  have hs : 0≤s := by dsimp [s]; linarith
  have ht : 0≤t := by dsimp [t]; linarith
  have hst : 0<s+t := by dsimp [s,t]; linarith
  have hp := homogPos s t hs ht hst 88251895446663442666567517100287459328 9806248427912693544803079309955694592000000 77003085462942316156625684004864000000000000 242466197356255635299172352000000000000000000 396423877789448912896000000000000000000000000 357430577458688000000000000000000000000000000 169275968000000000000000000000000000000000000 33000000000000000000000000000000000000000000
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : (3054386971509728007138541335216128000000000000000000000000000000000000000000:ℝ)*(f x) =
    88251895446663442666567517100287459328*t^7+9806248427912693544803079309955694592000000*s*t^6+77003085462942316156625684004864000000000000*s^2*t^5+242466197356255635299172352000000000000000000*s^3*t^4+396423877789448912896000000000000000000000000*s^4*t^3+357430577458688000000000000000000000000000000*s^5*t^2+169275968000000000000000000000000000000000000*s^6*t+33000000000000000000000000000000000000000000*s^7 := by
    unfold f s t
    ring
  have hm : 0 < (3054386971509728007138541335216128000000000000000000000000000000000000000000:ℝ)*(f x) := by rw [he]; exact hp
  exact pos_of_mul_pos_right hm (by norm_num)

theorem f_root_isolated (x : ℝ) (hx : -1<x) (hy : x<0) (hz : f x=0) :
    ((-99252:ℝ)/1000000<x ∧ x<(-99250:ℝ)/1000000) ∨
    ((-60753:ℝ)/1000000<x ∧ x<(-60752:ℝ)/1000000) := by
  by_cases h0 : x≤(-99252:ℝ)/1000000
  · have h := band_0 x (by linarith) h0
    linarith
  by_cases h1 : x<(-99250:ℝ)/1000000
  · exact Or.inl ⟨lt_of_not_ge h0,h1⟩
  by_cases h2 : x≤(-60753:ℝ)/1000000
  · have h := band_2 x (le_of_not_gt h1) h2
    linarith
  by_cases h3 : x<(-60752:ℝ)/1000000
  · exact Or.inr ⟨lt_of_not_ge h2,h3⟩
  · have h := band_4 x (le_of_not_gt h3) (by norm_num; exact le_of_lt hy)
    linarith

set_option maxHeartbeats 1800000

def U (x : ℝ) : ℝ := (-4850523:ℝ)*1+(-81130248:ℝ)*x+(25982235:ℝ)*x^2+(276655104:ℝ)*x^3+(144919266:ℝ)*x^4+(-83080784:ℝ)*x^5+(-42668730:ℝ)*x^6+(9067712:ℝ)*x^7+(-161239:ℝ)*x^8+(-1896:ℝ)*x^9+(-17:ℝ)*x^10
def V (x : ℝ) : ℝ := (-124416:ℝ)*1+(-1617975:ℝ)*x+(6340950:ℝ)*x^2+(83474829:ℝ)*x^3+(105072648:ℝ)*x^4+(-28252526:ℝ)*x^5+(-77958044:ℝ)*x^6+(-9387998:ℝ)*x^7+(9648072:ℝ)*x^8+(-696859:ℝ)*x^9+(2678:ℝ)*x^10+(17:ℝ)*x^11


private theorem q0_0 (x : ℝ) (ha : (-99252:ℝ)/1000000<x) (hb : x<(-99250:ℝ)/1000000) :
  0 < U x := by
  let s : ℝ := 1000000*x - (-99252:ℝ)
  let t : ℝ := (-99250:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (2000000000000000000000000000000000000000000000000000000000000:ℝ)*(U x) =
    3127045653881809410262371251767436319411844174507655222753860608*1*t^11+34397348449688481808173922693050260485567458334845599352048580608*s*t^10+171985973533201395972481230704472961107364487604260391672954720000*s^2*t^9+515955614453329436732498891776660127881702760326487706633660000000*s^3*t^8+1031906616613005950444957844132260421035918333796629657058750000000*s^4*t^7+1444662806045549454117851071129325652206863772648014120625000000000*s^5*t^6+1444656348831345797968907571059969193065743724458355850585937500000*s^6*t^5+1031892779725426690578067724929159349728379407389719848632812500000*s^7*t^4+515944083713680059025786094015986470058092485966672897338867187500*s^8*t^3+171980592521365023570335536184769596007326747295856475830078125000*s^9*t^2+34395964760930558799960553622587359844415334872901439666748046875*s^10*t+3126891910686484815428518074078855121106064878404140472412109375*s^11*1 := by
    unfold U s t
    ring
  have hpos : 0 < (2000000000000000000000000000000000000000000000000000000000000:ℝ)*(U x) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

private theorem q0_1 (x : ℝ) (ha : (-99252:ℝ)/1000000<x) (hb : x<(-99250:ℝ)/1000000) :
  0 < -(1000000*V x+(-8563:ℝ)*U x) := by
  let s : ℝ := 1000000*x - (-99252:ℝ)
  let t : ℝ := (-99250:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (2000000000000000000000000000000000000000000000000000000000000:ℝ)*(-(1000000*V x+(-8563:ℝ)*U x)) =
    4394671662319825888535293204662142363429160193378149263103321088*1*t^11+48645903451261398272674448046003733808959827584609843219748962304*s*t^10+244752138927702007487146473996099714551250885877263344787987360000*s^2*t^9+738824419325024458671837208117352693789400601147574355095580000000*s^3*t^8+1486785118788748647678834548138780077391009460855864017201250000000*s^4*t^7+2094290343574390243102374690899786672701555129686793435312500000000*s^5*t^6+2107081905919649403811806012590824966359317015198618782226562500000*s^6*t^5+1514195609527985783589482707486225800380080726213818969726562500000*s^7*t^4+761666494940048867343345562825653680283648777193422317504882812500*s^8*t^3+255411774214008821656027917645401543178730487732887268066406250000*s^9*t^2+51386952524641581386561876414557801148341374881565570831298828125*s^10*t+4699232670439628303832794975807938238269901834428310394287109375*s^11*1 := by
    unfold U V s t
    ring
  have hpos : 0 < (2000000000000000000000000000000000000000000000000000000000000:ℝ)*(-(1000000*V x+(-8563:ℝ)*U x)) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

private theorem q0_2 (x : ℝ) (ha : (-99252:ℝ)/1000000<x) (hb : x<(-99250:ℝ)/1000000) :
  0 < (1000000*V x+(-8560:ℝ)*U x) := by
  let s : ℝ := 1000000*x - (-99252:ℝ)
  let t : ℝ := (-99250:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (1000000000000000000000000000000000000000000000000000000000000:ℝ)*((1000000*V x+(-8560:ℝ)*U x)) =
    2493232649662801171125910275320083297403186165072408202579130368*1*t^11+27273070948902023575923660016573523823871273709963477418198389760*s*t^10+135602890835951090215148609058659584385421288467758915115438400000*s^2*t^9+404521212017481925762829733606313844927853839915944382402700000000*s^3*t^8+804467365525134601828019492129000592858372770267012476987500000000*s^4*t^7+1119849037281129059625589261244095141959518094128624463281250000000*s^5*t^6+1113443570287193995047458350294541306418957079088224384765625000000*s^6*t^5+790741364824147144072360233650626124402528747977670288085937500000*s^7*t^4+393082878100495654867006359611152864945314340353298187255859375000*s^8*t^3+130265001675043124527489345454453622421624877077341079711914062500*s^9*t^2+25900470879075047506659892226602139192452314868569374084472656250*s^10*t+2340721530809913071226379623214313562524146400392055511474609375*s^11*1 := by
    unfold U V s t
    ring
  have hpos : 0 < (1000000000000000000000000000000000000000000000000000000000000:ℝ)*((1000000*V x+(-8560:ℝ)*U x)) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

theorem q_band_0 (x q : ℝ) (ha : (-99252:ℝ)/1000000<x) (hb : x<(-99250:ℝ)/1000000)
    (he : U x*q+V x=0) : (-8563:ℝ)/1000000<q ∧ q<(-8560:ℝ)/1000000 := by
  have hu := q0_0 x ha hb
  have h0 := q0_1 x ha hb
  have h1 := q0_2 x ha hb
  constructor
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (le_of_lt hu)
    nlinarith only [he,h0]
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (le_of_lt hu)
    nlinarith only [he,h1]

private theorem q1_0 (x : ℝ) (ha : (-60753:ℝ)/1000000<x) (hb : x<(-60752:ℝ)/1000000) :
  0 < U x := by
  let s : ℝ := 1000000*x - (-60753:ℝ)
  let t : ℝ := (-60752:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (1000000000000000000000000000000000000000000000000000000000000:ℝ)*(U x) =
    114286577386096735704168162314456278413992032146173100509373001167*1*t^11+1257070991915239529708675038263029190220955938947128621011628406447*s*t^10+6284948162896020923527798092811721942276702824521095424585230001120*s^2*t^9+18853624098584371104614772465664193235609929901488707618641917664000*s^3*t^8+37704807416835036372583127134558349141585374960577200829532713287680*s^4*t^7+52783313290925011911707233653471524817226074072538015247356639707136*s^5*t^6+52779896198104122731182849131026228659230073935280191889653928820736*s^6*t^5+37697485075075988605737413188918371157633477569147915981267276922880*s^7*t^4+18847522147118498760801860895987869358385593347480344653020214067200*s^8*t^3+6282100585545281053072734396451488514268226020900800223418588856320*s^9*t^2+1256338757739335182445702671581736444066793137822140874368296681472*s^10*t+114205218033218501404677345511754908999866734804579079973704302592*s^11*1 := by
    unfold U s t
    ring
  have hpos : 0 < (1000000000000000000000000000000000000000000000000000000000000:ℝ)*(U x) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

private theorem q1_1 (x : ℝ) (ha : (-60753:ℝ)/1000000<x) (hb : x<(-60752:ℝ)/1000000) :
  0 < -(1000000*V x+(174800:ℝ)*U x) := by
  let s : ℝ := 1000000*x - (-60753:ℝ)
  let t : ℝ := (-60752:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (1000000000000000000000000000000000000000000000000000000000000:ℝ)*(-(1000000*V x+(174800:ℝ)*U x)) =
    4964437178113632904672559898231944418373507557487021911715138109649*1*t^11+70390344773385954300897451509594603324471780139714806659099911190976*s*t^10+430859413116430606013523442851687548115299972481762623877871321585920*s^2*t^9+1529301337634157995475833621381349469009308389292094924268995466403840*s^3*t^8+3532048932910577804746834852684903959104035437170826755718579170181120*s^4*t^7+5607693352275239663810729637992568795940779586105410805558949091213312*s^5*t^6+6270518283976657553991010027050131643780108514978504528870241214660608*s^6*t^5+4952388072270561108682405661353608040243053199229632105492842524180480*s^7*t^4+2712917287100480933242330686549750866086536039930897550688603246428160*s^8*t^3+983213522867150439445353718977338389974901381745562278885553843732480*s^9*t^2+212424258709206184317356089231285649357670902426801831462354093604864*s^10*t+20745983170971553500507567051532312369510038033865391663923347849216*s^11*1 := by
    unfold U V s t
    ring
  have hpos : 0 < (1000000000000000000000000000000000000000000000000000000000000:ℝ)*(-(1000000*V x+(174800:ℝ)*U x)) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

private theorem q1_2 (x : ℝ) (ha : (-60753:ℝ)/1000000<x) (hb : x<(-60752:ℝ)/1000000) :
  0 < (1000000*V x+(175000:ℝ)*U x) := by
  let s : ℝ := 1000000*x - (-60753:ℝ)
  let t : ℝ := (-60752:ℝ) - 1000000*x
  have hs : 0<s := by dsimp [s]; linarith
  have ht : 0<t := by dsimp [t]; linarith
  have he : (1000000000000000000000000000000000000000000000000000000000000:ℝ)*((1000000*V x+(175000:ℝ)*U x)) =
    17892878299105714236161072564659311264424898871747598190159462123751*1*t^11+181023853609661951640837556143011234719719407649710917543225770098424*s*t^10+826130219462773578692036175710656840340040592422456461039174678638080*s^2*t^9+2241423482082716225447120871751489178112677591005646599459388066396160*s^3*t^8+4008912550456429469769790574226765869213039554944613410187963487354880*s^4*t^7+4948969305909762718530717092701736167504435228402192243912378850213888*s^5*t^6+4285460955644166992245559799155114088065906272077533849060544549486592*s^6*t^5+2587108942744636612465076976430066191283642314599951090760612860395520*s^7*t^4+1056587142323218818918041492647823005590582629565171379915439567011840*s^8*t^3+273206594241905771169193160312959312878743822434597765798163927531520*s^9*t^2+38843492838660852171784445085061639455687725137626343411305242689536*s^10*t+2095060435672146780427902050818669430463308927050424330817512669184*s^11*1 := by
    unfold U V s t
    ring
  have hpos : 0 < (1000000000000000000000000000000000000000000000000000000000000:ℝ)*((1000000*V x+(175000:ℝ)*U x)) := by rw [he]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

theorem q_band_1 (x q : ℝ) (ha : (-60753:ℝ)/1000000<x) (hb : x<(-60752:ℝ)/1000000)
    (he : U x*q+V x=0) : (174800:ℝ)/1000000<q ∧ q<(175000:ℝ)/1000000 := by
  have hu := q1_0 x ha hb
  have h0 := q1_1 x ha hb
  have h1 := q1_2 x ha hb
  constructor
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (le_of_lt hu)
    nlinarith only [he,h0]
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (le_of_lt hu)
    nlinarith only [he,h1]

theorem discriminant_negative (p q : ℝ) (hp0 : (-60753:ℝ)/1000000<p) (hp1 : p<(-60752:ℝ)/1000000)
    (hq : (174800:ℝ)/1000000<q) : -4*p^3-27*q^2 < 0 := by
  have hh := mul_pos (show 0<(1/10:ℝ)+p by linarith) (show 0<(1/10:ℝ)-p by linarith)
  have hh2 : p^2<(1/100:ℝ) := by nlinarith only [hh]
  have hh3 := mul_pos (show 0<(1/100:ℝ)-p^2 by linarith) (show 0< -p by linarith)
  have hqs := mul_pos (show 0<q-1/10 by linarith) (show 0<q+1/10 by linarith)
  nlinarith only [hh3,hqs,hp0]

theorem nonnegative_real_shift_discriminant (a b c p q : ℝ)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    0 ≤ -4*p^3-27*q^2 := by
  have he : -4*p^3-27*q^2=(a-b)^2*(b-c)^2*(c-a)^2 := by
    have hc : c = -a-b := by linarith
    rw [hp,hq,hc]
    ring
  rw [he]
  positivity

theorem real_shift_first_band (a b c p q : ℝ)
    (hp0 : -1<p) (hp1 : p<0) (hf : f p=0) (he : U p*q+V p=0)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    ((-99252:ℝ)/1000000<p ∧ p<(-99250:ℝ)/1000000) ∧
    ((-8563:ℝ)/1000000<q ∧ q<(-8560:ℝ)/1000000) := by
  rcases f_root_isolated p hp0 hp1 hf with b0|b1
  · exact ⟨b0,q_band_0 p q b0.1 b0.2 he⟩
  · have hb := q_band_1 p q b1.1 b1.2 he
    have hn := discriminant_negative p q b1.1 b1.2 hb.1
    have hp := nonnegative_real_shift_discriminant a b c p q hs hp hq
    linarith
def A (x : ℝ) : ℝ := -3+16*x-x^2
def B (x : ℝ) : ℝ := x+6*x^2+x^3

theorem resultant_certificate (x : ℝ) :
    24*V x^2-(A x)*(U x)*(V x)+(B x)*(U x)^2 =
      13824*(x+3)^14*f x := by
  unfold A B U V f
  ring

theorem f_zero_of_pressure (p q : ℝ) (hp : -1<p)
    (hF : 24*q^2+(A p)*q+B p=0) (hUV : U p*q+V p=0) : f p=0 := by
  have hV : V p= -(U p*q) := by linarith only [hUV]
  have hR := resultant_certificate p
  rw [hV] at hR
  have hzero : 13824*(p+3)^14*f p=0 := by
    linear_combination -hR + (U p)^2*hF
  have hpos : 0 < p+3 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (by positivity))

def C (p q x : ℝ) := x^3+p*x-q

private theorem root_between (p q a b c l u : ℝ) (hlu : l<u)
    (he : ∀ x, C p q x=(x-a)*(x-b)*(x-c)) (h : C p q l * C p q u<0) :
    (l<a ∧ a<u) ∨ (l<b ∧ b<u) ∨ (l<c ∧ c<u) := by
  have it (x : ℝ) (hn : ¬(l<x ∧ x<u)) : 0≤(l-x)*(u-x) := by
    by_cases h' : l<x
    · have h'' : u≤x := le_of_not_gt (fun h''=>hn ⟨h',h''⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h'' := le_of_not_gt h'
      exact mul_nonneg (by linarith) (by linarith)
  by_contra hneg
  push_neg at hneg
  have hz := mul_nonneg (mul_nonneg (it a (fun h=>not_lt_of_ge (hneg.1 h.1) h.2)) (it b (fun h=>not_lt_of_ge (hneg.2.1 h.1) h.2))) (it c (fun h=>not_lt_of_ge (hneg.2.2 h.1) h.2))
  rw [he,he] at h
  nlinarith only [h,hz]

theorem real_shift_boxes (a b c p q : ℝ) (hab : a≤b) (hbc : b≤c)
    (hp0 : (-99252:ℝ)/1000000<p) (hp1 : p<(-99250:ℝ)/1000000)
    (hq0 : (-8563:ℝ)/1000000<q) (hq1 : q<(-8560:ℝ)/1000000)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c) :
    ((-352:ℝ)/1000<a ∧ a<(-351:ℝ)/1000) ∧
    ((94:ℝ)/1000<b ∧ b<(96:ℝ)/1000) ∧
    ((256:ℝ)/1000<c ∧ c<(258:ℝ)/1000) := by
  have he (x : ℝ) : C p q x=(x-a)*(x-b)*(x-c) := by
    unfold C
    rw [hp,hq]
    linear_combination x^2*hs
  have h0l : C p q ((-352:ℝ)/1000)<0 := by unfold C; norm_num; linarith
  have h0u : 0<C p q ((-351:ℝ)/1000) := by unfold C; norm_num; linarith
  have h1l : 0<C p q ((94:ℝ)/1000) := by unfold C; norm_num; linarith
  have h1u : C p q ((96:ℝ)/1000)<0 := by unfold C; norm_num; linarith
  have h2l : C p q ((256:ℝ)/1000)<0 := by unfold C; norm_num; linarith
  have h2u : 0<C p q ((258:ℝ)/1000) := by unfold C; norm_num; linarith
  have R0 := root_between p q a b c _ _ (by norm_num) he (mul_neg_of_neg_of_pos h0l h0u)
  have R1 := root_between p q a b c _ _ (by norm_num) he (mul_neg_of_pos_of_neg h1l h1u)
  have R2 := root_between p q a b c _ _ (by norm_num) he (mul_neg_of_neg_of_pos h2l h2u)
  rcases R0 with h0|h0|h0 <;> rcases R1 with h1|h1|h1 <;> rcases R2 with h2|h2|h2
  all_goals first
    | exact ⟨h0,h1,h2⟩
    | exfalso; linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,hab,hbc]

noncomputable def phase (p x : ℝ) := x*(2*x^2-2*x+p-1)/(1+x)

theorem phase_a_sq (p x : ℝ) (hp0 : (-99252:ℝ)/1000000<p) (hp1 : p<(-99250:ℝ)/1000000)
    (hx0 : (-352:ℝ)/1000<x) (hx1 : x<(-351:ℝ)/1000) :
    (phase p x)^2 < (7:ℝ)/1000 := by
  have hsq0 := mul_pos (show 0 < -x-351/1000 by linarith) (show 0 < -x+351/1000 by linarith)
  have hsq1 := mul_pos (show 0 < 352/1000+x by linarith) (show 0 < 352/1000-x by linarith)
  let j := 2*x^2-2*x+p-1
  have hj0 : (-151:ℝ)/1000<j := by dsimp [j]; nlinarith only [hsq0,hx1,hp0]
  have hj1 : j<0 := by dsimp [j]; nlinarith only [hsq1,hx0,hp1]
  have hp : 0<phase p x := by
    change 0<x*j/(1+x)
    exact div_pos (mul_pos_of_neg_of_neg (by linarith) hj1) (by linarith)
  have hu : phase p x<83/1000 := by
    change x*j/(1+x)<_
    apply (div_lt_iff₀ (by linarith)).2
    have h1 := mul_pos (show 0<j+151/1000 by linarith) (show 0< -x by linarith)
    nlinarith only [h1,hx0]
  have hm := mul_pos (show 0<83/1000-phase p x by linarith) (show 0<83/1000+phase p x by linarith)
  nlinarith only [hm]

theorem phase_b_sq (p x : ℝ) (hp0 : (-99252:ℝ)/1000000<p) (hp1 : p<(-99250:ℝ)/1000000)
    (hx0 : (94:ℝ)/1000<x) (hx1 : x<(96:ℝ)/1000) :
    (phase p x)^2 < (13:ℝ)/1000 := by
  have hsq0 := mul_pos (show 0 < x-94/1000 by linarith) (show 0 < x+94/1000 by linarith)
  have hsq1 := mul_pos (show 0 < 96/1000+x by linarith) (show 0 < 96/1000-x by linarith)
  let j := 2*x^2-2*x+p-1
  have hj0 : (-1274:ℝ)/1000<j := by dsimp [j]; nlinarith only [hsq0,hx1,hp0]
  have hj1 : j<0 := by dsimp [j]; nlinarith only [hsq1,hx0,hp1]
  have hp : phase p x<0 := by
    change x*j/(1+x)<0
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hj1) (by linarith)
  have hu : -113/1000<phase p x := by
    change _<x*j/(1+x)
    apply (lt_div_iff₀ (by linarith)).2
    have h1 := mul_pos (show 0<j+1274/1000 by linarith) (show 0<x by linarith)
    nlinarith only [h1,hx0,hx1]
  have hm := mul_pos (show 0<113/1000-phase p x by linarith) (show 0<113/1000+phase p x by linarith)
  nlinarith only [hm]

theorem phase_c_sq (p x : ℝ) (hp1 : p<(-99250:ℝ)/1000000)
    (hx0 : (256:ℝ)/1000<x) (hx1 : x<(258:ℝ)/1000) :
    (9:ℝ)/100 < (phase p x)^2 := by
  have hsq1 := mul_pos (show 0 < 258/1000+x by linarith) (show 0 < 258/1000-x by linarith)
  let j := 2*x^2-2*x+p-1
  have hj1 : j<(-1478:ℝ)/1000 := by dsimp [j]; nlinarith only [hsq1,hx0,hp1]
  have hu : phase p x< -3/10 := by
    change x*j/(1+x)<_
    apply (div_lt_iff₀ (by linarith)).2
    have h1 := mul_neg_of_pos_of_neg (show 0<x by linarith) (show j+1478/1000<0 by linarith)
    nlinarith only [h1,hx0,hx1]
  have hm := mul_pos (show 0< -3/10-phase p x by linarith) (show 0< -3/10-phase p x+3/5 by linarith)
  nlinarith only [hm]

theorem stripe_pressure_forbids_born (a b c p q w : ℝ)
    (hab : a≤b) (hbc : b≤c) (hp0 : -1<p) (hp1 : p<0)
    (hF : 24*q^2+(A p)*q+B p=0) (he : U p*q+V p=0)
    (hs : a+b+c=0) (hp : p=a*b+b*c+c*a) (hq : q=a*b*c)
    (hw : w=(3/2)*(phase p c)^2/((phase p a)^2+(phase p b)^2+(phase p c)^2)) :
    (6:ℝ)/5<w := by
  obtain ⟨pBand,qBand⟩ :=
    real_shift_first_band a b c p q hp0 hp1 (f_zero_of_pressure p q hp0 hF he) he hs hp hq
  obtain ⟨aB,bB,cB⟩ := real_shift_boxes a b c p q hab hbc pBand.1 pBand.2 qBand.1 qBand.2 hs hp hq
  have ha := phase_a_sq p a pBand.1 pBand.2 aB.1 aB.2
  have hb := phase_b_sq p b pBand.1 pBand.2 bB.1 bB.2
  have hc := phase_c_sq p c pBand.2 cB.1 cB.2
  rw [hw]
  apply (lt_div_iff₀ (by nlinarith only [sq_nonneg (phase p a), sq_nonneg (phase p b), hc])).2
  linarith only [ha,hb,hc]

end D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.f_root_isolated
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.real_shift_first_band
#print axioms D5.S3.Quantum.FourierCircuit.MUBStripeArithmetic.stripe_pressure_forbids_born
