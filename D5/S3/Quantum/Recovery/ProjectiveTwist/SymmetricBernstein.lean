/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein
   mirror-E: none(waiver:exact-reflected-symmetric-nonzero)
   anchors: []
   utility: none
   digest: An exact global Bernstein positivity certificate excludes an identically zero symmetric double-swap scale residual. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.SymmetricBernstein

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def f0 (x y : R) :=
    (-177147/2048)*x^8*y^6 +
    (885735/4096)*x^8*y^5 +
    (-531441/2048)*x^8*y^4 +
    (885735/4096)*x^8*y^3 +
    (-177147/2048)*x^8*y^2 +
    (19683/64)*x^7*y^6 +
    (-255879/256)*x^7*y^5 +
    (728271/512)*x^7*y^4 +
    (-295245/256)*x^7*y^3 +
    (334611/512)*x^7*y^2 +
    (-59049/256)*x^7*y^1 +
    (-32805/128)*x^6*y^6 +
    (19683/16)*x^6*y^5 +
    (-72171/32)*x^6*y^4 +
    (2001105/1024)*x^6*y^3 +
    (-229635/256)*x^6*y^2 +
    (269001/1024)*x^6*y^1 +
    (-59049/512)*x^6*y^0 +
    (-72171/256)*x^5*y^6 +
    (312741/512)*x^5*y^5 +
    (-181521/512)*x^5*y^4 +
    (-45927/256)*x^5*y^3 +
    (19683/512)*x^5*y^2 +
    (72171/512)*x^5*y^1 +
    (-32805/256)*x^5*y^0 +
    (557685/1024)*x^4*y^6 +
    (-4520529/2048)*x^4*y^5 +
    (3851307/1024)*x^4*y^4 +
    (-6487371/2048)*x^4*y^3 +
    (1266273/1024)*x^4*y^2 +
    (-201933/1024)*x^4*y^1 +
    (-19683/512)*x^4*y^0 +
    (-19683/128)*x^3*y^6 +
    (63423/64)*x^3*y^5 +
    (-1168587/512)*x^3*y^4 +
    (685989/256)*x^3*y^3 +
    (-804087/512)*x^3*y^2 +
    (25515/64)*x^3*y^1 +
    (-5103/128)*x^3*y^0 +
    (-45927/256)*x^2*y^6 +
    (330237/512)*x^2*y^5 +
    (-242757/256)*x^2*y^4 +
    (655857/1024)*x^2*y^3 +
    (-6885/128)*x^2*y^2 +
    (-116721/1024)*x^2*y^1 +
    (18225/512)*x^2*y^0 +
    (32805/256)*x^1*y^6 +
    (-308367/512)*x^1*y^5 +
    (575181/512)*x^1*y^4 +
    (-290385/256)*x^1*y^3 +
    (355185/512)*x^1*y^2 +
    (-121905/512)*x^1*y^1 +
    (9315/256)*x^1*y^0 +
    (-45927/2048)*x^0*y^6 +
    (474579/4096)*x^0*y^5 +
    (-423549/2048)*x^0*y^4 +
    (590247/4096)*x^0*y^3 +
    (-29727/2048)*x^0*y^2 +
    (-22923/1024)*x^0*y^1 +
    (3483/512)*x^0*y^0
private def f1 (x y : R) :=
    (531441/8192)*x^8*y^7 +
    (-2302911/16384)*x^8*y^6 +
    (1240029/16384)*x^8*y^5 +
    (1240029/16384)*x^8*y^4 +
    (-2302911/16384)*x^8*y^3 +
    (531441/8192)*x^8*y^2 +
    (-59049/256)*x^7*y^7 +
    (649539/1024)*x^7*y^6 +
    (-1121931/2048)*x^7*y^5 +
    (-177147/2048)*x^7*y^4 +
    (1003833/2048)*x^7*y^3 +
    (-885735/2048)*x^7*y^2 +
    (177147/1024)*x^7*y^1 +
    (98415/512)*x^6*y^7 +
    (-1397493/2048)*x^6*y^6 +
    (3562623/4096)*x^6*y^5 +
    (-492075/2048)*x^6*y^4 +
    (-767637/2048)*x^6*y^3 +
    (373977/1024)*x^6*y^2 +
    (-649539/4096)*x^6*y^1 +
    (177147/2048)*x^6*y^0 +
    (216513/1024)*x^5*y^7 +
    (-1410615/2048)*x^5*y^6 +
    (1646811/2048)*x^5*y^5 +
    (-295245/1024)*x^5*y^4 +
    (-98415/1024)*x^5*y^3 +
    (426465/2048)*x^5*y^2 +
    (-269001/2048)*x^5*y^1 +
    (98415/1024)*x^5*y^0 +
    (-1673055/4096)*x^4*y^7 +
    (14152077/8192)*x^4*y^6 +
    (-23766129/8192)*x^4*y^5 +
    (18324873/8192)*x^4*y^4 +
    (-4971051/8192)*x^4*y^3 +
    (-413343/4096)*x^4*y^2 +
    (544563/4096)*x^4*y^1 +
    (32805/2048)*x^4*y^0 +
    (59049/512)*x^3*y^7 +
    (-360855/512)*x^3*y^6 +
    (3378915/2048)*x^3*y^5 +
    (-4125411/2048)*x^3*y^4 +
    (2718441/2048)*x^3*y^3 +
    (-995085/2048)*x^3*y^2 +
    (22599/128)*x^3*y^1 +
    (-10935/512)*x^3*y^0 +
    (137781/1024)*x^2*y^7 +
    (-32805/64)*x^2*y^6 +
    (3090231/4096)*x^2*y^5 +
    (-476037/1024)*x^2*y^4 +
    (-12393/512)*x^2*y^3 +
    (32805/256)*x^2*y^2 +
    (31347/4096)*x^2*y^1 +
    (-25515/2048)*x^2*y^0 +
    (-98415/1024)*x^1*y^7 +
    (925101/2048)*x^1*y^6 +
    (-1769283/2048)*x^1*y^5 +
    (232551/256)*x^1*y^4 +
    (-305937/512)*x^1*y^3 +
    (477171/2048)*x^1*y^2 +
    (-64557/2048)*x^1*y^1 +
    (-2673/1024)*x^1*y^0 +
    (137781/8192)*x^0*y^7 +
    (-1384371/16384)*x^0*y^6 +
    (2604717/16384)*x^0*y^5 +
    (-2075463/16384)*x^0*y^4 +
    (369117/16384)*x^0*y^3 +
    (162405/8192)*x^0*y^2 +
    (-27459/4096)*x^0*y^1 +
    (-405/2048)*x^0*y^0

private def edgeX (x : R) := (1-x)^9+x^9
private def edgeY (y : R) := (1-y)^8+y^8
private def row0 (y : R) :=
    (9486603/2048)*y^0*(1-y)^8 +
    (69044157/4096)*y^1*(1-y)^7 +
    (2283147/8192)*y^2*(1-y)^6 +
    (21165381/16384)*y^3*(1-y)^5 +
    (1477845/2048)*y^4*(1-y)^4 +
    (51151743/16384)*y^5*(1-y)^3 +
    (9290781/8192)*y^6*(1-y)^2 +
    (646137/2048)*y^7*(1-y)^1 +
    (1197/1024)*y^8*(1-y)^0
private theorem row0_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row0 y := by unfold row0; positivity
private theorem row0_eval (y : R) : row0 y =
    (-7586883/512)*y^8 +
    (739346553/8192)*y^7 +
    (-3881806623/16384)*y^6 +
    (5540372469/16384)*y^5 +
    (-4379194035/16384)*y^4 +
    (1543478661/16384)*y^3 +
    (98164485/8192)*y^2 +
    (-82741491/4096)*y^1 +
    (9486603/2048)*y^0 := by unfold row0; ring
private def row1 (y : R) :=
    (134690121/2048)*y^0*(1-y)^8 +
    (651820851/4096)*y^1*(1-y)^7 +
    (398558475/8192)*y^2*(1-y)^6 +
    (85299237/16384)*y^3*(1-y)^5 +
    (276893235/4096)*y^4*(1-y)^4 +
    (1729378431/16384)*y^5*(1-y)^3 +
    (523256031/8192)*y^6*(1-y)^2 +
    (32282307/2048)*y^7*(1-y)^1 +
    (1254123/1024)*y^8*(1-y)^0
private theorem row1_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row1 y := by unfold row1; positivity
private theorem row1_eval (y : R) : row1 y =
    (-39464415/1024)*y^8 +
    (2098844217/8192)*y^7 +
    (-10974788091/16384)*y^6 +
    (13123484973/16384)*y^5 +
    (-3190620375/16384)*y^4 +
    (-10285625187/16384)*y^3 +
    (6358360113/8192)*y^2 +
    (-1503221085/4096)*y^1 +
    (134690121/2048)*y^0 := by unfold row1; ring
private def row2 (y : R) :=
    (769707441/2048)*y^0*(1-y)^8 +
    (3033438903/4096)*y^1*(1-y)^7 +
    (1404766395/4096)*y^2*(1-y)^6 +
    (20692341/256)*y^3*(1-y)^5 +
    (2799017613/4096)*y^4*(1-y)^4 +
    (4353583059/4096)*y^5*(1-y)^3 +
    (1478862765/2048)*y^6*(1-y)^2 +
    (436047867/2048)*y^7*(1-y)^1 +
    (21918843/1024)*y^8*(1-y)^0
private theorem row2_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row2 y := by unfold row2; positivity
private theorem row2_eval (y : R) : row2 y =
    (6200145/128)*y^8 +
    (-516567213/2048)*y^7 +
    (3853203129/4096)*y^6 +
    (-1457989065/512)*y^5 +
    (23803806393/4096)*y^4 +
    (-30602537343/4096)*y^3 +
    (11637155385/2048)*y^2 +
    (-9281880153/4096)*y^1 +
    (769707441/2048)*y^0 := by unfold row2; ring
private def row3 (y : R) :=
    (2306583459/2048)*y^0*(1-y)^8 +
    (8790877593/4096)*y^1*(1-y)^7 +
    (4111346727/4096)*y^2*(1-y)^6 +
    (61669593/128)*y^3*(1-y)^5 +
    (13354733817/4096)*y^4*(1-y)^4 +
    (21992896845/4096)*y^5*(1-y)^3 +
    (8079723351/2048)*y^6*(1-y)^2 +
    (2758455729/2048)*y^7*(1-y)^1 +
    (166712337/1024)*y^8*(1-y)^0
private theorem row3_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row3 y := by unfold row3; positivity
private theorem row3_eval (y : R) : row3 y =
    (39464415/256)*y^8 +
    (-2206182177/2048)*y^7 +
    (16805334465/4096)*y^6 +
    (-5571916857/512)*y^5 +
    (80398768347/4096)*y^4 +
    (-96423571341/4096)*y^3 +
    (2241996165/128)*y^2 +
    (-28114457751/4096)*y^1 +
    (2306583459/2048)*y^0 := by unfold row3; ring
private def row4 (y : R) :=
    (121936023/64)*y^0*(1-y)^8 +
    (1910485521/512)*y^1*(1-y)^7 +
    (739008117/512)*y^2*(1-y)^6 +
    (749026035/512)*y^3*(1-y)^5 +
    (4878577431/512)*y^4*(1-y)^4 +
    (2054595537/128)*y^5*(1-y)^3 +
    (3186256095/256)*y^6*(1-y)^2 +
    (300472173/64)*y^7*(1-y)^1 +
    (169065063/256)*y^8*(1-y)^0
private theorem row4_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row4 y := by unfold row4; positivity
private theorem row4_eval (y : R) : row4 y =
    (688905/16)*y^8 +
    (-79958907/128)*y^7 +
    (444291237/128)*y^6 +
    (-6346174635/512)*y^5 +
    (852234291/32)*y^4 +
    (-9096082515/256)*y^3 +
    (7339639311/256)*y^2 +
    (-5893419951/512)*y^1 +
    (121936023/64)*y^0 := by unfold row4; ring
private def row5 (y : R) :=
    (220605039/128)*y^0*(1-y)^8 +
    (830073987/256)*y^1*(1-y)^7 +
    (45603891/64)*y^2*(1-y)^6 +
    (114483537/32)*y^3*(1-y)^5 +
    (2432759265/128)*y^4*(1-y)^4 +
    (7863437313/256)*y^5*(1-y)^3 +
    (3094787493/128)*y^6*(1-y)^2 +
    (613958373/64)*y^7*(1-y)^1 +
    (193246965/128)*y^8*(1-y)^0
private theorem row5_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row5 y := by unfold row5; positivity
private theorem row5_eval (y : R) : row5 y =
    (-229635/2)*y^7 +
    (1141614)*y^6 +
    (-871719975/128)*y^5 +
    (4854526425/256)*y^4 +
    (-7454835729/256)*y^3 +
    (6725779839/256)*y^2 +
    (-2699606637/256)*y^1 +
    (220605039/128)*y^0 := by unfold row5; ring
private def row6 (y : R) :=
    (9686223/16)*y^0*(1-y)^8 +
    (2705805/4)*y^1*(1-y)^7 +
    (90801/4)*y^2*(1-y)^6 +
    (125526105/16)*y^3*(1-y)^5 +
    (433565379/16)*y^4*(1-y)^4 +
    (310249359/8)*y^5*(1-y)^3 +
    (234219843/8)*y^6*(1-y)^2 +
    (185920677/16)*y^7*(1-y)^1 +
    (7678557/4)*y^8*(1-y)^0
private theorem row6_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row6 y := by unfold row6; positivity
private theorem row6_eval (y : R) : row6 y =
    (153090)*y^6 +
    (-1836351)*y^5 +
    (6912864)*y^4 +
    (-191793987/16)*y^3 +
    (48953727/4)*y^2 +
    (-16666641/4)*y^1 +
    (9686223/16)*y^0 := by unfold row6; ring
private def row7 (y : R) :=
    (2511/8)*y^0*(1-y)^8 +
    (23733/8)*y^1*(1-y)^7 +
    (20214279/8)*y^2*(1-y)^6 +
    (101996901/8)*y^3*(1-y)^5 +
    (217926693/8)*y^4*(1-y)^4 +
    (253700343/8)*y^5*(1-y)^3 +
    (170723781/8)*y^6*(1-y)^2 +
    (63208431/8)*y^7*(1-y)^1 +
    (1257768)*y^8*(1-y)^0
private theorem row7_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row7 y := by unfold row7; positivity
private theorem row7_eval (y : R) : row7 y =
    (-204120)*y^5 +
    (1312686)*y^4 +
    (-4732749/2)*y^3 +
    (2514807)*y^2 +
    (3645/8)*y^1 +
    (2511/8)*y^0 := by unfold row7; ring
private def row8 (y : R) :=
    (163215)*y^0*(1-y)^8 +
    (1400571)*y^1*(1-y)^7 +
    (5553198)*y^2*(1-y)^6 +
    (12664107)*y^3*(1-y)^5 +
    (17753580)*y^4*(1-y)^4 +
    (15557265)*y^5*(1-y)^3 +
    (8335386)*y^6*(1-y)^2 +
    (2513673)*y^7*(1-y)^1 +
    (330237)*y^8*(1-y)^0
private theorem row8_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row8 y := by unfold row8; positivity
private theorem row8_eval (y : R) : row8 y =
    (136080)*y^4 +
    (-383130)*y^3 +
    (319221)*y^2 +
    (94851)*y^1 +
    (163215)*y^0 := by unfold row8; ring
private def row9 (y : R) :=
    (4432041/32)*y^0*(1-y)^8 +
    (1015092)*y^1*(1-y)^7 +
    (3182004)*y^2*(1-y)^6 +
    (5531652)*y^3*(1-y)^5 +
    (5760720)*y^4*(1-y)^4 +
    (3594780)*y^5*(1-y)^3 +
    (1245132)*y^6*(1-y)^2 +
    (185004)*y^7*(1-y)^1 +
    (4905/32)*y^8*(1-y)^0
private theorem row9_pos (y : R) (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) : 0 ≤ row9 y := by unfold row9; positivity
private theorem row9_eval (y : R) : row9 y =
    (-279/16)*y^8 +
    (279/4)*y^7 +
    (-1953/8)*y^6 +
    (1953/4)*y^5 +
    (-9765/16)*y^4 +
    (1953/4)*y^3 +
    (-364833/8)*y^2 +
    (-371673/4)*y^1 +
    (4432041/32)*y^0 := by unfold row9; ring

private theorem notBoth (x y : R) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h0 : f0 x y=0) (h1 : f1 x y=0) : False := by
  have hX : 0 < edgeX x := by
    unfold edgeX
    rcases hx.eq_or_lt with h|h
    · simp [←h]
    · have h' := pow_nonneg (sub_nonneg.mpr hx') 9
      positivity
  have hY : 0 < edgeY y := by
    unfold edgeY
    rcases hy.eq_or_lt with h|h
    · simp [←h]
    · have h' := pow_nonneg (sub_nonneg.mpr hy') 8
      positivity
  have hx0 : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hy0 : 0 ≤ 1-y := sub_nonneg.mpr hy'
  have he : ((687)+(-582)*y+(-35)*x+(2000)*x*y) * f0 x y + ((165)+(-880)*y+(1668)*x+(600)*x*y) * f1 x y =
    (279/32)*edgeX x*edgeY y +
    x^0*(1-x)^9*row0 y +
    x^1*(1-x)^8*row1 y +
    x^2*(1-x)^7*row2 y +
    x^3*(1-x)^6*row3 y +
    x^4*(1-x)^5*row4 y +
    x^5*(1-x)^4*row5 y +
    x^6*(1-x)^3*row6 y +
    x^7*(1-x)^2*row7 y +
    x^8*(1-x)^1*row8 y +
    x^9*(1-x)^0*row9 y := by rw [row0_eval, row1_eval, row2_eval, row3_eval, row4_eval, row5_eval, row6_eval, row7_eval, row8_eval, row9_eval]; unfold f0 f1 edgeX edgeY; ring
  have hp : 0 < ((687)+(-582)*y+(-35)*x+(2000)*x*y) * f0 x y + ((165)+(-880)*y+(1668)*x+(600)*x*y) * f1 x y := by
    rw [he]
    have hr0 := row0_pos y hy hy0
    have hr1 := row1_pos y hy hy0
    have hr2 := row2_pos y hy hy0
    have hr3 := row3_pos y hy hy0
    have hr4 := row4_pos y hy hy0
    have hr5 := row5_pos y hy hy0
    have hr6 := row6_pos y hy hy0
    have hr7 := row7_pos y hy hy0
    have hr8 := row8_pos y hy hy0
    have hr9 := row9_pos y hy hy0
    positivity
  simp [h0,h1] at hp

def intercept (s : R) := 1-4*s^2
def slope (s : R) := 4*s^2*(1-s)
def lane (s k : R) := intercept s + slope s*k
def L (U P Q k : R) :=
  (lane P k+lane Q k-intercept U)^2-4*lane P k*lane Q k-slope U^2*k^2
def M (P Q k : R) := lane P k*lane Q k

/-- Each component of the symmetric scale lane is the existing literal
physical squared-overlap deficit at the same inverse intensity product. -/
private theorem lane_physical (s k : R) : lane s k = DoubleSwapScale.physicalDeficit s k := by
  unfold lane intercept slope DoubleSwapScale.physicalDeficit
  ring

private def l0 (U P Q : R) := (intercept P+intercept Q-intercept U)^2-4*intercept P*intercept Q
private def l1 (U P Q : R) := 2*(intercept P+intercept Q-intercept U)*(slope P+slope Q)-
    4*(intercept P*slope Q+intercept Q*slope P)
private def l2 (U P Q : R) := (slope P+slope Q)^2-4*slope P*slope Q-slope U^2
private def m0 (P Q : R) := intercept P*intercept Q
private def m1 (P Q : R) := intercept P*slope Q+intercept Q*slope P
private def m2 (P Q : R) := slope P*slope Q
private def e0 (U P Q : R) := l0 U P Q*m2 P Q-l2 U P Q*m0 P Q
private def e1 (U P Q : R) := l1 U P Q*m2 P Q-l2 U P Q*m1 P Q

private theorem coeffs (U P Q g : R) (hg : g≠0)
    (h : ∀ k : R, g*L U P Q k+2*intercept U*M P Q k=0) : e0 U P Q=0 ∧ e1 U P Q=0 := by
  have h0 : g*l0 U P Q+2*intercept U*m0 P Q=0 := by
    simpa [L,M,lane,l0,m0] using h 0
  have h1 : g*l1 U P Q+2*intercept U*m1 P Q=0 := by
    have hp := h 1
    have hn := h (-1)
    unfold l1 m1 L M lane at *
    linear_combination (hp-hn)/2
  have h2 : g*l2 U P Q+2*intercept U*m2 P Q=0 := by
    have hp := h 1
    have hn := h (-1)
    unfold l0 l2 m0 m2 L M lane at *
    linear_combination (hp+hn)/2-h0
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hg
    unfold e0
    linear_combination m2 P Q*h0-m0 P Q*h2
  · apply (mul_eq_zero.mp ?_).resolve_left hg
    unfold e1
    linear_combination m2 P Q*h1-m1 P Q*h2

private theorem factor0 (x y : R) :
    let q := (1+3*x)/4
    let u := q+(1-q)*y
    e0 u (q+1-u) q = y*(1-x)^2*f0 x y := by
  dsimp only
  unfold e0 l0 l2 m0 m2 f0 intercept slope
  ring

private theorem factor1 (x y : R) :
    let q := (1+3*x)/4
    let u := q+(1-q)*y
    e1 u (q+1-u) q = y*(1-x)^3*f1 x y := by
  dsimp only
  unfold e1 l1 l2 m1 m2 f1 intercept slope
  ring

/-- The equal-overlap compatibility quadratic cannot vanish identically on the
physical reflected source region, for any nonzero fixed signal. The two
cleared coefficients cannot vanish together by a global rational Bernstein certificate on the closed unit square. -/
theorem symmetric_residual_not_identically_zero {U Q g : R}
    (hQ : 1/4<Q) (hQU : Q<U) (hU : U<1) (hg : g≠0) :
    ∃ k : R, g*L U (Q+1-U) Q k+2*intercept U*M (Q+1-U) Q k≠0 := by
  by_contra! h
  obtain ⟨he0,he1⟩ := coeffs U (Q+1-U) Q g hg h
  let x := (4*Q-1)/3
  let y := (U-Q)/(1-Q)
  have hQ' : Q<1 := hQU.trans hU
  have hQ0 : 0<1-Q := sub_pos.mpr hQ'
  have hx : 0<x := by dsimp [x]; linarith
  have hx' : x<1 := by dsimp [x]; linarith
  have hy : 0<y := div_pos (sub_pos.mpr hQU) hQ0
  have hy' : y<1 := by
    apply (div_lt_iff₀ hQ0).mpr
    linarith
  let q := (1+3*x)/4
  let u := q+(1-q)*y
  have hq : q=Q := by dsimp [q,x]; ring
  have hu : u=U := by dsimp [u]; rw [hq]; dsimp [y]; field_simp; ring
  have h0 := factor0 x y
  have h1 := factor1 x y
  change e0 u (q+1-u) q = _ at h0
  change e1 u (q+1-u) q = _ at h1
  rw [hq,hu,he0] at h0
  rw [hq,hu,he1] at h1
  have hx0 : 1-x≠0 := ne_of_gt (sub_pos.mpr hx')
  have hy0 : y≠0 := ne_of_gt hy
  exact notBoth x y hx.le hx'.le hy.le hy'.le
    ((mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hy0 (pow_ne_zero _ hx0)))
    ((mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hy0 (pow_ne_zero _ hx0)))

/-- The undivided equal-overlap residual is a quadratic in the common
physical scale, with coefficients fixed by the source overlaps and signal. -/
def symmetricPhysicalResidual (U Q g k : R) : R :=
  g*((DoubleSwapScale.physicalDeficit (Q+1-U) k +
      DoubleSwapScale.physicalDeficit Q k - intercept U)^2 -
      4*DoubleSwapScale.physicalDeficit (Q+1-U) k * DoubleSwapScale.physicalDeficit Q k -
      slope U^2*k^2) +
    2*intercept U*DoubleSwapScale.physicalDeficit (Q+1-U) k *
      DoubleSwapScale.physicalDeficit Q k

private theorem symmetric_physical_quad (U Q g k : R) :
    let P := Q+1-U
    symmetricPhysicalResidual U Q g k =
      DoubleSwapScale.quad
        (g*l2 U P Q+2*intercept U*m2 P Q)
        (g*l1 U P Q+2*intercept U*m1 P Q)
        (g*l0 U P Q+2*intercept U*m0 P Q) k := by
  dsimp [symmetricPhysicalResidual,DoubleSwapScale.quad,l0,l1,l2,m0,m1,m2]
  rw [← lane_physical, ← lane_physical]
  unfold lane
  ring

/-- The actual symmetric residual has at most two distinct scales under
the source overlap and nonzero signal conditions of the Bernstein theorem. -/
theorem symmetric_physical_atMostTwo {U Q g : R}
    (hQ : 1/4<Q) (hQU : Q<U) (hU : U<1) (hg : g≠0)
    (k₁ k₂ k₃ : R)
    (h₁ : symmetricPhysicalResidual U Q g k₁=0)
    (h₂ : symmetricPhysicalResidual U Q g k₂=0)
    (h₃ : symmetricPhysicalResidual U Q g k₃=0) :
    k₁=k₂ ∨ k₁=k₃ ∨ k₂=k₃ := by
  by_contra! h
  rw [symmetric_physical_quad] at h₁ h₂ h₃
  obtain ⟨hA,hB,hC⟩ := DoubleSwapScale.quad_three_distinct h.1 h.2.1 h.2.2 h₁ h₂ h₃
  obtain ⟨k,hk⟩ := symmetric_residual_not_identically_zero hQ hQU hU hg
  apply hk
  have hzero : symmetricPhysicalResidual U Q g k = 0 := by
    rw [symmetric_physical_quad]
    simp [DoubleSwapScale.quad,hA,hB,hC]
  simpa [symmetricPhysicalResidual,L,M,← lane_physical,mul_assoc] using hzero

#print axioms symmetric_residual_not_identically_zero

end D5.S3.Quantum.Recovery.ProjectiveTwist.SymmetricBernstein
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.SymmetricBernstein.symmetric_physical_atMostTwo
