/- GID: D5/S3/Analytic/HiddenGateFourShot
   generality: G
   mirror-B: D5/B/S3/Analytic/HiddenGateFourShot
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: certify four binary shots for hidden orthogonal gate priors -/

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.HiddenGateFourShot

/-- Signs are read from the binary expansion of an octant index. -/
def sign (mask bit : ℕ) : ℤ := if mask.testBit bit then 1 else -1

abbrev Vec := ℤ × ℤ × ℤ

/-- Rotate a vector by the (possibly unnormalized) Hamilton spinor (a,b,c,d). -/
def rotate (a b c d : ℤ) (v : Vec) : Vec :=
  let (x,y,z) := v
  ((a*a+b*b-c*c-d*d)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
   2*(b*c+a*d)*x + (a*a-b*b+c*c-d*d)*y + 2*(c*d-a*b)*z,
   2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a*a-b*b-c*c+d*d)*z)

def spinor (a b c d : ℤ) : Quaternion ℤ := ⟨a,b,c,d⟩

def pureVector (v : Vec) : Quaternion ℤ := spinor 0 v.1 v.2.1 v.2.2

theorem hamilton_rotation (a b c d : ℤ) (v : Vec) :
    pureVector (rotate a b c d v) =
      spinor a b c d * pureVector v * star (spinor a b c d) := by
  rcases v with ⟨x,y,z⟩
  apply Quaternion.ext <;> simp [spinor, pureVector, rotate, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

def hamming (a b : Fin 8) : ℕ :=
  ([0,1,2] : List ℕ).countP fun i => (a.val.testBit i != b.val.testBit i)

def representatives : Array (Fin 8 × Fin 8) := #[(0, 3), (0, 5), (0, 6), (1, 2), (1, 4), (1, 7), (2, 1), (2, 4), (2, 7), (3, 0), (3, 5), (3, 6)]

def label (j : Fin 12) : Fin 8 × Fin 8 := representatives[j.val]!

/-- Negating every sign complements the three-bit octant word. -/
def inverseLabel (g : Fin 8 × Fin 8) : Fin 8 × Fin 8 := (7 - g.1, 7 - g.2)

theorem representative_coverage (a b : Fin 8) :
    representatives.contains (a,b) = true ↔ a.val < 4 ∧ hamming a b = 2 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem representatives_distinct :
    representatives.toList.length = 12 ∧ representatives.toList.Nodup := by decide +kernel

theorem pair_coverage (a b : Fin 8) :
    (representatives.contains (a,b) || representatives.contains (inverseLabel (a,b))) = true
      ↔ hamming a b = 2 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

def readVector (g : Fin 8 × Fin 8) : Vec :=
  let a := g.1.val
  let b := g.2.val
  rotate 1 (sign a 2) (sign a 1) (sign a 0)
    (rotate 0 1 2 2 (rotate 1 (-(sign b 2)) (-(sign b 1)) (-(sign b 0)) (0,3,-4)))

/-- Integer likelihood numerator for four conditionally independent binary outcomes. -/
def likelihood (mask : Fin 16) (g : Fin 8 × Fin 8) : ℤ :=
  let (x,y,z) := readVector g
  (720 + sign mask 0 * x) * (720 + sign mask 1 * y) * (720 + sign mask 2 * z) *
    (2160 + sign mask 3 * (x + 2*y + 2*z))

def normalization : ℤ := 16 * 720^3 * 2160

theorem positive_normalization : 0 < normalization := by decide +kernel

theorem likelihood_law (a b : Fin 8) :
    (∀ i : Fin 16, 0 ≤ likelihood i (a,b)) ∧
      (∑ i : Fin 16, likelihood i (a,b)) = normalization := by
  fin_cases a <;> fin_cases b <;> decide +kernel

def differences (i : Fin 16) (j : Fin 12) : ℤ :=
  likelihood i (label j) - likelihood i (inverseLabel (label j))

private def observedTable : Array (Array ℤ) := #[
    (#[-2222983741440, 1525109882880, 1409797324800, -1919719833600, -42748477440, 905505669120, -3218339266560, -2725356503040, 223616040960, 4928262635520, -5383937064960, -1317920440320]),
    (#[1072543825920, -58606878720, 74199859200, -97147944960, -272795566080, 3411722895360, -3429920931840, -249149521920, 82467225600, 3433978920960, 876454871040, -10776084480]),
    (#[-2742390620160, 275386859520, 3487393382400, -3070898995200, -19183042560, -2052595384320, -1296079257600, -1040174284800, 2379985059840, 1968431431680, -444703703040, -1643963351040]),
    (#[1958443745280, -1504072826880, 1706596761600, -18929418240, 241298964480, -2733897154560, -381380198400, -132254269440, 906667622400, 1307498250240, 1455001436160, -8546549760]),
    (#[-1566281564160, 3303012433920, 68773478400, -833814528000, -94149672960, 807767900160, -180698480640, 490867261440, -80229826560, 282903183360, -2559576637440, -1843665960960]),
    (#[504173690880, 123782430720, -1255499366400, -15862333440, -950322462720, 2162397020160, 565027799040, -98374778880, -91019673600, 183812751360, 416675266560, 47828828160]),
    (#[-1940576010240, 1553244487680, 193816166400, -651834163200, -45638615040, -47130869760, -65470464000, 934713753600, 672295157760, 44095242240, -211416514560, -2246150062080]),
    (#[923908177920, -631384965120, -907503206400, 301809008640, 36921016320, 30568611840, 936050688000, -46816296960, 110483865600, -109494927360, 691721994240, 143486484480]),
    (#[-942955560960, 788828651520, 630049996800, -749351731200, -79875932160, -139678187520, -305741168640, 317459005440, 215743856640, 70849658880, -56127651840, -927716474880]),
    (#[1825851310080, -353857044480, -1540738252800, 27076853760, 73729966080, 268778864640, 1666819031040, -31134842880, 48296755200, -139222056960, 2232153538560, 106504519680]),
    (#[-1117889495040, -1092352081920, 1588160102400, 484638720000, -30185226240, -1293122273280, -103926988800, 435014860800, 3072996802560, -947799982080, 56127651840, -1059966812160]),
    (#[3315998392320, -4166907985920, -475752038400, 757860925440, 1276377169920, -1806567997440, 2482097356800, -14258012160, 1096551628800, -2595673866240, 1265030922240, 275913768960])]

private def inverseTable : Array (Array ℤ) := #[
    (#[9471165209721201952805, 2466560654994111465080, -25208926228855985549545, 27422190474302870780, 5364790590633880661910, -17951348784403110662640, -69711017699070904590990, 92958744056266630776960, 177999914588079777730520, -1706810270218109262655, 19942218293920815733820, -5981669137885060242805]),
    (#[3447236536769213884461, -2175834234774164445969, -8451815495570587365999, -1090408579797632290269, 7771559351043999562992, -11500129354525729893378, -21064313605301207703468, -19792792395787785677838, 28925717234551012092189, 28333760851020803953629, 12227888151226797961989, -7977583530510174281211]),
    (#[-38436157143597409452694, -7909850870595915544399, 90442361693957730349196, 47904834804858148078601, 24882240520925419835682, 121406727224860976257362, 260399512745712492259122, -564255351923381742199698, -751324778428922317470781, 54510240569489736826334, -81376229775821892836281, 55094919213923149512644]),
    (#[-12982081254915725671655, -12363098345794822740830, 40085232572848036778095, 34570168154535506626870, -281124800110253073510, 77034645925462069843140, 192231708229894682609190, -420495368124543846666660, -516378018996622630588970, 63591765825096680340205, -40233673513810883314670, 30422029047225256563955]),
    (#[-25007481492775370800679, 10375407438515990401141, 58204399129261761903961, 2264203975587655754041, 23918499942627076008012, 17630503041634848379242, 137191411123480141622352, -245738128686423709379418, -417868504670745730015121, 31495000246410603325969, -46845610824360804585521, 32088327347789784590029]),
    (#[-23578570965768354232290, 2555587677064525349265, 54336636834324533378280, 15831985220542367122185, 17054646691401087095610, 66904309375011664749090, 144888752295622764787050, -297202473781615547021970, -424425931048343183912685, 27190934326037106289890, -46171521599659587793305, 33205937729834927121120]),
    (#[-40728814765341427590375, -6804557921373964954050, 93326727211166570195175, 37561560973926095942250, 31251045994462703659050, 104210469936736982743500, 238093979090293952076150, -419508808872798973491900, -697090694994559196044950, 26502322032330945731925, -80839206774491007785250, 44959469057043007369875]),
    (#[-25418421351642099570950, 20784753672493764150955, 14835122562769802156920, -5208178303203406186925, 30860993658043878117390, -27597134281148575025130, -44873061571639741411170, 262453633880144499018810, 91730064513430386253825, -99157219630947274942250, -9099774020365215804995, -11415684185011376394320]),
    (#[7287806748678861933781, 9523843991740782154351, -22889623271118833613479, -21380950012784149226549, 8323609351851526732632, -50339462136539931587538, -111777990791584286544228, 235290236661757191007602, 261070539303584535319069, -22763662944472412164691, 41697693843155423913469, -23052448714186661220731]),
    (#[-23503551763784151952595, 4737909893070684456280, 50725030429362505031455, 20714646624830799395380, 19131172729399843223310, 39461188915834692363360, 114032499708744834171210, -126474555703546139466240, -335438186689962158561480, -12823361532314682202655, -43901212394929308607580, 14310143071368350224795]),
    (#[-903964656554489301170, -3392583716421217505765, 6609969969090645416500, 4904187150686341845955, -11573552661749105974650, 14165539536409575498630, 43702152611085176003190, -124852361162706490821030, -98343599342204878573055, 37714255208799264328570, -6762252940820172739475, 4791363972947214054700]),
    (#[-11930659786734386785535, 11115824559991701142645, 6759214511013440743585, -16771242862470094002335, 18011841249413092285620, -36232466562705409813350, -72858383678172688520040, 191708166953491349085990, 107941003621918355242735, -46544214161546742515615, 8625918644460308563015, -18902791179633144176435])]

private def observed (i j : Fin 12) : ℤ := (observedTable[i.val]!)[j.val]!
private def coeff (i j : Fin 12) : ℤ := (inverseTable[i.val]!)[j.val]!
def scale : ℤ := 41398385185843229581019342438400000

private theorem observed_entries (i j : Fin 12) :
    differences (Fin.castLE (by decide) i) j = observed i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem inverse_entries (i j : Fin 12) :
    (∑ k : Fin 12, coeff i k * observed k j) =
      if i = j then scale else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

open Matrix

/-- The full real matrix acts on arbitrary real differences of prior masses. -/
noncomputable def experiment : Matrix (Fin 16) (Fin 12) ℝ := fun i j => (differences i j : ℝ)

theorem observation_injective : Function.Injective experiment.mulVec := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := fun i j => (observed i j : ℝ)
  let B : Matrix (Fin 12) (Fin 12) ℝ := fun i j => (coeff i j : ℝ)
  have cert : B * A = (scale : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) := by
    ext i j
    change (∑ k, (coeff i k : ℝ) * (observed k j : ℝ)) = (scale : ℝ) * ((1 : Matrix _ _ ℝ) i j)
    rw [Matrix.one_apply]
    have h := inverse_entries i j
    split_ifs at h ⊢ <;> simp only [mul_one, mul_zero] <;> exact_mod_cast h
  intro x y h
  have sampled : A.mulVec x = A.mulVec y := by
    funext i
    have hi := congrFun h (Fin.castLE (by decide : 12 ≤ 16) i)
    simpa only [Matrix.mulVec, dotProduct, experiment, observed_entries, A] using hi
  have H := congrArg B.mulVec sampled
  simp only [Matrix.mulVec_mulVec, cert, Matrix.smul_mulVec, Matrix.one_mulVec] at H
  funext i
  have hi := congrFun H i
  change (scale : ℝ) * x i = (scale : ℝ) * y i at hi
  exact mul_left_cancel₀ (by norm_num [scale] : (scale : ℝ) ≠ 0) hi

/-- Three binary shots supply eight outcome rows for twelve independent pair differences. -/
theorem three_shots_insufficient (f : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) :
    ¬ Function.Injective f := by
  intro hf
  have h := LinearMap.finrank_le_finrank_of_injective hf
  norm_num at h

/-- Mixture probabilities when the representatives carry masses u and their inverses carry v. -/
noncomputable def mixture (u v : Fin 12 → ℝ) (i : Fin 16) : ℝ :=
  (∑ j, (u j * (likelihood i (label j) : ℝ) +
    v j * (likelihood i (inverseLabel (label j)) : ℝ))) / (normalization : ℝ)

theorem stage_laws_equal_iff (u v : Fin 12 → ℝ) : mixture u v = mixture v u ↔ u = v := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro h
  apply observation_injective
  funext i
  have h' := congrFun h i
  change _ / (normalization : ℝ) = _ / (normalization : ℝ) at h'
  have hn : (normalization : ℝ) ≠ 0 := by norm_num [normalization]
  have he := (div_left_inj' hn).mp h'
  change (∑ j, (differences i j : ℝ) * u j) = ∑ j, (differences i j : ℝ) * v j
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j, ((u j * (likelihood i (label j) : ℝ) +
               v j * (likelihood i (inverseLabel (label j)) : ℝ)) -
              (v j * (likelihood i (label j) : ℝ) +
               u j * (likelihood i (inverseLabel (label j)) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold differences
      push_cast
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, he, sub_self]

end D5.S3.Analytic.HiddenGateFourShot
