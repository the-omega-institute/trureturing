/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoQuintic
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoQuintic
   mirror-E: none(waiver:original-calibrated-quintic-coefficient-four)
   anchors: []
   utility: none
   digest: Exact coefficient-four Schur assembly in the literal phased physical chart with kernel-checked literal polynomial identities. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoQuintic
lemma boundStep (a x y u v : ℝ) (hx : |x|≤1/256)
    (hy : |y|≤u) (hu : 0≤u) (hv : |a|+u/256≤v) :
    |a+x*y|≤v := by
  have h := abs_add_le a (x*y)
  rw [abs_mul] at h
  have h1 := mul_le_mul hx hy (abs_nonneg y) (by norm_num : (0:ℝ)≤1/256)
  linarith
lemma determinantPositive (a b c : ℝ)
    (ha : 499/1000≤a) (hc : 437/1000≤c) (hb : |b|≤455/1000) :
    0<a*c-b*b := by
  have ha' : (0:ℝ)≤a := by linarith
  have hc' : (0:ℝ)≤c := by linarith
  have h1 := mul_le_mul ha hc (by norm_num : (0:ℝ)≤437/1000) ha'
  have h2 := mul_le_mul hb hb (abs_nonneg b) (by norm_num : (0:ℝ)≤455/1000)
  rw [← sq, sq_abs, sq] at h2
  nlinarith
lemma positiveBlock (a b c x y : ℝ) (ha:0<a) (hdet:0<a*c-b*b) :
    0≤a*x*x+2*b*x*y+c*y*y := by
  have h : 0≤(a*x+b*y)^2+(a*c-b*b)*y^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))
  have e : (a*x+b*y)^2+(a*c-b*b)*y^2=a*(a*x*x+2*b*x*y+c*y*y) := by ring
  rw [e] at h
  exact nonneg_of_mul_nonneg_right h ha

/-- Exact Schur certificate for the four real calibrated coordinates. -/
theorem certifiedSchur (l0 l1 l2 f0 f1 f2 f3 k0 k1 k2 x z u v : ℝ)
    (hk : 0<k0) (hd : 0<k0*k2-k1^2)
    (hn0 : 0<(k0*k2-k1^2)*l0-(k2*f0^2-2*k1*f0*f1+k0*f1^2))
    (hn : 0<((k0*k2-k1^2)*l0-(k2*f0^2-2*k1*f0*f1+k0*f1^2))*
       ((k0*k2-k1^2)*l2-(k2*f2^2-2*k1*f2*f3+k0*f3^2))-
       ((k0*k2-k1^2)*l1-(k2*f0*f2-k1*(f0*f3+f1*f2)+k0*f1*f3))^2) :
    0 ≤ l0*x*x+2*l1*x*z+l2*z*z+2*(f0*x*u+f1*x*v+f2*z*u+f3*z*v)+k0*u*u+2*k1*u*v+k2*v*v := by
  let D := k0*k2-k1^2
  let n0 := D*l0-(k2*f0^2-2*k1*f0*f1+k0*f1^2)
  let n1 := D*l1-(k2*f0*f2-k1*(f0*f3+f1*f2)+k0*f1*f3)
  let n2 := D*l2-(k2*f2^2-2*k1*f2*f3+k0*f3^2)
  let U := D*u+k2*(f0*x+f2*z)-k1*(f1*x+f3*z)
  let V := D*v-k1*(f0*x+f2*z)+k0*(f1*x+f3*z)
  have h1 := positiveBlock k0 k1 k2 U V hk (by nlinarith only [hd])
  have h2 := positiveBlock n0 n1 n2 x z hn0 (by simpa [n0,n1,n2,D,pow_two] using hn)
  have hsum := add_nonneg h1 (mul_nonneg hd.le h2)
  change 0 ≤ k0*U*U+2*k1*U*V+k2*V*V+D*(n0*x*x+2*n1*x*z+n2*z*z) at hsum
  have he :
    k0*U*U+2*k1*U*V+k2*V*V+D*(n0*x*x+2*n1*x*z+n2*z*z)=
    D^2*(l0*x*x+2*l1*x*z+l2*z*z+2*(f0*x*u+f1*x*v+f2*z*u+f3*z*v)+k0*u*u+2*k1*u*v+k2*v*v) := by
    dsimp [U,V,D,n0,n1,n2]
    ring
  rw [he] at hsum
  exact nonneg_of_mul_nonneg_right hsum (sq_pos_of_pos hd)
#print axioms certifiedSchur
theorem qTailBound (s : ℝ) (hs : |s|≤1/256) : |qTail s|≤(1:ℝ) := by
  unfold qTail
  apply boundStep _ _ _ ((1:ℝ)/1000000) (1:ℝ) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((9:ℝ)/200000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((11439:ℝ)/1000000) ((9:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((36603:ℝ)/12500) ((11439:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((203677:ℝ)/125000) ((36603:ℝ)/12500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((65209:ℝ)/500000) ((203677:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((9949321:ℝ)/1000000) ((65209:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4494747:ℝ)/1000000) ((9949321:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1332877:ℝ)/62500) ((4494747:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((229101:ℝ)/50000) ((1332877:ℝ)/62500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4476003:ℝ)/250000) ((229101:ℝ)/50000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((19121099:ℝ)/1000000) ((4476003:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((11245759:ℝ)/1000000) ((19121099:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((30334669:ℝ)/1000000) ((11245759:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3181517:ℝ)/1000000) ((30334669:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((738851:ℝ)/1000000) ((3181517:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((59729:ℝ)/1000000) ((738851:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5067:ℝ)/1000000) ((59729:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((77:ℝ)/250000) ((5067:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/200000) ((77:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem kTailBound (s : ℝ) (hs : |s|≤1/256) : |kTail s|≤(1:ℝ) := by
  unfold kTail
  apply boundStep _ _ _ ((127:ℝ)/125000) (1:ℝ) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((259881:ℝ)/1000000) ((127:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((252931:ℝ)/100000) ((259881:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1751641:ℝ)/500000) ((252931:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((13128:ℝ)/15625) ((1751641:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((19088947:ℝ)/1000000) ((13128:ℝ)/15625) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5770389:ℝ)/1000000) ((19088947:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1931323:ℝ)/100000) ((5770389:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((9093119:ℝ)/1000000) ((1931323:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((810463:ℝ)/200000) ((9093119:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2220217:ℝ)/100000) ((810463:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((15106083:ℝ)/1000000) ((2220217:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((181443:ℝ)/12500) ((15106083:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3293549:ℝ)/500000) ((181443:ℝ)/12500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((9811701:ℝ)/500000) ((3293549:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2074861:ℝ)/1000000) ((9811701:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((409271:ℝ)/1000000) ((2074861:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((167:ℝ)/4000) ((409271:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1941:ℝ)/1000000) ((167:ℝ)/4000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((97:ℝ)/500000) ((1941:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3:ℝ)/1000000) ((97:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((3:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem detKTailBound (s : ℝ) (hs : |s|≤1/256) : |detKTail s|≤(3:ℝ) := by
  unfold detKTail
  apply boundStep _ _ _ ((3003453:ℝ)/1000000) (3:ℝ) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((441861:ℝ)/500000) ((3003453:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2232783:ℝ)/1000000) ((441861:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3398077:ℝ)/250000) ((2232783:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2274887:ℝ)/250000) ((3398077:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1429587:ℝ)/500000) ((2274887:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((15376087:ℝ)/1000000) ((1429587:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((66039:ℝ)/25000) ((15376087:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3750151:ℝ)/200000) ((66039:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2048109:ℝ)/12500) ((3750151:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((28534589:ℝ)/1000000) ((2048109:ℝ)/12500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((64414313:ℝ)/250000) ((28534589:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((25130851:ℝ)/100000) ((64414313:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((9688893:ℝ)/200000) ((25130851:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((32229931:ℝ)/31250) ((9688893:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((82540879:ℝ)/500000) ((32229931:ℝ)/31250) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((59541223:ℝ)/62500) ((82540879:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((58512053:ℝ)/125000) ((59541223:ℝ)/62500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2728001:ℝ)/10000) ((58512053:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1786091071:ℝ)/1000000) ((2728001:ℝ)/10000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((31325209:ℝ)/25000) ((1786091071:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((139675969:ℝ)/125000) ((31325209:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((247593063:ℝ)/500000) ((139675969:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((434952993:ℝ)/1000000) ((247593063:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1526224789:ℝ)/1000000) ((434952993:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((703736897:ℝ)/1000000) ((1526224789:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1213693577:ℝ)/1000000) ((703736897:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((333973841:ℝ)/500000) ((1213693577:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((776970731:ℝ)/1000000) ((333973841:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((843358849:ℝ)/1000000) ((776970731:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((53596323:ℝ)/250000) ((843358849:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((16739413:ℝ)/500000) ((53596323:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4264683:ℝ)/500000) ((16739413:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((467807:ℝ)/1000000) ((4264683:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((69991:ℝ)/500000) ((467807:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((281:ℝ)/125000) ((69991:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1117:ℝ)/1000000) ((281:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7:ℝ)/1000000) ((1117:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/200000) ((7:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem n0TailBound (s : ℝ) (hs : |s|≤1/256) : |n0Tail s|≤(12:ℝ) := by
  unfold n0Tail
  apply boundStep _ _ _ ((33247793:ℝ)/1000000) (12:ℝ) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((16678357:ℝ)/500000) ((33247793:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((54979303:ℝ)/1000000) ((16678357:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1876131:ℝ)/20000) ((54979303:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((104814669:ℝ)/1000000) ((1876131:ℝ)/20000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((143089923:ℝ)/1000000) ((104814669:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((182987797:ℝ)/1000000) ((143089923:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((17115287:ℝ)/1000000) ((182987797:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((45231639:ℝ)/500000) ((17115287:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((557937501:ℝ)/1000000) ((45231639:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((174764609:ℝ)/100000) ((557937501:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((549932563:ℝ)/250000) ((174764609:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1270772729:ℝ)/250000) ((549932563:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3228942029:ℝ)/1000000) ((1270772729:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((11334687397:ℝ)/1000000) ((3228942029:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((169516313:ℝ)/10000) ((11334687397:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((13769628667:ℝ)/1000000) ((169516313:ℝ)/10000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((25796739397:ℝ)/1000000) ((13769628667:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((8443135083:ℝ)/500000) ((25796739397:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((47638882747:ℝ)/1000000) ((8443135083:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((33481892209:ℝ)/1000000) ((47638882747:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((65949402453:ℝ)/1000000) ((33481892209:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7046458499:ℝ)/200000) ((65949402453:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4641395459:ℝ)/500000) ((7046458499:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((18119155939:ℝ)/125000) ((4641395459:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((13029413171:ℝ)/500000) ((18119155939:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((115294724969:ℝ)/500000) ((13029413171:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((52939761849:ℝ)/1000000) ((115294724969:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((48164596101:ℝ)/1000000) ((52939761849:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((62136149803:ℝ)/250000) ((48164596101:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((189629368357:ℝ)/1000000) ((62136149803:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((53526318033:ℝ)/125000) ((189629368357:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((301006777691:ℝ)/1000000) ((53526318033:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((54199219777:ℝ)/1000000) ((301006777691:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((33630771921:ℝ)/250000) ((54199219777:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((93170905081:ℝ)/500000) ((33630771921:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((18345899683:ℝ)/50000) ((93170905081:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((82118219149:ℝ)/250000) ((18345899683:ℝ)/50000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3544909349:ℝ)/25000) ((82118219149:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((23640818107:ℝ)/250000) ((3544909349:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4636472669:ℝ)/25000) ((23640818107:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((32975025099:ℝ)/250000) ((4636472669:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((109205389957:ℝ)/500000) ((32975025099:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((113251934043:ℝ)/1000000) ((109205389957:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((38618381363:ℝ)/500000) ((113251934043:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((19868108453:ℝ)/500000) ((38618381363:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((639572193:ℝ)/200000) ((19868108453:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((579683783:ℝ)/250000) ((639572193:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1128289:ℝ)/200000) ((579683783:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((30753337:ℝ)/500000) ((1128289:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((894211:ℝ)/500000) ((30753337:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((226959:ℝ)/250000) ((894211:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((8547:ℝ)/200000) ((226959:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1577:ℝ)/200000) ((8547:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((97:ℝ)/200000) ((1577:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/25000) ((97:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/250000) ((1:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem n2TailBound (s : ℝ) (hs : |s|≤1/256) : |n2Tail s|≤(6:ℝ) := by
  unfold n2Tail
  apply boundStep _ _ _ ((14568931:ℝ)/1000000) (6:ℝ) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7533981:ℝ)/500000) ((14568931:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((6949343:ℝ)/1000000) ((7533981:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((88570457:ℝ)/1000000) ((6949343:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((11843299:ℝ)/200000) ((88570457:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((83964309:ℝ)/500000) ((11843299:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((14826819:ℝ)/250000) ((83964309:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((164265649:ℝ)/500000) ((14826819:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((137448207:ℝ)/500000) ((164265649:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((435565829:ℝ)/1000000) ((137448207:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1667894653:ℝ)/1000000) ((435565829:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((708701119:ℝ)/1000000) ((1667894653:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((441999121:ℝ)/125000) ((708701119:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((42252417:ℝ)/12500) ((441999121:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((168987031:ℝ)/50000) ((42252417:ℝ)/12500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3566059553:ℝ)/250000) ((168987031:ℝ)/50000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3773786931:ℝ)/1000000) ((3566059553:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((12045385833:ℝ)/500000) ((3773786931:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((6693380591:ℝ)/250000) ((12045385833:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4486336611:ℝ)/200000) ((6693380591:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((26765119383:ℝ)/500000) ((4486336611:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2400648591:ℝ)/250000) ((26765119383:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((17894846273:ℝ)/250000) ((2400648591:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((28504702131:ℝ)/500000) ((17894846273:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((14048919277:ℝ)/200000) ((28504702131:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((30231950903:ℝ)/500000) ((14048919277:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2736215993:ℝ)/125000) ((30231950903:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((81407222959:ℝ)/1000000) ((2736215993:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((102477192409:ℝ)/1000000) ((81407222959:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((141879358943:ℝ)/1000000) ((102477192409:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((10094816519:ℝ)/250000) ((141879358943:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((22855951787:ℝ)/1000000) ((10094816519:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((20772202429:ℝ)/1000000) ((22855951787:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((82550013241:ℝ)/1000000) ((20772202429:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((112524948451:ℝ)/1000000) ((82550013241:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((40483700601:ℝ)/1000000) ((112524948451:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((24273479467:ℝ)/1000000) ((40483700601:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((620791169:ℝ)/31250) ((24273479467:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((17987450129:ℝ)/1000000) ((620791169:ℝ)/31250) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((12145036151:ℝ)/250000) ((17987450129:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((763854449:ℝ)/100000) ((12145036151:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((892418297:ℝ)/100000) ((763854449:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2280868219:ℝ)/500000) ((892418297:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((403872183:ℝ)/1000000) ((2280868219:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((139751251:ℝ)/500000) ((403872183:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((320493:ℝ)/250000) ((139751251:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7550909:ℝ)/1000000) ((320493:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((6609:ℝ)/31250) ((7550909:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((28131:ℝ)/250000) ((6609:ℝ)/31250) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2609:ℝ)/500000) ((28131:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((123:ℝ)/125000) ((2609:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((3:ℝ)/50000) ((123:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/200000) ((3:ℝ)/50000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem n1TailBound (s : ℝ) (hs : |s|≤1/256) : |n1Tail s|≤((10:ℝ)/3) := by
  unfold n1Tail
  apply boundStep _ _ _ ((8813717:ℝ)/500000) ((10:ℝ)/3) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((2187259:ℝ)/125000) ((8813717:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((6441643:ℝ)/500000) ((2187259:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7089779:ℝ)/100000) ((6441643:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((69130517:ℝ)/1000000) ((7089779:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((21074539:ℝ)/250000) ((69130517:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((64900633:ℝ)/1000000) ((21074539:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5158487:ℝ)/50000) ((64900633:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((6174301:ℝ)/20000) ((5158487:ℝ)/50000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((143285827:ℝ)/500000) ((6174301:ℝ)/20000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((941396447:ℝ)/1000000) ((143285827:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((218026071:ℝ)/200000) ((941396447:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((290528449:ℝ)/100000) ((218026071:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1780464419:ℝ)/1000000) ((290528449:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5360663999:ℝ)/1000000) ((1780464419:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((8378345639:ℝ)/1000000) ((5360663999:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((486664347:ℝ)/100000) ((8378345639:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4070541543:ℝ)/250000) ((486664347:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((12985388309:ℝ)/1000000) ((4070541543:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((19549143971:ℝ)/1000000) ((12985388309:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7449943629:ℝ)/200000) ((19549143971:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5293162979:ℝ)/1000000) ((7449943629:ℝ)/200000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((50352870187:ℝ)/1000000) ((5293162979:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((21386301811:ℝ)/500000) ((50352870187:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((793361567:ℝ)/20000) ((21386301811:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((76937480179:ℝ)/1000000) ((793361567:ℝ)/20000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7480805483:ℝ)/1000000) ((76937480179:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((10010341679:ℝ)/125000) ((7480805483:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((59502280011:ℝ)/1000000) ((10010341679:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((12492225681:ℝ)/250000) ((59502280011:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((18463627381:ℝ)/250000) ((12492225681:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((16439148669:ℝ)/500000) ((18463627381:ℝ)/250000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((215024923:ℝ)/2500) ((16439148669:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((22902776091:ℝ)/500000) ((215024923:ℝ)/2500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((8961198519:ℝ)/125000) ((22902776091:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((12886854413:ℝ)/500000) ((8961198519:ℝ)/125000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1569230457:ℝ)/62500) ((12886854413:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((38041108853:ℝ)/1000000) ((1569230457:ℝ)/62500) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((20359560773:ℝ)/1000000) ((38041108853:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((47128406761:ℝ)/1000000) ((20359560773:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((726821191:ℝ)/25000) ((47128406761:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1957274621:ℝ)/100000) ((726821191:ℝ)/25000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4999270771:ℝ)/500000) ((1957274621:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((799701149:ℝ)/1000000) ((4999270771:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((581190909:ℝ)/1000000) ((799701149:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1284101:ℝ)/1000000) ((581190909:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((15390377:ℝ)/1000000) ((1284101:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((7026:ℝ)/15625) ((15390377:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((4539:ℝ)/20000) ((7026:ℝ)/15625) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((5353:ℝ)/500000) ((4539:ℝ)/20000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((197:ℝ)/100000) ((5353:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((61:ℝ)/500000) ((197:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/100000) ((61:ℝ)/500000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/100000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  apply boundStep _ _ _ ((1:ℝ)/1000000) ((1:ℝ)/1000000) hs _ (by norm_num) (by norm_num)
  norm_num
theorem q_factor (s : ℝ) : Q s=1+s*qTail s := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.q_factor_certificate s

theorem k_factor (s : ℝ) : K0 s=1+s*kTail s := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.k_factor_certificate s

theorem dk_factor (s : ℝ) : detK s=s^3*(1/4+s*detKTail s) := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.dk_factor_certificate s

theorem n0_factor (s : ℝ) : N0 s=s^8*(1/2+(1093/256)*s+s^2*n0Tail s) := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.n0_factor_certificate s

theorem n2_factor (s : ℝ) : N2 s=s^8*(7/16+(1161/256)*s+s^2*n2Tail s) := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.n2_factor_certificate s

theorem n1_factor (s : ℝ) : N1 s=s^8*(-113/256+s*n1Tail s) := by
  exact D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeQuinticIntegerCertificate.n1_factor_certificate s

#print axioms q_factor
#print axioms k_factor
#print axioms dk_factor
#print axioms n0_factor
#print axioms n1_factor
#print axioms n2_factor
theorem original_calibrated_quintic_four (s x z u v : ℝ)
    (hs : 0<s) (ht : s≤1/256) :
    0<Q s ∧
    0≤B s 0 0*x*x+2*B s 0 2*x*z+B s 2 2*z*z+
      2*(F0 s*x*u+F1 s*x*v+F2 s*z*u+F3 s*z*v)+
      K0 s*u*u+2*K1 s*u*v+K2 s*v*v := by
  have habs : |s|≤1/256 := by rwa [abs_of_pos hs]
  have qB := abs_le.mp (qTailBound s habs)
  have kB := abs_le.mp (kTailBound s habs)
  have dB := abs_le.mp (detKTailBound s habs)
  have n0B := abs_le.mp (n0TailBound s habs)
  have n2B := abs_le.mp (n2TailBound s habs)
  have n1B := n1TailBound s habs
  have hq : 0<Q s := by
    rw [q_factor]
    have := mul_le_mul_of_nonneg_left qB.1 hs.le
    nlinarith
  have hk : 0<K0 s := by
    rw [k_factor]
    have := mul_le_mul_of_nonneg_left kB.1 hs.le
    nlinarith
  have hdet : 0<detK s := by
    rw [dk_factor]
    have := mul_le_mul_of_nonneg_left dB.1 hs.le
    exact mul_pos (pow_pos hs _) (by nlinarith)
  let n0 := 1/2+(1093/256)*s+s^2*n0Tail s
  let n2 := 7/16+(1161/256)*s+s^2*n2Tail s
  let n1 := -113/256+s*n1Tail s
  have hs2 : s^2≤(1/256:ℝ)^2 := (sq_le_sq₀ hs.le (by norm_num)).2 ht
  have hn0 : 499/1000≤n0 := by
    have := mul_le_mul_of_nonneg_left n0B.1 (sq_nonneg s)
    unfold n0
    nlinarith
  have hn2 : 437/1000≤n2 := by
    have := mul_le_mul_of_nonneg_left n2B.1 (sq_nonneg s)
    unfold n2
    nlinarith
  have hn1 : |n1|≤455/1000 := by
    have hh := abs_add_le (-113/256:ℝ) (s*n1Tail s)
    rw [abs_mul,abs_of_pos hs] at hh
    have hm := mul_le_mul_of_nonneg_left n1B hs.le
    unfold n1
    have hraw : |n1| ≤ 113/256+s*|n1Tail s| := by
      unfold n1
      simpa only [neg_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤113/256)] using hh
    linarith [hraw,hm]
  have hpN0 : 0<N0 s := by
    rw [n0_factor]
    change 0<s^8*n0
    exact mul_pos (pow_pos hs _) (by linarith)
  have hpN : 0<N0 s*N2 s-N1 s^2 := by
    rw [n0_factor,n2_factor,n1_factor]
    change 0 < (s^8*n0)*(s^8*n2)-(s^8*n1)^2
    have he : (s^8*n0)*(s^8*n2)-(s^8*n1)^2 = s^16*(n0*n2-n1*n1) := by ring
    rw [he]
    exact mul_pos (pow_pos hs _) (determinantPositive n0 n1 n2 hn0 hn2 hn1)
  exact ⟨hq, certifiedSchur _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hdet hpN0 hpN⟩

#print axioms original_calibrated_quintic_four

set_option maxHeartbeats 2000000 in
/-- Literal phase-weighted lag-one vanishing, supplying the unit-site-diagonal adapter. -/
theorem actual_lag_one (s : ℝ) : H s 0 1-H s 1 2+H s 2 3+H s 3 0=0 := by
  norm_num [H,A,D,a,h,p,d,u,v,j,f,e,E] <;> ring

/-- The original real phased matrix is positive for the actual coefficient-four witness. -/
theorem literal_calibrated_matrix_psd_four (s x y z w : ℝ) (hs : 0<s) (ht : s≤1/256) :
    0<Q s ∧
    0≤ B s 0 0*x*x+B s 1 1*y*y+B s 2 2*z*z+B s 3 3*w*w+
      2*(B s 0 1*x*y+B s 0 2*x*z+B s 0 3*x*w+B s 1 2*y*z+
        B s 1 3*y*w+B s 2 3*z*w) := by
  have q := original_calibrated_quintic_four s x z ((y+w)/2) ((y-w)/2) hs ht
  refine ⟨q.1,?_⟩
  have e21 : B s 2 1=B s 1 2 := by
    norm_num [B,shifted,sign,H] <;> ring
  have e := q.2
  unfold F0 F1 F2 F3 K0 K1 K2 at e
  rw [e21] at e
  linarith only [e]

theorem literal_calibrated_zero (x y z w : ℝ) :
    Q 0=1 ∧
    0≤ B 0 0 0*x*x+B 0 1 1*y*y+B 0 2 2*z*z+B 0 3 3*w*w+
      2*(B 0 0 1*x*y+B 0 0 2*x*z+B 0 0 3*x*w+B 0 1 2*y*z+
        B 0 1 3*y*w+B 0 2 3*z*w) := by
  norm_num [B,Q,H,A,D,shifted,sign,a,h,p,d,u,v,j,f,e,E]
  nlinarith [sq_nonneg (y+w)]

/-- Real and imaginary coordinates of the literal half-twisted four-site
Fourier chart, using the four signed phases (1,r(1-I),I,r(1+I)).
These definitions are real scalar formulas, not a complex transport theorem. -/
noncomputable def rawSiteReal (r : ℝ) (X : ℕ → ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => X 0+r*(X 1+X 3)
  | 1 => X 0-r*(X 1+X 3)
  | 2 => X 0-r*(X 1+X 3)
  | _ => X 0+r*(X 1+X 3)

noncomputable def rawSiteImag (r : ℝ) (X : ℕ → ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => X 2+r*(-X 1+X 3)
  | 1 => -X 2+r*(-X 1+X 3)
  | 2 => X 2-r*(-X 1+X 3)
  | _ => -X 2-r*(-X 1+X 3)

noncomputable def rawSiteMass (s r : ℝ) (i : Fin 4) : ℝ :=
  (rawSiteReal r (A s) i)^2+(rawSiteImag r (A s) i)^2+
    ((rawSiteReal r (D s) i)^2+(rawSiteImag r (D s) i)^2)/2

/-- The actual phase-weighted lag cancellation enforces identical raw mass
at all four sites in the real half-twisted chart. -/
theorem actual_unit_site_mass (s r : ℝ) (hr : r^2=1/2) (i : Fin 4) :
    rawSiteMass s r i=Q s := by
  have hl := actual_lag_one s
  unfold H at hl
  fin_cases i <;> norm_num [rawSiteMass, rawSiteReal, rawSiteImag, Q, H]
  · linear_combination (2*(A s 1)^2+2*(A s 3)^2+(D s 1)^2+(D s 3)^2)*hr + (2*r)*hl
  · linear_combination (2*(A s 1)^2+2*(A s 3)^2+(D s 1)^2+(D s 3)^2)*hr - (2*r)*hl
  · linear_combination (2*(A s 1)^2+2*(A s 3)^2+(D s 1)^2+(D s 3)^2)*hr - (2*r)*hl
  · linear_combination (2*(A s 1)^2+2*(A s 3)^2+(D s 1)^2+(D s 3)^2)*hr + (2*r)*hl

/-- The complete real phased coefficient-four certificate on the closed
latitude interval: positive mass, equal raw site mass, and positive
semidefinite literal four-coordinate calibrated quadratic form. -/
theorem literal_calibrated_witness_closed (s r : ℝ)
    (hs : 0≤s) (ht : s≤1/256) (hr : r^2=1/2) :
    0<Q s ∧ (∀ i : Fin 4, rawSiteMass s r i=Q s) ∧
    ∀ x y z w : ℝ,
      0≤ B s 0 0*x*x+B s 1 1*y*y+B s 2 2*z*z+B s 3 3*w*w+
        2*(B s 0 1*x*y+B s 0 2*x*z+B s 0 3*x*w+B s 1 2*y*z+
          B s 1 3*y*w+B s 2 3*z*w) := by
  rcases eq_or_lt_of_le hs with hz | hp
  · subst s
    refine ⟨?_, actual_unit_site_mass 0 r hr, ?_⟩
    · rw [(literal_calibrated_zero 0 0 0 0).1]
      norm_num
    · intro x y z w
      exact (literal_calibrated_zero x y z w).2
  · refine ⟨(literal_calibrated_matrix_psd_four s 0 0 0 0 hp ht).1,
      actual_unit_site_mass s r hr, ?_⟩
    intro x y z w
    exact (literal_calibrated_matrix_psd_four s x y z w hp ht).2

#print axioms actual_unit_site_mass
#print axioms literal_calibrated_witness_closed

#print axioms actual_lag_one
#print axioms literal_calibrated_matrix_psd_four
#print axioms literal_calibrated_zero
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoQuintic
