/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertifiedBranchInputs
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Certified Branch Inputs for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertificateParameters
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay

open Set Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay (scale_deriv gap_deriv radial_value)

namespace NymanTaylor

noncomputable section

private def scaleAtOne (r : ℝ) : ℝ := (30*r^2-33*r+36)/(1-r)
private def radialAtOne (r : ℝ) : ℝ := r*(76-106*r+72*r^2)/(4*(1-r)^2)
private def alphaAtOne (r : ℝ) : ℝ :=
  7*scaleAtOne r-r*((60*r-33)/(1-r)+(30*r^2-33*r+36)/(1-r)^2)
private def gammaAtOne (r : ℝ) : ℝ :=
  let d := 4*(2-r)*(1-r)
  2*((r^2-2*r+4)/d)-r*(((2*r-2)*d-(r^2-2*r+4)*4*(2*r-3))/d^2)

theorem cancellation_source_scalar_forms {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    A = scaleAtOne rho ∧ D = radialAtOne rho ∧ α = alphaAtOne rho ∧ γ = gammaAtOne rho := by
  dsimp only
  have h := radial_root_in_tight_interval hRoot
  have hUnit : rho ∈ Ioo 0 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [radial_value hUnit hRoot,scale_deriv hUnit.2,gap_deriv hUnit.2]
  simp only [anchorScaleCoefficient, leadingGap,scaleAtOne,radialAtOne,alphaAtOne,gammaAtOne,
    mul_one,one_pow, eq_self, and_self]

def contactSlope (rho k : ℝ) : ℝ :=
  let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
  let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
  (k^2*α+γ/k^3)/(2*radialCoefficient rho rho 1)-k^2

def cancellingSlope (rho k : ℝ) : ℝ :=
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
  let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
  let e := k*α-3*γ/(2*k^4)
  contactSlope rho k+(4*k-3*e/(H+D))*k/(2*(D/(H+D))^2)

theorem cancellation_inputs_enclosed {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    (5*anchorScaleCoefficient rho 1) ∈ Icc 819.92961524511549 819.92961524511550 ∧
    radialCoefficient rho rho 1 ∈ Icc 244.11152392380615 244.11152392380616 ∧
    contactSlope rho k ∈ Icc (-0.27635266027315729) (-0.27635266027315728) ∧
    cancellingSlope rho k ∈ Icc 3.66882626577718709 3.66882626577718711 := by
  obtain ⟨hA,hD,hα,hγ⟩ := cancellation_source_scalar_forms hRoot
  have hρ := radial_root_in_tight_interval hRoot
  have hK := balanced_depth_in_tight_interval hRoot hk
  simp only [Set.mem_Icc]
  unfold cancellingSlope contactSlope
  rw [hα,hγ,hA,hD]
  dsimp only [scaleAtOne, radialAtOne, alphaAtOne, gammaAtOne]
  have hStep0 : (Bounds.mk (16444988459126719834053/20000000000000000000000) (3288997691825343966811/4000000000000000000000)).Holds rho :=
    by norm_num [Bounds.Holds] at hρ ⊢; exact hρ
  have hStep1 : (Bounds.mk (50583201703689598531/100000000000000000000) (50583201703689598533/100000000000000000000)).Holds k :=
    by norm_num [Bounds.Holds] at hK ⊢; exact hK
  have hStep2 : (Bounds.mk 1 1).Holds (1 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep3 : (Bounds.mk 2 2).Holds (2 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep4 : (Bounds.mk 3 3).Holds (3 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep5 : (Bounds.mk 4 4).Holds (4 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep6 : (Bounds.mk 5 5).Holds (5 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep7 : (Bounds.mk 7 7).Holds (7 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep8 : (Bounds.mk 30 30).Holds (30 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep9 : (Bounds.mk (1755240670935040755666148286804963/2596148429267413814265248164610048) (3510481341870081511333150446229077/5192296858534827628530496329220096)).Holds (rho*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep0) (by decide +kernel)
  have hStep10 : (Bounds.mk (26328610064025611334992224302074445/1298074214633706907132624082305024) (52657220128051222669997256693436155/2596148429267413814265248164610048)).Holds ((30 : ℝ)*(rho*rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep8 hStep9) (by decide +kernel)
  have hStep11 : (Bounds.mk 33 33).Holds (33 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep12 : (Bounds.mk (140888982159692518945059566431668233/5192296858534827628530496329220096) (140888982159692518945076701011301399/5192296858534827628530496329220096)).Holds ((33 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep11 hStep0) (by decide +kernel)
  have hStep13 : (Bounds.mk (-35574541903590073605107803803003619/5192296858534827628530496329220096) (-35574541903590073605065053044795923/5192296858534827628530496329220096)).Holds (((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho)) :=
    Bounds.of_refines (Bounds.sub_sound hStep10 hStep12) (by decide +kernel)
  have hStep14 : (Bounds.mk 36 36).Holds (36 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep15 : (Bounds.mk (151348145003663721021990064048919837/5192296858534827628530496329220096) (151348145003663721022032814807127533/5192296858534827628530496329220096)).Holds ((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ)) :=
    Bounds.of_refines (Bounds.add_sound hStep13 hStep14) (by decide +kernel)
  have hStep16 : (Bounds.mk (230733440696642369669921801916377/1298074214633706907132624082305024) (461466881393284739340103218675681/2596148429267413814265248164610048)).Holds ((1 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep2 hStep0) (by decide +kernel)
  have hStep17 : (Bounds.mk (851463593091376618306880383574981975/5192296858534827628530496329220096) (212865898272844154576899978738071649/1298074214633706907132624082305024)).Holds (((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep15 (Bounds.inv_sound hStep16 (by decide +kernel))) (by decide +kernel)
  have hStep18 : (Bounds.mk (4257317965456883091534401917874909875/5192296858534827628530496329220096) (1064329491364220772884499893690358245/1298074214633706907132624082305024)).Holds ((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho))) :=
    Bounds.of_refines (Bounds.mul_sound hStep6 hStep17) (by decide +kernel)
  have hStep19 : (Bounds.mk 76 76).Holds (76 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep20 : (Bounds.mk 106 106).Holds (106 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep21 : (Bounds.mk (226276244074657681942065364269042921/2596148429267413814265248164610048) (56569061018664420485523220860598289/649037107316853453566312041152512)).Holds ((106 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep20 hStep0) (by decide +kernel)
  have hStep22 : (Bounds.mk (-7242240862583558014483505733007377/649037107316853453566312041152512) (-28968963450334232057906503758679273/2596148429267413814265248164610048)).Holds ((76 : ℝ)-((106 : ℝ)*rho)) :=
    Bounds.of_refines (Bounds.sub_sound hStep19 hStep21) (by decide +kernel)
  have hStep23 : (Bounds.mk 72 72).Holds (72 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep24 : (Bounds.mk (1755240670935040755666148286804963/2596148429267413814265248164610048) (3510481341870081511333150446229077/5192296858534827628530496329220096)).Holds (rho*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep0) (by decide +kernel)
  have hStep25 : (Bounds.mk (15797166038415366800995334581244667/324518553658426726783156020576256) (31594332076830733601998354016061693/649037107316853453566312041152512)).Holds ((72 : ℝ)*(rho*rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep23 hStep24) (by decide +kernel)
  have hStep26 : (Bounds.mk (24352091214247175587507163429481957/649037107316853453566312041152512) (97408364856988702350086912305567499/2596148429267413814265248164610048)).Holds (((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))) :=
    Bounds.of_refines (Bounds.add_sound hStep22 hStep25) (by decide +kernel)
  have hStep27 : (Bounds.mk (160187943589558396746965907414972201/5192296858534827628530496329220096) (160187943589558396747081195268081541/5192296858534827628530496329220096)).Holds (rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho)))) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep26) (by decide +kernel)
  have hStep28 : (Bounds.mk (230733440696642369669921801916377/1298074214633706907132624082305024) (461466881393284739340103218675681/2596148429267413814265248164610048)).Holds ((1 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep2 hStep0) (by decide +kernel)
  have hStep29 : (Bounds.mk (41013002227098210040507133084999/1298074214633706907132624082305024) (82026004454196420081106559546277/2596148429267413814265248164610048)).Holds (((1 : ℝ)-rho)*((1 : ℝ)-rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep28 hStep28) (by decide +kernel)
  have hStep30 : (Bounds.mk (41013002227098210040507133084999/324518553658426726783156020576256) (82026004454196420081106559546277/649037107316853453566312041152512)).Holds ((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))) :=
    Bounds.of_refines (Bounds.mul_sound hStep5 hStep29) (by decide +kernel)
  have hStep31 : (Bounds.mk (1267499498801728115000023582912708521/5192296858534827628530496329220096) (158437437350216014375295245264381777/649037107316853453566312041152512)).Holds ((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep27 (Bounds.inv_sound hStep30 (by decide +kernel))) (by decide +kernel)
  have hStep32 : (Bounds.mk (5960245151639636328148162685024873825/5192296858534827628530496329220096) (1490061287909909082038299851166501543/1298074214633706907132624082305024)).Holds ((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho))) :=
    Bounds.of_refines (Bounds.mul_sound hStep7 hStep17) (by decide +kernel)
  have hStep33 : (Bounds.mk 60 60).Holds (60 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep34 : (Bounds.mk (256161785744895488991017393512124061/5192296858534827628530496329220096) (256161785744895488991048547293275271/5192296858534827628530496329220096)).Holds ((60 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep33 hStep0) (by decide +kernel)
  have hStep35 : (Bounds.mk 33 33).Holds (33 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep36 : (Bounds.mk (84815989413246177249511014647860893/5192296858534827628530496329220096) (84815989413246177249542168429012103/5192296858534827628530496329220096)).Holds (((60 : ℝ)*rho)-(33 : ℝ)) :=
    Bounds.of_refines (Bounds.sub_sound hStep34 hStep35) (by decide +kernel)
  have hStep37 : (Bounds.mk (230733440696642369669921801916377/1298074214633706907132624082305024) (461466881393284739340103218675681/2596148429267413814265248164610048)).Holds ((1 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep2 hStep0) (by decide +kernel)
  have hStep38 : (Bounds.mk (238581474175499667473723559801865501/2596148429267413814265248164610048) (477162948350999334947890831670932805/5192296858534827628530496329220096)).Holds ((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho)) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep36 (Bounds.inv_sound hStep37 (by decide +kernel))) (by decide +kernel)
  have hStep39 : (Bounds.mk (230733440696642369669921801916377/1298074214633706907132624082305024) (461466881393284739340103218675681/2596148429267413814265248164610048)).Holds ((1 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep2 hStep0) (by decide +kernel)
  have hStep40 : (Bounds.mk (41013002227098210040507133084999/1298074214633706907132624082305024) (82026004454196420081106559546277/2596148429267413814265248164610048)).Holds (((1 : ℝ)-rho)*((1 : ℝ)-rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep39 hStep39) (by decide +kernel)
  have hStep41 : (Bounds.mk (2395107816955825136707337934547944811/2596148429267413814265248164610048) (4790215633911650273421418761077637997/5192296858534827628530496329220096)).Holds (((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep15 (Bounds.inv_sound hStep40 (by decide +kernel))) (by decide +kernel)
  have hStep42 : (Bounds.mk (329211161391415600522632686793726289/324518553658426726783156020576256) (2633689291131324804184654796374285401/2596148429267413814265248164610048)).Holds (((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))) :=
    Bounds.of_refines (Bounds.add_sound hStep38 hStep41) (by decide +kernel)
  have hStep43 : (Bounds.mk (541387374969753351600716448809597389/649037107316853453566312041152512) (4331098999758026812812167509367270329/5192296858534827628530496329220096)).Holds (rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep42) (by decide +kernel)
  have hStep44 : (Bounds.mk (203643268985201189416999396957200437/649037107316853453566312041152512) (407286537970402378836866953547306765/1298074214633706907132624082305024)).Holds (((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))) :=
    Bounds.of_refines (Bounds.sub_sound hStep32 hStep43) (by decide +kernel)
  have hStep45 : (Bounds.mk (1528807655330349276802545884221401/1298074214633706907132624082305024) (3057615310660698553605351383285729/2596148429267413814265248164610048)).Holds ((2 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep3 hStep0) (by decide +kernel)
  have hStep46 : (Bounds.mk (1528807655330349276802545884221401/324518553658426726783156020576256) (3057615310660698553605351383285729/649037107316853453566312041152512)).Holds ((4 : ℝ)*((2 : ℝ)-rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep5 hStep45) (by decide +kernel)
  have hStep47 : (Bounds.mk (230733440696642369669921801916377/1298074214633706907132624082305024) (461466881393284739340103218675681/2596148429267413814265248164610048)).Holds ((1 : ℝ)-rho) :=
    Bounds.of_refines (Bounds.sub_sound hStep2 hStep0) (by decide +kernel)
  have hStep48 : (Bounds.mk (4347943086779849275366862960022017/5192296858534827628530496329220096) (271746442923740579710604889110979/324518553658426726783156020576256)).Holds (((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)) :=
    Bounds.of_refines (Bounds.mul_sound hStep46 hStep47) (by decide +kernel)
  have hStep49 : (Bounds.mk (1755240670935040755666148286804963/2596148429267413814265248164610048) (3510481341870081511333150446229077/5192296858534827628530496329220096)).Holds (rho*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep0) (by decide +kernel)
  have hStep50 : (Bounds.mk (2134681547874129074925144945934367/1298074214633706907132624082305024) (1067340773937064537462702280388647/649037107316853453566312041152512)).Holds ((2 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep0) (by decide +kernel)
  have hStep51 : (Bounds.mk (-2514122424813217394184660834749625/2596148429267413814265248164610048) (-5028244849626434788367429337508391/5192296858534827628530496329220096)).Holds ((rho*rho)-((2 : ℝ)*rho)) :=
    Bounds.of_refines (Bounds.sub_sound hStep49 hStep50) (by decide +kernel)
  have hStep52 : (Bounds.mk 4 4).Holds (4 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep53 : (Bounds.mk (7870471292256437862876331823690567/2596148429267413814265248164610048) (15740942584512875725754555979371993/5192296858534827628530496329220096)).Holds (((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ)) :=
    Bounds.of_refines (Bounds.add_sound hStep51 hStep52) (by decide +kernel)
  have hStep54 : (Bounds.mk (18797772901042032064271216975262769/5192296858534827628530496329220096) (1174860806315127004017853014396221/324518553658426726783156020576256)).Holds ((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep53 (Bounds.inv_sound hStep48 (by decide +kernel))) (by decide +kernel)
  have hStep55 : (Bounds.mk (18797772901042032064271216975262769/2596148429267413814265248164610048) (1174860806315127004017853014396221/162259276829213363391578010288128)).Holds ((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep54) (by decide +kernel)
  have hStep56 : (Bounds.mk (2134681547874129074925144945934367/1298074214633706907132624082305024) (1067340773937064537462702280388647/649037107316853453566312041152512)).Holds ((2 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep0) (by decide +kernel)
  have hStep57 : (Bounds.mk 2 2).Holds (2 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep58 : (Bounds.mk (-461466881393284739340103218675681/1298074214633706907132624082305024) (-230733440696642369669921801916377/649037107316853453566312041152512)).Holds (((2 : ℝ)*rho)-(2 : ℝ)) :=
    Bounds.of_refines (Bounds.sub_sound hStep56 hStep57) (by decide +kernel)
  have hStep59 : (Bounds.mk (-772849392628127903687553102788485/2596148429267413814265248164610048) (-193212348157031975921654473341891/649037107316853453566312041152512)).Holds ((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))) :=
    Bounds.of_refines (Bounds.mul_sound hStep58 hStep48) (by decide +kernel)
  have hStep60 : (Bounds.mk (7870471292256437862876331823690567/649037107316853453566312041152512) (15740942584512875725754555979371993/1298074214633706907132624082305024)).Holds ((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ)) :=
    Bounds.of_refines (Bounds.mul_sound hStep53 hStep5) (by decide +kernel)
  have hStep61 : (Bounds.mk (2134681547874129074925144945934367/1298074214633706907132624082305024) (1067340773937064537462702280388647/649037107316853453566312041152512)).Holds ((2 : ℝ)*rho) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep0) (by decide +kernel)
  have hStep62 : (Bounds.mk 3 3).Holds (3 : ℝ) :=
    by norm_num [Bounds.Holds]
  have hStep63 : (Bounds.mk (-1759541096026991646472727300980705/1298074214633706907132624082305024) (-879770548013495823236233843068889/649037107316853453566312041152512)).Holds (((2 : ℝ)*rho)-(3 : ℝ)) :=
    Bounds.of_refines (Bounds.sub_sound hStep61 hStep62) (by decide +kernel)
  have hStep64 : (Bounds.mk (-85347463358918283477421793877563407/5192296858534827628530496329220096) (-5334216459932392717337433805669105/324518553658426726783156020576256)).Holds (((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))) :=
    Bounds.of_refines (Bounds.mul_sound hStep60 hStep63) (by decide +kernel)
  have hStep65 : (Bounds.mk (41900882286831013835011917342564355/2596148429267413814265248164610048) (83801764573662027670048558090828279/5192296858534827628530496329220096)).Holds (((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ)))) :=
    Bounds.of_refines (Bounds.sub_sound hStep59 hStep64) (by decide +kernel)
  have hStep66 : (Bounds.mk (56888988633476430455559615678905/81129638414606681695789005144064) (910223818135622887290132579236889/1298074214633706907132624082305024)).Holds ((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))) :=
    Bounds.of_refines (Bounds.mul_sound hStep48 hStep48) (by decide +kernel)
  have hStep67 : (Bounds.mk (119510067267506768677620866859376393/5192296858534827628530496329220096) (119510067267506768677810889048761143/5192296858534827628530496329220096)).Holds ((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep65 (Bounds.inv_sound hStep66 (by decide +kernel))) (by decide +kernel)
  have hStep68 : (Bounds.mk (3070846370255635582030717456196723/162259276829213363391578010288128) (49133541924090169312575577620296199/2596148429267413814265248164610048)).Holds (rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep0 hStep67) (by decide +kernel)
  have hStep69 : (Bounds.mk (-15167884511524068624152180322516715/1298074214633706907132624082305024) (-947992781970254289006432220900251/81129638414606681695789005144064)).Holds (((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))) :=
    Bounds.of_refines (Bounds.sub_sound hStep55 hStep68) (by decide +kernel)
  have hStep70 : (Bounds.mk (332133095242234176188681095402185/1298074214633706907132624082305024) (664266190484468352429890790664511/2596148429267413814265248164610048)).Holds (k*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep1 hStep1) (by decide +kernel)
  have hStep71 : (Bounds.mk (52105394661419713897757487868486541/649037107316853453566312041152512) (104210789322839427804489583194642901/1298074214633706907132624082305024)).Holds ((k*k)*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep70 hStep44) (by decide +kernel)
  have hStep72 : (Bounds.mk (332133095242234176188681095402185/1298074214633706907132624082305024) (664266190484468352429890790664511/2596148429267413814265248164610048)).Holds (k*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep1 hStep1) (by decide +kernel)
  have hStep73 : (Bounds.mk (84001776745543397365438117056647/649037107316853453566312041152512) (336007106982173589501608439655657/2596148429267413814265248164610048)).Holds ((k*k)*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep72 hStep1) (by decide +kernel)
  have hStep74 : (Bounds.mk (-468776745867960426045378912549882613/5192296858534827628530496329220096) (-468776745867960425988251706011207687/5192296858534827628530496329220096)).Holds ((((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))/((k*k)*k)) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep69 (Bounds.inv_sound hStep73 (by decide +kernel))) (by decide +kernel)
  have hStep75 : (Bounds.mk (-51933588576602714863319009601990285/5192296858534827628530496329220096) (-51933588576602714770293373232636083/5192296858534827628530496329220096)).Holds (((k*k)*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))+((((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))/((k*k)*k))) :=
    Bounds.of_refines (Bounds.add_sound hStep71 hStep74) (by decide +kernel)
  have hStep76 : (Bounds.mk (1267499498801728115000023582912708521/2596148429267413814265248164610048) (158437437350216014375295245264381777/324518553658426726783156020576256)).Holds ((2 : ℝ)*((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep31) (by decide +kernel)
  have hStep77 : (Bounds.mk (-106372668815120338692728876713377/5192296858534827628530496329220096) (-53186334407560169250996708583655/2596148429267413814265248164610048)).Holds ((((k*k)*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))+((((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))/((k*k)*k)))/((2 : ℝ)*((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep75 (Bounds.inv_sound hStep76 (by decide +kernel))) (by decide +kernel)
  have hStep78 : (Bounds.mk (332133095242234176188681095402185/1298074214633706907132624082305024) (664266190484468352429890790664511/2596148429267413814265248164610048)).Holds (k*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep1 hStep1) (by decide +kernel)
  have hStep79 : (Bounds.mk (-1434905049784057043552510458042399/5192296858534827628530496329220096) (-717452524892028521628358899388025/2596148429267413814265248164610048)).Holds (((((k*k)*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))+((((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))/((k*k)*k)))/((2 : ℝ)*((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))-(k*k)) :=
    Bounds.of_refines (Bounds.sub_sound hStep77 hStep78) (by decide +kernel)
  have hStep80 : (Bounds.mk (824074284054171838836465765942147975/5192296858534827628530496329220096) (412037142027085919437425958434483263/2596148429267413814265248164610048)).Holds (k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep1 hStep44) (by decide +kernel)
  have hStep81 : (Bounds.mk (-45503653534572205872456540967550145/1298074214633706907132624082305024) (-2843978345910762867019296662700753/81129638414606681695789005144064)).Holds ((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep4 hStep69) (by decide +kernel)
  have hStep82 : (Bounds.mk (332133095242234176188681095402185/1298074214633706907132624082305024) (664266190484468352429890790664511/2596148429267413814265248164610048)).Holds (k*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep1 hStep1) (by decide +kernel)
  have hStep83 : (Bounds.mk (84001776745543397365438117056647/649037107316853453566312041152512) (336007106982173589501608439655657/2596148429267413814265248164610048)).Holds ((k*k)*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep82 hStep1) (by decide +kernel)
  have hStep84 : (Bounds.mk (84981576331762481542419035273217/1298074214633706907132624082305024) (169963152663524963111718639105009/2596148429267413814265248164610048)).Holds (((k*k)*k)*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep83 hStep1) (by decide +kernel)
  have hStep85 : (Bounds.mk (84981576331762481542419035273217/649037107316853453566312041152512) (169963152663524963111718639105009/1298074214633706907132624082305024)).Holds ((2 : ℝ)*(((k*k)*k)*k)) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep84) (by decide +kernel)
  have hStep86 : (Bounds.mk (-1390115878629032974065328540233950471/5192296858534827628530496329220096) (-86882242414314560865059958470102063/324518553658426726783156020576256)).Holds (((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep81 (Bounds.inv_sound hStep85 (by decide +kernel))) (by decide +kernel)
  have hStep87 : (Bounds.mk (2214190162683204812677425101463780983/5192296858534827628530496329220096) (2214190162683204812940180457102916997/5192296858534827628530496329220096)).Holds ((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))) :=
    Bounds.of_refines (Bounds.sub_sound hStep80 hStep86) (by decide +kernel)
  have hStep88 : (Bounds.mk (5252859986014020865409135705052281/2596148429267413814265248164610048) (10505719972028041731233655158787349/5192296858534827628530496329220096)).Holds ((4 : ℝ)*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep5 hStep1) (by decide +kernel)
  have hStep89 : (Bounds.mk (6642570488049614438032275304391342949/5192296858534827628530496329220096) (6642570488049614438820541371308750991/5192296858534827628530496329220096)).Holds ((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep4 hStep87) (by decide +kernel)
  have hStep90 : (Bounds.mk (1381204366064652801633606375196904599/1298074214633706907132624082305024) (1381204366064652801635090384219121799/1298074214633706907132624082305024)).Holds (((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))) :=
    Bounds.of_refines (Bounds.add_sound hStep18 hStep31) (by decide +kernel)
  have hStep91 : (Bounds.mk (6242776001346950198951786982052087/5192296858534827628530496329220096) (6242776001346950199699317338177219/5192296858534827628530496329220096)).Holds (((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep89 (Bounds.inv_sound hStep90 (by decide +kernel))) (by decide +kernel)
  have hStep92 : (Bounds.mk (4262943970681091531118954071927343/5192296858534827628530496329220096) (2131471985340545766140934088367631/2596148429267413814265248164610048)).Holds (((4 : ℝ)*k)-(((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))) :=
    Bounds.of_refines (Bounds.sub_sound hStep88 hStep91) (by decide +kernel)
  have hStep93 : (Bounds.mk (2156333547204890911067121428960301/5192296858534827628530496329220096) (1078166773602445455870309747824785/2596148429267413814265248164610048)).Holds ((((4 : ℝ)*k)-(((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))*k) :=
    Bounds.of_refines (Bounds.mul_sound hStep92 hStep1) (by decide +kernel)
  have hStep94 : (Bounds.mk (1381204366064652801633606375196904599/1298074214633706907132624082305024) (1381204366064652801635090384219121799/1298074214633706907132624082305024)).Holds (((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))) :=
    Bounds.of_refines (Bounds.add_sound hStep18 hStep31) (by decide +kernel)
  have hStep95 : (Bounds.mk (1191212869637464715726444295614061/5192296858534827628530496329220096) (595606434818732357864960905846947/2596148429267413814265248164610048)).Holds (((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep31 (Bounds.inv_sound hStep94 (by decide +kernel))) (by decide +kernel)
  have hStep96 : (Bounds.mk (273287167404048680370996501379209/5192296858534827628530496329220096) (273287167404048680372592119665887/5192296858534827628530496329220096)).Holds ((((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))*(((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep95 hStep95) (by decide +kernel)
  have hStep97 : (Bounds.mk (273287167404048680370996501379209/2596148429267413814265248164610048) (273287167404048680372592119665887/2596148429267413814265248164610048)).Holds ((2 : ℝ)*((((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))*(((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))) :=
    Bounds.of_refines (Bounds.mul_sound hStep3 hStep96) (by decide +kernel)
  have hStep98 : (Bounds.mk (5121135036022252048621539050216995/1298074214633706907132624082305024) (20484540144089008201003792838246717/5192296858534827628530496329220096)).Holds (((((4 : ℝ)*k)-(((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))*k)/((2 : ℝ)*((((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))*(((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))))) :=
    by rw [div_eq_mul_inv]; exact Bounds.of_refines (Bounds.mul_sound hStep93 (Bounds.inv_sound hStep97 (by decide +kernel))) (by decide +kernel)
  have hStep99 : (Bounds.mk (19049635094304951150933645742825581/5192296858534827628530496329220096) (19049635094304951157747075039470667/5192296858534827628530496329220096)).Holds ((((((k*k)*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))+((((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))))/((k*k)*k)))/((2 : ℝ)*((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))-(k*k))+(((((4 : ℝ)*k)-(((3 : ℝ)*((k*(((7 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))-(rho*(((((60 : ℝ)*rho)-(33 : ℝ))/((1 : ℝ)-rho))+(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))-(((3 : ℝ)*(((2 : ℝ)*((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))/(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))))-(rho*((((((2 : ℝ)*rho)-(2 : ℝ))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))-(((((rho*rho)-((2 : ℝ)*rho))+(4 : ℝ))*(4 : ℝ))*(((2 : ℝ)*rho)-(3 : ℝ))))/((((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho))*(((4 : ℝ)*((2 : ℝ)-rho))*((1 : ℝ)-rho)))))))/((2 : ℝ)*(((k*k)*k)*k)))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))*k)/((2 : ℝ)*((((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))))*(((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho))))/(((5 : ℝ)*(((((30 : ℝ)*(rho*rho))-((33 : ℝ)*rho))+(36 : ℝ))/((1 : ℝ)-rho)))+((rho*(((76 : ℝ)-((106 : ℝ)*rho))+((72 : ℝ)*(rho*rho))))/((4 : ℝ)*(((1 : ℝ)-rho)*((1 : ℝ)-rho)))))))))) :=
    Bounds.of_refines (Bounds.add_sound hStep79 hStep98) (by decide +kernel)
  have hH := Bounds.of_refines hStep18 (J := ⟨819.92961524511549,819.92961524511550⟩) (by decide +kernel)
  have hD' := Bounds.of_refines hStep31 (J := ⟨244.11152392380615,244.11152392380616⟩) (by decide +kernel)
  have hS := Bounds.of_refines hStep79 (J := ⟨-0.27635266027315729,-0.27635266027315728⟩) (by decide +kernel)
  have hL := Bounds.of_refines hStep99 (J := ⟨3.66882626577718709,3.66882626577718711⟩) (by decide +kernel)
  simpa only [Bounds.Holds, pow_succ, pow_zero, one_mul, Rat.cast_ofScientific,
    Rat.cast_neg] using And.intro hH (And.intro hD' (And.intro hS hL))



end
end NymanTaylor
