/- GID: D5/S3/Quantum/Foundation/Tiling/FanKadirLiteral
   generality: I
   mirror-B: D5/B/S3/Quantum/Foundation/Tiling/FanKadirLiteral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual orthonormal product-basis counterexample in dimensions 64 by 16 from the Fan–Kadir nonspectral tile. -/

import D5.S3.Quantum.Foundation.Tiling.TilingProductBasis
import D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters
import D5.S3.Quantum.Foundation.Tiling.FanKadirNonTile
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace D5.S3.Quantum.Foundation.Tiling.FanKadirLiteral
open D5.S3.Quantum.Foundation.Tiling.FanKadirNonTile
abbrev G := H × ZMod 2

def pointG (n : ℕ) : G := (point n, ((n / 512) % 2 : ℕ))
def code (x : G) : ℕ :=
  x.1.1.val + 4*x.1.2.1.val + 16*x.1.2.2.1.val + 64*x.1.2.2.2.1.val +
    256*x.1.2.2.2.2.val + 512*x.2.val
/- Fan–Kadir Appendix A data, arXiv:2609.00087v1.
   A codes are T0 followed by T1 with the sixth binary digit set.
   The integer literals store ten-bit mixed-radix group labels from low to high.
   The inverse table below uses the same packing for the pair index 16*i+j.
   All table claims are checked by kernel decide, not trusted as assumptions.
   A decoded: 0, 130, 334, 460, 77, 207, 45, 175, 12, 142, 96, 226, 481, 355, 224, 98, 495, 365, 110, 236, 128, 2, 140, 14, 193, 67, 161, 35, 399, 269, 163, 33, 512, 519, 588, 1001, 941, 536, 568, 977, 1009, 776, 998, 737, 871, 997, 589, 719, 814, 940, 516, 646, 985, 745, 1017, 707, 713, 577, 936, 810, 768, 898, 640, 514
   B decoded: 0, 144, 104, 122, 456, 474, 290, 434, 245, 206, 94, 231, 492, 380, 341, 327 -/
def A (i : Fin 64) : G := pointG ((2292919837287624521702601273215795929261268821123808857246412209600354110121473925050052117614844678686693548030773034796393626009586239866697101002636108054824152374337160213827969483580508160 >>> (10*i.val)) % 1024)
def B (i : Fin 16) : G := pointG ((467185798030370433322455721183097201134244347904 >>> (10*i.val)) % 1024)
def translate (x : Fin 64 × Fin 16) : G := A x.1 + B x.2
def inverse (x : G) : Fin 64 × Fin 16 :=
  let y := (25595241525357972584443490922166108293354428312864773354154571100992876756439329846673956437446544450019228242600220561345967887481999978411171312032834698570030014550574081399917356164171792041406039373308017877380353968448049687778872667454676783390067301394344212287713704524795578133243875740211216409458202052249988391150880322608444874938721621716273134426123105524633624479044316135242436314814259904795103789758762576043455186679125228551863127017500236487793569077787609176108238173603100747167315105486318615129034885470907241729086310525898261244937258407287890462931282113692436440587594445100779655888174015078133437008481532374822226267244544050169021479158957004450183484694481672581961655805739388804198776319117034902331894364026009620817503661709961627143648369578854822415552647351607969939078046124605455516628479948371972758780060702676810473491041317329799601442107027149846138346820345689493689205304640754498028108276984422395738662073968183373296022716668649047636097681891460718235840449373084296011690631931170565155254536073219679973198802743865837261680636773666693570521780652795460916380874790993037452774671458661856047335696782718423028717240316598886208478967132539106101940651081144154077776161211344537927342712804166700657652707108876992501470628357823062702172116358026823043465426643702986257403938721852934585173813106376239145760821549348771593414820973421443020985813852181119173352614241268942857880016793140091789860210781012571882552061896171193505963684125775276507907402179226241382286342943164877881550009660946096426751291666203851545563480837660948405171386226938779178937118595226847396404300842763537157521772082312523802376678729599745543425534393585274020085896672854414740584791997044869556549528258646705690229320819974122076738537291315860777922772730752015880498354238725556094061009621590157458520890221912200200448462055287469377850556847869110318088512879846256105952953451009504116178262457117999764652541930043932384935736098635895513086337081043919212079331513874093977728674767640544868344775201953105609260198502978700280182316663840341473104970372503863611963627986775378517183960501740138080791094274152872983532768707397266411875442325930952516339064193606539286537985186936801714079767740386210427989054083728112014588124403760573385059564036025617994154892406456748669207604586472692166309875689850943576900244746530567824058122684704385720407127918467298872947100722631247095218091182873625422065500857219242297574334154329576427424313110676070761452128045436356318752417165506251953695162360258980673676565326621792415465601846296058272077738060100276075066239234595473820293170630391332391897933882285165540420420376548921061461710765578375327757236005888998449374338034292022108278802804830379869374769689221452685365316382358639004345987642688482132533085751855393474851409660757830092999742776191693502773901314612174990194114057094481004327944924414680810686038194876850370650893456804338602915094215313298549810027948707873901785420784977353073419285066955894427939695769848086518016679919658984183999488 >>> (10*code x)) % 1024
  (Fin.ofNat 64 (y / 16), Fin.ofNat 16 (y % 16))
theorem left_inv : Function.LeftInverse inverse translate := by
  intro x
  have hc : ∀ i : Fin 64, ∀ j : Fin 16, inverse (translate (i,j)) = (i,j) := by
    intro i
    fin_cases i <;> decide
  exact hc x.1 x.2

noncomputable section
abbrev C := D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters.Carrier 4 2
open D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters
def toC : G ≃+ C where
  toFun x := (![x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2.1], ![x.1.2.2.2.2,x.2])
  invFun x := ((x.1 0,x.1 1,x.1 2,x.1 3,x.2 0),x.2 1)
  left_inv x := by rfl
  right_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext j; fin_cases j <;> rfl
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext j; fin_cases j <;> rfl

def charG (x : G) : AddChar G ℂ where
  toFun y := char (toC x) (toC y)
  map_zero_eq_one' := by rw [map_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' y z := by rw [map_add, AddChar.map_add_eq_mul]

theorem charG_add (x y : G) : charG (x+y) = charG x * charG y := by
  ext z
  change char (toC (x+y)) (toC z) = char (toC x) (toC z) * char (toC y) (toC z)
  rw [map_add, char_add, AddChar.mul_apply]

theorem charG_injective : Function.Injective charG := by
  intro x y h
  apply toC.injective
  apply char_injective
  ext z
  obtain ⟨w,rfl⟩ := toC.surjective z
  exact congrArg (fun ψ : AddChar G ℂ => ψ w) h

def dualG : G ≃ AddChar G ℂ :=
  Equiv.ofBijective charG ⟨charG_injective,
    D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters.complete_character_family_surjective charG charG_injective rfl⟩

theorem no_complement (t : Fin 64 → G)
    (h : Function.Bijective (fun x : Fin 64 × Fin 16 => t x.1 + (K x.2, 0))) : False := by
  let T : Set H := {u | ∃ a : Fin 64, t a = (u, 0)}
  apply no_cover T
  · intro p
    obtain ⟨⟨a,i⟩, hi⟩ := h.surjective (p,0)
    have he : t a = ((t a).1, 0) := by
      apply Prod.ext
      · rfl
      · simpa using congrArg Prod.snd hi
    refine ⟨(t a).1, ⟨a, he⟩, i, ?_⟩
    simpa using congrArg Prod.fst hi
  · intro u v hu hv i j hij
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    have he := h.injective (a₁ := (a,i)) (a₂ := (b,j)) (show t a + (K i, 0) = t b + (K j, 0) by
      rw [ha,hb]
      exact Prod.ext hij rfl)
    have hab : a = b := congrArg Prod.fst he
    subst b
    exact congrArg Prod.fst (ha.symm.trans hb)

theorem translate_bijective : Function.Bijective translate := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨left_inv.injective, ?_⟩
  simp [G, H]

def tiling : (Fin 64 × Fin 16) ≃ G := Equiv.ofBijective translate translate_bijective

def KG (i : Fin 16) : G := (K i,0)
theorem KG_injective : Function.Injective KG := by
  intro i j h
  have hK : ∀ i j : Fin 16, K i = K j → i = j := by decide
  exact hK i j (congrArg Prod.fst h)

def phaseRe (x : ZMod 4) : ℤ := if x.val = 0 then 1 else if x.val = 2 then -1 else 0
def phaseIm (x : ZMod 4) : ℤ := if x.val = 1 then 1 else if x.val = 3 then -1 else 0

theorem quarter_re (x : ZMod 4) : (quarter x).re = (phaseRe x : ℝ) := by
  fin_cases x <;> simp (config := {decide := true}) [quarter, phaseRe]
theorem quarter_im (x : ZMod 4) : (quarter x).im = (phaseIm x : ℝ) := by
  fin_cases x <;> simp (config := {decide := true}) [quarter, phaseIm]

def reCoeff (d : G) : ℤ := ∑ a : Fin 64, phaseRe (phase (toC d) (toC (A a)))
def imCoeff (d : G) : ℤ := ∑ a : Fin 64, phaseIm (phase (toC d) (toC (A a)))

theorem char_sum_re (d : G) : (∑ a : Fin 64, charG d (A a)).re = (reCoeff d : ℝ) := by
  simp only [reCoeff, Complex.re_sum, charG, AddChar.coe_mk, char, quarter_re, Int.cast_sum]
theorem char_sum_im (d : G) : (∑ a : Fin 64, charG d (A a)).im = (imCoeff d : ℝ) := by
  simp only [imCoeff, Complex.im_sum, charG, AddChar.coe_mk, char, quarter_im, Int.cast_sum]

theorem integer_forbidden :
    ∀ i j : Fin 16, i ≠ j → reCoeff (KG i - KG j) ≠ 0 ∨ imCoeff (KG i - KG j) ≠ 0 := by
  intro i
  fin_cases i <;> decide

theorem forbidden (i j : Fin 16) (hij : i ≠ j) :
    (∑ a : Fin 64, dualG (KG i - KG j) (A a)) ≠ 0 := by
  intro h
  change (∑ a : Fin 64, charG (KG i - KG j) (A a)) = 0 at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [char_sum_re, Complex.zero_re] at hr
  rw [char_sum_im, Complex.zero_im] at hi
  exact (integer_forbidden i j hij).elim (fun h => h (by exact_mod_cast hr)) (fun h => h (by exact_mod_cast hi))

open D5.S3.Quantum.Foundation.Tiling.TilingProductBasis

theorem nonspectralA : ¬ Spectral A := by
  apply nonspectral_of_no_complement A KG KG_injective dualG charG_add
  · simp [G, H]
  · exact forbidden
  · rintro ⟨t, ht⟩
    exact no_complement t ht

/-- McNulty–Pammer–Weigert Conjecture 2 forward implication is false: this
actual orthonormal product basis has no full orthonormal left subfamily. -/
theorem mcnulty_counterexample :
    (∃ b : OrthonormalBasis G ℂ (EuclideanSpace ℂ (Fin 64 × Fin 16)),
      ∀ i, b i = productVector (restriction A (charG i)) (restriction B (charG i))) ∧
    ¬ ∃ σ : Fin 64 → G, Orthonormal ℂ (fun a => restriction A (charG (σ a))) :=
  nonspectral_tile_product_basis A B tiling (fun _ => rfl) charG charG_injective rfl nonspectralA

end
end D5.S3.Quantum.Foundation.Tiling.FanKadirLiteral
