/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersQuartetDependence
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersQuartetDependence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Transported constant modes and literal relative chirps exclude all mixed dependence patterns. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersTwoChirpInterference
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination
import D5.S3.Quantum.FourierCircuit.Axial.KramersConstantFaceModes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersQuartetDependence

open KramersCommonPhaseAutocorrelation KramersTwoChirpInterference KramersTripleVandermonde KramersConstantFaceModes

def constantMass (a : Fin 3 → ℂ) : Prop :=
  ∀ i, Complex.normSq (a i) = Complex.normSq (a 0)

def distinctMass (a : Fin 3 → ℂ) : Prop :=
  ∀ i j, i ≠ j → Complex.normSq (a i) ≠ Complex.normSq (a j)

def repeatedMass (a : Fin 3 → ℂ) : Prop :=
  ∃ i j, i ≠ j ∧ Complex.normSq (a i) = Complex.normSq (a j)

/-- An actual repeated profile collinear with a distinct profile is constant. -/
theorem mixed_anchor_constant (a b : Fin 3 → ℂ)
    (ha : repeatedMass a) (hb : distinctMass b)
    (hcol : ∃ t : ℝ, ∀ i,
      Complex.normSq (a i) - Complex.normSq (a 0) =
        t * (Complex.normSq (b i) - Complex.normSq (b 0))) :
    constantMass a := by
  obtain ⟨i,j,hij,he⟩ := ha
  obtain ⟨t,ht⟩ := hcol
  have hz : t * (Complex.normSq (b i) - Complex.normSq (b j)) = 0 := by
    linarith only [ht i, ht j, he]
  have ht0 : t = 0 :=
    (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hb i j hij))
  intro k
  have h := ht k
  rw [ht0,zero_mul] at h
  exact sub_eq_zero.mp h

/-- Exact mass correspondence allowing the genuine row permutation and
component - complement gauge choices. -/
def massEquivalent (a b : Fin 3 → ℂ) : Prop :=
  ∃ e : Equiv.Perm (Fin 3), ∃ flip : Bool, ∀ i,
    Complex.normSq (b i) =
      if flip then 1 - Complex.normSq (a (e i)) else Complex.normSq (a (e i))

private theorem const_equiv {a b : Fin 3 → ℂ}
    (ha : constantMass a) (he : massEquivalent a b) : constantMass b := by
  obtain ⟨e,flip,h⟩ := he
  intro i
  rw [h i,h 0,ha (e i),ha (e 0)]

private theorem dist_equiv {a b : Fin 3 → ℂ}
    (ha : distinctMass a) (he : massEquivalent a b) : distinctMass b := by
  obtain ⟨e,flip,h⟩ := he
  intro i j hij heq
  rw [h i,h j] at heq
  have hne : e i ≠ e j := fun q => hij (e.injective q)
  apply ha (e i) (e j) hne
  cases flip <;> simp at heq
  all_goals linarith

/-- Actual four complex component rows in a common reference chart,
with literal relative first - component mass correspondence. -/
structure RelativeWitness (x y z : Fin 3 → ℂ) where
  a : Fin 3 → ℂ
  b : Fin 3 → ℂ
  c : Fin 3 → ℂ
  d : Fin 3 → ℂ
  ex : massEquivalent x a
  ey : massEquivalent y c
  ez : massEquivalent z (firstRelative a b c d 1 1 1 1)
  unitA : ∀ i, Complex.normSq (a i) + Complex.normSq (b i) = 1
  unitC : ∀ i, Complex.normSq (c i) + Complex.normSq (d i) = 1
  flatA : cross a a = 0
  flatB : cross b b = 0
  flatC : cross c c = 0
  flatD : cross d d = 0
  flatR : cross (firstRelative a b c d 1 1 1 1)
    (firstRelative a b c d 1 1 1 1) = 0

/-- Two constant incident actual profiles exclude a distinct third
using the protected boundary - inclusive two - chirp obstruction. -/
theorem relative_constant_contradiction (w : ℂ) (x y z : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwi : w.im ≠ 0)
    (hx : constantMass x) (hy : constantMass y)
    (hz : distinctMass z) (W : RelativeWitness x y z) : False := by
  have ha : constantMass W.a := const_equiv hx W.ex
  have hc : constantMass W.c := const_equiv hy W.ey
  have hb : constantMass W.b := by
    intro i
    linarith only [W.unitA i,W.unitA 0,ha i]
  have hd : constantMass W.d := by
    intro i
    linarith only [W.unitC i,W.unitC 0,hc i]
  exact actual_all_constant_flat_relative_mass_obstruction w W.a W.b W.c W.d
    hw hcw hwi ha hb hc hd W.flatA W.flatB W.flatC W.flatD
    (dist_equiv hz W.ez) W.flatR

private theorem not_repeated_distinct {a : Fin 3 → ℂ}
    (h : ¬ repeatedMass a) : distinctMass a := by
  intro i j hij heq
  exact h ⟨i,j,hij,heq⟩

private theorem remaining_two (i j : Fin 4) (h : i ≠ j) :
    ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  fin_cases i <;> fin_cases j <;> simp at h <;> decide

/-- Four - face dependence dichotomy from actual collinear profile data,
the written pure - complex boundary, and actual relative Fourier witnesses. -/
theorem quartet_dependence_dichotomy (w : ℂ)
    (p : Fin 4 → Fin 4 → Fin 3 → ℂ) (dep : Fin 4 → Bool)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwi : w.im ≠ 0)
    (hdep : ∀ i f, i ≠ f → (dep f = true ↔ repeatedMass (p i f)))
    (hcol : ∀ i f g, i ≠ f → i ≠ g → f ≠ g → dep f = true → dep g = false →
      ∃ t : ℝ, ∀ k, Complex.normSq (p i f k) - Complex.normSq (p i f 0) =
        t * (Complex.normSq (p i g k) - Complex.normSq (p i g 0)))
    (hpure : ∀ f, (∀ i, i ≠ f → constantMass (p i f)) → ∀ j, dep j = true)
    (hrel : ∀ i f g h, i ≠ f → i ≠ g → i ≠ h → f ≠ g → f ≠ h → g ≠ h →
      Nonempty (RelativeWitness (p i f) (p i g) (p i h))) :
    (∀ f, dep f = true) ∨ (∀ f, dep f = false) := by
  have hmix : ∀ i f g, i ≠ f → i ≠ g → f ≠ g → dep f = true → dep g = false →
      constantMass (p i f) := by
    intro i f g hif hig hfg hf hg
    have hr := (hdep i f hif).mp hf
    have hn : ¬ repeatedMass (p i g) := by
      intro h
      have hh := (hdep i g hig).mpr h
      rw [hg] at hh
      contradiction
    exact mixed_anchor_constant (p i f) (p i g) hr (not_repeated_distinct hn)
      (hcol i f g hif hig hfg hf hg)
  by_cases ha : ∀ f, dep f = true
  · exact Or.inl ha
  by_cases hb : ∀ f, dep f = false
  · exact Or.inr hb
  exfalso
  push Not at ha hb
  obtain ⟨f0,h0'⟩ := ha
  obtain ⟨f1,h1'⟩ := hb
  have h0 : dep f0 = false := by cases h : dep f0 <;> simp_all
  have h1 : dep f1 = true := by cases h : dep f1 <;> simp_all
  have h01 : f0 ≠ f1 := by
    intro h
    rw [h] at h0
    rw [h1] at h0
    contradiction
  by_cases htwo : ∃ f2, f2 ≠ f0 ∧ dep f2 = false
  · obtain ⟨f2,h20,h2⟩ := htwo
    have h12 : f1 ≠ f2 := by
      intro he
      rw [he,h2] at h1
      contradiction
    have hc : ∀ i, i ≠ f1 → constantMass (p i f1) := by
      intro i hif
      by_cases hi : i = f0
      · subst i
        exact hmix f0 f1 f2 hif (Ne.symm h20) h12 h1 h2
      · exact hmix i f1 f0 hif hi (Ne.symm h01) h1 h0
    have hall := hpure f1 hc f0
    rw [h0] at hall
    contradiction
  · push Not at htwo
    have ht : ∀ f, f ≠ f0 → dep f = true := by
      intro f hf
      have hn := htwo f hf
      cases he : dep f <;> simp_all
    obtain ⟨j,k,hjk,hji,hj0,hki,hk0⟩ := remaining_two f1 f0 (Ne.symm h01)
    have hj := ht j hj0
    have hk := ht k hk0
    have hcx := hmix f1 j f0 (Ne.symm hji) (Ne.symm h01) hj0 hj h0
    have hcy := hmix f1 k f0 (Ne.symm hki) (Ne.symm h01) hk0 hk h0
    have hnr : ¬ repeatedMass (p f1 f0) := by
      intro hr
      have hh := (hdep f1 f0 (Ne.symm h01)).mpr hr
      rw [h0] at hh
      contradiction
    obtain ⟨W⟩ := hrel f1 j k f0 (Ne.symm hji) (Ne.symm hki) (Ne.symm h01)
      hjk hj0 hk0
    exact relative_constant_contradiction w (p f1 j) (p f1 k) (p f1 f0)
      hw hcw hwi hcx hcy (not_repeated_distinct hnr) W


open KramersAnchorShapeElimination in
private theorem constant_variance_zero (a : Fin 3 → ℂ) (h : constantMass a) :
    profileVariance a = 0 := by
  unfold profileVariance profileMean
  rw [h 1,h 2]
  ring

/-- The actual constant - row complementary mode squares, signed offset
transport up to complement, and common - norm variance transition. -/
structure ConstantFaceModes (w : ℂ) (a b c : Fin 3 → ℂ) where
  q : Fin 3 → ℂ
  unit : ∀ i, Complex.normSq (a i) + Complex.normSq (q i) = 1
  flatA : cross a a = 0
  flatQ : cross q q = 0
  offsetB : (KramersAnchorShapeElimination.profileOffset b) ^ 2 = ((Complex.normSq (directedCubeCoefficient q w) - Complex.normSq (directedCubeCoefficient q (conj w))) - (Complex.normSq (directedCubeCoefficient a w) - Complex.normSq (directedCubeCoefficient a (conj w)))) ^ 2
  offsetC : (KramersAnchorShapeElimination.profileOffset c) ^ 2 = ((Complex.normSq (directedCubeCoefficient q w) - Complex.normSq (directedCubeCoefficient q (conj w))) + (Complex.normSq (directedCubeCoefficient a w) - Complex.normSq (directedCubeCoefficient a (conj w)))) ^ 2
  varianceB : KramersAnchorShapeElimination.profileVariance b -
    KramersAnchorShapeElimination.profileVariance a =
      3 * ((KramersAnchorShapeElimination.profileOffset b) ^ 2 -
        (KramersAnchorShapeElimination.profileOffset a) ^ 2) / 2
  varianceC : KramersAnchorShapeElimination.profileVariance c -
    KramersAnchorShapeElimination.profileVariance a =
      3 * ((KramersAnchorShapeElimination.profileOffset c) ^ 2 -
        (KramersAnchorShapeElimination.profileOffset a) ^ 2) / 2

/-- Three constant actual anchor profiles force a pure component under
the literal transported mode - square and variance identities. -/
theorem constant_face_pure (w : ℂ) (a b c : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwn : Complex.normSq w = 1)
    (ha : constantMass a) (hb : constantMass b) (hc : constantMass c)
    (M : ConstantFaceModes w a b c) :
    Complex.normSq (a 0) = 0 ∨ Complex.normSq (a 0) = 1 := by
  have hvA := constant_variance_zero a ha
  have hvB := constant_variance_zero b hb
  have hvC := constant_variance_zero c hc
  have heB := M.varianceB
  have heC := M.varianceC
  rw [hvA,hvB] at heB
  rw [hvA,hvC] at heC
  obtain ⟨sqA, sqB⟩ := constant_complementary_mode_squares w a M.q hw hcw hwn ha M.unit M.flatA M.flatQ
  have hp : (Complex.normSq (directedCubeCoefficient a w) - Complex.normSq (directedCubeCoefficient a (conj w))) * (Complex.normSq (directedCubeCoefficient M.q w) - Complex.normSq (directedCubeCoefficient M.q (conj w))) = 0 := by
    nlinarith only [heB,heC,M.offsetB,M.offsetC]
  rcases mul_eq_zero.mp hp with h | h
  · left
    have hpow : (Complex.normSq (a 0)) ^ 4 = 0 := by
      have hm := sqA
      rw [h,zero_pow] at hm
      · exact hm.symm
      · norm_num
    by_contra hn
    exact pow_ne_zero 4 hn hpow
  · right
    have hpow : (1 - Complex.normSq (a 0)) ^ 4 = 0 := by
      have hm := sqB
      rw [h,zero_pow] at hm
      · exact hm.symm
      · norm_num
    by_contra hn
    exact pow_ne_zero 4 (sub_ne_zero.mpr (Ne.symm hn)) hpow

private theorem remaining_three (f : Fin 4) :
    ∃ i j k : Fin 4, i ≠ f ∧ j ≠ f ∧ k ≠ f ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases f <;> decide

/-- The actual four - face dichotomy, deriving the pure - face step from
transported constant modes instead of assuming all - three - constant closure. -/
theorem quartet_dependence_actual_modes (w : ℂ)
    (p : Fin 4 → Fin 4 → Fin 3 → ℂ) (dep : Fin 4 → Bool)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwi : w.im ≠ 0) (hwn : Complex.normSq w = 1)
    (hdep : ∀ i f, i ≠ f → (dep f = true ↔ repeatedMass (p i f)))
    (hcol : ∀ i f g, i ≠ f → i ≠ g → f ≠ g → dep f = true → dep g = false →
      ∃ t : ℝ, ∀ k, Complex.normSq (p i f k) - Complex.normSq (p i f 0) =
        t * (Complex.normSq (p i g k) - Complex.normSq (p i g 0)))
    (hface : ∀ f i j k, i ≠ f → j ≠ f → k ≠ f → i ≠ j → i ≠ k → j ≠ k →
      constantMass (p i f) → Nonempty (ConstantFaceModes w (p i f) (p j f) (p k f)))
    (hpure : ∀ f i, i ≠ f → constantMass (p i f) →
      (Complex.normSq (p i f 0) = 0 ∨ Complex.normSq (p i f 0) = 1) →
      ∀ j, dep j = true)
    (hrel : ∀ i f g h, i ≠ f → i ≠ g → i ≠ h → f ≠ g → f ≠ h → g ≠ h →
      Nonempty (RelativeWitness (p i f) (p i g) (p i h))) :
    (∀ f, dep f = true) ∨ (∀ f, dep f = false) := by
  apply quartet_dependence_dichotomy w p dep hw hcw hwi hdep hcol _ hrel
  intro f hconst
  obtain ⟨i,j,k,hif,hjf,hkf,hij,hik,hjk⟩ := remaining_three f
  obtain ⟨M⟩ := hface f i j k hif hjf hkf hij hik hjk (hconst i hif)
  exact hpure f i hif (hconst i hif)
    (constant_face_pure w (p i f) (p j f) (p k f) hw hcw hwn (hconst i hif)
      (hconst j hjf) (hconst k hkf) M)

#print axioms constant_face_pure
#print axioms quartet_dependence_actual_modes

#print axioms mixed_anchor_constant
#print axioms relative_constant_contradiction
#print axioms quartet_dependence_dichotomy

end D5.S3.Quantum.FourierCircuit.Axial.KramersQuartetDependence
