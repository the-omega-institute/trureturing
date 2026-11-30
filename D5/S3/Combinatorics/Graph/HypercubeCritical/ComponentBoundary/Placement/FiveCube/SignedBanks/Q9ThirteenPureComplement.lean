import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPureCircuit
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureCircuitComplement

/-! The circuit forced into a pure colour support has at most eight banks.
At size eight its complement contains no transverse star. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureComplement

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseSelfDual (code mem_code paritySign paritySign_ne_zero)
open Q9ModThreeTransverseCompression (exists_mod_three_transverse_eigenvector)
open Q9TransverseEigenSupport (support rowSupported_iff_eigen exists_minimal_eigen_support)
open Q9ThirteenPureCircuit (pure_circuit_of_thirteen_pure)
open Q9PureCircuitComplement (no_connected_complement_of_eight_line)
open private self_dual finrank_code from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TwoMixedPureCircuit
open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion

local notation "𝔽₃" => ZMod 3

open Classical in
private theorem line_of_minimal_support {g : Q 4 → 𝔽₃} (hg : g ∈ code)
    {p : Q 4} (hp : p ∈ support g)
    (hmin : ∀ f : Q 4 → 𝔽₃, f ≠ 0 → f ∈ code → support f ⊆ support g →
      support f = support g) :
    finrank 𝔽₃ (shorten code (support g)) = 1 := by
  let W := shorten code (support g)
  let G : W := ⟨g, mem_shorten.mpr ⟨hg, fun s hs => by
    by_contra hn
    exact hs (mem_support.mpr hn)⟩⟩
  have hn : G ≠ 0 := fun h => (mem_support.mp hp)
    (congrArg (fun x : W => x.val p) h)
  apply (finrank_eq_one_iff_of_nonzero' G hn).mpr
  intro X
  let a := X.val p / g p
  let Y : W := X - a • G
  have hz : Y.val p = 0 := by
    change X.val p - a * g p = 0
    rw [show a * g p = X.val p from div_mul_cancel₀ _ (mem_support.mp hp), sub_self]
  have hY : Y = 0 := by
    by_contra hy
    have hYval : Y.val ≠ 0 := fun he => hy (Subtype.ext he)
    obtain ⟨hc, hs⟩ := mem_shorten.mp Y.property
    have hsub : support Y.val ⊆ support g := by
      intro q hq
      by_contra hn'
      exact (mem_support.mp hq) (hs q hn')
    have heq := hmin Y.val hYval hc hsub
    exact (mem_support.mp (heq.symm ▸ hp)) hz
  exact ⟨a, (sub_eq_zero.mp hY).symm⟩

open Classical in
private theorem extract_line {P : Finset (Q 4)} (hP : shorten code P ≠ ⊥) :
    ∃ S : Finset (Q 4), S ⊆ P ∧ S.Nonempty ∧ finrank 𝔽₃ (shorten code S) = 1 := by
  obtain ⟨f, hf, hne⟩ := (Submodule.ne_bot_iff (shorten code P)).mp hP
  obtain ⟨hfc, hfz⟩ := mem_shorten.mp hf
  obtain ⟨p, hp⟩ : ∃ p : Q 4, f p ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hS := (rowSupported_iff_eigen (support f)).mpr
    (fun q hq => ⟨f, mem_support.mp hq, fun s hs => by
      by_contra hn
      exact hs (mem_support.mpr hn), (mem_code f).mp hfc⟩)
  obtain ⟨g, hgp, hgf, hgc, hmin⟩ := exists_minimal_eigen_support hS (mem_support.mpr hp)
  have hfp : support f ⊆ P := by
    intro q hq
    by_contra hn
    exact (mem_support.mp hq) (hfz q hn)
  exact ⟨support g, hgf.trans hfp, ⟨p, hgp⟩,
    line_of_minimal_support ((mem_code g).mpr hgc) hgp
      (fun x hx hc => hmin x hx ((mem_code x).mp hc))⟩

open Classical in
private theorem pure_shortening_constraint {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hc : ((hypercube 9).induce (C : Set (Q 9))).Connected)
    (hCn : (chosenSupport C b).Nonempty) (P : Finset (Q 4))
    (hP : shorten code P ≠ ⊥) (hdis : Disjoint P (chosenSupport C b)) :
    ∃ S ⊆ P, S.Nonempty ∧ S.card ≤ 8 ∧ finrank 𝔽₃ (shorten code S) = 1 ∧
      (S.card = 8 → ∀ p : Q 4, ¬ star p ⊆ Sᶜ) := by
  obtain ⟨S, hSP, hSn, hline⟩ := extract_line hP
  have hsep : chosenSupport C b ⊆ Sᶜ := by
    intro p hp
    exact mem_compl.mpr (fun h => disjoint_left.mp hdis (hSP h) hp)
  have hnonzero : shorten code Sᶜ ≠ ⊥ := by
    obtain ⟨p, hp⟩ := hCn
    obtain ⟨x, hx, hzero, hrow⟩ := exists_mod_three_transverse_eigenvector hr hb p hp
    have h : x ∈ shorten code Sᶜ :=
      mem_shorten.mpr ⟨(mem_code x).mpr hrow, fun q hq => hzero q (fun hqC => hq (hsep hqC))⟩
    intro hbot
    rw [hbot, Submodule.mem_bot] at h
    exact hx (congrFun h p)
  have hdim := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    paritySign paritySign_ne_zero code self_dual S
  rw [hline, finrank_code] at hdim
  have hn : 1 ≤ finrank 𝔽₃ (shorten code Sᶜ) := Submodule.one_le_finrank_iff.mpr hnonzero
  refine ⟨S, hSP, hSn, by omega, hline, fun hs p hstar => ?_⟩
  exact no_connected_complement_of_eight_line hr hb hc hCn S hs hline hstar hsep

open Classical in
/-- A thirteen-pure 129-point chosen side with two connected colours has
a pure shortened line of size at most eight. At size eight it has no
complementary star. -/
theorem small_pure_line_of_thirteen_pure {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hcR : ((hypercube 9).induce (R : Set (Q 9))).Connected)
    (hcB : ((hypercube 9).induce (B : Set (Q 9))).Connected)
    (hRn : (chosenSupport R b).Nonempty) (hBn : (chosenSupport B b).Nonempty)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (hpure : (chosenSupport R b \ chosenSupport B b).card +
      (chosenSupport B b \ chosenSupport R b).card = 13)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    ∃ S : Finset (Q 4),
      (S ⊆ chosenSupport R b \ chosenSupport B b ∨ S ⊆ chosenSupport B b \ chosenSupport R b) ∧
      S.Nonempty ∧ S.card ≤ 8 ∧ finrank 𝔽₃ (shorten code S) = 1 ∧
      (S.card = 8 → ∀ p : Q 4, ¬
        insert p (univ.image (BalancedCriticalSpectrum.flip p)) ⊆ Sᶜ) := by
  rcases pure_circuit_of_thirteen_pure hr hb hR hB hsep hmask hpure hbig with h | h
  · obtain ⟨S, hS, hother⟩ := pure_shortening_constraint hb hB hcB hBn _ h sdiff_disjoint
    exact ⟨S, Or.inl hS, hother⟩
  · obtain ⟨S, hS, hother⟩ := pure_shortening_constraint hr hR hcR hRn _ h sdiff_disjoint
    exact ⟨S, Or.inr hS, hother⟩

#print axioms small_pure_line_of_thirteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPureComplement
