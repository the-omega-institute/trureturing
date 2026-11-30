import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorTripleTransport

/-! The red chosen-bank compression and exterior transport for normalized case 16. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16Rank

open Finset
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (flipSign parity)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport incoming lift transverse opposite_mem_iff_of_three_incoming)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (transverseAction freeTwist freeTwist_involutive twistBanks
  bank_annihilation_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private bankMod bankMod_ne_zero bankMod_annihilation transverseAction_apply lift_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankVector_ne_zero_iff_mem_bank bank_card_eq_free_words from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

local notation "𝔽₃" => ZMod 3

/-- The normalized case 16 red support in little-endian mask order. -/
def redMasks : Finset Mask := {0, 1, 3, 4, 7, 8, 11}

abbrev redSupport : Finset (Q 4) := redMasks.map cubeMask.toEmbedding

private def maskedHuangRow (z : Mask → 𝔽₃) (p : Mask) : 𝔽₃ :=
  ∑ i : Fin 4, (flipSign i (cubeMask p) : 𝔽₃) * z (maskFlip p i)

private def pythonSign (p : Mask) (i : Fin 4) : 𝔽₃ :=
  if (∑ j : Fin 4, if j < i ∧ p.val.testBit j.val then 1 else (0 : ℕ)) % 2 = 0 then 1
  else -1

/-- The sign change from true-prefix Python rows to false-prefix Lean rows. -/
def prefixGauge (p : Mask) : 𝔽₃ :=
  if p.val.testBit 1 != p.val.testBit 3 then -1 else 1

private theorem prefixGauge_coefficient : ∀ (p : Mask) (i : Fin 4),
    (flipSign i (cubeMask p) : 𝔽₃) * prefixGauge (maskFlip p i) =
      prefixGauge p * pythonSign p i := by decide

/-- The diagonal sign change intertwines the rows after subtracting the identity,
as in the Python operator. -/
theorem python_row_conjugacy (z : Mask → 𝔽₃) (p : Mask) :
    maskedHuangRow (fun q => prefixGauge q * z q) p - prefixGauge p * z p =
      prefixGauge p * ((∑ i : Fin 4, pythonSign p i * z (maskFlip p i)) - z p) := by
  simp only [maskedHuangRow, mul_sub, mul_sum, ← mul_assoc, prefixGauge_coefficient]

private def generatorAt (p : Mask) : 𝔽₃ :=
  if p ∈ ({0, 3, 4, 7} : Finset Mask) then 1
  else if p ∈ ({1, 8, 11} : Finset Mask) then -1
  else 0

/-- The supported eigenvector normalized to have coefficient one at bank zero. -/
def redGenerator (p : Q 4) : 𝔽₃ := generatorAt (cubeMask.symm p)

theorem redGenerator_spec :
    redGenerator (cubeMask 0) = 1 ∧
    (∀ p ∉ redSupport, redGenerator p = 0) ∧
    (∀ p ∈ redSupport, redGenerator p = 1 ∨ redGenerator p = -1) ∧
    ∀ p, huangRow redGenerator p = redGenerator p := by decide

/-- Direct elimination on the supported columns of the transverse eigen-equation. -/
theorem eq_redGenerator_mul {x : Q 4 → 𝔽₃} (hzero : ∀ p ∉ redSupport, x p = 0)
    (heigen : ∀ p, huangRow x p = x p) :
    ∀ p, x p = redGenerator p * x (cubeMask 0) := by
  let z (p : Mask) := x (cubeMask p)
  have hrow (p : Mask) : maskedHuangRow z p = z p := by
    simpa only [maskedHuangRow, huangRow, z, decode_flip] using heigen (cubeMask p)
  have hz (p : Mask) (hp : p ∉ redMasks) : z p = 0 :=
    hzero _ (by simpa only [redSupport, mem_map_equiv, Equiv.symm_apply_apply] using hp)
  have h2 := hrow 2
  have h1 := hrow 1
  have h4 := hrow 4
  have h7 := hrow 7
  have h8 := hrow 8
  have h11 := hrow 11
  simp only [maskedHuangRow, Fin.sum_univ_four] at h2 h1 h4 h7 h8 h11
  change 1 * z 3 + (-1) * z 0 + (-1) * z 6 + 1 * z 10 = z 2 at h2
  change 1 * z 0 + 1 * z 3 + (-1) * z 5 + 1 * z 9 = z 1 at h1
  change 1 * z 5 + (-1) * z 6 + 1 * z 0 + 1 * z 12 = z 4 at h4
  change 1 * z 6 + 1 * z 5 + 1 * z 3 + 1 * z 15 = z 7 at h7
  change 1 * z 9 + (-1) * z 10 + 1 * z 12 + (-1) * z 0 = z 8 at h8
  change 1 * z 10 + 1 * z 9 + 1 * z 15 + (-1) * z 3 = z 11 at h11
  simp only [hz 2 (by decide), hz 5 (by decide), hz 6 (by decide), hz 9 (by decide),
    hz 10 (by decide), hz 12 (by decide), hz 15 (by decide), mul_zero, one_mul,
    neg_one_mul, add_zero, zero_add] at h2 h1 h4 h7 h8 h11
  have h3 : z 3 = z 0 := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h2)
  rw [h3, ← two_mul, show (2 : 𝔽₃) = -1 by decide, neg_one_mul] at h1
  rw [h3] at h7 h11
  intro p
  obtain ⟨q, rfl⟩ := cubeMask.surjective p
  change z q = redGenerator (cubeMask q) * z 0
  rw [redGenerator, Equiv.symm_apply_apply]
  by_cases hq : q ∈ redMasks
  · simp only [redMasks, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show generatorAt 0 = 1 by decide, one_mul]
    · simpa only [show generatorAt 1 = -1 by decide, neg_one_mul] using h1.symm
    · simpa only [show generatorAt 3 = 1 by decide, one_mul] using h3
    · simpa only [show generatorAt 4 = 1 by decide, one_mul] using h4.symm
    · simpa only [show generatorAt 7 = 1 by decide, one_mul] using h7.symm
    · simpa only [show generatorAt 8 = -1 by decide, neg_one_mul] using h8.symm
    · simpa only [show generatorAt 11 = -1 by decide, neg_one_mul] using h11.symm
  · have hp : cubeMask q ∉ redSupport := by
      simpa only [redSupport, mem_map_equiv, Equiv.symm_apply_apply] using hq
    have hg := redGenerator_spec.2.1 (cubeMask q) hp
    rw [redGenerator, Equiv.symm_apply_apply] at hg
    rw [hz q hq, hg, zero_mul]

/-- The space of eigenvalue-one transverse vectors vanishing outside the red support. -/
def redEigenspace : Submodule 𝔽₃ (Q 4 → 𝔽₃) where
  carrier := {x | (∀ p ∉ redSupport, x p = 0) ∧ ∀ p, huangRow x p = x p}
  zero_mem' := by simp [huangRow]
  add_mem' := by
    rintro x y ⟨hx, hxe⟩ ⟨hy, hye⟩
    refine ⟨fun p hp => by simp [hx p hp, hy p hp], fun p => ?_⟩
    simp only [Pi.add_apply, huangRow, mul_add, sum_add_distrib] at hxe hye ⊢
    rw [hxe, hye]
  smul_mem' := by
    rintro a x ⟨hx, hxe⟩
    refine ⟨fun p hp => by simp [hx p hp], fun p => ?_⟩
    change huangRow (a • x) p = a * x p
    rw [← hxe p, huangRow, huangRow, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem redEigenspace_finrank : Module.finrank 𝔽₃ redEigenspace = 1 := by
  let v : redEigenspace := ⟨redGenerator, redGenerator_spec.2.1, redGenerator_spec.2.2.2⟩
  refine finrank_eq_one v ?_ ?_
  · intro h
    have hz := congrArg (fun w : redEigenspace => w.val (cubeMask 0)) h
    exact (by decide : (1 : 𝔽₃) ≠ 0) (redGenerator_spec.1.symm.trans hz)
  · intro w
    refine ⟨w.val (cubeMask 0), Subtype.ext (funext fun p => ?_)⟩
    change w.val (cubeMask 0) * redGenerator p = w.val p
    exact (mul_comm _ _).trans (eq_redGenerator_mul w.property.1 w.property.2 p).symm

local notation "oddRedMasks" => ({1, 4, 7, 8, 11} : Finset Mask)

private theorem oddRed_parity : ∀ p ∈ oddRedMasks, cubeParity (cubeMask p) = true := by decide

private theorem oddRed_generator : ∀ p ∈ oddRedMasks,
    redGenerator (cubeMask p) = redGenerator (cubeMask 1) ∨
      redGenerator (cubeMask p) = -redGenerator (cubeMask 1) := by decide

open Classical in
/-- The five odd red banks select the same chosen free words, in the original
free coordinates. -/
theorem chosen_free_words_iff {R : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced R) (hR : chosenSupport R false = redSupport)
    (p : Mask) (hp : p ∈ oddRedMasks) (u : Q 5) :
    lift u (cubeMask p) ∈ bank R transverse false (cubeMask p) ↔
      lift u (cubeMask 1) ∈ bank R transverse false (cubeMask 1) := by
  obtain ⟨σ, hs⟩ := hb
  let f := bankMod R σ false
  let g := twistBanks f
  have he : ∀ q, transverseAction g q = g q :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hr hs)
  have hz (q : Q 4) (hq : q ∉ redSupport) : g q = 0 := by
    have hf : f q = 0 := by
      funext v
      by_contra hn
      have hv := (bankMod_ne_zero hs false q v).mp hn
      exact hq (hR ▸ (Q9ChosenBankTransport.mem_chosenSupport_iff_bankVector hs).mpr ⟨v, hv⟩)
    simp [g, twistBanks, hf]
  have hfactor (q : Q 4) (v : Q 5) :
      g q v = redGenerator q * g (cubeMask 0) v :=
    eq_redGenerator_mul (x := fun r => g r v) (fun r h => congrFun (hz r h) v)
      (fun r => by simpa only [huangRow, transverseAction_apply] using congrFun (he r) v) q
  have hsign : g (cubeMask p) = g (cubeMask 1) ∨
      g (cubeMask p) = -g (cubeMask 1) := by
    rcases oddRed_generator p hp with h | h
    · exact Or.inl (funext fun v => by rw [hfactor (cubeMask p), hfactor (cubeMask 1), h])
    · exact Or.inr (funext fun v => by
        rw [hfactor (cubeMask p), Pi.neg_apply, hfactor (cubeMask 1), h, neg_mul])
  have htwist (q : Mask) (hq : q ∈ oddRedMasks) :
      g (cubeMask q) = freeTwist (f (cubeMask q)) := by
    simp [g, twistBanks, oddRed_parity q hq]
  rw [htwist p hp, htwist 1 (by decide)] at hsign
  rw [← bankVector_ne_zero_iff_mem_bank hs, ← bankVector_ne_zero_iff_mem_bank hs,
    ← bankMod_ne_zero hs, ← bankMod_ne_zero hs]
  change f (cubeMask p) u ≠ 0 ↔ f (cubeMask 1) u ≠ 0
  rcases hsign with h | h
  · have hf := congrArg freeTwist h
    rw [freeTwist_involutive, freeTwist_involutive] at hf
    rw [hf]
  · have hf := congrArg freeTwist h
    rw [freeTwist_involutive, map_neg, freeTwist_involutive] at hf
    rw [hf, Pi.neg_apply, neg_ne_zero]

private theorem exterior_incoming_five :
    incoming redSupport (cubeMask 5) = {0, 1, 2} := by
  ext i
  rw [Q9ChosenBankTransport.mem_incoming, ← decode_flip]
  simp only [redSupport, mem_map_equiv, Equiv.symm_apply_apply]
  revert i
  decide

private theorem exterior_incoming_nine :
    incoming redSupport (cubeMask 9) = {0, 1, 3} := by
  ext i
  rw [Q9ChosenBankTransport.mem_incoming, ← decode_flip]
  simp only [redSupport, mem_map_equiv, Equiv.symm_apply_apply]
  revert i
  decide

open Classical in
/-- Each of the two exterior banks selects, on the opposite side, exactly the
chosen free words at red bank one. -/
theorem opposite_free_words_iff {R : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced R) (hR : chosenSupport R false = redSupport)
    (p : Mask) (hp : p = 5 ∨ p = 9) (u : Q 5) :
    lift u (cubeMask p) ∈ bank R transverse true (cubeMask p) ↔
      lift u (cubeMask 1) ∈ bank R transverse false (cubeMask 1) := by
  have hexterior : cubeMask p ∉ chosenSupport R false := by
    rw [hR]
    rcases hp with rfl | rfl <;> decide
  have hcard : (incoming (chosenSupport R false) (cubeMask p)).card = 3 := by
    rw [hR]
    rcases hp with rfl | rfl
    · rw [exterior_incoming_five]
      decide
    · rw [exterior_incoming_nine]
      decide
  have hin : (0 : Fin 4) ∈ incoming (chosenSupport R false) (cubeMask p) := by
    rw [hR, Q9ChosenBankTransport.mem_incoming]
    rcases hp with rfl | rfl <;> decide
  have hsources (i : Fin 4) (hi : i ∈ incoming (chosenSupport R false) (cubeMask p)) :
      maskFlip p i ∈ oddRedMasks := by
    have hmask : maskFlip p i ∈ redMasks := by
      simpa only [hR, Q9ChosenBankTransport.mem_incoming, ← decode_flip,
        redSupport, mem_map_equiv, Equiv.symm_apply_apply] using hi
    rcases hp with rfl | rfl <;> exact
      (show ∀ j : Fin 4, maskFlip _ j ∈ redMasks → maskFlip _ j ∈ oddRedMasks by decide) i hmask
  have hparity : parity (lift u (cubeMask p)) = true ↔
      parity (lift u (cubeMask 1)) = false := by
    have heven : cubeParity (cubeMask p) = false := by
      rcases hp with rfl | rfl <;> decide
    rw [lift_parity, lift_parity, heven, oddRed_parity 1 (by decide)]
    cases cubeParity u <;> decide
  by_cases hu : parity (lift u (cubeMask p)) = true
  · have ht := opposite_mem_iff_of_three_incoming hr hb hexterior hcard u hu
    refine ht.trans ⟨fun h => ?_, fun h i hi => ?_⟩
    · exact (chosen_free_words_iff hr hb hR _ (hsources 0 hin) u).mp
        (by simpa only [decode_flip] using h 0 hin)
    · simpa only [decode_flip] using (chosen_free_words_iff hr hb hR _ (hsources i hi) u).mpr h
  · have hu' : parity (lift u (cubeMask 1)) ≠ false := hparity.not.mp hu
    simp [mem_bank, lift_transverse, hu, hu']

/-- The normalized red chosen and opposite bank counts. -/
noncomputable def h_red (R : Finset (Q 9)) (p : Mask) : ℕ :=
  (bank R transverse false (cubeMask p)).card

noncomputable def k_red (R : Finset (Q 9)) (p : Mask) : ℕ :=
  (bank R transverse true (cubeMask p)).card

open Classical in
/-- The three red bank count equalities for case 16. Here the false-parity and
true-parity bank cardinalities are respectively the chosen counts and opposite counts. -/
theorem red_bank_counts {R : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced R) (hR : chosenSupport R false = redSupport) :
    h_red R 1 = h_red R 4 ∧
    k_red R 5 = h_red R 1 ∧
    k_red R 9 = h_red R 1 := by
  have eqCard (b c : Bool) (p q : Mask)
      (h : ∀ u, lift u (cubeMask p) ∈ bank R transverse b (cubeMask p) ↔
        lift u (cubeMask q) ∈ bank R transverse c (cubeMask q)) :
      (bank R transverse b (cubeMask p)).card = (bank R transverse c (cubeMask q)).card := by
    rw [bank_card_eq_free_words, bank_card_eq_free_words]
    congr 1
    exact filter_congr (fun u _ => h u)
  change
    (bank R transverse false (cubeMask 1)).card =
        (bank R transverse false (cubeMask 4)).card ∧
      (bank R transverse true (cubeMask 5)).card =
        (bank R transverse false (cubeMask 1)).card ∧
      (bank R transverse true (cubeMask 9)).card =
        (bank R transverse false (cubeMask 1)).card
  exact ⟨(eqCard false false 4 1 (chosen_free_words_iff hr hb hR 4 (by decide))).symm,
    eqCard true false 5 1 (opposite_free_words_iff hr hb hR 5 (Or.inl rfl)),
    eqCard true false 9 1 (opposite_free_words_iff hr hb hR 9 (Or.inr rfl))⟩

#print axioms python_row_conjugacy
#print axioms redGenerator_spec
#print axioms eq_redGenerator_mul
#print axioms redEigenspace_finrank
#print axioms chosen_free_words_iff
#print axioms opposite_free_words_iff
#print axioms red_bank_counts

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase16Rank
