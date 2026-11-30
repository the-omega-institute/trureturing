import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorTripleTransport

/-! The signed transverse equations on the triangular prism in the
thirteen-pure branch have a one-dimensional solution space. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneTransfer

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open Q9ModThreeRowCovariance (huangRow)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9IsotropicHuang (flipSign)
open BalancedCriticalSpectrum (IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff_bankVector
  incoming mem_incoming opposite_mem_iff_of_three_incoming)
open Q9TransverseEdgeProfile (bank)
open Q9ModThreeTransverseCompression (freeAction freeSignAction freeTwist freeTwist_involutive
  twistBanks transverseAction bank_annihilation_iff)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero bankMod_annihilation twistBanks_ne_zero transverseAction_apply
  freeSignAction_freeAction from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

private abbrev lower : Finset Mask := {0, 3, 5}
private abbrev upper : Finset Mask := {8, 11, 13}

local notation "𝔽₃" => ZMod 3

def prism : Finset Mask := {0, 3, 5, 8, 11, 13}

def pattern (p : Mask) : 𝔽₃ :=
  if p ∈ ({0, 3, 13} : Finset Mask) then 1
  else if p ∈ ({5, 8, 11} : Finset Mask) then -1 else 0

private theorem sum_four (f : Fin 4 → 𝔽₃) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem rows {p : Mask} (x : Q 4 → 𝔽₃)
    (he : ∀ q, huangRow x q = x q) :
    (∑ i, (flipSign i (cubeMask p) : 𝔽₃) * x (cubeMask (maskFlip p i))) = x (cubeMask p) := by
  simpa only [huangRow, decode_flip] using he (cubeMask p)

/-- Values at three paired prism banks all follow from the coefficient at zero.
The exterior rows at masks two and four fix the two other coefficients of
the even transverse parity. The three even rows then determine the odd side. -/
theorem factors {x : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ prism → x (cubeMask p) = 0)
    (he : ∀ q, huangRow x q = x q) (p : Mask) :
    x (cubeMask p) = pattern p * x (cubeMask 0) := by
  have h2 := rows (p := 2) x he
  have h4 := rows (p := 4) x he
  have h0 := rows (p := 0) x he
  have h3 := rows (p := 3) x he
  have h5 := rows (p := 5) x he
  rw [sum_four] at h2 h4 h0 h3 h5
  have h03 : x (cubeMask 3) = x (cubeMask 0) := by
    have H : x (cubeMask 3) - x (cubeMask 0) = 0 := by
      simpa only [show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
        show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl,
        show (flipSign 0 (cubeMask 2) : 𝔽₃) = 1 by decide,
        show (flipSign 1 (cubeMask 2) : 𝔽₃) = -1 by decide, hz 6 (by decide), hz 10 (by decide),
        hz 2 (by decide), mul_zero, one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using h2
    exact sub_eq_zero.mp H
  have h05 : x (cubeMask 5) = -x (cubeMask 0) := by
    have H : x (cubeMask 5) + x (cubeMask 0) = 0 := by
      simpa only [show maskFlip 4 0 = 5 from rfl, show maskFlip 4 1 = 6 from rfl,
        show maskFlip 4 2 = 0 from rfl, show maskFlip 4 3 = 12 from rfl,
        show (flipSign 0 (cubeMask 4) : 𝔽₃) = 1 by decide,
        show (flipSign 2 (cubeMask 4) : 𝔽₃) = 1 by decide, hz 6 (by decide), hz 12 (by decide),
        hz 4 (by decide), mul_zero, one_mul, add_zero] using h4
    linear_combination H
  have h08 : x (cubeMask 8) = -x (cubeMask 0) := by
    have H : -x (cubeMask 8) = x (cubeMask 0) := by
      simpa only [show maskFlip 0 0 = 1 from rfl, show maskFlip 0 1 = 2 from rfl,
        show maskFlip 0 2 = 4 from rfl, show maskFlip 0 3 = 8 from rfl,
        show (flipSign 3 (cubeMask 0) : 𝔽₃) = -1 by decide, hz 1 (by decide),
        hz 2 (by decide), hz 4 (by decide), mul_zero, neg_one_mul, zero_add] using h0
    linear_combination -H
  have h11 : x (cubeMask 11) = -x (cubeMask 0) := by
    have H : -x (cubeMask 11) = x (cubeMask 3) := by
      simpa only [show maskFlip 3 0 = 2 from rfl, show maskFlip 3 1 = 1 from rfl,
        show maskFlip 3 2 = 7 from rfl, show maskFlip 3 3 = 11 from rfl,
        show (flipSign 3 (cubeMask 3) : 𝔽₃) = -1 by decide, hz 2 (by decide),
        hz 1 (by decide), hz 7 (by decide), mul_zero, neg_one_mul, zero_add] using h3
    rw [h03] at H
    linear_combination -H
  have h13 : x (cubeMask 13) = x (cubeMask 0) := by
    have H : -x (cubeMask 13) = x (cubeMask 5) := by
      simpa only [show maskFlip 5 0 = 4 from rfl, show maskFlip 5 1 = 7 from rfl,
        show maskFlip 5 2 = 1 from rfl, show maskFlip 5 3 = 13 from rfl,
        show (flipSign 3 (cubeMask 5) : 𝔽₃) = -1 by decide, hz 4 (by decide),
        hz 7 (by decide), hz 1 (by decide), mul_zero, neg_one_mul, zero_add] using h5
    rw [h05] at H
    linear_combination -H
  by_cases hp : p ∈ prism
  · simp only [prism, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show pattern 0 = 1 by decide, one_mul]
    · simpa only [show pattern 3 = 1 by decide, one_mul] using h03
    · simpa only [show pattern 5 = -1 by decide, neg_one_mul] using h05
    · simpa only [show pattern 8 = -1 by decide, neg_one_mul] using h08
    · simpa only [show pattern 11 = -1 by decide, neg_one_mul] using h11
    · simpa only [show pattern 13 = 1 by decide, one_mul] using h13
  · have ha : p ∉ ({0, 3, 13} : Finset Mask) := fun h =>
      hp ((by decide : ({0, 3, 13} : Finset Mask) ⊆ prism) h)
    have hb : p ∉ ({5, 8, 11} : Finset Mask) := fun h =>
      hp ((by decide : ({5, 8, 11} : Finset Mask) ⊆ prism) h)
    simp only [hz p hp, pattern, ha, hb, if_false, zero_mul]

#print axioms factors

open Classical in
/-- In the rank-one prism the three chosen leaf banks in each layer are exact copies.
The free-coordinate Huang operator transports the lower chosen mask to the upper one. -/
theorem chosen_leaf_fields {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C false = prism.map cubeMask.toEmbedding) :
    ∃ f : Q 5 → 𝔽₃,
      (∀ p ∈ lower, ∀ u, lift u (cubeMask p) ∈ bank C transverse false (cubeMask p) ↔ f u ≠ 0) ∧
      (∀ p ∈ upper, ∀ u, lift u (cubeMask p) ∈ bank C transverse false (cubeMask p) ↔
        freeAction f u ≠ 0) := by
  obtain ⟨σ, hs⟩ := hb
  let a := bankMod C σ false
  let g := twistBanks a
  let f := a (cubeMask 0)
  have he : ∀ r, transverseAction g r = g r :=
    (bank_annihilation_iff a).mp (bankMod_annihilation hr hs)
  have hz (p : Mask) (hp : p ∉ prism) : g (cubeMask p) = 0 := by
    by_contra hn
    have ha := (twistBanks_ne_zero a _).mp hn
    apply ha
    funext u
    by_contra hv
    have hm := (mem_chosenSupport_iff_bankVector hs).mpr
      ⟨u, (bankMod_ne_zero hs false (cubeMask p) u).mp hv⟩
    exact hp (by simpa [hS] using hm)
  have hp0 : cubeParity (cubeMask 0) = false := by decide
  have hf (p : Mask) : g (cubeMask p) = pattern p • f := by
    funext u
    have h := factors (x := fun r => g r u) (fun r h => congrFun (hz r h) u)
      (fun r => by simpa only [huangRow, transverseAction_apply] using congrFun (he r) u) p
    simpa only [g, f, twistBanks, hp0, Bool.false_eq_true, ite_false, Pi.smul_apply,
      smul_eq_mul] using h
  have hmem (p : Mask) (u : Q 5) : a (cubeMask p) u ≠ 0 ↔
      lift u (cubeMask p) ∈ bank C transverse false (cubeMask p) :=
    (bankMod_ne_zero hs false _ _).trans (bankVector_ne_zero_iff_mem_bank hs false _ _)
  have hn : ∀ p ∈ prism, pattern p ≠ 0 := by decide +kernel
  have hlo : ∀ p ∈ lower, cubeParity (cubeMask p) = false ∧ p ∈ prism := by decide +kernel
  have hhi : ∀ p ∈ upper, cubeParity (cubeMask p) = true ∧ p ∈ prism := by decide +kernel
  refine ⟨f, ?_, ?_⟩
  · intro p hp u
    obtain ⟨hpar, hp⟩ := hlo p hp
    have ha : a (cubeMask p) = pattern p • f := by simpa [g, twistBanks, hpar] using hf p
    rw [← hmem, ha, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (hn p hp)]
  · intro p hp u
    obtain ⟨hpar, hp⟩ := hhi p hp
    have ha : freeTwist (a (cubeMask p)) = pattern p • f := by
      simpa [g, twistBanks, hpar] using hf p
    have ha' := congrArg freeTwist ha
    rw [freeTwist_involutive, map_smul] at ha'
    rw [← hmem, ha', Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (hn p hp)]
    have htw : freeTwist f = -freeSignAction (freeAction f) := by
      rw [freeSignAction_freeAction, neg_neg]
      rfl
    rw [htw]
    have hsupp := Q9FiveCubeStarSupport.signed_support f
    simpa [Q9FiveCubeStarSupport.support] using Finset.ext_iff.mp hsupp u

#print axioms chosen_leaf_fields

open Classical in
/-- Both centre receivers are supplied by the same common masks as the lower
and upper chosen leaves. The two masks are coupled by the free Huang operator. -/
theorem chosen_leaves_and_centres {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C false = prism.map cubeMask.toEmbedding) :
    ∃ f : Q 5 → 𝔽₃,
      (∀ p ∈ lower, ∀ u, lift u (cubeMask p) ∈ bank C transverse false (cubeMask p) ↔ f u ≠ 0) ∧
      (∀ p ∈ upper, ∀ u, lift u (cubeMask p) ∈ bank C transverse false (cubeMask p) ↔
        freeAction f u ≠ 0) ∧
      (∀ u, Q9IsotropicHuang.parity (lift u (cubeMask 1)) = true →
        (lift u (cubeMask 1) ∈ bank C transverse true (cubeMask 1) ↔ f u ≠ 0)) ∧
      (∀ u, Q9IsotropicHuang.parity (lift u (cubeMask 9)) = true →
        (lift u (cubeMask 9) ∈ bank C transverse true (cubeMask 9) ↔ freeAction f u ≠ 0)) := by
  obtain ⟨f, hlow, hhigh⟩ := chosen_leaf_fields hr hb hS
  have hcentre (p : Mask) (A : Finset Mask) (hp : p ∉ prism)
      (hd : ∀ i : Fin 4, maskFlip p i ∈ prism ↔ i ∈ ({0, 1, 2} : Finset (Fin 4)))
      (ha : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), maskFlip p i ∈ A)
      (F : Q 5 → 𝔽₃)
      (hf : ∀ m ∈ A, ∀ u, lift u (cubeMask m) ∈ bank C transverse false (cubeMask m) ↔ F u ≠ 0)
      (u : Q 5) (hu : Q9IsotropicHuang.parity (lift u (cubeMask p)) = true) :
      lift u (cubeMask p) ∈ bank C transverse true (cubeMask p) ↔ F u ≠ 0 := by
    have hp' : cubeMask p ∉ chosenSupport C false := by simpa [hS] using hp
    have hinc : incoming (chosenSupport C false) (cubeMask p) = {0, 1, 2} := by
      ext i
      rw [mem_incoming, hS, ← decode_flip]
      simpa [mem_map_equiv] using hd i
    have hcount : (incoming (chosenSupport C false) (cubeMask p)).card = 3 := by
      rw [hinc]
      decide
    have hrec := opposite_mem_iff_of_three_incoming hr hb hp' hcount u hu
    simp only [Bool.not_false] at hrec
    rw [hrec, hinc]
    constructor
    · intro h
      exact (hf (maskFlip p 0) (ha 0 (by decide)) u).mp
        (by simpa only [decode_flip] using h 0 (by decide))
    · intro h i hi
      simpa only [decode_flip] using (hf (maskFlip p i) (ha i hi) u).mpr h
  refine ⟨f, hlow, hhigh, ?_, ?_⟩
  · exact hcentre 1 lower (by decide) (by decide +kernel) (by decide +kernel) f hlow
  · exact hcentre 9 upper (by decide) (by decide +kernel) (by decide +kernel) (freeAction f) hhigh

#print axioms chosen_leaves_and_centres

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneTransfer
