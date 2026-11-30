/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ModThreeTransverseCompression
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A signed involution on free-bank functions conjugates the mod-three kernel to a transverse cube eigenspace. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

/-! Modulo-three compression of a chosen switching parity to the full transverse
Huang eigen-equation in Hong–Wu–Xia Problem 2. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression

open Finset
open scoped BigOperators Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj IsBalanced IsSwitching switchingVector)
local notation "flip" => BalancedCriticalSpectrum.flip
open Q9IsotropicHuang (parity flipSign weightedLinear weightedLinear_apply weightedAction
  weightedLinear_square)
open Q9ChosenBankTransport (transverse lift chosenSupport bankVector
  mem_chosenSupport_iff_bankVector)
open private cubeParity cubeParity_ne_of_adj from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private matrix_flip_prefix from D5.S3.Combinatorics.Graph.HypercubeCritical.GrayGridComponent
open private matrix_row from D5.S3.Combinatorics.Graph.HypercubeCritical.HuangCubeCovariance
open private edge_lift freeSignInt freeSignInt_cast freeSign_sq
  flip_lift_free flip_lift_transverse fromSignedReal fromSignedReal_cast
  unitOrZero_bank unitOrZero_switch from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

local notation "𝔽₃" => ZMod 3
local notation "V" => (Q 5 → ZMod 3)

private theorem cubeParity_flip {n : ℕ} (x : Q n) (i : Fin n) :
    cubeParity (flip x i) = !cubeParity x :=
  (Bool.not_eq_iff.mpr (cubeParity_ne_of_adj (flip_adj x i))).symm

private theorem lift_parity (u : Q 5) (p : Q 4) :
    parity (lift u p) = cubeParity u + cubeParity p := by
  simp [parity, cubeParity, lift, Fin.sum_univ_add (a := 5) (b := 4)]

private theorem flipSign_lift_free (u : Q 5) (p : Q 4) (i : Fin 5) :
    flipSign (i.castAdd 4) (lift u p) = flipSign i u := by
  apply Int.cast_injective (α := ℝ)
  rw [flipSign_cast, flipSign_cast, matrix_flip_prefix, matrix_flip_prefix,
    Fin.prod_univ_add (a := 5) (b := 4)]
  have h (k : Fin 4) : ¬Fin.natAdd 5 k < i.castAdd 4 := by
    change ¬5 + k.val < i.val
    omega
  have hcast (k : Fin 5) : k.castAdd 4 < i.castAdd 4 ↔ k < i := Iff.rfl
  simp [h, hcast, lift]

private theorem flipSign_lift_transverse (u : Q 5) (p : Q 4) (i : Fin 4) :
    flipSign (transverse i) (lift u p) = freeSignInt u * flipSign i p := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, freeSignInt_cast, flipSign_cast, flipSign_cast]
  exact edge_lift u p i

/-- The signed adjacency in the five free coordinates. -/
def freeAction : Module.End 𝔽₃ V :=
  ∑ i : Fin 5, LinearMap.pi fun u => (flipSign i u : 𝔽₃) • LinearMap.proj (flip u i)

private theorem freeAction_apply (f : V) (u : Q 5) :
    freeAction f u = ∑ i : Fin 5, (flipSign i u : 𝔽₃) * f (flip u i) := by
  simp only [freeAction, LinearMap.sum_apply, Finset.sum_apply, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- Multiplication by the sign of the complete free prefix. -/
def freeSignAction : Module.End 𝔽₃ V :=
  LinearMap.pi fun u => (freeSignInt u : 𝔽₃) • LinearMap.proj u

private theorem freeSignAction_apply (f : V) (u : Q 5) :
    freeSignAction f u = (freeSignInt u : 𝔽₃) * f u := rfl

private def freeWeight (i : Fin 9) : 𝔽₃ :=
  Fin.addCases (motive := fun _ => 𝔽₃) (fun _ : Fin 5 => 1) (fun _ : Fin 4 => 0) i

private theorem freeWeight_apply (f : Q 9 → 𝔽₃) (u : Q 5) (p : Q 4) :
    weightedLinear freeWeight f (lift u p) = freeAction (fun v => f (lift v p)) u := by
  rw [weightedLinear_apply, freeAction_apply, weightedAction,
    Fin.sum_univ_add (a := 5) (b := 4)]
  simp [freeWeight, flipSign_lift_free, flip_lift_free]

private theorem freeAction_square (f : V) : freeAction (freeAction f) = -f := by
  let p : Q 4 := fun _ => false
  let w : Q 9 → 𝔽₃ := fun x => f (fun i => x (i.castAdd 4))
  have hw (v : Q 5) : w (lift v p) = f v := by simp [w, lift]
  have hi : (fun v => weightedLinear freeWeight w (lift v p)) = freeAction f := by
    funext v
    simp only [freeWeight_apply, hw]
  have hweight : (∑ i, freeWeight i ^ 2) = (-1 : 𝔽₃) := by
    rw [Fin.sum_univ_add (a := 5) (b := 4)]
    simp [freeWeight]
    decide
  funext u
  have h := congrArg (fun L : Module.End 𝔽₃ (Q 9 → 𝔽₃) => L w (lift u p))
    (weightedLinear_square freeWeight)
  change weightedLinear freeWeight (weightedLinear freeWeight w) (lift u p) =
    ((∑ i, freeWeight i ^ 2) • w) (lift u p) at h
  simpa only [freeWeight_apply, hi, hweight, Pi.smul_apply, neg_smul, one_smul, hw,
    Pi.neg_apply] using h

private theorem freeSignInt_flip (u : Q 5) (i : Fin 5) :
    freeSignInt (flip u i) = -freeSignInt u := by
  let a (v : Q 5) (j : Fin 5) : ℤ := if v j then 1 else -1
  change (∏ j, a (flip u i) j) = -(∏ j, a u j)
  have hprod : (∏ j ∈ univ.erase i, a (flip u i) j) = ∏ j ∈ univ.erase i, a u j := by
    apply prod_congr rfl
    intro j hj
    simp [a, BalancedCriticalSpectrum.flip, Function.update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (a u) (mem_univ i), hprod]
  cases h : u i <;> simp [a, h]

private theorem freeSignAction_square (f : V) : freeSignAction (freeSignAction f) = f := by
  have hs (u : Q 5) : freeSignInt u ^ 2 = 1 := by
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_pow, freeSignInt_cast, Int.cast_one] using freeSign_sq u
  funext u
  rw [freeSignAction_apply, freeSignAction_apply, ← mul_assoc, ← pow_two, ← Int.cast_pow,
    hs, Int.cast_one, one_mul]

private theorem freeSignAction_freeAction (f : V) :
    freeSignAction (freeAction f) = -freeAction (freeSignAction f) := by
  funext u
  simp only [Pi.neg_apply, freeSignAction_apply, freeAction_apply, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [freeSignInt_flip, Int.cast_neg]
  ring

/-- The involution (J=Fs) on free words. -/
def freeTwist : Module.End 𝔽₃ V := freeAction * freeSignAction

theorem freeTwist_involutive : Function.Involutive freeTwist := by
  intro f
  change freeAction (freeSignAction (freeAction (freeSignAction f))) = f
  rw [freeSignAction_freeAction, freeSignAction_square, map_neg, freeAction_square, neg_neg]

/-- Signed transverse adjacency on bank-valued functions. -/
def transverseAction (f : Q 4 → V) (p : Q 4) : V :=
  ∑ i : Fin 4, (flipSign i p : 𝔽₃) • f (flip p i)

private theorem transverseAction_apply (f : Q 4 → V) (p : Q 4) (u : Q 5) :
    transverseAction f p u = ∑ i : Fin 4, (flipSign i p : 𝔽₃) * f (flip p i) u := by
  simp only [transverseAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Apply the free involution at each odd transverse bank. -/
def twistBanks (f : Q 4 → V) (p : Q 4) : V :=
  if cubeParity p then freeTwist (f p) else f p

private theorem twistBanks_ne_zero (f : Q 4 → V) (p : Q 4) :
    twistBanks f p ≠ 0 ↔ f p ≠ 0 := by
  cases hp : cubeParity p
  · simp [twistBanks, hp]
  · simp only [twistBanks, hp, ite_true]
    rw [← freeTwist.map_zero]
    exact freeTwist_involutive.injective.ne_iff

private theorem transverseAction_twistBanks (f : Q 4 → V) (p : Q 4) :
    transverseAction (twistBanks f) p =
      if cubeParity p then transverseAction f p else freeTwist (transverseAction f p) := by
  cases hp : cubeParity p <;>
    simp [transverseAction, twistBanks, cubeParity_flip, hp, map_sum]

private theorem free_row_iff (v w : V) :
    freeAction v + freeSignAction w = 0 ↔ v = freeTwist w := by
  rw [add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have h' := congrArg (fun z => freeAction z) h
    rw [freeAction_square, map_neg] at h'
    exact neg_injective h'
  · intro h
    rw [h]
    exact freeAction_square (freeSignAction w)

/-- The bankwise involution conjugates the full split Huang kernel equation
to the transverse eigen-equation. This holds in both directions for any bank array. -/
theorem bank_annihilation_iff (f : Q 4 → V) :
    (∀ p, freeAction (f p) + freeSignAction (transverseAction f p) = 0) ↔
      ∀ p, transverseAction (twistBanks f) p = twistBanks f p := by
  apply forall_congr'
  intro p
  rw [free_row_iff, transverseAction_twistBanks, twistBanks]
  cases hp : cubeParity p
  · simp [eq_comm]
  · simp only [ite_true]
    constructor
    · intro h
      rw [h, freeTwist_involutive]
    · intro h
      rw [h, freeTwist_involutive]

private def bankMod (C : Finset (Q 9)) (σ : Q 9 → ℝ) (b : Bool) (p : Q 4) (u : Q 5) : 𝔽₃ :=
  fromSignedReal (bankVector C σ b p u)

private theorem bankMod_ne_zero {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) (u : Q 5) :
    bankMod C σ b p u ≠ 0 ↔ bankVector C σ b p u ≠ 0 := by
  rcases unitOrZero_bank hs b p u with h | h | h <;>
    norm_num [bankMod, fromSignedReal, h]

private theorem bankMod_annihilation {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (p : Q 4) :
    freeAction (bankMod C σ b p) + freeSignAction (transverseAction (bankMod C σ b) p) = 0 := by
  funext u
  let z := switchingVector C σ
  have hz (y : Q 9) : (fromSignedReal (z y) : ℝ) = z y :=
    fromSignedReal_cast (unitOrZero_switch hs y)
  have hZ :
      (∑ i : Fin 5, flipSign i u * fromSignedReal (bankVector C σ b p (flip u i))) +
        freeSignInt u * (∑ i : Fin 4, flipSign i p *
          fromSignedReal (bankVector C σ b (flip p i) u)) =
      3 * (if parity (lift u p) = b then 0 else fromSignedReal (z (lift u p))) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    simp only [fromSignedReal_cast (unitOrZero_bank hs _ _ _), freeSignInt_cast, hz]
    by_cases hb : parity (lift u p) = b
    · have hoff (k : Fin 9) : parity (flip (lift u p) k) ≠ b :=
        Q9IsotropicHuang.flip_off_parity k (by rw [hb]; cases b <;> decide)
      have hfree (i : Fin 5) : bankVector C σ b p (flip u i) = 0 := by
        rw [bankVector, ← flip_lift_free, ite_eq_right (hoff _)]
      have htrans (i : Fin 4) : bankVector C σ b (flip p i) u = 0 := by
        rw [bankVector, ← flip_lift_transverse, ite_eq_right (hoff _)]
      simp [hb, hfree, htrans]
    · have hon (k : Fin 9) : parity (flip (lift u p) k) = b := by
        rw [parity_flip, Bool.not_eq_iff]
        exact hb
      have hfree (i : Fin 5) : bankVector C σ b p (flip u i) = z (lift (flip u i) p) := by
        rw [bankVector, ← flip_lift_free, ite_eq_left (hon _)]
      have htrans (i : Fin 4) : bankVector C σ b (flip p i) u = z (lift u (flip p i)) := by
        rw [bankVector, ← flip_lift_transverse, ite_eq_left (hon _)]
      have hrow := congrFun (BalancedCriticalSpectrum.ambient_eigenvector (d := 3) C σ hr hs)
        (lift u p)
      rw [matrix_row, Fin.sum_univ_add (a := 5) (b := 4)] at hrow
      simp only [← flipSign_cast, flipSign_lift_free, flip_lift_free] at hrow
      change (∑ i : Fin 5, (flipSign i u : ℝ) * z (lift (flip u i) p)) +
          ∑ i : Fin 4, (flipSign (transverse i) (lift u p) : ℝ) *
            z (flip (lift u p) (transverse i)) = _ at hrow
      simpa only [flipSign_lift_transverse, flip_lift_transverse, Int.cast_mul, freeSignInt_cast,
        mul_assoc, ← mul_sum, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat, hb, ite_false,
        hfree, htrans, z] using hrow
  have h := congrArg (fun a : ℤ => (a : 𝔽₃)) hZ
  push_cast at h
  simpa only [Pi.add_apply, Pi.zero_apply, freeAction_apply, freeSignAction_apply,
    transverseAction_apply, bankMod, show (3 : 𝔽₃) = 0 by decide, zero_mul] using h

/-- The compressed bank array has the same occupied banks, lies in one common free
parity, and satisfies the signed transverse eigen-equation at every bank. -/
theorem exists_mod_three_bank_eigenvector {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    ∃ g : Q 4 → Q 5 → 𝔽₃,
      (∀ p, p ∈ chosenSupport C b ↔ g p ≠ 0) ∧
      (∀ p u, cubeParity u ≠ b → g p u = 0) ∧
      (∀ p, transverseAction g p = g p) := by
  obtain ⟨σ, hs⟩ := hb
  let f := bankMod C σ b
  have hf (p : Q 4) (u : Q 5) (h : parity (lift u p) ≠ b) : f p u = 0 := by
    simp [f, bankMod, bankVector, h, fromSignedReal]
  refine ⟨twistBanks f, ?_, ?_, (bank_annihilation_iff f).mp (bankMod_annihilation hr hs)⟩
  · intro p
    rw [twistBanks_ne_zero, mem_chosenSupport_iff_bankVector hs]
    constructor
    · rintro ⟨u, hu⟩ hz
      exact ((bankMod_ne_zero hs b p u).mpr hu) (congrFun hz u)
    · intro h
      by_contra hn
      apply h
      funext u
      exact not_ne_iff.mp (fun hu => hn ⟨u, (bankMod_ne_zero hs b p u).mp hu⟩)
  · intro p u hu
    cases hp : cubeParity p
    · simp only [twistBanks, hp, Bool.false_eq_true, ite_false]
      apply hf
      have hparity : parity (lift u p) = cubeParity u := by
        rw [lift_parity, hp]
        cases cubeParity u <;> rfl
      rwa [hparity]
    · simp only [twistBanks, hp, ite_true, freeTwist, Module.End.mul_apply,
        freeAction_apply, freeSignAction_apply]
      apply sum_eq_zero
      intro i _
      have hz : f p (flip u i) = 0 := by
        apply hf
        have hparity : parity (lift (flip u i) p) = cubeParity u := by
          rw [lift_parity, cubeParity_flip, hp]
          cases cubeParity u <;> rfl
        rwa [hparity]
      rw [hz, mul_zero, mul_zero]

/-- Every occupied bank is detected by a scalar modulo-three eigenvector supported
on the chosen banks. Its eigen-equation holds on the full transverse four-cube. -/
theorem exists_mod_three_transverse_eigenvector {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (q : Q 4) (hq : q ∈ chosenSupport C b) :
    ∃ x : Q 4 → ZMod 3, x q ≠ 0 ∧ (∀ p ∉ chosenSupport C b, x p = 0) ∧
      ∀ p, (∑ i : Fin 4, (flipSign i p : ZMod 3) * x (flip p i)) = x p := by
  obtain ⟨g, hs, _, he⟩ := exists_mod_three_bank_eigenvector hr hb
  have hq' := (hs q).mp hq
  have h : ∃ u, g q u ≠ 0 := by
    by_contra hn
    apply hq'
    funext u
    exact not_ne_iff.mp (fun hu => hn ⟨u, hu⟩)
  obtain ⟨u, hu⟩ := h
  refine ⟨fun p => g p u, hu, ?_, ?_⟩
  · intro p hp
    exact congrFun (not_ne_iff.mp (fun hg => hp ((hs p).mpr hg))) u
  · intro p
    simpa only [transverseAction_apply] using congrFun (he p) u

#print axioms bank_annihilation_iff
#print axioms exists_mod_three_bank_eigenvector
#print axioms exists_mod_three_transverse_eigenvector

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression
