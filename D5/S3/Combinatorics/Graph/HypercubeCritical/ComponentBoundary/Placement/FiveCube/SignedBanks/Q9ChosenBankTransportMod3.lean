/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ChosenBankTransportMod3
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exterior Huang rows induce signed transport and modular constraints on chosen banks. -/

import Mathlib.Data.ZMod.Basic
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.GrayGridComponent
import D5.S3.Combinatorics.Graph.HypercubeCritical.HuangCubeCovariance

/-! Signed transport across empty chosen parity banks of a cubic component. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport

open Finset
open scoped BigOperators Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj IsBalanced IsSwitching switchingVector)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open Q9IsotropicHuang (parity flipSign)
open Q9TransverseEdgeProfile (bank mem_bank)
open private huangMatrix from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private matrix_flip_prefix from
  D5.S3.Combinatorics.Graph.HypercubeCritical.GrayGridComponent
open private matrix_row from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangCubeCovariance

/-- The transverse coordinates are the last four actual axes. -/
def transverse : Fin 4 ↪ Fin 9 := ⟨Fin.natAdd 5, fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

/-- Join a free word and a transverse word in coordinate order. -/
def lift (u : Q 5) (p : Q 4) : Q 9 := Fin.append u p

/-- Transverse words whose chosen parity bank is occupied. -/
def chosenSupport (C : Finset (Q 9)) (b : Bool) : Finset (Q 4) := by
  classical
  exact univ.filter (fun p => (bank C transverse b p).Nonempty)

/-- Candidate directions from a transverse word toward the occupied banks. -/
def incoming (S : Finset (Q 4)) (p : Q 4) : Finset (Fin 4) := by
  classical
  exact univ.filter (fun i => flip p i ∈ S)

/-- The signed switching vector on the chosen bank, in common free coordinates. -/
def bankVector (C : Finset (Q 9)) (σ : Q 9 → ℝ) (b : Bool) (p : Q 4) (u : Q 5) : ℝ :=
  if parity (lift u p) = b then switchingVector C σ (lift u p) else 0

private abbrev edge {n : ℕ} (x : Q n) (i : Fin n) : ℝ :=
  huangMatrix n x (flip x i)

private theorem edge_sq {n : ℕ} (x : Q n) (i : Fin n) : edge x i ^ 2 = 1 :=
  SupportedEigenSaturation.matrix_sq_of_adj (flip_adj x i)

/-- The signed multiplier from the bank in direction `i` to the bank in direction `j`. -/
def transportSign (p : Q 4) (i j : Fin 4) : ℝ := -(flipSign i p : ℝ) * flipSign j p

private theorem transportSign_sq (p : Q 4) (i j : Fin 4) :
    transportSign p i j ^ 2 = 1 := by
  rw [transportSign, flipSign_cast, flipSign_cast, mul_pow, neg_sq, edge_sq, edge_sq, one_mul]

@[simp] private theorem lift_transverse (u : Q 5) (p : Q 4) :
    lift u p ∘ transverse = p :=
  funext (Fin.append_right u p)

private theorem lift_of_project (x : Q 9) :
    lift (x ∘ (fun i : Fin 5 => i.castAdd 4)) (x ∘ transverse) = x :=
  Fin.append_castAdd_natAdd

@[simp] private theorem flip_lift_free (u : Q 5) (p : Q 4) (i : Fin 5) :
    flip (lift u p) (i.castAdd 4) = lift (flip u i) p := by
  funext k
  refine Fin.addCases (m := 5) (n := 4) (motive := fun k => _ = _)
    (fun j => ?_) (fun j => ?_) k
  · by_cases h : j = i
    · subst j
      simp [lift]
    · have h' : j.castAdd 4 ≠ i.castAdd 4 := fun e =>
        h (Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) e))
      simp [lift, BalancedCriticalSpectrum.flip, Function.update_of_ne h, Function.update_of_ne h']
  · have h : Fin.natAdd 5 j ≠ i.castAdd 4 := by
      intro e
      have he := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at he
      omega
    simp [lift, BalancedCriticalSpectrum.flip, Function.update_of_ne h]

@[simp] private theorem flip_lift_transverse (u : Q 5) (p : Q 4) (i : Fin 4) :
    flip (lift u p) (transverse i) = lift u (flip p i) := by
  change flip (Fin.append u p) (Fin.natAdd 5 i) = _
  funext k
  refine Fin.addCases (m := 5) (n := 4) (motive := fun k => _ = _)
    (fun j => ?_) (fun j => ?_) k
  · have h : j.castAdd 4 ≠ Fin.natAdd 5 i := by
      intro e
      have he := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at he
      omega
    simp [lift, BalancedCriticalSpectrum.flip, Function.update_of_ne h]
  · by_cases h : j = i
    · subst j
      simp [lift]
    · have h' : Fin.natAdd 5 j ≠ Fin.natAdd 5 i := transverse.injective.ne h
      simp [lift, BalancedCriticalSpectrum.flip, Function.update_of_ne h, Function.update_of_ne h']

private theorem lift_flip_parity (u : Q 5) (p : Q 4) (i : Fin 4) :
    parity (lift u (flip p i)) = !parity (lift u p) := by
  rw [← flip_lift_transverse, parity_flip]

private def freeSign (u : Q 5) : ℝ := ∏ k : Fin 5, if u k then 1 else -1

private theorem freeSign_ne_zero (u : Q 5) : freeSign u ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => by cases u k <;> simp)

private theorem edge_lift (u : Q 5) (p : Q 4) (i : Fin 4) :
    edge (lift u p) (transverse i) = freeSign u * edge p i := by
  rw [edge, matrix_flip_prefix, edge, matrix_flip_prefix, Fin.prod_univ_add (a := 5) (b := 4), freeSign]
  congr 1
  · apply prod_congr rfl
    intro k _
    have h : k.castAdd 4 < transverse i := by
      change k.val < 5 + i.val
      omega
    simp only [h, true_and, lift, Fin.append_left]
    cases u k <;> rfl
  · apply prod_congr rfl
    intro k _
    have h : Fin.natAdd 5 k < transverse i ↔ k < i := by
      change 5 + k.val < 5 + i.val ↔ k.val < i.val
      omega
    simp [h, lift]

/-- Membership in the chosen support is witnessed by a free word of the chosen parity. -/
theorem mem_chosenSupport_iff {C : Finset (Q 9)} {b : Bool} {p : Q 4} :
    p ∈ chosenSupport C b ↔ ∃ u, lift u p ∈ C ∧ parity (lift u p) = b := by
  classical
  simp only [chosenSupport, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hxC, hxb, hxp⟩ := mem_bank.mp hx
    refine ⟨x ∘ (fun i : Fin 5 => i.castAdd 4), ?_⟩
    rw [← hxp, lift_of_project]
    exact ⟨hxC, hxb⟩
  · rintro ⟨u, hu, hb⟩
    exact ⟨lift u p, mem_bank.mpr ⟨hu, hb, lift_transverse u p⟩⟩

private theorem bankVector_sign {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) (u : Q 5)
    (hne : bankVector C σ b p u ≠ 0) :
    bankVector C σ b p u = 1 ∨ bankVector C σ b p u = -1 := by
  by_cases hb : parity (lift u p) = b
  · by_cases hu : lift u p ∈ C
    · simpa [bankVector, switchingVector, hb, hu] using hs.1 _ hu
    · exact (hne (by simp [bankVector, switchingVector, hb, hu])).elim
  · exact (hne (by simp [bankVector, hb])).elim

theorem mem_chosenSupport_iff_bankVector {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) {b : Bool} {p : Q 4} :
    p ∈ chosenSupport C b ↔ ∃ u, bankVector C σ b p u ≠ 0 := by
  rw [mem_chosenSupport_iff]
  constructor
  · rintro ⟨u, hu, hb⟩
    refine ⟨u, ?_⟩
    rcases hs.1 _ hu with h | h <;> simp [bankVector, switchingVector, hu, hb, h]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · by_contra h
      exact hu (by simp [bankVector, switchingVector, h])
    · by_contra h
      exact hu (by simp [bankVector, h])

@[simp] theorem mem_incoming {S : Finset (Q 4)} {p : Q 4} {i : Fin 4} :
    i ∈ incoming S p ↔ flip p i ∈ S := by
  classical
  simp [incoming]

private theorem exterior_row {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hp : p ∉ chosenSupport C b)
    (hsmall : (incoming (chosenSupport C b) p).card ≤ 2)
    (u : Q 5) (hu : parity (lift u p) = !b) :
    (∑ i ∈ incoming (chosenSupport C b) p,
      edge p i * bankVector C σ b (flip p i) u) = 0 := by
  classical
  let A := incoming (chosenSupport C b) p
  let x := lift u p
  have hpar (k : Fin 9) : parity (flip x k) = b := by rw [parity_flip, hu, Bool.not_not]
  have hsub : directions C x ⊆ A.map transverse := by
    intro k hk
    have hmem := (mem_directions C x k).mp hk
    revert hmem
    refine Fin.addCases (m := 5) (n := 4) (motive := fun k => flip x k ∈ C → k ∈ A.map transverse)
      (fun j hj => ?_) (fun i hi => ?_) k
    · exact (hp (mem_chosenSupport_iff.mpr
        ⟨flip u j, flip_lift_free u p j ▸ hj, flip_lift_free u p j ▸ hpar (j.castAdd 4)⟩)).elim
    · change flip x (transverse i) ∈ C at hi
      exact mem_map.mpr ⟨i, mem_incoming.mpr (mem_chosenSupport_iff.mpr
        ⟨u, flip_lift_transverse u p i ▸ hi,
          flip_lift_transverse u p i ▸ hpar (transverse i)⟩), rfl⟩
  have houtside : x ∉ C := by
    intro hx
    have h := card_le_card hsub
    rw [regular_directions C hr hx, card_map] at h
    change 3 ≤ (incoming (chosenSupport C b) p).card at h
    exact (by omega : False)
  have hrow := congrFun (BalancedCriticalSpectrum.ambient_eigenvector (d := 3) C σ hr hs) x
  rw [matrix_row] at hrow
  have hfull : (∑ k : Fin 9, edge x k * switchingVector C σ (flip x k)) = 0 := by
    simpa [switchingVector, houtside] using hrow
  apply (mul_eq_zero.mp ?_).resolve_left (freeSign_ne_zero u)
  calc
    _ = ∑ i ∈ A, edge x (transverse i) * switchingVector C σ (flip x (transverse i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      change _ = edge (lift u p) (transverse i) * _
      rw [edge_lift, flip_lift_transverse, bankVector, lift_flip_parity, hu, Bool.not_not, ite_eq_left rfl,
        mul_assoc]
    _ = ∑ k ∈ A.map transverse, edge x k * switchingVector C σ (flip x k) := by
      rw [sum_map]
    _ = ∑ k : Fin 9, edge x k * switchingVector C σ (flip x k) := by
      apply sum_subset (subset_univ _)
      intro k _ hk
      have h : flip x k ∉ C := fun hm => hk (hsub ((mem_directions C x k).mpr hm))
      simp [switchingVector, h]
    _ = 0 := hfull

/-- An empty chosen bank cannot have exactly one occupied transverse neighbour. -/
theorem incoming_card_ne_one {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b) :
    (incoming (chosenSupport C b) p).card ≠ 1 := by
  classical
  intro hcard
  obtain ⟨σ, hs⟩ := hb
  obtain ⟨i, hi⟩ := card_eq_one.mp hcard
  have hmem : flip p i ∈ chosenSupport C b := mem_incoming.mp (by rw [hi]; simp)
  obtain ⟨u, hu⟩ := (mem_chosenSupport_iff_bankVector hs).mp hmem
  have hu' : parity (lift u (flip p i)) = b := by
    by_contra h
    exact hu (by simp [bankVector, h])
  have hmid : parity (lift u p) = !b := by
    rw [lift_flip_parity] at hu'
    simpa using congrArg Bool.not hu'
  have hrow := exterior_row hr hs hp (by omega) u hmid
  rw [hi, sum_singleton] at hrow
  exact (mul_eq_zero.mp hrow).elim
    (fun h => by have hsq := edge_sq p i; simp [h] at hsq) hu

/-- Cancellation across an empty chosen bank with two candidate directions
identifies the two switching vectors up to the transverse sign. -/
theorem bankVector_transport {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool} {p : Q 4}
    {i j : Fin 4} (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (hp : p ∉ chosenSupport C b) (hij : i ≠ j)
    (hpair : incoming (chosenSupport C b) p = {i, j}) (u : Q 5) :
    bankVector C σ b (flip p j) u =
      transportSign p i j * bankVector C σ b (flip p i) u := by
  classical
  by_cases hmid : parity (lift u p) = !b
  · have hrow := exterior_row hr hs hp (by rw [hpair, card_pair hij]) u hmid
    rw [hpair, sum_pair hij] at hrow
    have h := congrArg (fun z => edge p j * z) hrow
    rw [transportSign, flipSign_cast, flipSign_cast]
    have hsq := edge_sq p j
    linear_combination h - (bankVector C σ b (flip p j) u) * hsq
  · have h (k : Fin 4) : parity (lift u (flip p k)) ≠ b := by
      rw [← flip_lift_transverse]
      exact Q9IsotropicHuang.flip_off_parity _ hmid
    simp [bankVector, h]


/-- Paths through empty two-direction banks, indexed by the product of their signs. -/
inductive TransportPath (S : Finset (Q 4)) : Q 4 → Q 4 → ℝ → Prop
  | nil (p : Q 4) : TransportPath S p p 1
  | cons {p q : Q 4} {i j : Fin 4} {s : ℝ}
      (hp : p ∉ S) (hij : i ≠ j) (hpair : incoming S p = {i, j})
      (rest : TransportPath S (flip p j) q s) :
      TransportPath S (flip p i) q (s * transportSign p i j)

/-- The signed multiplier of a path is exactly the product of its edge multipliers. -/
theorem bankVector_transport_path {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    {b : Bool} {p q : Q 4} {s : ℝ}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (path : TransportPath (chosenSupport C b) p q s) (u : Q 5) :
    bankVector C σ b q u = s * bankVector C σ b p u := by
  induction path with
  | nil => simp
  | cons hp hij hpair _ ih =>
    rw [ih, bankVector_transport hr hs hp hij hpair, mul_assoc]

/-- A closed path based at an occupied bank has sign product one. -/
theorem closed_path_sign_eq_one {C : Finset (Q 9)} {b : Bool} {p : Q 4} {s : ℝ}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∈ chosenSupport C b)
    (path : TransportPath (chosenSupport C b) p p s) : s = 1 := by
  obtain ⟨σ, hs⟩ := hb
  obtain ⟨u, hu⟩ := (mem_chosenSupport_iff_bankVector hs).mp hp
  have h := bankVector_transport_path hr hs path u
  apply mul_right_cancel₀ hu
  simpa only [one_mul] using h.symm

/-- A negative closed path forces its base bank to be empty. -/
theorem not_mem_chosenSupport_of_negative_path {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (path : TransportPath (chosenSupport C b) p p (-1)) :
    p ∉ chosenSupport C b := by
  intro hp
  have h := closed_path_sign_eq_one hr hb hp path
  norm_num at h

/-- Unit labels on the occupied banks satisfying every two-direction relation. -/
structure IsSignedLabel (S : Finset (Q 4)) (sign : Q 4 → Fin 4 → Fin 4 → ℝ)
    (label : Q 4 → ℝ) : Prop where
  unit : ∀ p ∈ S, label p = 1 ∨ label p = -1
  transport : ∀ p ∉ S, ∀ {i j}, i ≠ j → incoming S p = {i, j} →
    label (flip p j) = sign p i j * label (flip p i)

/-- Choose one common nonzero free word for equal bank supports, and take its signed value. -/
theorem exists_signed_label {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    ∃ label, IsSignedLabel (chosenSupport C b) transportSign label := by
  obtain ⟨σ, hs⟩ := hb
  let pick (p : Q 4) := Classical.epsilon (fun u => bankVector C σ b p u ≠ 0)
  refine ⟨fun p => bankVector C σ b p (pick p), ⟨?_, ?_⟩⟩
  · intro p hp
    exact bankVector_sign hs b p _ (Classical.epsilon_spec
      ((mem_chosenSupport_iff_bankVector hs).mp hp))
  · intro p hp i j hij hpair
    have hsign : transportSign p i j ≠ 0 := by
      intro hz
      have h := transportSign_sq p i j
      simp [hz] at h
    have hpick : pick (flip p j) = pick (flip p i) := by
      apply congrArg Classical.epsilon
      funext u
      apply propext
      rw [bankVector_transport hr hs hp hij hpair, mul_ne_zero_iff]
      simp [hsign]
    rw [hpick, bankVector_transport hr hs hp hij hpair]

private def complement : Q 4 ≃ Q 4 where
  toFun p k := !p k
  invFun p k := !p k
  left_inv p := funext fun k => Bool.not_not (p k)
  right_inv p := funext fun k => Bool.not_not (p k)

private theorem complement_flip (p : Q 4) (i : Fin 4) :
    complement (flip p i) = flip (complement p) i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [complement]
  · simp [complement, BalancedCriticalSpectrum.flip, Function.update_of_ne h]

/-- The same multiplier in the true-prefix convention of four-bit masks. -/
def maskTransportSign (p : Q 4) (i j : Fin 4) : ℝ :=
  transportSign (complement p) i j

theorem maskTransportSign_eq (p : Q 4) (i j : Fin 4) :
    maskTransportSign p i j =
      -(∏ k : Fin 4, if k < i ∧ p k then (-1 : ℝ) else 1) *
        ∏ k : Fin 4, if k < j ∧ p k then (-1 : ℝ) else 1 := by
  simp only [maskTransportSign, transportSign, flipSign_cast, matrix_flip_prefix,
    complement, Equiv.coe_fn_mk, Bool.not_eq_false_eq_eq_true]

/-- Huang covariance changes the sign convention by a vertex gauge on the same support. -/
theorem exists_mask_signed_label {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    ∃ label, IsSignedLabel (chosenSupport C b) maskTransportSign label := by
  obtain ⟨label, hlabel⟩ := exists_signed_label (b := b) hr hb
  obtain ⟨θ, hθ, hg, _⟩ :=
    HuangCubeCovariance.exists_signed_covariance complement (Equiv.refl _) complement_flip
  have hsq (p : Q 4) : θ p ^ 2 = 1 := sq_eq_one_iff.mpr (hθ p)
  refine ⟨fun p => θ p * label p, ⟨?_, ?_⟩⟩
  · intro p hp
    rcases hθ p with h | h <;>
      rcases hlabel.unit p hp with h' | h' <;> simp [h, h']
  · intro p hp i j hij hpair
    have hedge (k : Fin 4) : edge (complement p) k = θ p * edge p k * θ (flip p k) := by
      have h := hg p k
      rw [complement_flip] at h
      exact h
    rw [hlabel.transport p hp hij hpair, maskTransportSign, transportSign, transportSign]
    simp only [flipSign_cast, hedge]
    calc
      _ = (θ p ^ 2 * θ (flip p i) ^ 2) *
          (-(edge p i) * edge p j * (θ (flip p j) * label (flip p i))) := by
        rw [hsq, hsq]
        ring
      _ = _ := by ring

private def fromSignedReal (a : ℝ) : ℤ :=
  if a = 1 then 1 else if a = -1 then -1 else 0

private theorem fromSignedReal_cast {a : ℝ} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    (fromSignedReal a : ℝ) = a := by
  rcases h with rfl | rfl | rfl <;> norm_num [fromSignedReal]

private theorem unitOrZero_bank {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) (u : Q 5) :
    bankVector C σ b p u = 0 ∨ bankVector C σ b p u = 1 ∨ bankVector C σ b p u = -1 := by
  by_cases h : bankVector C σ b p u = 0
  · exact Or.inl h
  · exact Or.inr (bankVector_sign hs b p u h)

private theorem unitOrZero_switch {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (x : Q 9) :
    switchingVector C σ x = 0 ∨ switchingVector C σ x = 1 ∨ switchingVector C σ x = -1 := by
  by_cases hx : x ∈ C
  · exact Or.inr (by simpa [switchingVector, hx] using hs.1 x hx)
  · simp [switchingVector, hx]

private def freeSignInt (u : Q 5) : ℤ := ∏ k : Fin 5, if u k then 1 else -1

private theorem freeSignInt_cast (u : Q 5) : (freeSignInt u : ℝ) = freeSign u := by
  rw [freeSignInt, freeSign, Int.cast_prod]
  apply prod_congr rfl
  intro k _
  cases u k <;> simp

private theorem freeSign_sq (u : Q 5) : freeSign u ^ 2 = 1 := by
  rw [freeSign, ← Finset.prod_pow]
  exact prod_eq_one (fun k _ => by cases u k <;> simp)

private theorem bankRow_dvd_three {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (u : Q 5) (p : Q 4) (hp : p ∉ chosenSupport C b) :
    3 ∣ ∑ i : Fin 4, flipSign i p * fromSignedReal (bankVector C σ b (flip p i) u) := by
  classical
  by_cases hb : parity (lift u p) = b
  · have hz (i : Fin 4) : bankVector C σ b (flip p i) u = 0 := by
      cases b <;> simp [bankVector, lift_flip_parity, hb]
    simp [hz, fromSignedReal]
  · have hu : parity (lift u p) = !b := by cases b <;> cases h : parity (lift u p) <;> simp_all
    let x := lift u p
    have hpar (k : Fin 9) : parity (flip x k) = b := by rw [parity_flip, hu, Bool.not_not]
    have hrow := congrFun
      (BalancedCriticalSpectrum.ambient_eigenvector (d := 3) C σ hr hs) x
    rw [matrix_row, Fin.sum_univ_add (a := 5) (b := 4)] at hrow
    have hfree : (∑ i : Fin 5, edge x (i.castAdd 4) *
        switchingVector C σ (flip x (i.castAdd 4))) = 0 := by
      apply sum_eq_zero
      intro i _
      have hnone : flip x (i.castAdd 4) ∉ C := fun hi =>
        hp (mem_chosenSupport_iff.mpr
          ⟨flip u i, flip_lift_free u p i ▸ hi, flip_lift_free u p i ▸ hpar _⟩)
      simp [switchingVector, hnone]
    rw [hfree, zero_add] at hrow
    have hsum : freeSign u *
        (∑ i : Fin 4, edge p i * bankVector C σ b (flip p i) u) =
          3 * switchingVector C σ x := by
      rw [mul_sum]
      have heq : (∑ i : Fin 4, freeSign u * (edge p i * bankVector C σ b (flip p i) u)) =
          ∑ i : Fin 4, edge x (Fin.natAdd 5 i) * switchingVector C σ (flip x (Fin.natAdd 5 i)) := by
        apply sum_congr rfl
        intro i _
        change _ = edge (lift u p) (transverse i) *
          switchingVector C σ (flip (lift u p) (transverse i))
        rw [edge_lift, flip_lift_transverse, bankVector, lift_flip_parity, hu,
          Bool.not_not, ite_eq_left rfl, mul_assoc]
      rw [heq, hrow]
      norm_num
    refine ⟨freeSignInt u * fromSignedReal (switchingVector C σ x), ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    simp only [flipSign_cast, fromSignedReal_cast (unitOrZero_bank hs _ _ _),
      fromSignedReal_cast (unitOrZero_switch hs _), freeSignInt_cast]
    have h := congrArg (fun z : ℝ => freeSign u * z) hsum
    calc
      (∑ i : Fin 4, edge p i * bankVector C σ b (flip p i) u) =
          (freeSign u ^ 2) * (∑ i : Fin 4, edge p i * bankVector C σ b (flip p i) u) := by
        rw [freeSign_sq, one_mul]
      _ = _ := by nlinarith [h]

/-- Every occupied bank is detected by a vector in the transverse Huang kernel modulo three. -/
theorem exists_mod_three_label {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (q : Q 4) (hq : q ∈ chosenSupport C b) :
    ∃ x : Q 4 → ZMod 3, x q ≠ 0 ∧ (∀ p ∉ chosenSupport C b, x p = 0) ∧
      ∀ p ∉ chosenSupport C b, (∑ i : Fin 4, ((flipSign i p : ℤ) : ZMod 3) * x (flip p i)) = 0 := by
  obtain ⟨σ, hs⟩ := hb
  obtain ⟨u, hu⟩ := (mem_chosenSupport_iff_bankVector hs).mp hq
  refine ⟨fun p => (fromSignedReal (bankVector C σ b p u) : ZMod 3), ?_, ?_, ?_⟩
  · rcases bankVector_sign hs b q u hu with h | h <;> norm_num [h, fromSignedReal]
  · intro p hp
    have hz : bankVector C σ b p u = 0 := by
      by_contra h
      exact hp ((mem_chosenSupport_iff_bankVector hs).mpr ⟨u, h⟩)
    simp [hz, fromSignedReal]
  · intro p hp
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
      (bankRow_dvd_three hr hs u p hp)
    push_cast at hd
    exact hd

#print axioms exists_mod_three_label

/-- A linear combination of exterior Huang rows can force an occupied bank to vanish. -/
theorem no_mod_three_row_certificate {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (S T : Finset (Q 4)) (hS : chosenSupport C b = S)
    (q : Q 4) (hq : q ∈ S) (hT : Disjoint T S) (weight : Q 4 → ZMod 3)
    (hcoeff : ∀ r ∈ S,
      (∑ p ∈ T, ∑ i : Fin 4, if flip p i = r then
        weight p * (flipSign i p : ZMod 3) else 0) = if r = q then 1 else 0) : False := by
  have hq' : q ∈ chosenSupport C b := hS.symm ▸ hq
  obtain ⟨x, hxq, hzero, hrow⟩ := exists_mod_three_label hr hb q hq'
  rw [hS] at hzero hrow
  let a (p : Q 4) (i : Fin 4) : ZMod 3 := weight p * (flipSign i p : ZMod 3)
  have hterm (p : Q 4) (i : Fin 4) :
      (∑ r ∈ S, (if flip p i = r then a p i else 0) * x r) =
        a p i * x (flip p i) := by
    by_cases hp : flip p i ∈ S
    · simp [ite_mul, hp]
    · simp [ite_mul, hp, hzero _ hp]
  have hc : (∑ r ∈ S, (∑ p ∈ T, ∑ i : Fin 4,
      if flip p i = r then a p i else 0) * x r) = x q := by
    refine (sum_congr rfl fun r hr => congrArg (fun s : ZMod 3 => s * x r) (hcoeff r hr)).trans ?_
    simp [ite_mul, hq]
  have hc' : (∑ r ∈ S, (∑ p ∈ T, ∑ i : Fin 4,
      if flip p i = r then a p i else 0) * x r) = 0 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro p hp
    rw [sum_comm]
    simp_rw [hterm, a, mul_assoc, ← mul_sum]
    rw [hrow p (disjoint_left.mp hT hp), mul_zero]
  exact hxq (hc.symm.trans hc')

#print axioms no_mod_three_row_certificate

/-- The transverse word for a four-bit mask, with bit zero on the first transverse axis. -/
def maskWord (m : Fin 16) : Q 4 := fun i => m.val.testBit i.val

local notation "S₁₁" => ({maskWord 1, maskWord 2, maskWord 4, maskWord 11, maskWord 13} : Finset (Q 4))
local notation "T₁₁" => ({maskWord 0, maskWord 3, maskWord 6} : Finset (Q 4))

private def bank11Weight (p : Q 4) : ZMod 3 := if p = maskWord 3 then -1 else 1

/-- On the occupied columns, exterior rows 0, 3, and 6 with weights 1, -1, and 1
give the coordinate row for bank 11 in the false-prefix convention. -/
theorem bank11_row_coefficients :
    ∀ r ∈ S₁₁,
      (∑ p ∈ T₁₁, ∑ i : Fin 4, if flip p i = r then
        bank11Weight p * (flipSign i p : ZMod 3) else 0) =
        if r = maskWord 11 then 1 else 0 := by
  intro r hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The three exterior rows exclude this chosen support for a balanced cubic component. -/
theorem no_chosenSupport_bank11 {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) : chosenSupport C b ≠ S₁₁ := by
  intro hS
  exact no_mod_three_row_certificate hr hb S₁₁ T₁₁ hS (maskWord 11) (by decide)
    (by decide) bank11Weight bank11_row_coefficients

#print axioms bank11_row_coefficients
#print axioms no_chosenSupport_bank11

#print axioms incoming_card_ne_one
#print axioms bankVector_transport
#print axioms bankVector_transport_path
#print axioms closed_path_sign_eq_one
#print axioms not_mem_chosenSupport_of_negative_path
#print axioms exists_signed_label
#print axioms maskTransportSign_eq
#print axioms exists_mask_signed_label

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport
