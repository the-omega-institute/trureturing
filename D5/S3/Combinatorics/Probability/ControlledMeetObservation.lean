/- GID: D5/S3/Combinatorics/Probability/ControlledMeetObservation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ControlledMeetObservation
   mirror-E: none(waiver:finite-controlled-meet-channels)
   anchors: []
   utility: none
   digest: Actual iid intersection law realizes arbitrary finite meet channels and identifies exactly their unrooted and common-anchor pushforward probabilities. -/
import D5.S3.Combinatorics.Probability.CouponIntersectionInverse
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.ControlledMeetObservation

open CouponIntersectionInverse
noncomputable section
set_option autoImplicit false

variable {I P : Type*} [Fintype I] [Fintype P] [SemilatticeInf P]
  [DecidableEq P] [DecidableLE P]

/-- The literal finite principal ideal records all filters passed by a semilattice atom. -/
def ideal (x : P) : Finset P := Finset.univ.filter fun t=>t≤x

private theorem mem_ideal (x t : P) : t∈ideal x ↔ t≤x := by
  simp [ideal]

private theorem ideal_inf (x y : P) : ideal (x⊓y)=ideal x∩ideal y := by
  ext t
  simp [mem_ideal,le_inf_iff]

private theorem ideal_injective : Function.Injective (ideal : P→Finset P) := by
  intro x y h
  apply le_antisymm
  · have hx : x∈ideal x := (mem_ideal x x).2 le_rfl
    rw [h] at hx
    exact (mem_ideal y x).1 hx
  · have hy : y∈ideal y := (mem_ideal y y).2 le_rfl
    rw [←h] at hy
    exact (mem_ideal x y).1 hy

/-- Exact unrooted probability of a channel atom, not its tuple of signatures. -/
def push (φ : I→P) (w : I→ℝ) (b : P) : ℝ :=
  ∑ i : I,if φ i=b then w i else 0

/-- The actual full set intersection observation after replacing each semilattice
atom by its literal principal ideal. This representation needs no top element. -/
def observation (φ : I→P) (w : I→ℝ) (k : ℕ) : Finset P→ℝ :=
  intersectionMass (fun i=>ideal (φ i)) w k Finset.univ

private def encodedPush (φ : I→P) (w : I→ℝ) (T : Finset P) : ℝ :=
  ∑ i : I,if ideal (φ i)=T then w i else 0

private theorem regroup {X : Type*} [Fintype X] [DecidableEq X]
    (φ : I→X) (w : I→ℝ) (f : X→ℝ) :
    (∑ x : X,(∑ i : I,if φ i=x then w i else 0)*f x)=
      ∑ i : I,w i*f (φ i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul]
  simp

private theorem encoded_recurrence (φ : I→P) (w : I→ℝ)
    (k : ℕ) (S T : Finset P) :
    intersectionMass id (encodedPush φ w) k S T=
      intersectionMass (fun i=>ideal (φ i)) w k S T := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [intersectionMass,encodedPush]
    rw [regroup (fun i=>ideal (φ i)) w]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ=>w i*x) (ih (S∩ideal (φ i)))

private theorem encoded_eq_iff (φ : I→P) (w v : I→ℝ) :
    encodedPush φ w=encodedPush φ v ↔ push φ w=push φ v := by
  constructor
  · intro h
    funext b
    have he := congrFun h (ideal b)
    simpa [encodedPush,push,ideal_injective.eq_iff] using he
  · intro h
    funext T
    by_cases ht : ∃ b : P,ideal b=T
    · obtain ⟨b,rfl⟩:=ht
      simpa [encodedPush,push,ideal_injective.eq_iff] using congrFun h b
    · have him : ∀ i : I,ideal (φ i)≠T := fun i hi=>ht ⟨φ i,hi⟩
      simp [encodedPush,him]

private theorem encoded_nonneg (φ : I→P) (w : I→ℝ)
    (hw : ∀ i,0≤w i) (T : Finset P) : 0≤encodedPush φ w T := by
  unfold encodedPush
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [hw]

/-- The actual iid observation has precisely the upper-filter kth-power
readout. This uses the existing coupon full-law theorem, not a new sample recursion. -/
theorem actual_meet_filter_power (φ : I→P) (w : I→ℝ) (k : ℕ) (t : P) :
    containment (observation φ w k) {t}=
      (∑ i : I,if t≤φ i then w i else 0)^k := by
  unfold observation
  rw [actual_containment_power,if_pos (Finset.subset_univ _)]
  congr 1
  unfold atomContainment
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.singleton_subset_iff,mem_ideal]

private theorem anchored_initial (φ : I→P) (w : I→ℝ)
    (a : P) (k : ℕ) (S T : Finset P) (hS : S⊆ideal a) :
    intersectionMass (fun i=>ideal (a⊓φ i)) w k S T=
      intersectionMass (fun i=>ideal (φ i)) w k S T := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [intersectionMass,ideal_inf]
    apply Finset.sum_congr rfl
    intro i _
    have he : S∩(ideal a∩ideal (φ i))=S∩ideal (φ i) := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hS h.1,h.2⟩⟩
    rw [he]
    simpa only [ideal_inf] using congrArg (fun x : ℝ=>w i*x)
      (ih (S∩ideal (φ i)) (Finset.inter_subset_left.trans hS))

/-- One or more preanchored draws are identical to ordinary draws from
the rooted channel, because the anchor is idempotent. The starting ideal
is actual common-tag information, not an independent hypothetical output. -/
theorem actual_rooted_observation (φ : I→P) (w : I→ℝ) (a : P) (k : ℕ) :
    observation (fun i=>a⊓φ i) w (k+1)=
      intersectionMass (fun i=>ideal (φ i)) w (k+1) (ideal a) := by
  funext T
  unfold observation
  simp only [intersectionMass,Finset.univ_inter,ideal_inf]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [ideal_inf] using congrArg (fun x : ℝ=>w i*x)
    (anchored_initial φ w a k (ideal a∩ideal (φ i)) T Finset.inter_subset_left)

/-- Equality of actual full nonnegative positive-horizon observations
is exactly equality of unrooted channel pushforwards, even for noninjective
maps and nondistributive finite semilattices. -/
theorem actual_observation_eq_iff_push (φ : I→P) (w v : I→ℝ)
    (hw : ∀ i,0≤w i) (hv : ∀ i,0≤v i) (k : ℕ) (hk : 0<k) :
    observation φ w k=observation φ v k ↔ push φ w=push φ v := by
  have he (q : I→ℝ) : iidLaw (encodedPush φ q) k=observation φ q k := by
    funext T
    exact encoded_recurrence φ q k Finset.univ T
  rw [←he w,←he v]
  constructor
  · intro h
    exact (encoded_eq_iff φ w v).1
      (actual_full_intersection_identifies (encodedPush φ w) (encodedPush φ v)
        (encoded_nonneg φ w hw) (encoded_nonneg φ v hv) k hk h)
  · intro h
    rw [(encoded_eq_iff φ w v).2 h]

/-- Complete actual common-anchor identifiability test. Across any
controlled family of channels the equality constraints stack as separate
rooted pushforward constraints, not pointwise joint signature injectivity. -/
theorem actual_anchored_observation_eq_iff (φ : I→P) (w v : I→ℝ)
    (hw : ∀ i,0≤w i) (hv : ∀ i,0≤v i) (a : P) (k : ℕ) :
    intersectionMass (fun i=>ideal (φ i)) w (k+1) (ideal a)=
      intersectionMass (fun i=>ideal (φ i)) v (k+1) (ideal a) ↔
      push (fun i=>a⊓φ i) w=push (fun i=>a⊓φ i) v := by
  rw [←actual_rooted_observation φ w a k,←actual_rooted_observation φ v a k]
  exact actual_observation_eq_iff_push _ w v hw hv _ (Nat.succ_pos k)

variable {J : Type*} [Fintype J]

/-- The exact controlled-channel equality criterion on a hidden atom carrier,
with arbitrary dependent finite semilattice outputs represented as principal ideals.
This is the native equality mechanism behind the stacked unrooted and rooted rank
conditions; sample complexity/adaptive testing is separate written mathematics. -/
theorem actual_controlled_observation_eq_iff
    (Q : J→Type*) [∀ j,Fintype (Q j)] [∀ j,SemilatticeInf (Q j)]
    [∀ j,DecidableEq (Q j)] [∀ j,DecidableLE (Q j)]
    (φ : ∀ j,I→Q j) (w v : I→ℝ)
    (hw : ∀ i,0≤w i) (hv : ∀ i,0≤v i) (k : ℕ) (hk : 0<k) :
    (∀ j,observation (φ j) w k=observation (φ j) v k) ↔
      ∀ j,push (φ j) w=push (φ j) v := by
  constructor
  · intro h j
    exact (actual_observation_eq_iff_push (φ j) w v hw hv k hk).1 (h j)
  · intro h j
    exact (actual_observation_eq_iff_push (φ j) w v hw hv k hk).2 (h j)

/-- Stacked common-anchor observations are exactly the stacked rooted
law constraints for one hidden anchor across all channels. Unlike a tuple
of signatures, this tests each channel probability pushforward separately. -/
theorem actual_controlled_anchored_eq_iff
    (Q : J→Type*) [∀ j,Fintype (Q j)] [∀ j,SemilatticeInf (Q j)]
    [∀ j,DecidableEq (Q j)] [∀ j,DecidableLE (Q j)]
    (φ : ∀ j,I→Q j) (w v : I→ℝ)
    (hw : ∀ i,0≤w i) (hv : ∀ i,0≤v i) (a : I) (k : ℕ) :
    (∀ j,intersectionMass (fun i=>ideal (φ j i)) w (k+1) (ideal (φ j a))=
      intersectionMass (fun i=>ideal (φ j i)) v (k+1) (ideal (φ j a))) ↔
      ∀ j,push (fun i=>φ j a⊓φ j i) w=push (fun i=>φ j a⊓φ j i) v := by
  constructor
  · intro h j
    exact (actual_anchored_observation_eq_iff (φ j) w v hw hv (φ j a) k).1 (h j)
  · intro h j
    exact (actual_anchored_observation_eq_iff (φ j) w v hw hv (φ j a) k).2 (h j)

end
end D5.S3.Combinatorics.Probability.ControlledMeetObservation
