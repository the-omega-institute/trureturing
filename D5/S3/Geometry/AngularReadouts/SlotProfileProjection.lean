/- GID: D5/S3/Geometry/AngularReadouts/SlotProfileProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotProfileProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A family summing each feasible visible slot history once, with its weight read from visible payload slots, is the native permanent witness polynomial. -/
import D5.S3.Geometry.AngularReadouts.SlotVisibleFrame
import D5.S3.Geometry.AngularReadouts.IntervalRookPermanent

namespace D5.S3.Geometry.AngularReadouts.SlotProfileProjection
open SlotVisibleFrame SlotCompletion IntervalSlotReader IntervalRecordCount IntervalTape
set_option autoImplicit false

/-- Read just the first unordered slot of each three-frame block. -/
def payloadSlots : List Slot → List Bool
  | a::_::_::ss => signal a :: payloadSlots ss
  | _ => []

theorem decode_profile (bs : List Bool) : payloadSlots (profile bs)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> exact congrArg (_ :: ·) ih

theorem profile_length (bs : List Bool) : (profile bs).length=3*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have len : (triple b).length=3 := by cases b <;> rfl
    change ((triple b++wire bs).map slot).length=3*(bs.length+1)
    simp only [List.length_map,List.length_append,len,Nat.mul_succ]
    simpa [profile,Nat.add_comm] using ih

/-- The allowed profiles are the position-wise masks (00 or 25),25,25.
    A profile is retained once if it admits any ordered window witness. -/
noncomputable def profiles (n : ℕ) (ws : List Window) : Finset (List Slot) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).image (fun a => profile (List.ofFn a))).filter
    (fun ss => (completions ss (SlotVisibleFrame.compile n ws)).Nonempty)

theorem profile_image (n : ℕ) (ws : List Window) :
    profiles n ws = (records n ws).image profile := by
  classical
  ext ss
  simp only [profiles,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,rfl⟩,gs,hg⟩
    obtain ⟨hv,hs⟩ := (mem_completions _ _ _).mp hg
    have exactTest := full_tests (List.ofFn a) ws gs hv
    rw [List.length_ofFn] at exactTest
    exact ⟨_,(mem_records _ _ _).mpr ⟨List.length_ofFn,(exactTest.mp hs).2⟩,rfl⟩
  · rintro ⟨bs,h,rfl⟩
    obtain ⟨hl,hw⟩ := (mem_records _ _ _).mp h
    obtain ⟨a,eq⟩ := represent hl
    refine ⟨⟨a,congrArg profile eq.symm⟩,wire bs,(mem_completions _ _ _).mpr ⟨rfl,?_⟩⟩
    rw [← hl]
    exact (full_tests _ _ _ rfl).mpr ⟨rfl,hw⟩

theorem sum_profiles {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window) (weight : List Bool → R) :
    ∑ ss ∈ profiles n ws, weight (payloadSlots ss) = ∑ bs ∈ records n ws, weight bs := by
  classical
  have inj : Function.Injective profile := Function.LeftInverse.injective decode_profile
  rw [profile_image,Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  simp only [decode_profile]

open IntervalDifferenceCompiler IntervalWeightedSum IntervalTerminalWeight

noncomputable def family (k : ℕ) : MvPolynomial (IntervalRookPermanent.Coordinate k) ℚ :=
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
  ∑ ss ∈ profiles (length es+1) (IntervalDifferenceCompiler.compile es),
    let bs := payloadSlots ss
    monomial (fun i => MvPolynomial.X (some i)) (decode bs) *
      (if bs[length es]?.getD false then MvPolynomial.X none else 1)

theorem same_family (k : ℕ) : family k=IntervalRookPermanent.family k := by
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
  exact sum_profiles (R:=MvPolynomial (IntervalRookPermanent.Coordinate k) ℚ) (length es+1)
    (IntervalDifferenceCompiler.compile es) (fun bs =>
      monomial (fun i => MvPolynomial.X (some i)) (decode bs) *
        (if bs[length es]?.getD false then MvPolynomial.X none else 1))

theorem permanent {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (IntervalRookPermanent.projectVariable A) (family k)=A.permanent := by
  rw [same_family,IntervalRookPermanent.aeval_family]

end D5.S3.Geometry.AngularReadouts.SlotProfileProjection
