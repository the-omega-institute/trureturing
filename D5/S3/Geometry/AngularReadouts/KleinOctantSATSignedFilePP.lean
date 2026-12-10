/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedFilePP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedFilePP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Establish membership of ternary signed face-file positivity in PP under the fair-bit single-tape verifier formulation. One fixed polynomial-time tape machine handles every physical input and its branch count agrees with the exact word tally. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairTrialTape
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinMajority

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFilePP
open Complexity Finset
open KleinOctantSATFairTrialTape (machine decision tape_run)
open KleinOctantSATFairWordTrial (trial)
open KleinOctantSATFirstTruePairReadout (positive)
set_option autoImplicit false

/-- Count only actual accepting computations of the specified deterministic tape verifier. -/
noncomputable def accepting (M : Machine) (x : Word) (k : ℕ) : ℕ := by
  classical
  exact (univ.filter fun r : Fin k → Bool => Accepts M (pairWords x (List.ofFn r))).card

/-- Strict majority over a polynomial number of independent fair coins on a polynomial-time verifier. -/
def InPP (L : Language) : Prop :=
  ∃ (p : Polynomial ℕ) (M : Machine),PolynomialTimeMachine M ∧
    ∀ x,L x ↔ 2^(p.eval x.length)<2*accepting M x (p.eval x.length)

theorem polynomialTime : PolynomialTimeMachine machine := by
  refine ⟨220000,2,?_⟩
  intro z
  obtain ⟨n,t,lim,run⟩ := tape_run z
  exact ⟨n,decision z,t,by simpa only [powerBound_eq] using lim,run⟩

theorem branch_iff (w r : Word) : Accepts machine (pairWords w r) ↔ trial w r=true := by
  obtain ⟨n,t,_,run⟩ := tape_run (pairWords w r)
  simp only [decision,StackPair.decodePair_pairWords,Option.any_some] at run
  constructor
  · rintro ⟨k,u,ok⟩
    exact congrArg Prod.fst (run_deterministic machine _ run ok)
  · intro yes; rw [yes] at run; exact ⟨n,t,run⟩

theorem machine_count (w : Word) : accepting machine w (2*w.length+1)=KleinOctantSATFixedCoinMajority.count w := by
  classical
  rw [KleinOctantSATFixedCoinMajority.count,KleinOctantSATFairBranchPadding.accepted_card]
  simp only [accepting,branch_iff]

theorem inPP : InPP positive := by
  refine ⟨2*Polynomial.X+1,machine,polynomialTime,?_⟩
  intro w
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
  rw [machine_count,KleinOctantSATFixedCoinMajority.count,KleinOctantSATFairBranchPadding.accepted_card,
    KleinOctantSATFixedCoinMajority.strict,pow_succ]
  omega

/-- The bound in terms of the source file includes its complete fixed-length random word and the pair header. -/
theorem source_time (w : Word) (r : Fin (2*w.length+1) → Bool) :
    ∃ n tape,n≤220000*(4*w.length+3)^2 ∧
      runInput machine n (pairWords w (List.ofFn r))=some (trial w (List.ofFn r),tape) := by
  obtain ⟨n,t,lim,run⟩ := tape_run (pairWords w (List.ofFn r))
  refine ⟨n,t,?_,?_⟩
  · simp only [pairWords_length,List.length_ofFn] at lim
    simpa only [show 2*w.length+1+(2*w.length+1)+1=4*w.length+3 by omega] using lim
  · simpa only [decision,StackPair.decodePair_pairWords,Option.any_some] using run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFilePP
