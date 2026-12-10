/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedNPComplete
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedNPComplete
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary language of edge-paired three-axis face files is NP-complete under single-tape polynomial many-one reductions, with no input promise. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedWordVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedNPComplete
open Complexity KleinOctantSATPairedWordVerifier
open KleinOctantSATBipyramidHardness (PairedLanguage)
set_option autoImplicit false

def machine := StackCompile.compile stack

theorem tape_run (word : Word) : ∃ t tape, t≤3000000*(word.length+1)^4 ∧
    runInput machine t word=some (decision word,tape) := by
  obtain ⟨t,R,lim,run⟩ := stack_run word
  obtain ⟨s,tape,bound,sim,_⟩ := StackCompile.simulate stack t word (decision word,R) run
  refine ⟨s,tape,bound.trans ((StackCompile.budget_mono stack word.length lim).trans ?_),sim⟩
  let L := word.length
  change 2*L+2*20+9+(180*(L+1)^2)*(4*((20+1)*(L+180*(L+1)^2+1)+1)+13)≤3000000*(L+1)^4
  nlinarith only [Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]

theorem accepts (word : Word) : Accepts machine word ↔ decision word=true := by
  obtain ⟨t,tape,_,h⟩ := tape_run word
  constructor
  · rintro ⟨s,u,acc⟩
    exact congrArg Prod.fst (run_deterministic machine (initial machine word) h acc)
  · intro yes
    rw [yes] at h
    exact ⟨t,tape,h⟩

theorem inNP : InNP PairedLanguage := by
  refine ⟨machine,2,1,⟨3000000,4,?_⟩,?_⟩
  · intro word
    obtain ⟨t,tape,lim,run⟩ := tape_run word
    exact ⟨t,decision word,tape,lim,run⟩
  · intro w
    have pair (cs : Word) : Accepts machine (pairWords w cs) ↔ KleinOctantSATPairedRowCheck.verifier w cs=true := by
      rw [accepts]
      simp [decision]
    rw [KleinOctantSATPairedRowCheck.certificate_iff]
    constructor
    · rintro ⟨cs,h⟩
      refine ⟨cs,?_,(pair cs).mpr h⟩
      have len := KleinOctantSATPairedRowCheck.cert_length h
      simp [powerBound_eq]
      omega
    · rintro ⟨cs,_,h⟩
      exact ⟨cs,(pair cs).mp h⟩

theorem np_complete : NPComplete PairedLanguage := ⟨inNP,KleinOctantSATBipyramidHardness.np_hard⟩
theorem reduces_to_cnf_sat : PolyRed PairedLanguage SAT.SAT := inNP.polyRed_sat

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedNPComplete
