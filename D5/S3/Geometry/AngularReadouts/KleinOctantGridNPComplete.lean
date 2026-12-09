/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridNPComplete
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridNPComplete
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dense fixed-107-coordinate binary grid is NP-complete under single-tape polynomial-time many-one reductions; certificates for positive instances have at most the length of the instance. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRowProbe
import D5.S3.Geometry.AngularReadouts.KleinOctantResiduePacket
import D5.S3.Geometry.AngularReadouts.KleinOctantGridHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridNPComplete
set_option autoImplicit false

open Complexity KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantPermissionReader
open KleinOctantPinQueries KleinOctantUniformVerifier KleinOctantSynchronousRows TernarySupportTransfer

def verify (A : KleinOctantResidueAutomaton.Machine) (xs : Word) :=
  KleinOctantResiduePacket.check A xs && !KleinOctantRowProbe.rowError xs

theorem verifier_in_p (A : KleinOctantResidueAutomaton.Machine) : InP (fun xs => verify A xs=true) :=
  BinaryDecisionConjunction.combine (fun c err => c && !err)
    (KleinOctantResiduePacket.in_p A) KleinOctantRowProbe.in_p

private theorem on_packet (A : KleinOctantResidueAutomaton.Machine) (a : File) (w : Witness a) :
    verify A (packet a w)=true ↔ KleinOctantResiduePacket.check A (packet a w)=true ∧
      rowsMatch lines (den a) w (fun _ => 0) := by
  simp only [verify,Bool.and_eq_true,KleinOctantRowProbe.rowError,inspect_packet,Bool.not_not,rows_exact]

theorem certificate_bound (a : File) (w : Witness a) : (certificate w).length≤(pack a).length := by
  rw [certificate_length,length_pack]
  have := (witness_length a.first a.second).2
  omega

private theorem accepted_shape (A : KleinOctantResidueAutomaton.Machine) {xs cert : Word}
    (ok : verify A (pairWords xs cert)=true) :
    ∃ (a : File) (w : Witness a), xs=pack a ∧ cert=certificate w := by
  have checked := (Bool.and_eq_true_iff.mp ok).1
  have pinned := (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨a,w,eq,_⟩ := (KleinOctantPinnedVerifier.accepted _).1 pinned
  have same := congrArg StackPair.decodePair eq
  simp only [packet,StackPair.decodePair_pairWords,Option.some.injEq,Prod.mk.injEq] at same
  exact ⟨a,w,same⟩

/-- An exact verifier on all raw inputs, with a linear certificate bound. -/
theorem characterization : ∃ A : KleinOctantResidueAutomaton.Machine, ∀ xs, language xs ↔
    ∃ cert : Word, cert.length≤xs.length ∧ verify A (pairWords xs cert)=true := by
  obtain ⟨A,remaining⟩ := KleinOctantResiduePacket.remaining
  refine ⟨A,fun xs => ?_⟩
  rw [remaining]
  constructor
  · rintro ⟨a,w,rfl,ok,rows⟩
    exact ⟨certificate w,certificate_bound a w,(on_packet A a w).2 ⟨ok,rows⟩⟩
  · rintro ⟨cert,_,ok⟩
    obtain ⟨a,w,rfl,rfl⟩ := accepted_shape A ok
    exact ⟨a,w,rfl,(on_packet A a w).1 ok⟩

theorem in_np : InNP language := by
  obtain ⟨A,spec⟩ := characterization
  obtain ⟨M,time,correct⟩ := verifier_in_p A
  refine ⟨M,1,1,time,fun xs => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨cert,len,ok⟩
    exact ⟨cert,by simpa only [powerBound_eq,pow_one,one_mul] using Nat.le_succ_of_le len,
      (correct _).1 ok⟩
  · rintro ⟨cert,_,accept⟩
    have ok := (correct _).2 accept
    obtain ⟨a,w,rfl,rfl⟩ := accepted_shape A ok
    exact ⟨certificate w,certificate_bound a w,ok⟩

theorem np_complete : NPComplete language := ⟨in_np,KleinOctantGridHardness.np_hard⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantGridNPComplete
