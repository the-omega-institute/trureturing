/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPinnedVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPinnedVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One polynomial-time single-tape predicate checks exact grid and certificate framing, denominator positivity, every physical permission, pinned zeros and tip nonvanishing. Its remaining geometric conditions are row sums and the finite residue scan. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPinQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPinnedVerifier
set_option autoImplicit false

open Complexity KleinOctantPinQueries KleinOctantUniformVerifier
open KleinOctantBinaryGrid KleinOctantBinaryFrame KleinOctantSynchronousRows KleinOctantResidueReadback
open KleinOctantPermissionReader TernarySupportTransfer

def tipSet (xs : Complexity.Word) := inspect (fun _ w => !zeroWord w tipCell) xs
def pinError (xs : Complexity.Word) := inspect (fun _ w => !marked w) xs

def check (xs : Complexity.Word) := (KleinOctantFrameProbe.check xs && KleinOctantPermissionTape.check xs) &&
  (tipSet xs && !pinError xs)

theorem in_p : InP (fun xs => check xs=true) := by
  have tip := inspect_in_p (someExtra true) (fun _ w => !zeroWord w tipCell) (fun a w => by
    rw [extra_exact]; change (¬zeroAt w tipCell) ↔ _
    rw [←zero_exact]; cases zeroWord w tipCell <;> decide)
  have pins := inspect_in_p pinnedHit (fun _ w => !marked w) (fun a w => by
    rw [pinned_exact,←marked_exact]; cases marked w <;> decide)
  have frame : InP (fun xs => KleinOctantFrameProbe.check xs=true) := by
    simpa only [KleinOctantFrameProbe.check_iff] using KleinOctantFrameProbe.in_p
  exact BinaryDecisionConjunction.combine (· && ·)
    (BinaryDecisionConjunction.combine (· && ·) frame KleinOctantPermissionTape.in_p)
    (BinaryDecisionConjunction.combine (fun t e => t && !e) tip pins)

theorem packet_exact (a : File) (w : Witness a) : check (packet a w)=true ↔
    0<readWord (den a) ∧ (∀ i j h, permit a i j h (w h (physical i j))=true) ∧
    pinned w ∧ ¬zeroAt w tipCell := by
  have frame : KleinOctantFrameProbe.check (packet a w)=positive a := by
    simp [KleinOctantFrameProbe.check,packet,parse_pack,certificate_length]
  have perms := KleinOctantPermissionTape.file_check a w
  change KleinOctantPermissionTape.check (packet a w)=true ↔ _ at perms
  simp only [check,tipSet,pinError,inspect_packet,Bool.and_eq_true,Bool.not_not,frame,perms,
    KleinOctantBinaryGrid.positive_iff,marked_exact,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,zero_exact]
  tauto

theorem accepted (xs : Complexity.Word) : check xs=true ↔ ∃ (a : File) (w : Witness a),
    xs=packet a w ∧ 0<readWord (den a) ∧ (∀ i j h, permit a i j h (w h (physical i j))=true) ∧
    pinned w ∧ ¬zeroAt w tipCell := by
  constructor
  · intro ok
    have hf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨a,w,rfl,_⟩ := (KleinOctantCertificateReadback.valid_iff xs).1
      ((KleinOctantFrameProbe.check_iff xs).1 hf)
    exact ⟨a,w,rfl,(packet_exact a w).1 ok⟩
  · rintro ⟨a,w,rfl,props⟩
    exact (packet_exact a w).2 props

theorem remaining : ∃ A : KleinOctantResidueAutomaton.Machine, ∀ xs, language xs ↔
    ∃ (a : File) (w : Witness a), xs=pack a ∧ check (packet a w)=true ∧
      rowsMatch lines (den a) w (fun _ => 0) ∧
      ∃ tape, runInput (KleinOctantNumeratorTape.tape A) ((a.first+1)*107*(2*a.second+1)+1)
        (KleinOctantNumeratorTape.input w)=some (true,tape) := by
  obtain ⟨A,test⟩ := KleinOctantNumeratorTape.geometric
  refine ⟨A,fun xs => ?_⟩
  constructor
  · rintro ⟨a,w,rfl,hd,good,perms⟩
    obtain ⟨rows,pins,tip,scan⟩ := (test (den a) w hd).1 good
    exact ⟨a,w,rfl,(packet_exact a w).2 ⟨hd,perms,pins,tip⟩,rows,scan⟩
  · rintro ⟨a,w,rfl,ok,rows,scan⟩
    obtain ⟨hd,perms,pins,tip⟩ := (packet_exact a w).1 ok
    exact ⟨a,w,rfl,hd,(test (den a) w hd).2 ⟨rows,pins,tip,scan⟩,perms⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantPinnedVerifier
