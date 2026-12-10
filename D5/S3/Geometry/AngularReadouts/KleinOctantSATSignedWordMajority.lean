/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedWordMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedWordMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On every binary word, including malformed pairs, positivity is equivalent to strict majority. Valid trials use two bits per vertex and one balancing bit, bounded by the original word length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceMajority

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedWordMajority
open Complexity
open KleinOctantSATAxisTableWords (Table parse file parse_iff file_bounds)
open KleinOctantSATFirstTruePairReadout (interpret positive)
open KleinOctantSATSignedFaceBallot (fieldWeight)
open KleinOctantSATSignedFaceMajority (yesCount)
set_option autoImplicit false

def ballot (w : Word) : Option (ℕ × ℕ) := do
  let (faces,weights) ← StackPair.decodePair w
  let t ← parse 3 faces
  let (ks,tail) ← SAT.readMany SAT.readNat (t.vertices*3) weights
  if tail.isEmpty then return (t.vertices,yesCount t ks) else none

theorem evaluated (w : Word) : interpret (fun _ _ => 1) w=
    (ballot w).map (fun (v,a) => (a : ℚ)-4^v) := by
  cases pair : StackPair.decodePair w with
  | none => simp [interpret,ballot,pair]
  | some ab =>
    obtain ⟨faces,weights⟩ := ab
    cases table : parse 3 faces with
    | none => simp [interpret,ballot,pair,table]
    | some t =>
      cases fields : SAT.readMany SAT.readNat (t.vertices*3) weights with
      | none => simp [interpret,ballot,pair,table,fields]
      | some rest =>
        obtain ⟨ks,tail⟩ := rest
        cases tail with
        | cons b tail => simp [interpret,ballot,pair,table,fields]
        | nil =>
          simp [interpret,ballot,pair,table,fields,KleinOctantSATSignedFaceMajority.yes_count]
          rfl

theorem positive_iff (w : Word) : positive w ↔ ∃ v a,ballot w=some (v,a) ∧ 4^v<a := by
  rw [positive,evaluated]
  cases h : ballot w with
  | none => simp
  | some p =>
    obtain ⟨v,a⟩ := p
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,exists_eq_left',sub_pos]
    constructor
    · intro h; exact ⟨v,a,⟨rfl,rfl⟩,by exact_mod_cast h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact_mod_cast h

theorem bit_budget (w : Word) {v a : ℕ} (ok : ballot w=some (v,a)) : 2*v+1≤2*w.length+1 := by
  cases pair : StackPair.decodePair w with
  | none => simp [ballot,pair] at ok
  | some ab =>
    obtain ⟨faces,weights⟩ := ab
    cases table : parse 3 faces with
    | none => simp [ballot,pair,table] at ok
    | some t =>
      cases fields : SAT.readMany SAT.readNat (t.vertices*3) weights with
      | none => simp [ballot,pair,table,fields] at ok
      | some rest =>
        obtain ⟨ks,tail⟩ := rest
        cases tail with
        | cons b tail => simp [ballot,pair,table,fields] at ok
        | nil =>
          have hv : t.vertices=v := (by simpa [ballot,pair,table,fields] using ok : t.vertices=v ∧ yesCount t ks=a).1
          have size := (file_bounds t).1
          rw [←(parse_iff faces t).mp table] at size
          rw [(StackPair.decodePair_eq_some_iff ..).mp pair,pairWords_length]
          omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedWordMajority
