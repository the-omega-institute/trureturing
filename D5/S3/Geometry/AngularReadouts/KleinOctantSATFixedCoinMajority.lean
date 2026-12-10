/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove an exact accepting-cardinality formula with precisely twice the original input length plus one random bits on every input. Malformed files tie, and positive signed files are exactly strict majorities. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairWordTrial

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinMajority
open Complexity Finset
open KleinOctantSATAxisTableWords (Table file parse parse_iff file_bounds emit)
open KleinOctantSATSignedBranchScan (bits)
open KleinOctantSATSignedFaceMajority (accepts yesCount)
open KleinOctantSATSignedWordMajority (ballot)
open KleinOctantSATFairBranchPadding (total leading padded)
open KleinOctantSATFairWordTrial (trial)
open KleinOctantSATFirstTruePairReadout (positive)
set_option autoImplicit false

def count (w : Word) := total (2*w.length+1) fun r => (trial w r).toNat

private theorem multiplicity (w : Word) (v : ℕ) (le : v≤w.length)
    (vote : (Fin v → Fin 4) → Bool → Bool)
    (branch : ∀ a b r,trial w (b::(emit bits a++r))=vote a b) :
    count w=(∑ b : Bool,∑ a,(vote a b).toNat)*4^(w.length-v) := by
  rw [count,leading]
  have k (b : Bool) : total (2*w.length) (fun r => (trial w (b::r)).toNat)=
      (∑ a,(vote a b).toNat)*4^(w.length-v) := by
    rw [show 2*w.length=2*v+2*(w.length-v) by omega]
    have hp := padded v (2*(w.length-v)) (fun r => (trial w (b::r)).toNat)
      (fun a => (vote a b).toNat) (fun a r => congrArg Bool.toNat (branch a b r))
    simpa only [pow_mul,(by decide : (2:ℕ)^2=4)] using hp
  simp only [k,Finset.sum_mul]

private theorem yes (t : Table 3) (ks : List ℕ) :
    (∑ b : Bool,∑ a,(accepts t ks (a,b)).toNat)=yesCount t ks := by
  rw [yesCount,Finset.card_filter,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  cases accepts t ks (a,b) <;> rfl

private theorem neutral (w : Word) (v : ℕ) (le : v≤w.length)
    (branch : ∀ (a : Fin v → Fin 4) b r,trial w (b::(emit bits a++r))=b) :
    count w=4^w.length := by
  rw [multiplicity w v le (fun _ b => b) branch]
  simp [←pow_add,show v+(w.length-v)=w.length by omega]

theorem count_eq (w : Word) : count w=match ballot w with
    | none => 4^w.length
    | some (v,a) => a*4^(w.length-v) := by
  cases pair : StackPair.decodePair w with
  | none =>
    simp [ballot,pair]
    exact neutral w 0 (Nat.zero_le _) (fun _ b r => KleinOctantSATFairWordTrial.bad_pair pair b r)
  | some p =>
    obtain ⟨faces,weights⟩ := p
    obtain rfl := (StackPair.decodePair_eq_some_iff ..).mp pair
    cases parsed : parse 3 faces with
    | none =>
      have missing : ballot (pairWords faces weights)=none := by simp [ballot,parsed]
      rw [missing]
      exact neutral _ 0 (Nat.zero_le _) (fun _ b r => KleinOctantSATFairWordTrial.bad_faces _ _ parsed b r)
    | some t =>
      obtain rfl := (parse_iff faces t).mp parsed
      let w := pairWords (file t) weights
      have le : t.vertices≤w.length := by
        have h := (file_bounds t).1
        simp only [w,pairWords_length]; omega
      by_cases valid : ∃ ks,SAT.readMany SAT.readNat (t.vertices*3) weights=some (ks,[])
      · obtain ⟨ks,h⟩ := valid
        change count w=_
        rw [multiplicity w t.vertices le (fun a b => accepts t ks (a,b))
          (fun a b r => KleinOctantSATFairWordTrial.good_trial t weights ks h a b r),yes]
        simp [ballot,StackPair.decodePair_pairWords,parsed,h,w]
      · have cnt := neutral w t.vertices le (fun a b r => KleinOctantSATFairWordTrial.bad_directory t weights valid a b r)
        change count w=_
        rw [cnt]
        cases h : SAT.readMany SAT.readNat (t.vertices*3) weights with
        | none => simp [ballot,StackPair.decodePair_pairWords,parsed,h,w]
        | some p =>
          obtain ⟨ks,tail⟩ := p
          cases tail with
          | nil => exact False.elim (valid ⟨ks,h⟩)
          | cons _ _ => simp [ballot,StackPair.decodePair_pairWords,parsed,h,w]

theorem probability (w : Word) {v a : ℕ} (ok : ballot w=some (v,a)) :
    (count w : ℚ)/2^(2*w.length+1)=(a : ℚ)/(2*4^v) := by
  have len := KleinOctantSATSignedWordMajority.bit_budget w ok
  have cut : (4:ℚ)^w.length=4^v*4^(w.length-v) := by
    rw [←pow_add,show v+(w.length-v)=w.length by omega]
  rw [count_eq,ok,pow_succ,pow_mul,(by norm_num : (2:ℚ)^2=4),cut]
  push_cast
  field_simp

theorem positive_gap (w : Word) {v a : ℕ} (ok : ballot w=some (v,a)) (pos : positive w) :
    1/2+1/(2*(4:ℚ)^v)≤(count w : ℚ)/2^(2*w.length+1) := by
  obtain ⟨u,b,other,lt⟩ := (KleinOctantSATSignedWordMajority.positive_iff w).mp pos
  rw [ok] at other
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj other)
  have bound : (4:ℚ)^v+1≤a := by exact_mod_cast (show 4^v+1≤a by omega)
  rw [probability w ok]
  field_simp
  linarith

theorem strict (w : Word) :
    positive w ↔ 2^(2*w.length) <
      (univ.filter fun r : Fin (2*w.length+1) → Bool => trial w (List.ofFn r)=true).card := by
  rw [←KleinOctantSATFairBranchPadding.accepted_card,←count,count_eq,
    KleinOctantSATSignedWordMajority.positive_iff,pow_mul,(by decide : (2:ℕ)^2=4)]
  cases h : ballot w with
  | none => simp
  | some p =>
    obtain ⟨v,a⟩ := p
    have budget := KleinOctantSATSignedWordMajority.bit_budget w h
    have le : v≤w.length := by omega
    have half : 4^w.length=(4:ℕ)^v*4^(w.length-v) := by
      rw [←pow_add,show v+(w.length-v)=w.length by omega]
    simp [half]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinMajority
