/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotReturnRook
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotReturnRook
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each of the 147 directed two-slot alphabets admits an ordinary projection to the permanent using a cubic family of guarded windows. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnRecords
import D5.S3.Geometry.AngularReadouts.TwoSlotRookPermanent
import D5.S3.Geometry.AngularReadouts.TwoSlotGuardedVNP

namespace D5.S3.Geometry.AngularReadouts.TwoSlotReturnRook
open TwoSlotDifferenceClasses TwoSlotReturnBlock FreeSlotPolynomial FreeSlotPermanent
open SlotRegisterWeights IntervalRookPermanent MvPolynomial
set_option autoImplicit false
variable {R : Type*} [CommRing R] [Algebra ℚ R]

abbrev steps (k : ℕ) := TwoSlotRookPermanent.steps k
abbrev frames (k : ℕ) := 3*(12*steps k)
abbrev windows (k : ℕ) := TwoSlotReturnRecords.compile (steps k) (IntervalDifferenceCompiler.compile (boardBans k))

noncomputable def polynomial (a b : Name) (k : ℕ) : MvPolynomial (Fin (frames k) × Bool) ℚ :=
  aeval (TwoSlotOrbit.labels a b X) (unrestricted (frames k) (windows k))

noncomputable def compact (a b : Name) (r : Fin 3) {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :=
  mark a b r (TwoSlotReturnWeights.spread (fun p : Fin (steps k) × Bool =>
    if p.2 then frameAt (boardBans k) (projectVariable A) p.1 else 1))

theorem exact_permanent (a b : Name) (r : Fin 3) (h : kind a b=directed r) {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (compact a b r A) (polynomial a b k)=A.permanent := by
  let es := boardBans k
  let v := projectVariable A
  let weight := frameAt es v
  have fit (u) (hu : u ∈ IntervalDifferenceCompiler.compile es) : IntervalTape.Fits (steps k) u :=
    ⟨(IntervalDifferenceCompiler.compile_fits es u hu).1,Nat.le_succ_of_le (IntervalDifferenceCompiler.compile_fits es u hu).2⟩
  rw [polynomial,comp_aeval_apply]
  have same (p : Fin (frames k) × Name) : aeval (compact a b r A) (TwoSlotOrbit.labels a b (X (R:=ℚ)) p) =
      TwoSlotReturnWeights.substitution a b r (fun t : Fin (steps k) × Bool => if t.2 then weight t.1 else 1) p := by
    unfold TwoSlotReturnWeights.substitution TwoSlotOrbit.labels
    rw [map_add]
    congr 1 <;> split <;> simp [compact,weight,v,es]
  simp only [same]
  rw [TwoSlotReturnRecords.record_sum _ _ _ h _ _ fit]
  trans IntervalTerminalWeight.padded es (fun i => v (some i)) (v none)
  · exact Finset.sum_congr rfl fun xs hx => read_weights es v xs ((IntervalRecordCount.mem_records _ _ _).mp hx).1
  · exact IntervalRookPermanent.projection A

theorem ordinary (a b : Name) (r : Fin 3) {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Fin (frames k) × Bool) :
    (∃ q : ℚ, compact a b r A p=algebraMap ℚ R q) ∨ ∃ i j, compact a b r A p=A i j := by
  unfold compact mark TwoSlotReturnWeights.spread frameAt
  dsimp only
  split_ifs <;> first
    | exact Or.inl ⟨1,(map_one _).symm⟩
    | split <;> first | exact project_image A _ | exact Or.inl ⟨1,(map_one _).symm⟩

theorem resources (k : ℕ) :
    frames k=504*k^3+1008*k^2+756*k+36 ∧ (windows k).length=372*k^3+742*k^2+556*k+26 := by
  obtain ⟨n,w⟩ := IntervalRookPermanent.sizes k
  change steps k=_ at n
  change (IntervalDifferenceCompiler.compile (boardBans k)).length=_ at w
  rw [frames,windows,TwoSlotReturnRecords.resources,n,w]
  unfold IntervalRookPermanent.jumps ThreeLiteralRookClauses.Clauses ThreeLiteralRookClauses.Half ThreeLiteralRookClauses.Area
  constructor <;> ring

noncomputable def family (a b : Name) : Statement.Family ℚ where
  vars k := Fin (frames k) × Bool
  poly := polynomial a b

theorem member (a b : Name) (distinct : a≠b) : family a b ∈ Statement.VNP ℚ := by
  apply TwoSlotGuardedVNP.member a b distinct (fun k => 12*steps k)
    (fun k => TwoSlotReturnTape.windows (steps k) ((IntervalDifferenceCompiler.compile (boardBans k)).map SlotCompletion.shift))
  intro k
  change 80000*(frames k+(windows k).length+1) ≤ _
  rw [(resources k).1,(resources k).2]; ring_nf; omega

end D5.S3.Geometry.AngularReadouts.TwoSlotReturnRook
