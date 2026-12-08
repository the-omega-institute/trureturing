/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotRookPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotRookPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fifty-six fixed two-slot alphabets realize the same cubic visible rook family and its ordinary rational permanent projection. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotOrbit

namespace D5.S3.Geometry.AngularReadouts.TwoSlotRookPermanent
open FreeSlotPolynomial TwoSlotOrbit FreeSlotPermanent MvPolynomial
set_option autoImplicit false
variable {R : Type*} [CommRing R] [Algebra ℚ R]

abbrev steps (k : ℕ) := IntervalDifferenceCompiler.length (boardBans k)+1
abbrev windows (k : ℕ) := SlotVisibleFrame.compile (steps k) (IntervalDifferenceCompiler.compile (boardBans k))

noncomputable def polynomial (a b : Name) (k : ℕ) : MvPolynomial (Fin (frames k) × Bool) ℚ :=
  aeval (labels a b X) (FreeSlotPermanent.family k)

noncomputable def substitution {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Fin (frames k) × Bool) :=
  assignment (boardBans k) (IntervalRookPermanent.projectVariable A) (p.1,if p.2 then third else diagonal)

theorem ordinary {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Fin (frames k) × Bool) :
    (∃ q : ℚ, substitution A p=algebraMap ℚ R q) ∨ ∃ i j, substitution A p=A i j :=
  FreeSlotPermanent.ordinary A _

theorem exact_permanent (a b : Name) (ha : gap a=0) (hb : gap b=3 ∨ gap b=6)
    {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (substitution A) (polynomial a b k)=A.permanent := by
  have same : polynomial a b k=polynomial diagonal third k := exchange (steps k) _ a b ha hb X
  rw [same,polynomial,comp_aeval_apply]
  have identity (p : Fin (frames k) × Name) : aeval (substitution A) (labels diagonal third (X (R:=ℚ)) p) =
      assignment (boardBans k) (IntervalRookPermanent.projectVariable A) p := by
    obtain ⟨i,s⟩ := p
    have sep : diagonal≠third := by decide
    by_cases d : s=diagonal
    · subst s; simp [labels,sep,substitution]; rfl
    · by_cases e : s=third
      · subst s; simp [labels,d,substitution]; rfl
      · have dz : ∀ s : Name, readName s=(0,0) ↔ s=diagonal := by decide
        have th : ∀ s : Name, readName s=(2,5) ↔ s=third := by decide
        have zero := assignment_off (boardBans k) (IntervalRookPermanent.projectVariable A)
          (i,s) (fun h => d ((dz s).mp h)) (fun h => e ((th s).mp h))
        simp [labels,d,e]; exact zero.symm
  simp only [identity]
  exact FreeSlotPermanent.permanent A

theorem resources (k : ℕ) :
    frames k=42*k^3+84*k^2+63*k+3 ∧ (windows k).length=36*k^3+70*k^2+52*k+2 := by
  obtain ⟨n,w⟩ := IntervalRookPermanent.sizes k
  change steps k=_ at n
  change (IntervalDifferenceCompiler.compile (boardBans k)).length=_ at w
  change 3*steps k=_ ∧ _=_
  rw [windows,SlotVisibleFrame.window_count,n,w]
  unfold IntervalRookPermanent.jumps ThreeLiteralRookClauses.Clauses ThreeLiteralRookClauses.Half ThreeLiteralRookClauses.Area
  constructor <;> ring

end D5.S3.Geometry.AngularReadouts.TwoSlotRookPermanent
