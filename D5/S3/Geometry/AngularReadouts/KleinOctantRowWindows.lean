/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRowWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRowWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every three-numerator row equation is equivalent to bounded tests on consecutive addressed columns and a terminal overflow test, including at zero precision. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPinQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRowWindows
set_option autoImplicit false

open TernaryCarryWindow TernarySupportTransfer KleinOctantUniformVerifier
open KleinOctantSynchronousRows KleinOctantBinaryGrid KleinOctantPinQueries

/-- Two zero columns precede bit zero. All real columns have address h+2. -/
def padded {b : ℕ} (z : Fin b → Col) : ℕ → Col
  | 0 | 1 => empty
  | h+2 => if p : h<b then z ⟨h,p⟩ else empty

def transition (x : ℕ → Col) (k : ℕ) :=
  outgoing (x k) (x (k+1))=required (x (k+1)) (x (k+2))

def terminal (x : ℕ → Col) (b : ℕ) :=
  high (x (b+1))+outgoing (x b) (x (b+1))=0

theorem indexed (b : ℕ) (x : ℕ → Col) :
    windows (fun h : Fin b => x (h.val+2)) (x 0) (x 1) ↔
    (∀ k<b, transition x k) ∧ terminal x b := by
  induction b generalizing x with
  | zero => simp [windows,terminal]
  | succ b ih =>
    change (transition x 0 ∧ windows (fun h : Fin b => x (h.val+3)) (x 1) (x 2)) ↔ _
    rw [ih (fun k => x (k+1))]
    constructor
    · rintro ⟨first,rest,last⟩
      refine ⟨fun k hk => ?_,last⟩
      cases k with
      | zero => exact first
      | succ k => exact rest k (by omega)
    · rintro ⟨all,last⟩
      exact ⟨all 0 (by omega),fun k hk => all (k+1) (by omega),last⟩

def windowsAt {b : ℕ} (z : Fin b → Col) :=
  (∀ k<b, transition (padded z) k) ∧ terminal (padded z) b

theorem row_exact {b : ℕ} (z : Fin b → Col) :
    windowsAt z ↔ rowSum z=targetSum z := by
  rw [windowsAt,←indexed]
  simpa [padded] using TernaryCarryWindow.exact z

abbrev columns (a : File) (w : Witness a) (r : Row a.first) :=
  rowDigits (den a) w r

theorem all_rows (a : File) (w : Witness a) :
    (∀ r, windowsAt (columns a w r)) ↔ rowsMatch lines (den a) w (fun _ => 0) := by
  simp only [row_exact,columns,rowSum,targetSum,rowDigits,rowsMatch,Fin.val_zero,Nat.zero_add]


end D5.S3.Geometry.AngularReadouts.KleinOctantRowWindows
