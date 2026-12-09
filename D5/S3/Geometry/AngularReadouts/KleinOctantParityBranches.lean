/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityBranches
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityBranches
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Branch once on the winner of each clause with all three positions left open. All other clauses become a pin and a disequality. The branches partition compatible assignments without multiplicity, including repeated variables. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskedAssignments

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityBranches
open KleinOctantPartialReadings ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (T : Trace F)

abbrev Plan (m : ℕ) := Fin m → Option (Fin 3)
def Sound (p : Plan m) := ∀ c j, p c=some j → ¬winnerMask F T c j
/-- A globally forbidden winner may follow from several clauses and readings. -/
def Excluded (p : Plan m) := ∀ a, Satisfies F a → sources F T → (∀ x, unary F T x (a x)) →
  ∀ c j, p c=some j → a (F c j)=false

theorem Sound.excluded {p : Plan m} (h : Sound F T p) : Excluded F T p := by
  intro a _ _ mask c j pick
  cases hv : a (F c j) with
  | false => rfl
  | true => exact False.elim ((h c j pick) ((mask (F c j)).2 c j rfl hv))

noncomputable def plan : Plan m := open scoped Classical in
  fun c => (List.finRange 3).find? (fun j => decide (¬winnerMask F T c j))

theorem plan_sound : Sound F T (plan F T) := by
  classical
  intro c j h
  exact of_decide_eq_true (List.find?_some (p := fun s => decide (¬winnerMask F T c s)) h)

theorem plan_open (c : Fin m) : plan F T c=none ↔ ∀ j, winnerMask F T c j := by
  classical
  unfold plan
  simp [List.find?_eq_none,List.mem_finRange]

abbrev Open (p : Plan m) := {c // p c=none}
abbrev Branch (p : Plan m) := Open p → Fin 3
def atClause (p : Plan m) (b : Branch p) (c : Fin m) := if h : p c=none then b ⟨c,h⟩ else 0

def row (p : Option (Fin 3)) (winner : Fin 3) (a : Fin 3 → Bool) : Prop :=
  match p with
  | some j => a j=false ∧ a (j+1)≠a (j+2)
  | none => ∀ t, a t=decide (t=winner)

private theorem row_iff (p : Option (Fin 3)) (j : Fin 3) (a : Fin 3 → Bool) :
    row p j a ↔ (∃! t, a t=true) ∧ (match p with
      | some s => a s=false
      | none => hit a=j) := by
  cases p with
  | none => revert j a; unfold row ExistsUnique; decide +kernel
  | some s => revert s j a; unfold row ExistsUnique; decide +kernel

def residual (p : Plan m) (b : Branch p) (a : Fin v → Bool) :=
  (sources F T ∧ ∀ x, unary F T x (a x)) ∧
    ∀ c, row (p c) (atClause p b c) (a ∘ F c)

def winners (p : Plan m) (a : Fin v → Bool) : Branch p := fun c => hit (a ∘ F c.val)

theorem residual_of_excluded (p : Plan m) (excluded : Excluded F T p) (b : Branch p) (a : Fin v → Bool) :
    residual F T p b a ↔
      (Satisfies F a ∧ sources F T ∧ ∀ x, unary F T x (a x)) ∧ winners F p a=b := by
  constructor
  · rintro ⟨mask,rows⟩
    refine ⟨⟨fun c => ((row_iff ..).mp (rows c)).1,mask⟩,?_⟩
    funext c
    have eq := ((row_iff ..).mp (rows c.val)).2
    simpa [c.property,atClause,winners] using eq
  · rintro ⟨⟨ha,hs,mask⟩,rfl⟩
    refine ⟨⟨hs,mask⟩,fun c => (row_iff ..).mpr ⟨ha c,?_⟩⟩
    cases h : p c with
    | none => simp [atClause,h,winners]
    | some j => exact excluded a ha hs mask c j h

theorem residual_iff (p : Plan m) (sound : Sound F T p) (b : Branch p) (a : Fin v → Bool) :
    residual F T p b a ↔
      (Satisfies F a ∧ sources F T ∧ ∀ x, unary F T x (a x)) ∧ winners F p a=b :=
  residual_of_excluded F T p (Sound.excluded F T sound) b a

theorem branch_count (p : Plan m) : Nat.card (Branch p) = 3 ^ Nat.card (Open p) := by
  rw [Nat.card_fun,Nat.card_fin]

end D5.S3.Geometry.AngularReadouts.KleinOctantParityBranches
