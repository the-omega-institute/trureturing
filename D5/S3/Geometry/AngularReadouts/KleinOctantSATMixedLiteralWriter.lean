/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMixedLiteralWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMixedLiteralWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read the sign and unary name of one source literal, restore the saved variable name, update the within-clause flag and emit the induced mixed edge at the exact stack instruction count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedCellAction
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFieldMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedLiteralWriter
open Complexity StackProgram StackControl
open SAT (Literal encodeLiteral writeNat)
open KleinOctantSATLiteralGraphWriter (state sign sign_run)
open KleinOctantSATMixedCellAction (act appendEdge)
set_option autoImplicit false

private def slot : Fin 3 → Fin 9 := ![0,5,2]
private def field := StackFrame.lift slot KleinOctantSATPairedFieldMachine.field
private def action (matchSign hit : Bool) := act (hit && matchSign) (hit && !matchSign)
private def byName (matchSign : Bool) := choose field (action matchSign true) (action matchSign false)
def writer (b : Bool) := choose sign (byName b) (byName (!b))
def encoding := chooseEncoding (Encoding.fin 2)
  (chooseEncoding KleinOctantSATPairedFieldMachine.encoding KleinOctantSATMixedCellAction.encoding)

private theorem compare_run (k v x j n c z : ℕ) (w out : Word) :
    Exec field field.start (state (writeNat k++w) out x j v n c z) (k+4*min k v+6)
      (decide (k=v),state w out x j v n c z) := by
  let r := state (writeNat k++w) out x j v n c z
  have view : StackFrame.pull slot r=KleinOctantSATPairedFieldMachine.state (writeNat k++w) v 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨end',ex,post,frame⟩ := StackFrame.exec_lift slot (by decide +revert) _
    (KleinOctantSATPairedFieldMachine.field_run k v w) r view
  have eq : end'=state w out x j v n c z := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact frame _ (by decide)
    · exact congrFun post 2
    · exact frame _ (by decide)
    · exact frame _ (by decide)
    · exact congrFun post 1
    all_goals exact frame _ (by decide)
  exact eq ▸ ex

private theorem after_sign (k v x j n c : ℕ) (w out : Word) (seen s : Bool) :
    let h := decide (k=v)
    let yes := h && s
    let no := h && !s
    Exec (byName s) (byName s).start (state (writeNat k++w) out x j v n c seen.toNat)
      (k+4*min k v+6+KleinOctantSATMixedCellAction.ticks x j seen yes no)
      (true,state w (appendEdge out x j (seen || no)) x (j+1) v n c (seen || yes).toNat) := by
  let h := decide (k=v)
  have branch : (if h then action s true else action s false)=action s h := by cases h <;> rfl
  exact exec_choose _ _ _ (compare_run k v x j n c seen.toNat w out) (by
    change Exec (if h then _ else _) (if h then action s true else action s false).start _ _ _
    rw [branch]; exact KleinOctantSATMixedCellAction.run ..)

def ticks (x j v : ℕ) (b seen : Bool) (l : Literal) :=
  2+(l.var+4*min l.var v+6+KleinOctantSATMixedCellAction.ticks x j seen
    (decide (l=⟨v,b⟩)) (decide (l=⟨v,!b⟩)))

theorem run (l : Literal) (w out : Word) (x j v n c : ℕ) (b seen : Bool) :
    Exec (writer b) (writer b).start (state (encodeLiteral l++w) out x j v n c seen.toNat)
      (ticks x j v b seen l)
      (true,state w (appendEdge out x j (seen || decide (l=⟨v,!b⟩))) x (j+1) v n c
        (seen || decide (l=⟨v,b⟩)).toNat) := by
  rcases l with ⟨k,s⟩
  let pos := (s==b)
  have ps : (if s then byName b else byName (!b))=byName pos := by cases s <;> cases b <;> rfl
  have eq (q : Bool) : decide ((⟨k,s⟩ : Literal)=⟨v,q⟩)=(decide (k=v) && (s==q)) := by
    apply Bool.eq_iff_iff.mpr; simp
  have opp : (s==(!b))=(!pos) := by cases s <;> cases b <;> rfl
  simp only [ticks,eq,opp]
  exact exec_choose _ _ _ (sign_run s (writeNat k++w) out x j v n c seen.toNat) (by
    rw [ps]; exact after_sign ..)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedLiteralWriter
