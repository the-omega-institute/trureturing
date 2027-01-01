/- GID: D5/S0/Computability/WordNetwork/TapeBoundaryAccounting
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/TapeBoundaryAccounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count the exact new tape cells and the direction balance of continuing word-network paths. -/

import D5.S0.Computability.WordNetwork.Tape

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.TapeBoundaryAccounting

open D5.S0.Computability.WordNetwork

structure Counts where
  leftMoves : Nat
  rightMoves : Nat
  leftEdges : Nat
  implicitWrites : Nat
deriving DecidableEq

private def add (a b : Counts) : Counts :=
  ⟨a.leftMoves + b.leftMoves, a.rightMoves + b.rightMoves,
    a.leftEdges + b.leftEdges, a.implicitWrites + b.implicitWrites⟩

private def moveCount (t : Tape) (d : Direction) : Counts :=
  let implicitWrite := t.right.isEmpty.toNat
  match d with
  | .stay => ⟨0, 0, 0, implicitWrite⟩
  | .left => ⟨1, 0, t.left.isEmpty.toNat, implicitWrite⟩
  | .right => ⟨0, 1, 0, implicitWrite⟩

private theorem update_count (t : Tape) (s : Fin 4) (d : Direction) :
    let e := moveCount t d
    (t.update s d).size = t.size + e.leftEdges + e.implicitWrites ∧
    (t.update s d).left.length + e.leftMoves = t.left.length + e.rightMoves + e.leftEdges ∧
    e.leftMoves + e.rightMoves ≤ 1 ∧ e.leftEdges ≤ e.leftMoves := by
  obtain ⟨left,right⟩ := t
  cases left <;> cases right <;> cases d <;>
    simp [Tape.update,Tape.size,moveCount,Bool.toNat] <;> omega

private def nextWithCount {states : Nat} (p : Program states) (c : Config) :
    Option (Config × Counts) :=
  if hq : c.state.val < states then
    if hs : c.tape.scan.val < 4 then
      match p.rom[c.state.val][c.tape.scan.val] with
      | .halt _ => none
      | .move write direction next =>
        some (⟨⟨next.val, Nat.lt_of_lt_of_le next.isLt p.fits⟩,
          c.tape.update write direction⟩,moveCount c.tape direction)
    else none
  else none

private theorem from_next {states : Nat} {p : Program states} {c next : Config}
    (step : tick p c = .next next) :
    ∃ e, nextWithCount p c = some (next,e) ∧
      next.tape.size = c.tape.size + e.leftEdges + e.implicitWrites ∧
      next.tape.left.length + e.leftMoves = c.tape.left.length + e.rightMoves + e.leftEdges ∧
      e.leftMoves + e.rightMoves ≤ 1 ∧ e.leftEdges ≤ e.leftMoves := by
  unfold tick at step
  split at step
  · rename_i hq
    split at step
    · rename_i hs
      cases entry : p.rom[c.state.val][c.tape.scan.val] with
      | halt b => rw [entry] at step; cases step
      | move write direction toState =>
        rw [entry] at step
        cases step
        exact ⟨moveCount c.tape direction, by simp only [nextWithCount,dite_eq_left hq,dite_eq_left hs,entry],
          update_count c.tape write direction⟩
    · cases step
  · cases step

/-- Read only continuing edges, keeping counts by their actual instruction.
Zero edges require no scan, and a halt or fault cannot supply another edge. -/
def tally {states : Nat} (p : Program states) : Nat → Config → Option (Config × Counts)
  | 0, c => some (c,⟨0,0,0,0⟩)
  | n+1, c => do
    let (next,first) ← nextWithCount p c
    let (last,rest) ← tally p n next
    pure (last,add first rest)

private theorem next_sound {states : Nat} {p : Program states} {start next : Config} {e : Counts}
    (seen : nextWithCount p start = some (next,e)) : tick p start = .next next := by
  unfold nextWithCount at seen
  unfold tick
  split at seen
  · rename_i control
    rw [dite_eq_left control]
    split at seen
    · rename_i scan
      rw [dite_eq_left scan]
      cases entry : p.rom[start.state.val][start.tape.scan.val] with
      | halt b => rw [entry] at seen; cases seen
      | move write direction q =>
        rw [entry] at seen
        cases seen
        rfl
    · cases seen
  · cases seen

private theorem tally_sound {states : Nat} (p : Program states) (n : Nat) (start last : Config)
    (e : Counts) (seen : tally p n start = some (last,e)) :
    Advances p n start last := by
  induction n generalizing start last e with
  | zero =>
    unfold tally at seen
    cases seen
    exact .zero _
  | succ n ih =>
    unfold tally at seen
    cases head : nextWithCount p start with
    | none => simp [head] at seen
    | some pair =>
      obtain ⟨next,edge⟩ := pair
      simp only [head,Option.pure_def] at seen
      change ((tally p n next).bind (fun (endState,rest) => some (endState,add edge rest))) =
        some (last,e) at seen
      cases restEq : tally p n next with
      | none => simp [restEq] at seen
      | some pair =>
        obtain ⟨endState,rest⟩ := pair
        rw [restEq] at seen
        change some (endState,add edge rest) = some (last,e) at seen
        cases seen
        exact .more (next_sound head) (ih next last rest restEq)


/-- Exact storage growth and left-side balance along the original path. -/
private theorem path_account {states : Nat} {p : Program states} {n : Nat} {start last : Config}
    (path : Advances p n start last) :
    ∃ e, tally p n start = some (last,e) ∧
      last.tape.size = start.tape.size + e.leftEdges + e.implicitWrites ∧
      last.tape.left.length + e.leftMoves =
        start.tape.left.length + e.rightMoves + e.leftEdges ∧
      e.leftMoves + e.rightMoves ≤ n ∧ e.leftEdges ≤ e.leftMoves := by
  induction path with
  | zero c =>
    exact ⟨⟨0,0,0,0⟩,rfl,by simp,by simp,by decide,by decide⟩
  | more first rest ih =>
    obtain ⟨a, firstEq, grow, left, takesOne, pops⟩ := from_next first
    obtain ⟨b, tailEq, tailSize, tailLeft, tailMoves, tailPops⟩ := ih
    refine ⟨add a b, ?_, ?_, ?_, ?_, ?_⟩
    · simp [tally, firstEq, tailEq]
    · simp only [add]; omega
    · simp only [add]; omega
    · simp only [add]; omega
    · simp only [add]; omega

/-- An original continuing path has exactly this tally. Storage grows only
by exposing a new cell on a left move or writing an implicit cell under the
head. The left split also records the balance between moves and new cells. -/
theorem tally_account {states : Nat} (p : Program states) (start : Config) (n : Nat) (last : Config) :
    Advances p n start last ↔
      ∃ e, tally p n start = some (last,e) ∧
        last.tape.size = start.tape.size + e.leftEdges + e.implicitWrites ∧
        last.tape.left.length + e.leftMoves =
          start.tape.left.length + e.rightMoves + e.leftEdges ∧
        e.leftMoves + e.rightMoves ≤ n ∧ e.leftEdges ≤ e.leftMoves := by
  constructor
  · exact path_account
  · rintro ⟨e, observed, _⟩
    exact tally_sound p n start last e observed

end D5.S0.Computability.WordNetwork.TapeBoundaryAccounting
