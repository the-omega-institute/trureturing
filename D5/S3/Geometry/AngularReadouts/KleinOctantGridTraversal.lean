/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridTraversal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridTraversal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three nested finite stack loops emit the physical permission payload in order, given a bounded position writer for the two digit candidates. All six counter registers are restored and all loop overhead is charged. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantAxisStack

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridTraversal
set_option autoImplicit false
open Complexity StackProgram KleinOctantScheduleLoops KleinOctantAxisStack KleinOctantScheduleCell
open KleinOctantCursorStack KleinOctantClauseLayout
open StackMachine (Registers)

def charge (n K : ℕ) := n*(K+6)+4
private def reg (extra : ℕ) (j : Fin 6) : Fin ((6+extra)+1) := ⟨j.val,by have := j.isLt; omega⟩

def gridProgram {extra : ℕ} {L : Type} (body : Program (6+extra) L) :=
  traverse (reg extra 0) (reg extra 1) (traverse (reg extra 2) (reg extra 3)
    (traverse (reg extra 4) (reg extra 5) body))

def frame {extra : ℕ} (r u x v h w : ℕ) (base : Registers (6+extra)) : Registers (6+extra) :=
  fun j => match j.val with
  | 0 => List.replicate r true | 1 => List.replicate u true
  | 2 => List.replicate x true | 3 => List.replicate v true
  | 4 => List.replicate h true | 5 => List.replicate w true
  | _ => base j

private theorem rowFrame {e : ℕ} (a b r u x v h w : ℕ) (q : Registers (6+e)) :
    counters (reg e 0) (reg e 1) a b (frame r u x v h w q)=frame a b x v h w q := by
  funext j
  rcases j with ⟨j,hj⟩
  rcases j with _|_|_|_|_|_|j <;> rfl

private theorem coordFrame {e : ℕ} (a b r u x v h w : ℕ) (q : Registers (6+e)) :
    counters (reg e 2) (reg e 3) a b (frame r u x v h w q)=frame r u a b h w q := by
  funext j
  rcases j with ⟨j,hj⟩
  rcases j with _|_|_|_|_|_|j <;> rfl

private theorem bitFrame {e : ℕ} (a b r u x v h w : ℕ) (q : Registers (6+e)) :
    counters (reg e 4) (reg e 5) a b (frame r u x v h w q)=frame r u x v a b q := by
  funext j
  rcases j with ⟨j,hj⟩
  rcases j with _|_|_|_|_|_|j <;> rfl

def pairCode (c n r x h : ℕ) := script (cell c n r x h false ++ cell c n r x h true)

private theorem distribute {m : ℕ} (f : ℕ → List OpCode) :
    script (axis m f)=axis m (fun i => script (f i)) := by simp [script,axis,List.flatMap_assoc]

theorem exec_grid {e : ℕ} {L : Type} (body : Program (6+e) L) (base : Word → Registers (6+e))
    (c n K : ℕ)
    (each : ∀ r u x v h w out, r+u+1=c+n*2+1 → x+v+1=107 → h+w+1=width (c+n*2) (n*2+1) →
      ∃ t, t≤K ∧ Exec body body.start (frame r u x v h w (base out)) t
        (true,frame r u x v h w (base ((pairCode c n r x h).reverse++out)))) (out : Word) :
    let R := c+n*2+1
    let W := width (c+n*2) (n*2+1)
    ∃ t, t≤charge R (charge 107 (charge W K)) ∧ Exec (gridProgram body) (gridProgram body).start
      (frame 0 R 0 107 0 W (base out)) t (true,frame 0 R 0 107 0 W (base ((script (positions c n)).reverse++out))) := by
  let R := c+n*2+1
  let W := width (c+n*2) (n*2+1)
  let atH (r x : ℕ) := axis W (pairCode c n r x)
  let atX (r : ℕ) := axis 107 (atH r)
  let bits := traverse (reg e 4) (reg e 5) body
  let columns := traverse (reg e 2) (reg e 3) bits
  have hs (r u x v : ℕ) (hr : r+u+1=R) (hx : x+v+1=107) (o : Word) :
      ∃ t, t≤charge W K ∧ Exec bits bits.start (frame r u x v 0 W (base o)) t
        (true,frame r u x v 0 W (base ((atH r x).reverse++o))) := by
    have bound := exec_traverse (idx:=reg e 4) (left:=reg e 5)
      (by intro h; exact (by decide : (4:ℕ)≠5) (congrArg Fin.val h)) body
      (fun o => frame r u x v 0 W (base o)) (pairCode c n r x) W K
    simp only [bitFrame] at bound
    exact bound (fun h w acc size => each r u x v h w acc hr hx size) o
  have cs (r u : ℕ) (hr : r+u+1=R) (o : Word) : ∃ t, t≤charge 107 (charge W K) ∧
      Exec columns columns.start (frame r u 0 107 0 W (base o)) t
        (true,frame r u 0 107 0 W (base ((atX r).reverse++o))) := by
    have bound := exec_traverse (idx:=reg e 2) (left:=reg e 3)
      (by intro h; exact (by decide : (2:ℕ)≠3) (congrArg Fin.val h)) bits
      (fun o => frame r u 0 107 0 W (base o)) (atH r) 107 (charge W K)
    simp only [coordFrame] at bound
    exact bound (fun x v acc hx => hs r u x v hr hx acc) o
  have eq : script (positions c n)=axis R atX := by
    simp only [positions,distribute,atX,atH,R,W]
    rfl
  dsimp only
  rw [eq]
  have bound := exec_traverse (idx:=reg e 0) (left:=reg e 1)
    (by intro h; exact (by decide : (0:ℕ)≠1) (congrArg Fin.val h)) columns
    (fun o => frame 0 R 0 107 0 W (base o)) atX R (charge 107 (charge W K))
  simp only [rowFrame] at bound
  exact bound (fun r u acc hr => cs r u hr acc) out

/-- Total loop cost in terms of the two unary headers and the per-position instruction bound. -/
theorem charge_bound (c n K : ℕ) :
    charge (c+n*2+1) (charge 107 (charge (width (c+n*2) (n*2+1)) K))≤
      3000*(c+n+2)^2*(K+10) := by
  unfold charge width
  ring_nf
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantGridTraversal
