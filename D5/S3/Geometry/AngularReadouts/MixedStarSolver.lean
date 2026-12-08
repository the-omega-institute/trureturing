/- GID: D5/S3/Geometry/AngularReadouts/MixedStarSolver
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MixedStarSolver
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Elimination of equal or opposite Boolean signs decides mixed-star feasibility when every occurring leaf has a named spoke. Its complete-word indicator yields the native visible polynomial. -/
import D5.S3.Geometry.AngularReadouts.MixedStarParity
import D5.S3.Geometry.AngularReadouts.BookColumnPackets

namespace D5.S3.Geometry.AngularReadouts.MixedStarSolver
open MixedStarGaps MixedStarParity EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

private def acceptsPair (p : Parity V) (a b : Bool) := if a=b then p.equalOK else p.oppositeOK
private def valid (f : Option V → Bool) (p : Parity V) := acceptsPair p (f p.src) (f p.dst)=true
private def Sat (ps : List (Parity V)) := ∃ f : Option V → Bool, ∀ p ∈ ps, valid f p

private def flip (s x : Bool) := if s then !x else x
private def replace (x y : Option V) (s : Bool) (f : Option V → Bool) (v : Option V) :=
  if v=x then flip s (f y) else f v

private def rewriteRow (x y : Option V) (s : Bool) (p : Parity V) : Parity V :=
  let a := decide (p.src=x)
  let b := decide (p.dst=x)
  let swap := s && (a != b)
  ⟨if a then y else p.src,if b then y else p.dst,
    if swap then p.oppositeOK else p.equalOK,if swap then p.equalOK else p.oppositeOK⟩

private theorem rewrite_ok (x y : Option V) (s : Bool) (f : Option V → Bool) (p : Parity V) :
    valid f (rewriteRow x y s p) ↔ valid (replace x y s f) p := by
  by_cases a : p.src=x <;> by_cases b : p.dst=x <;> cases s <;>
    simp [valid,acceptsPair,rewriteRow,replace,a,b,flip] <;>
    cases hy : f y <;> cases hl : f p.src <;> cases hr : f p.dst <;> simp_all

private theorem eliminate (p : Parity V) (ps : List (Parity V)) (ne : p.src≠p.dst)
    (s : Bool) (spec : ∀ a b, acceptsPair p a b=true ↔ a=flip s b) :
    Sat (p::ps) ↔ Sat (ps.map (rewriteRow p.src p.dst s)) := by
  constructor
  · rintro ⟨f,ok⟩
    have eq := (spec ..).mp (ok p (List.mem_cons_self ..))
    have same : replace p.src p.dst s f=f := by
      funext v; by_cases h : v=p.src
      · subst v; simpa [replace] using eq.symm
      · simp [replace,h]
    refine ⟨f,?_⟩
    rintro _ mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    rw [rewrite_ok,same]; exact ok _ (List.mem_cons_of_mem _ hq)
  · rintro ⟨f,ok⟩
    refine ⟨replace p.src p.dst s f,List.forall_mem_cons.mpr ⟨(spec ..).mpr ?_,?_⟩⟩
    · simp [replace,Ne.symm ne]
    · intro q hq
      exact (rewrite_ok ..).mp (ok _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

/-- Eliminate one forced relation and transport its signs into the remaining tests.
Every recursive call processes one fewer row. -/
def solve : List (Parity V) → Bool
  | [] => true
  | p::ps =>
    if p.src=p.dst then p.equalOK && solve ps
    else if p.equalOK && p.oppositeOK then solve ps
    else if p.equalOK || p.oppositeOK then solve (ps.map (rewriteRow p.src p.dst p.oppositeOK))
    else false
termination_by ps => ps.length
decreasing_by all_goals simp

private theorem solve_sat (ps : List (Parity V)) : solve ps=true ↔ Sat ps := by
  induction ps using solve.induct with
  | case1 => simp [solve,Sat]
  | case2 p ps eq ih =>
    rw [solve,ite_eq_left eq,Bool.and_eq_true,ih]
    have head (f : Option V → Bool) : valid f p ↔ p.equalOK=true := by simp [valid,acceptsPair,eq]
    constructor
    · rintro ⟨ok,f,h⟩; exact ⟨f,List.forall_mem_cons.mpr ⟨(head f).mpr ok,h⟩⟩
    · rintro ⟨f,h⟩; exact ⟨(head f).mp (h _ (List.mem_cons_self ..)),f,(List.forall_mem_cons.mp h).2⟩
  | case3 p ps ne both ih =>
    rw [solve,ite_eq_right ne,ite_eq_left both,ih]
    obtain ⟨a,b⟩ : p.equalOK=true ∧ p.oppositeOK=true := by simpa using both
    simp [Sat,valid,acceptsPair,a,b]
  | case4 p ps ne both either ih =>
    have ih' : solve (ps.map (rewriteRow p.src p.dst p.oppositeOK))=true ↔ Sat (ps.map (rewriteRow p.src p.dst p.oppositeOK)) := by simpa using ih
    rw [solve,ite_eq_right ne,ite_eq_right both,ite_eq_left either,ih']
    symm
    apply eliminate p ps ne
    intro a b
    cases h₁ : p.equalOK <;> cases h₂ : p.oppositeOK <;> cases a <;> cases b <;>
      simp_all [acceptsPair,flip]
  | case5 p ps ne both neither =>
    rw [solve,ite_eq_right ne,ite_eq_right both,ite_eq_right neither]
    have a : p.equalOK=false := by cases h : p.equalOK <;> simp_all
    have b : p.oppositeOK=false := by cases h : p.oppositeOK <;> simp_all
    simp [Sat,valid,acceptsPair,a,b]

omit [DecidableEq V] in
private theorem normalized (ps : List (Parity V)) :
    Sat ps ↔ ∃ f : V → Bool, ∀ p ∈ ps, holds f p := by
  constructor
  · rintro ⟨f,ok⟩
    let b := f none
    let g v := flip b (f (some v))
    have eq (v : Option V) : bit g v=flip b (f v) := by
      cases v with
      | none => change false=flip (f none) (f none); cases f none <;> rfl
      | some v => rfl
    have inj (a c : Bool) : flip b a=flip b c ↔ a=c := by cases b <;> cases a <;> cases c <;> decide
    exact ⟨g,fun p h => by simpa only [holds,eq,inj,valid,acceptsPair] using (ok p h : acceptsPair p (f p.src) (f p.dst)=true)⟩
  · rintro ⟨f,ok⟩; exact ⟨bit f,ok⟩

theorem solve_holds (ps : List (Parity V)) :
    solve ps=true ↔ ∃ f : V → Bool, ∀ p ∈ ps, holds f p :=
  (solve_sat ps).trans (normalized ps)

def test (m : Mask) (ss : List (Spoke V)) :=
  solve ((checks m ss 0 none).map (reduce (radius m ss)))

theorem correct (m : Mask) (ss : List (Spoke V)) (h : covered m ss) :
    test m ss=true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) := by
  rw [test,solve_holds,reduction m ss h]

theorem complete (w : ℕ → Name) (ss : List (Spoke V)) :
    test (fun j => some (w j)) ss=true ↔
    feasible (n:=3*(ss.map ends).length) (fun i => some (w i.val)) (compile threeSlot (ss.map ends)) :=
  correct _ _ (complete_covered _ ss 0 (fun _ => rfl))

/-- The verified polynomial-time predicate supplies the coefficient of every complete visible word. -/
theorem polynomial (ss : List (Spoke V)) :
    let n := 3*(ss.map ends).length
    let full := fun (s : Fin n → Name) (j : ℕ) => if h : j<n then s ⟨j,h⟩ else (⟨(0,0),by decide⟩ : Name)
    unrestricted n (compile threeSlot (ss.map ends)) = ∑ s : Fin n → Name,
      if test (fun j => some (full s j)) ss then ∏ i, MvPolynomial.X (i,s i) else 0 := by
  apply LaminarSlotPolynomial.visible_of_test
  intro s
  simpa only [dite_eq_left (Fin.isLt _)] using complete
    (fun j => if h : j<3*(ss.map ends).length then s ⟨j,h⟩ else ⟨(0,0),by decide⟩) ss

end D5.S3.Geometry.AngularReadouts.MixedStarSolver
