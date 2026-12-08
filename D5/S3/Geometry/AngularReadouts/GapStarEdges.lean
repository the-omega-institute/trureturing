/- GID: D5/S3/Geometry/AngularReadouts/GapStarEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GapStarEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two independently chosen connector names per edge realize its allowed difference relation, with six physical frames per edge and one normalized residue assignment per witness. -/
import D5.S3.Geometry.AngularReadouts.StarCutWords
import D5.S3.Geometry.AngularReadouts.StarQuotientWeights

namespace D5.S3.Geometry.AngularReadouts.GapStarEdges
open MixedStarGaps StarCutWords EdgeBlockPaths FreeSlotPolynomial
set_option autoImplicit false
variable {V : Type}
abbrev Names := Option Name × Option Name

def permits (p : Names) (x y : Fin 9) := allows (.two p.1 p.2) (y-x)
instance (p : Names) (x y : Fin 9) : Decidable (permits p x y) := inferInstanceAs (Decidable (allows _ _))

def spokes (es : List (V × V)) : List (Spoke V) := es.flatMap (fun (a,b) => [(false,a),(true,b)])

def tape (atEdge : ℕ → Names) (j : ℕ) :=
  if j%3=2 then none else if j%6=3 then (atEdge (j/6)).1 else if j%6=4 then (atEdge (j/6)).2 else some zero

private theorem blocks (es : List (V × V)) (atEdge : ℕ → Names) (names : V × V → Names)
    (t : ℕ) (prev : Option (Option V)) (center : prev=none ∨ prev=some none) (c : V → Fin 9)
    (aligned : ∀ i : Fin es.length, atEdge (t+i.val)=names es[i]) :
    (∀ q ∈ checks (tape atEdge) (spokes es) (6*t) prev, passes c q) ↔
    ∀ e ∈ es, permits (names e) (c e.1) (c e.2) := by
  induction es generalizing t prev with
  | nil => simp [spokes,checks]
  | cons e es ih =>
    have head : atEdge t=names e := aligned 0
    have rest (i : Fin es.length) : atEdge (t+1+i.val)=names es[i] := by
      have h := aligned i.succ
      change atEdge (t+(i.val+1))=names es[i] at h
      simpa only [Nat.add_right_comm t 1 i.val,Nat.add_assoc] using h
    have tail := ih (t+1) (some none) (Or.inr rfl) rest
    rw [show 6*(t+1)=6*t+3+3 by omega] at tail
    have loop : allows (.two (some zero) (some zero)) 0 := by decide
    have free (x : Fin 9) : allows (.one none) x := by trivial
    have per (r : Fin 6) : tape atEdge (6*t+r.val) =
        (if r.val%3=2 then none else if r.val=3 then (names e).1 else if r.val=4 then (names e).2 else some zero) := by
      simp only [tape,show (6*t+r.val)%3=r.val%3 by omega,show (6*t+r.val)%6=r.val by omega,
        show (6*t+r.val)/6=t by omega,head]
    have h0 : tape atEdge (6*t)=some zero := per 0
    have h1 : tape atEdge (6*t+1)=some zero := per 1
    have h2 : tape atEdge (6*t+2)=none := per 2
    have h3 : tape atEdge (6*t+3)=(names e).1 := per 3
    have h4 : tape atEdge (6*t+3+1)=(names e).2 := per 4
    have h5 : tape atEdge (6*t+3+2)=none := per 5
    rcases center with rfl | rfl <;>
      simp only [spokes,List.flatMap_cons,List.cons_append,List.nil_append,checks,ends,List.forall_mem_cons,
        h0,h1,h2,h3,h4,h5] <;>
      simp only [passes,value,Option.elim_some,Option.elim_none,sub_self,loop,free,true_and] <;>
      exact and_congr_right' tail

theorem exact (es : List (V × V)) (atEdge : ℕ → Names) (names : V × V → Names) (c : V → Fin 9)
    (aligned : ∀ i : Fin es.length, atEdge i.val=names es[i]) :
    (∀ q ∈ checks (tape atEdge) (spokes es) 0 none, passes c q) ↔
    ∀ e ∈ es, permits (names e) (c e.1) (c e.2) :=
  blocks es atEdge names 0 none (Or.inl rfl) c (fun i => by simpa using aligned i)

def mask (es : List (V × V)) (names : V × V → Names) :=
  let words := (es.map names).toArray
  tape (fun j => words.getD j (none,none))

def rows (es : List (V × V)) (names : V × V → Names) :=
  checks (mask es names) (spokes es) 0 none

theorem rows_exact (es : List (V × V)) (names : V × V → Names) (c : V → Fin 9) :
    (∀ q ∈ rows es names, passes c q) ↔ ∀ e ∈ es, permits (names e) (c e.1) (c e.2) := by
  unfold rows mask
  apply exact
  intro i
  simp [Array.getD,i.isLt]

end D5.S3.Geometry.AngularReadouts.GapStarEdges
