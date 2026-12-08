/- GID: D5/S3/Geometry/AngularReadouts/UnitStarEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitStarEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six physical frames per edge realize the cycle on nine residues, preserving each normalized vertex assignment under arbitrary vertex weights. -/
import D5.S3.Geometry.AngularReadouts.StarCutWords
import D5.S3.Geometry.AngularReadouts.StarQuotientWeights

namespace D5.S3.Geometry.AngularReadouts.UnitStarEdges
open MixedStarGaps StarQuotientWeights StarCutWords EdgeBlockPaths
set_option autoImplicit false
variable {V : Type}

abbrev Adj (x y : Fin 9) := y=x+1 ∨ y=x-1

def spokes (es : List (V × V)) : List (Spoke V) := es.flatMap (fun (a,b) => [(false,a),(true,b)])
def mask (j : ℕ) := if j%3=2 then none else if j%6=3 then some unit else some zero

private theorem edges (es : List (V × V)) (t : ℕ) (prev : Option (Option V))
    (center : prev=none ∨ prev=some none) (c : V → Fin 9) :
    (∀ q ∈ checks mask (spokes es) (6*t) prev, passes c q) ↔ ∀ e ∈ es, Adj (c e.1) (c e.2) := by
  induction es generalizing t prev with
  | nil => simp [spokes,checks]
  | cons e es ih =>
    have tail := ih (t+1) (some none) (Or.inr rfl)
    have shift : 6*(t+1) = 6*t+3+3 := by omega
    rw [shift] at tail
    have named : ∀ z w : Fin 9, allows (.two (some unit) (some zero)) (w-z) ↔ Adj z w := by decide
    have loop : allows (.two (some zero) (some zero)) 0 := by decide
    have free (x : Fin 9) : allows (.one none) x := by trivial
    have per (r : Fin 6) : mask (6*t+r.val) = mask r.val := by
      have p3 : (6*t+r.val)%3 = r.val%3 := by omega
      have p6 : (6*t+r.val)%6 = r.val%6 := by omega
      simp only [mask,p3,p6]
    have h0 : mask (6*t)=some zero := per 0
    have h1 : mask (6*t+1)=some zero := per 1
    have h2 : mask (6*t+2)=none := per 2
    have h3 : mask (6*t+3)=some unit := per 3
    have h4 : mask (6*t+3+1)=some zero := per 4
    have h5 : mask (6*t+3+2)=none := per 5
    rcases center with rfl | rfl <;>
      simp only [spokes,List.flatMap_cons,List.cons_append,List.nil_append,checks,ends,List.forall_mem_cons,
        h0,h1,h2,h3,h4,h5] <;>
      simp only [passes,value,Option.elim_some,Option.elim_none,sub_self,loop,free,named,true_and] <;>
      exact and_congr_right' tail

theorem exact (es : List (V × V)) (c : V → Fin 9) :
    (∀ q ∈ checks mask (spokes es) 0 none, passes c q) ↔ ∀ e ∈ es, Adj (c e.1) (c e.2) :=
  edges es 0 none (Or.inl rfl) c

end D5.S3.Geometry.AngularReadouts.UnitStarEdges
