/- GID: D5/S3/Geometry/AngularReadouts/UniformEdgePathFibers
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UniformEdgePathFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed-center replacement of any list of mixed two-step edges has exactly two choices per repeated nonzero sign orbit and one choice per other accepted edge; the weighted sum scales uniformly. -/
import D5.S3.Geometry.AngularReadouts.DoubleLeafPathReplacement

namespace D5.S3.Geometry.AngularReadouts.UniformEdgePathFibers
open TwoStepLiftMultiplicity DoubleLeafPathReplacement SixFrameResidueLifts GapStarEdges
open MixedStarGaps PartialSlotFeasibility FreeSlotPolynomial
set_option autoImplicit false
variable {I V R : Type}

def special (s : Names) := repeated (s.1.map delta) (s.2.map delta)

def first (s : Names) : Z := (s.1.map delta).getD 0

/-- A blank half makes every net difference feasible. The second increment can then be fixed to zero. -/
def plain (s : Names) : Names :=
  if s.1.isNone || s.2.isNone then (none,some StarCutWords.zero) else s

def Local (s : Names) (h x y : Z) :=
  if special s then Paths (first s) h x (y-x) else Chunk (plain s) h x y

private theorem repeated_case : ∀ (a b : Option Z), repeated a b=true → a.getD 0≠0 ∧
    ∀ z, UniformSupportCatalog.target (a.getD 0) z=true ↔ (middles a b z).Nonempty := by decide +kernel

private theorem plain_count (s : Names) (hs : special s=false) (h x y : Z) :
    Nat.card (Chunk (plain s) h x y) = if GapStarEdges.permits s x y then 1 else 0 := by
  rw [Nat.card_congr (middleEquiv ..),Nat.card_eq_fintype_card,Fintype.card_coe]
  have finite : ∀ (a b : Option Z) (z : Z), repeated a b=false →
      (middles (if a.isNone || b.isNone then none else a)
        (if a.isNone || b.isNone then some 0 else b) z).card = if (middles a b z).Nonempty then 1 else 0 := by decide +kernel
  have f := finite (s.1.map delta) (s.2.map delta) (y-x) hs
  have allowed : (middles (s.1.map delta) (s.2.map delta) (y-x)).Nonempty ↔ GapStarEdges.permits s x y := by
    simp [middles,Finset.Nonempty,GapStarEdges.permits,allows,accepts_name]
  rw [if_congr allowed rfl rfl] at f
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> exact f

theorem local_count (s : Names) (h x y : Z) : Nat.card (Local s h x y) =
    if GapStarEdges.permits s x y then (if special s then 2 else 1) else 0 := by
  cases hs : special s with
  | false => simpa [Local,hs] using plain_count s hs h x y
  | true =>
    obtain ⟨nonzero,accept⟩ := repeated_case _ _ hs
    have ok : UniformSupportCatalog.target (first s) (y-x)=true ↔ GapStarEdges.permits s x y := by
      simpa [first,middles,Finset.Nonempty,GapStarEdges.permits,allows,accepts_name] using accept (y-x)
    simp only [Local,hs,ite_true]
    exact (path_count (first s) h x (y-x) nonzero).trans (if_congr ok rfl rfl)

def passesBoard (s : I → Names) (l r : I → V) (c : V → Z) :=
  ∀ i, GapStarEdges.permits (s i) (c (l i)) (c (r i))

def doubled [Fintype I] (s : I → Names) := (Finset.univ.filter (fun i => special (s i)=true)).card

open scoped Classical in
theorem board [Fintype I] (s : I → Names) (l r : I → V) (h : Z) (c : V → Z) :
    Nat.card ((i : I) → Local (s i) h (c (l i)) (c (r i))) =
      if passesBoard s l r c then 2^(doubled s) else 0 := by
  classical
  rw [Nat.card_pi]
  simp only [local_count]
  by_cases ok : passesBoard s l r c
  · simp only [ok, ite_true, ok _]
    rw [← Finset.prod_filter, Finset.prod_const]
    rfl
  · obtain ⟨i,bad⟩ := not_forall.mp ok
    rw [ite_eq_right ok]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad)

open scoped Classical in
theorem weighted [Fintype I] [Fintype V] [CommSemiring R] (s : I → Names) (l r : I → V)
    (h : Z) (W : (V → Z) → R) :
    (∑ c, (Nat.card ((i : I) → Local (s i) h (c (l i)) (c (r i))) : R)*W c) =
      (2:R)^(doubled s) * ∑ c : {c : V → Z // passesBoard s l r c}, W c.val := by
  classical
  simp only [board]
  rw [Finset.mul_sum]
  trans ∑ c ∈ Finset.univ.filter (passesBoard s l r), (2:R)^doubled s * W c
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases ok : passesBoard s l r c <;> simp [ok]
  · exact Finset.sum_subtype _ (fun _ => by simp) _

end D5.S3.Geometry.AngularReadouts.UniformEdgePathFibers
