/- GID: D5/S3/Geometry/AngularReadouts/StarCutsetWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCutsetWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cutset conditioning on original leaf names evaluates the rational residue polynomial and the feasibility predicate even when equality contraction identifies cut vertices or fixes them to the center. -/
import D5.S3.Geometry.AngularReadouts.StarCutsetSum
import D5.S3.Geometry.AngularReadouts.StarResiduePolynomial

namespace D5.S3.Geometry.AngularReadouts.StarCutsetWindows
open MixedStarGaps StarQuotientWeights StarEqualityQuotient StarWidthTwoWindows
open EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {n : ℕ} {R : Type} [CommSemiring R]

def selected (qs : List (Check (Fin n))) (cut : List (Fin n)) :=
  (cut.filterMap (fun v => rootMap qs (some v))).dedup

def compute (qs : List (Check (Fin n))) (cut : List (Fin n)) (w : Fin n → Fin 9 → R) :=
  StarCutsetSum.run (selected qs cut) (roots qs) (factors qs w)

open scoped Classical in
theorem weighted (qs : List (Check (Fin n))) (cut : List (Fin n)) (w : Fin n → Fin 9 → R) (s : R)
    (ok : compute qs cut w = some s) : s = ∑ c : Original qs, ∏ v, w v (c.val v) :=
  (StarCutsetSum.exact _ _ (List.nodup_dedup _) _ s ok).trans (quotient_mass qs w)

open scoped Classical in
theorem full (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) :
    compute qs (List.finRange n) w = some (∑ c : Original qs, ∏ v, w v (c.val v)) := by
  exact (StarCutsetSum.covers (roots qs) (roots qs) (List.nodup_dedup _) (fun _ h => h) _).trans
    (congrArg some (quotient_mass qs w))

theorem evaluates (qs : List (Check (Fin n))) (cut : List (Fin n)) (w : Fin n → Fin 9 → ℚ)
    (s : ℚ) (ok : compute qs cut w = some s) :
    MvPolynomial.eval (fun p => w p.1 p.2) (StarResiduePolynomial.polynomial qs) = s := by
  classical
  rw [weighted qs cut w s ok]
  simp [StarResiduePolynomial.polynomial,map_sum,map_prod]

theorem native_count (m : Mask) (ss : List (Spoke (Fin n))) (cut : List (Fin n)) (s : ℕ)
    (ok : compute (checks m ss 0 none) cut (fun _ _ => 1) = some s) :
    (0 < s ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends))) := by
  classical
  rw [MixedStarGaps.native]
  have hs := weighted _ cut _ s ok
  simp only [Finset.prod_const_one,← Fintype.card_eq_sum_ones] at hs
  rw [hs,Fintype.card_pos_iff]
  exact ⟨fun ⟨c⟩ => ⟨c.val,c.property⟩,fun ⟨c,h⟩ => ⟨⟨c,h⟩⟩⟩

end D5.S3.Geometry.AngularReadouts.StarCutsetWindows
