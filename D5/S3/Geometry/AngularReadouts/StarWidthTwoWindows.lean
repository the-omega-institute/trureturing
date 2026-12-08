/- GID: D5/S3/Geometry/AngularReadouts/StarWidthTwoWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarWidthTwoWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality contraction followed by width-two elimination computes the native normalized residue-witness sum with a separate weight for every original leaf. Unit weights decide feasibility whenever elimination succeeds. -/
import D5.S3.Geometry.AngularReadouts.StarWidthTwoSum
import D5.S3.Geometry.AngularReadouts.StarQuotientWeights
import D5.S3.Geometry.AngularReadouts.StarResidualSearch

namespace D5.S3.Geometry.AngularReadouts.StarWidthTwoWindows
open MixedStarGaps StarEqualityQuotient StarQuotientWeights StarFactorElimination
open EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {n : ℕ} {R : Type} [CommSemiring R]

def roots (qs : List (Check (Fin n))) :=
  ((List.finRange n).filterMap (fun v => rootMap qs (some v))).dedup

private theorem attained (qs : List (Check (Fin n))) (r : Option (Fin n)) :
    r ∈ roots qs ↔ ∃ v, rootMap qs (some v)=some r := by simp [roots]

private def indicator (q : Check (Option (Fin n))) : Factor (Option (Fin n)) R :=
  ⟨q.src,q.dst,.input (fun x y => if allows q.gap (y-x) then 1 else 0)⟩

def factors (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) :=
  (residual qs).map indicator ++ List.ofFn (fun v : Fin n =>
    (⟨none,rootMap qs (some v),.input (fun _ x => w v x)⟩ : Factor (Option (Fin n)) R))

def compute (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) :=
  StarWidthTwoSum.run (roots qs) (factors qs w)

open scoped Classical in
private theorem checks_product (rows : List (Check (Option (Fin n)))) (c : Option (Fin n) → Fin 9) :
    product (rows.map (indicator (R:=R))) c = if ∀ q ∈ rows, passes c q then 1 else 0 := by
  classical
  induction rows with
  | nil => simp [product]
  | cons q rows ih =>
    change evaluate (indicator q) c * product (rows.map indicator) c = _
    rw [ih]
    have entry : evaluate (indicator (R:=R) q) c = if passes c q then 1 else 0 := by
      change (if allows q.gap _ then 1 else 0) = _
      by_cases ok : passes c q <;> simp_all [passes,indicator]
    rw [entry]
    simp only [List.forall_mem_cons]
    by_cases left : passes c q <;> by_cases right : ∀ p ∈ rows, passes c p <;> simp [left,right]

open scoped Classical in
private theorem factors_eval (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) (c : Option (Fin n) → Fin 9) :
    product (factors qs w) c =
      if ∀ q ∈ residual qs, passes c q then ∏ v, w v (pullback qs c v) else 0 := by
  classical
  unfold factors
  rw [show ∀ (a b : List (Factor (Option (Fin n)) R)), product (a++b) c = product a c * product b c by
    intro a b; simp [product],checks_product]
  split <;> simp_all [product,List.map_ofFn,List.prod_ofFn,evaluate,Table.read,pullback]

private theorem indicator_sum {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P] [Fintype {a // P a}] (F : A → R) :
    (∑ a, if P a then F a else 0) = ∑ s : {a // P a}, F s.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

private noncomputable def extension (qs : List (Check (Fin n))) : (Root qs → Fin 9) ≃
    {c : Option (Fin n) → Fin 9 // ∀ r ∉ roots qs, c r=0} where
  toFun d := ⟨extend qs d,fun r absent => by simp [extend,← attained,absent]⟩
  invFun c r := c.val r.val
  left_inv d := by
    funext r
    rcases r with ⟨r,h⟩
    simp [extend,h]
  right_inv c := by
    apply Subtype.ext
    funext r
    by_cases h : ∃ v, rootMap qs (some v)=some r
    · simp [extend,h]
    · simp [extend,h,c.property r (fun mem => h ((attained qs r).mp mem))]

open scoped Classical in
private theorem reduced_sum (qs : List (Check (Fin n))) (f : (Root qs → Fin 9) → R) :
    (∑ d, if ∀ q ∈ residual qs, passes (extend qs d) q then f d else 0) =
      ∑ d : Reduced qs, f d.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

open scoped Classical in
theorem quotient_mass (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) :
    StarWidthTwoSum.mass (roots qs) (factors qs w) = ∑ c : Original qs, ∏ v, w v (c.val v) := by
  let outside (c : Option (Fin n) → Fin 9) := ∀ u ∉ roots qs, c u=0
  have sub : StarWidthTwoSum.mass (roots qs) (factors qs w) = ∑ c : {c // outside c}, product (factors qs w) c.val := by
    refine Eq.trans ?_ (indicator_sum outside (product (factors qs w)))
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : outside c
    · simp [outside]
    · simp [outside] at h; simp_all [outside]
  rw [← (witnesses qs).sum_comp (fun c => ∏ v, w v (c.val v))]
  rw [← (extension qs).sum_comp (fun c => product (factors qs w) c.val)] at sub
  have eval (d : Root qs → Fin 9) :
      product (factors qs w) ((extension qs d).val) =
        if ∀ q ∈ residual qs, passes (extend qs d) q then ∏ v, w v (pullback qs (extend qs d) v) else 0 :=
    factors_eval qs w (extend qs d)
  simp only [eval] at sub
  exact sub.trans (reduced_sum qs (fun d => ∏ v, w v (pullback qs (extend qs d) v)))

open scoped Classical in
theorem weighted (qs : List (Check (Fin n))) (w : Fin n → Fin 9 → R) (s : R)
    (ok : compute qs w = some s) : s = ∑ c : Original qs, ∏ v, w v (c.val v) :=
  (StarWidthTwoSum.run_exact _ (List.nodup_dedup _) _ s ok).trans (quotient_mass qs w)

theorem native_count (m : Mask) (ss : List (Spoke (Fin n))) (s : ℕ)
    (ok : compute (checks m ss 0 none) (fun _ _ => 1) = some s) :
    (0 < s ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends))) := by
  classical
  rw [MixedStarGaps.native]
  have hs := weighted _ _ s ok
  simp only [Finset.prod_const_one,← Fintype.card_eq_sum_ones] at hs
  rw [hs,Fintype.card_pos_iff]
  exact ⟨fun ⟨c⟩ => ⟨c.val,c.property⟩,fun ⟨c,h⟩ => ⟨⟨c,h⟩⟩⟩

/-- Fall back to the general radius search when the width bound is exceeded. -/
def feasibleWindow (m : Mask) (ss : List (Spoke (Fin n))) : Bool :=
  let qs := checks m ss 0 none
  match compute qs (fun _ _ => (1 : ℕ)) with
  | some s => decide (0 < s)
  | none => StarResidualSearch.solve qs

theorem feasibleWindow_exact (m : Mask) (ss : List (Spoke (Fin n))) :
    feasibleWindow m ss = true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) := by
  simp only [feasibleWindow]
  split
  · rename_i s ok
    exact (decide_eq_true_iff ..).trans (native_count m ss s ok)
  · exact StarResidualSearch.correct m ss

end D5.S3.Geometry.AngularReadouts.StarWidthTwoWindows
