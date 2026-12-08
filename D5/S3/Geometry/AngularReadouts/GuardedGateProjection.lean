/- GID: D5/S3/Geometry/AngularReadouts/GuardedGateProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GuardedGateProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Keeping five helper slots per guard frame projects the deduplicated visible polynomial exactly to the ordered-gate polynomial for every window list. -/
import D5.S3.Geometry.AngularReadouts.NativeGatePermanent
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks

namespace D5.S3.Geometry.AngularReadouts.GuardedGateProjection
open IntervalTape IntervalSlotReader FreeSlotPolynomial FreeSlotPrefixSum DiagonalSlotWiring
open DiagonalSlotBlocks CanonicalGatePaths SlotVisibleFrame MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {R : Type} [CommSemiring R]

def labels (σ : Fin m × Name → R) (p : Fin (3*m) × Name) : R :=
  if p.1.val%3=0 then σ (⟨p.1.val/3,by omega⟩,p.2)
  else if keep none p.2 then 1 else 0

private def values (σ : Fin m × Name → R) (i : Fin m) (g : Gate) := σ (i,name (slot g))

private theorem helper (x y : Z) :
    (∑ g : Gate, if accumulate x g=y then (if kept none g then (1:R) else 0) else 0)=1 := by
  have unique : ∀ a b : Z,
      (Finset.univ.filter (fun g : Gate => accumulate a g=b ∧ kept none g=true)).card=1 := by decide +kernel
  have same (g : Gate) : (if accumulate x g=y then (if kept none g then (1:R) else 0) else 0)=
      if accumulate x g=y ∧ kept none g=true then 1 else 0 := by split_ifs <;> simp_all
  simp only [same,Finset.sum_boole,unique,Nat.cast_one]

private theorem triple (σ : Fin m × Name → R) (c : Path m) (i : Fin m) :
    ∏ k : Fin 3, stepWeight (values (labels σ)) (expand c) (frame i k) = stepWeight (values σ) c i := by
  have first (s : Name) : labels σ (frame i 0,s)=σ (i,s) := by
    simp [labels,frame]
  have other (k : Fin 3) (h : k≠0) (g : Gate) :
      values (labels σ) (frame i k) g = if kept none g then 1 else 0 := by
    have rem : (frame i k).val%3=k.val := by simp [frame,Nat.mod_eq_of_lt k.isLt]
    by_cases sel : keep none (name (slot g))=true <;> simp [values,labels,rem,h,kept,sel]
  rw [Fin.prod_univ_three]
  simp only [stepWeight,other 1 (by decide),other 2 (by decide),helper,mul_one]
  simp only [(payload c i).1,(payload c i).2,values,first]

theorem bridge [Algebra ℚ R] (σ : Fin m × Name → R) (ws : List Window) :
    aeval (labels σ) (unrestricted (3*m) (compile m ws)) =
      aeval σ (NativeGatePermanent.polynomial m ws) := by
  classical
  have evalStep (p : Path (3*m)) (j : Fin (3*m)) :
      aeval (labels σ) (stepWeight (values (X (R:=ℚ))) p j) = stepWeight (values (labels σ)) p j := by
    simp [stepWeight,values,map_sum,apply_ite]
  rw [FreeSlotPrefixSum.polynomial,map_sum]
  trans ∑ p : Path (3*m), if allowed p (compile m ws) then ∏ j, stepWeight (values (labels σ)) p j else 0
  · apply Finset.sum_congr rfl
    intro p _
    change aeval (labels σ) (score (values X) _ p)=_
    unfold score allowed
    split_ifs <;> simp [map_prod,evalStep]
  rw [sum_guarded]
  trans ∑ p : Path m, score (values σ) ws p
  · apply Finset.sum_congr rfl
    intro c _
    rw [frame_product (stepWeight (values (labels σ)) (expand c))]
    simp only [triple,score,allowed]
    split_ifs <;> simp
  · rw [transfer,NativeGatePermanent.polynomial,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp [values,map_prod]

open ThreeLiteralPositiveRook SerialNativeReduction NativeGatePermanent SerialRootWeights

open BicliqueUnlistedSAT BicliqueReferenceWindows ThreeLiteralWireContraction

def indicator (mask : Fin m → Option Name) (p : Fin m × Name) : ℚ :=
  if keep (mask p.1) p.2 then 1 else 0

open scoped Classical in
private theorem filtered (mask : Fin m → Option Name) (ws : List Window) :
    aeval (indicator mask) (NativeGatePermanent.polynomial m ws) = (Fintype.card (Gates mask ws) : ℚ) := by
  classical
  rw [NativeGatePermanent.polynomial,map_sum]
  trans ∑ a : Fin m → Gate,
    if (∀ i, kept (mask i) (a i)=true) ∧ SlotCompletion.tests (List.ofFn a) ws then (1:ℚ) else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ok : SlotCompletion.tests (List.ofFn a) ws
    · by_cases all : ∀ i, kept (mask i) (a i)=true
      · have h (i : Fin m) : keep (mask i) (name (slot (a i)))=true := all i
        simp [ok,all,indicator,h]
      · obtain ⟨i,h⟩ := not_forall.mp all
        simp only [ok,ite_true,all,false_and,ite_false,map_prod,aeval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right h)
    · simp [ok]
  · simp only [Finset.sum_boole]
    congr 1
    rw [Fintype.card_subtype]

open scoped Classical in
/-- Evaluating the visible polynomial at a Boolean mask counts distinct surviving records. -/
theorem visible_sat_count {n q : ℕ} (F : Formula n q) :
    let g := instanceLabels F
    let T := Frames n q
    let ws := checks (n+q+9) (q*6+9)
    aeval (labels (indicator (maskFor g))) (unrestricted (3*T) (compile T ws)) =
      ((2:ℚ)^exponent F * (18 * Fintype.card {a : Assignment n // (toCNF F).eval a=true})) := by
  dsimp only
  rw [bridge,filtered,sat_count]
  push_cast
  rfl

theorem visible_permanent (d : ℕ) :
    let T := Frames (Vars d) (Count d)
    let ws := checks (Vars d+Count d+9) (Count d*6+9)
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    let F := formula d
    let σ := labels (images F (inputWeight A))
    (∀ p, σ p=0 ∨ σ p=1 ∨ σ p=C (normal (exponent F)) ∨ ∃ ij, σ p=X ij) ∧
    aeval σ (unrestricted (3*T) (compile T ws)) = A.permanent := by
  dsimp only
  obtain ⟨source,eq⟩ := generic_projection d
  refine ⟨?_,(bridge _ _).trans eq⟩
  intro p
  unfold labels
  split
  · exact source _
  · split <;> tauto

end D5.S3.Geometry.AngularReadouts.GuardedGateProjection
