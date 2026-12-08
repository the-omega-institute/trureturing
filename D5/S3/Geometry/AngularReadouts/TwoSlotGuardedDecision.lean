/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotGuardedDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotGuardedDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-slot feasibility is an affine ternary difference system for the ternary palettes and contains graph three-colorability for all directed palettes. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnRecords
import D5.S3.Geometry.AngularReadouts.IntervalGraphCompiler

namespace D5.S3.Geometry.AngularReadouts.TwoSlotGuardedDecision
open FreeSlotPolynomial FreeSlotPrefixSum TwoSlotDifferenceClasses TwoSlotGuardedPaths IntervalTape
open DiagonalSlotWiring TwoSlotReturnBlock IntervalRecordCount TwoSlotOrbit MvPolynomial
set_option autoImplicit false
variable {m : ℕ}

noncomputable def unweighted (a b : Name) (m : ℕ) (ws : List Window) :=
  aeval (labels a b (fun _ => (1:ℚ))) (unrestricted (3*m) (SlotVisibleFrame.compile m ws))

theorem positive (a b : Name) (ws : List Window) : 0<unweighted a b m ws ↔
    ∃ p : Path m, allowed p ws ∧ TwoSlotReturnTape.admissible a b p := by
  classical
  let U := fun (_ : Fin (3*m) × Bool) => (1:ℚ)
  have lin (j : Fin (3*m)) (d : Fin 9) :
      0≤linear a b U j d ∧ (0<linear a b U j d ↔ active a b d) := by
    by_cases ha : admits a d <;> by_cases hb : admits b d <;> norm_num [linear,active,U,ha,hb]
  have nonneg (i : Fin m) (d : Fin 9) : 0≤factor a b U i d := mul_nonneg (mul_nonneg (lin _ _).1 (lin _ _).1) (lin _ _).1
  let val (p : Path m) := if allowed p ws then ∏ i, factor a b U i (p i.succ-p i.castSucc) else 0
  have nn (p : Path m) : 0≤val p := by unfold val; split <;> first | exact Finset.prod_nonneg (fun _ _ => nonneg ..) | rfl
  have pos (p : Path m) : 0<val p ↔ allowed p ws ∧ TwoSlotReturnTape.admissible a b p := by
    by_cases ok : allowed p ws
    · simp only [val,ok,ite_true,true_and]
      constructor
      · intro hp i
        by_contra bad
        exact (ne_of_gt hp) (Finset.prod_eq_zero (Finset.mem_univ i) (absent _ _ _ _ _ bad))
      · intro all
        exact Finset.prod_pos fun i _ => mul_pos (mul_pos ((lin _ _).2.mpr (all i).1)
          ((lin _ _).2.mpr (all i).2)) ((lin _ _).2.mpr (all i).2)
    · simp [val,ok]
  rw [unweighted,paths]
  change 0<∑ p, val p ↔ _
  simp only [Finset.sum_pos_iff_of_nonneg (fun p _ => nn p),Finset.mem_univ,true_and,pos]

private def high (u : Fin 9) : Fin 3 := ⟨u.val/3,by omega⟩

/-- Each ternary window is a single difference equation between its endpoint variables. -/
theorem ternary (a b : Name) (cls : kind a b=.ternary) (ws : List Window) :
    0<unweighted a b m ws ↔ ∃ x : Fin (m+1) → Fin 3, x 0=0 ∧
      ∀ w ∈ ws, x (cut m (max w.last w.first))-x (cut m w.first)=w.color := by
  rw [positive]
  have read : ∀ (u v : Fin 9) (c : Fin 3), 1+v-u=IntervalRayColoring.obs c → high v-high u=c := by decide
  have encode : ∀ (u v c : Fin 3), v-u=c → 1+IntervalRayColoring.obs v-IntervalRayColoring.obs u=IntervalRayColoring.obs c := by decide
  constructor
  · rintro ⟨p,ok,_⟩
    exact ⟨high ∘ p,by simp only [Function.comp_apply,ok.1]; rfl,fun w hw => read _ _ _ (ok.2 w hw)⟩
  · rintro ⟨x,start,edges⟩
    refine ⟨IntervalRayColoring.obs ∘ x,⟨by simp [start,IntervalRayColoring.obs],fun w hw => encode _ _ _ (edges w hw)⟩,?_⟩
    intro i
    rw [table,cls]
    exact (show ∀ u v : Fin 3, IntervalRayColoring.obs v-IntervalRayColoring.obs u ∈ differences .ternary by decide) _ _

theorem directed_count (a b : Name) (r : Fin 3) (cls : kind a b=directed r)
    (ws : List Window) (fit : ∀ u ∈ ws, Fits m u) :
    unweighted a b (12*m) (TwoSlotReturnTape.windows m (ws.map SlotCompletion.shift))=(records m ws).card := by
  have h := TwoSlotReturnRecords.record_sum a b r cls (fun _ : Fin m => (1:ℚ)) ws fit
  have rows : TwoSlotReturnWeights.substitution a b r (fun p : Fin m × Bool => if p.2 then (1:ℚ) else 1)=
      labels a b (fun _ => (1:ℚ)) := by
    funext p; simp [TwoSlotReturnWeights.substitution,labels,mark,TwoSlotReturnWeights.spread]
  rw [rows] at h
  unfold TwoSlotReturnRecords.compile at h
  unfold unweighted
  rw [h]
  have unit (xs) (hx : xs ∈ records m ws) : SlotWeightFilter.bitTerm (List.ofFn (fun _ : Fin m => (1:ℚ))) xs=1 := by
    obtain ⟨z,rfl⟩ := represent ((mem_records _ _ _).mp hx).1
    rw [SlotRegisterWeights.bit_product]; simp
  rw [Finset.sum_congr rfl unit]; simp

theorem graph (a b : Name) (r : Fin 3) (cls : kind a b=directed r)
    {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    let m := IntervalGraphCompiler.length es
    let ws := IntervalGraphCompiler.compile es
    0<unweighted a b (12*m) (TwoSlotReturnTape.windows m (ws.map SlotCompletion.shift)) ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  dsimp only
  obtain ⟨f⟩ := IntervalGraphCompiler.compiled_fiber (fun _ => 0) es
  rw [directed_count a b r cls _ f.windows_fit,← IntervalGraphCompiler.feasible_iff]
  norm_cast
  simp only [Finset.card_pos,Finset.Nonempty,mem_records]

end D5.S3.Geometry.AngularReadouts.TwoSlotGuardedDecision
