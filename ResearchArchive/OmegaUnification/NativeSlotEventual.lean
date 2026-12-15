import NativeSlotEndpoints
namespace NativeSlotEventual
open Filter Real NativeSlotCycle NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotIsolatedHit NativeSlotRobustHit
open NativeSlotDirect NativeSlotDecoder NativeSlotScalarCode NativeSlotIntegerGain
open NativeSlotFiniteProbe NativeSlotInterior NativeSlotEndpoints
open scoped Topology
noncomputable section

theorem convergence (rh : RiemannHypothesis) (y h : ℝ) (v : 0 < y) (q : 0 < h)
    (k : Fin 18) : Tendsto (fun t => |test k (probe y h t)|) (𝓝[>] (0:ℝ))
      (𝓝 (|atom (y+k.val*h)|/9)) := by
  have c (s : ℝ) : Continuous (fun x : Vec => extend x s) := by
    unfold extend
    split
    · fun_prop
    split <;> fun_prop
  have ct : Continuous (test k) := by
    unfold test delta
    exact ((c _).sub (continuous_const.mul (c _))).add (c _)
  have e : test k (readings y h) = delta (scan y h) k := by
    have r : padded (fun t => extend (readings y h) t - scan y h t) := by
      unfold padded
      dsimp
      rw [(pad _).1,(pad _).2,(edge y h).1,(edge y h).2]
      constructor <;> ring
    have l := noise _ 0 r (by intro i; rw [sample]; simp [readings]) k
    have z : delta (fun t => extend (readings y h) t - scan y h t) k = 0 := by simpa using l
    unfold test delta
    unfold delta at z
    linarith
  have a := (ct.continuousAt.tendsto.comp (limit rh y h v q)).abs
  rw [e,show delta (scan y h) k = atom (y+k.val*h)*alt k /9 from isolate y h k,
    abs_div,abs_mul,show |alt k| = 1 by simp [alt,abs_pow],mul_one,
    abs_of_pos (by norm_num : (0:ℝ)<9)] at a
  exact a

theorem reduction (rh : RiemannHypothesis) (B y h : ℝ) (p : 0 < B) (v : Valid B y h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ k, Safe B y h t (level B/144) k) ↔
      ∀ k : Fin 18, 0 < k.val → k.val < 17 → ¬Hit y h k → test k (probe y h t) = 0 := by
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  obtain ⟨l,g,u⟩ := better B p
  have q : 0 ≤ level B/144 := by linarith
  have each (k : Fin 18) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ((Hit y h k → level B/18 + radius k (level B/144) < |test k (probe y h t)|) ∧
       (¬Hit y h k → |test k (probe y h t)| + radius k (level B/144) ≤ level B/18)) ↔
      (0 < k.val → k.val < 17 → ¬Hit y h k → test k (probe y h t) = 0) := by
    have c := convergence rh y h v.1 v.2.1 k
    by_cases hit : Hit y h k
    · have margin : level B/18 + radius k (level B/144) < |atom (y+k.val*h)|/9 := by
        have a := le_abs_self (atom (y+k.val*h))
        unfold radius
        split
        · have i : (k.val:ℝ) ≤ 17 := by exact_mod_cast (show k.val ≤ 17 by omega)
          have h0 := v.2.1.le
          have cap := v.2.2
          have b := lower y h B k (le_trans (by gcongr) cap) hit
          linarith
        next e =>
          have i : (k.val:ℝ) < 17 := by exact_mod_cast (show k.val < 17 by omega)
          have lt : y+k.val*h < B := lt_of_lt_of_le
            (by nlinarith [v.2.1] : y+k.val*h < y+17*h) v.2.2
          have b := lower y h _ k (integerCap y h B k hit lt) hit
          linarith
      filter_upwards [c.eventually (lt_mem_nhds margin)] with t ht
      exact iff_of_true ⟨fun _ => ht,fun n => (n hit).elim⟩ (fun _ _ n => (n hit).elim)
    rw [not_ne_iff.mp (mt (support y h k).mp hit),abs_zero,zero_div] at c
    unfold radius
    split
    next edge =>
      have m : 0 < level B/18 - 72*(level B/144)/17 := by linarith
      filter_upwards [c.eventually (gt_mem_nhds m)] with t ht
      change |test k (probe y h t)| < _ at ht
      exact iff_of_true ⟨fun a => (hit a).elim,fun _ => by linarith⟩
        (fun i j => by omega)
    next inner =>
      filter_upwards with t
      constructor
      · intro a _ _ _
        exact abs_nonpos_iff.mp (by linarith [a.2 hit])
      intro a
      rw [a (by omega) (by omega) hit,abs_zero]
      exact ⟨fun b => (hit b).elim,fun _ => by linarith⟩
  filter_upwards [eventually_all.mpr each,self_mem_nhdsWithin] with t a ht
  rw [NativeSlotEndpoints.criterion B y h t _ ht q p]
  exact forall_congr' a

#print axioms convergence
#print axioms reduction
end
end NativeSlotEventual
