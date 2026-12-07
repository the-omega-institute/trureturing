/- GID: D5/S3/Geometry/AngularReadouts/IntervalBoolean
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalBoolean
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A reset window followed by one physical frame stores a Boolean prefix color with exactly two extensions per value. -/
import D5.S3.Geometry.AngularReadouts.IntervalFiber

namespace D5.S3.Geometry.AngularReadouts.IntervalBoolean
open IntervalFiber IntervalRecordCount IntervalRayColoring IntervalTape
set_option autoImplicit false

def reset (n : ℕ) : Window := ⟨0,n,0⟩

theorem pass_reset (xs : List Bool) (n : ℕ) : Pass xs (reset n) ↔ pref xs n=0 := by
  rw [pass_iff _ _ (Nat.zero_le _)]
  simp [reset,pref,count]

def windows (n : ℕ) := bridge n ++ [reset (n+6)]

private def expose {n ways : ℕ} {ws : List Window} {ps : List Pin}
    (f : Fiber n ws (ps++[(n,0)]) 0 ways) : Fiber n (ws++[reset n]) ps 0 ways where
  tapes := f.tapes
  exact_card := f.exact_card
  final_value := f.final_value
  exact_mem xs := by
    rw [f.exact_mem,passes_append]
    simp only [agrees,passes,List.mem_append,or_imp,forall_and,List.mem_singleton,forall_eq,pass_reset]
    tauto
  windows_fit w h := by
    rcases List.mem_append.mp h with h|h
    · exact f.windows_fit _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Nat.zero_le _,le_rfl⟩
  pins_fit p h := f.pins_fit p (List.mem_append_left _ h)

theorem register {n ways : ℕ} {ws : List Window} {ps : List Pin} {last : Fin 3}
    (f : Fiber n ws ps last ways) (b : Bool) :
    Nonempty (Fiber (n+7) (ws++windows n) (ps++[(n+7,bit b)]) (bit b) (ways*2)) := by
  obtain ⟨bridgeFiber⟩ := vertex f 0
  let g := expose bridgeFiber
  have hlen (y : List Bool) (hy : y ∈ ({[b]} : Finset (List Bool))) : y.length=1 := by
    obtain rfl := Finset.mem_singleton.mp hy
    rfl
  have test (x : List Bool) (hx : x ∈ g.tapes) (y : List Bool) (hy : y.length=1) :
      (passes [] (x++y) ∧ agrees [(n+7,bit b)] (x++y)) ↔ y ∈ ({[b]} : Finset (List Bool)) := by
    obtain ⟨v,rfl⟩ := represent hy
    have lx := ((g.exact_mem x).mp hx).1
    have single : List.ofFn v = [v 0] := by simp [List.ofFn_succ]
    rw [single]
    simp only [passes,List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_and,agrees,
      List.mem_singleton,forall_eq,Finset.mem_singleton,List.cons.injEq,and_true]
    rw [show n+7=x.length+1 by omega,prefix_new,g.final_value x hx,zero_add]
    have inj : Function.Injective bit := by decide
    simpa [pref,count] using (inj.eq_iff : bit (v 0) = bit b ↔ v 0 = b)
  have h := glue g 1 [] [(n+7,bit b)] {[b]} (bit b) (by simp) (by simp) hlen test
    (by intro y hy; obtain rfl := Finset.mem_singleton.mp hy; simp [count])
  exact ⟨by simpa [windows,List.append_assoc] using h⟩

/-- The zero-endpoint observation makes the following frame directly readable. -/
theorem read_bit (xs : List Bool) {k : ℕ} (hk : k < xs.length) (h : Pass xs (reset k)) :
    pref xs (k+1) = bit xs[k] := by
  have hz := (pass_reset xs k).mp h
  unfold pref at hz ⊢
  rw [List.take_succ_eq_append_getElem hk]
  simp only [count,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
  exact (congrArg (· + bit xs[k]) hz).trans (zero_add _)

end D5.S3.Geometry.AngularReadouts.IntervalBoolean
