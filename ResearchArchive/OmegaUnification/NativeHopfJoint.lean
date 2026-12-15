import NativeHopfInfluence
namespace NativeHopfJoint
open NativeWords NativeHopfBridge NativeHopfTwoSides NativeHopfInfluence
noncomputable section

inductive Walk (T : ℕ → ℕ) (u : ℕ → ℝ) : ℕ → ℝ → Prop
  | stop (n : ℕ) : Walk T u n 0
  | forward {n : ℕ} {r : ℝ} : Walk T u (T n) r → Walk T u n (u n+r)
  | reverse {n : ℕ} {r : ℝ} : Walk T u n r → Walk T u (T n) (r-u n)

theorem potential (T : ℕ → ℕ) (u : ℕ → ℝ) (ε : ℝ) :
    (∃ h : ℕ → ℝ, (∀ n, |h n| ≤ ε) ∧ ∀ n, h n - h (T n) = u n) ↔
      ∀ n r, Walk T u n r → r ≤ 2*ε := by
  constructor
  · rintro ⟨h,b,e⟩ n r w
    have q : r ≤ h n + ε := by
      induction w with
      | stop m => linarith [(abs_le.mp (b m)).1]
      | @forward m s _ ih => linarith [e m]
      | @reverse m s _ ih => linarith [e m]
    linarith [(abs_le.mp (b n)).2]
  · intro b
    let S := fun n => {r | Walk T u n r}
    have ne (n : ℕ) : (S n).Nonempty := ⟨0,Walk.stop n⟩
    have bd (n : ℕ) : BddAbove (S n) := ⟨2*ε,fun _ h => b n _ h⟩
    let p := fun n => sSup (S n)
    have le (n : ℕ) (r : ℝ) (w : Walk T u n r) : r ≤ p n :=
      le_csSup (bd n) w
    refine ⟨fun n => p n - ε,?_,?_⟩
    · intro n
      have t : p n ≤ 2*ε := csSup_le (ne n) (fun _ h => b n _ h)
      rw [abs_le]
      constructor <;> linarith [le n 0 (Walk.stop n)]
    · intro n
      have x : p (T n) ≤ p n - u n := by
        apply csSup_le (ne _)
        intro r hr
        linarith [le n _ (Walk.forward hr)]
      have y : p n ≤ p (T n) + u n := by
        apply csSup_le (ne _)
        intro r hr
        linarith [le (T n) _ (Walk.reverse (n := n) hr)]
      linarith

theorem joint (a : ℕ → ℕ) (f z : ℕ → ℝ) (ε : ℝ) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε) ∧ ∀ n, bridge 0 a (raw (f+h)) n = z n) ↔
    ∃ u : ℕ → ℝ, (∀ n, fold (change a f n + u n) = z n) ∧
      ∀ n r, Walk (jump a) u n r → r ≤ 2*ε := by
  have eq (h : ℕ → ℝ) (n : ℕ) :
      bridge 0 a (raw (f+h)) n = fold (change a f n + change a h n) := by
    rw [formula,Function.iterate_zero_apply]
    simp only [change,Pi.add_apply]
    congr 1
    ring
  constructor
  · rintro ⟨h,b,e⟩
    refine ⟨change a h,fun n => (eq h n).symm.trans (e n),?_⟩
    exact (potential _ _ _).mp ⟨h,b,fun _ => rfl⟩
  · rintro ⟨u,e,b⟩
    obtain ⟨h,t,q⟩ := (potential _ _ _).mpr b
    refine ⟨h,t,fun n => ?_⟩
    rw [eq,show change a h n = u n from q n,e]

theorem higher (d : ℕ) (a : ℕ → ℕ) (f z : ℕ → ℝ) (ε : ℝ) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε) ∧ ∀ n, bridge (d+1) a (raw (f+h)) n = z n) ↔
    ∃ u : ℕ → ℝ, (∀ n, bridge d a (raw (delta2 f + u)) n = z n) ∧
      ∀ n r, Walk (fun m => 2*m) u n r → r ≤ 2*ε := by
  have eq (h : ℕ → ℝ) (n : ℕ) :
      bridge (d+1) a (raw (f+h)) n = bridge d a (raw (delta2 f + delta2 h)) n := by
    have add : delta2 (f+h) = delta2 f + delta2 h := by
      funext m
      simp only [delta2,Pi.add_apply]
      ring
    rw [formula,formula,Function.iterate_succ_apply,add]
  constructor
  · rintro ⟨h,b,e⟩
    refine ⟨delta2 h,fun n => (eq h n).symm.trans (e n),?_⟩
    exact (potential _ _ _).mp ⟨h,b,fun _ => rfl⟩
  · rintro ⟨u,e,b⟩
    obtain ⟨h,t,q⟩ := (potential _ _ _).mpr b
    refine ⟨h,t,fun n => ?_⟩
    rw [eq,show delta2 h = u from funext q,e]

#print axioms higher
#print axioms joint
#print axioms potential
end
end NativeHopfJoint
