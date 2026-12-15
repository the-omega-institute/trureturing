import NativeHopfRectangle
namespace NativeHopfReadout
open NativeHopfMinimax NativeHopfRectangle Finset
noncomputable section

def prefixSum (f : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, f i

theorem onto (f : ℕ → ℝ) : diff (prefixSum (prefixSum f)) = f := by
  funext j
  have a (g : ℕ → ℝ) (i : ℕ) : prefixSum g (i+1) = prefixSum g i + g i :=
    sum_range_succ _ _
  rw [diff,a _ (j+1),a _ j,a f j]
  ring

def rect (a b : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range a, ∑ j ∈ range b, f (i+j)

theorem all_inputs (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) :
    (∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → |readout N w (diff e)| ≤ 4) ↔
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b ≤ N+1 ∧ ∀ f, readout N w f = rect a b f := by
  rw [classification N w hn hw hr]
  constructor
  · rintro ⟨a,b,ha,hb,hk,h⟩
    refine ⟨a,b,ha,hb,hk,fun f => ?_⟩
    have u : readout N w (diff (prefixSum (prefixSum f))) =
        rect a b (diff (prefixSum (prefixSum f))) :=
      (h _).trans (rectangle a b _).symm
    rwa [onto] at u
  · rintro ⟨a,b,ha,hb,hk,h⟩
    exact ⟨a,b,ha,hb,hk,fun e => (h _).trans (rectangle a b e)⟩

theorem gain (a b : ℕ) (ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {d : ℝ | ∃ e : ℕ → ℝ, (∀ j, |e j| ≤ ε) ∧ d = |rect a b e|}
      ((a:ℝ)*b*ε) := by
  constructor
  · refine ⟨fun _ => ε,fun _ => (abs_of_nonneg he).le,?_⟩
    simp [rect,mul_assoc,abs_of_nonneg he]
  · rintro d ⟨e,h,rfl⟩
    have row (i : ℕ) : |∑ j ∈ range b, e (i+j)| ≤ (b:ℝ)*ε := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_sum (s := range b) (fun j _ => h (i+j))
    unfold rect
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_assoc]
    simpa using sum_le_sum (s := range a) (fun i _ => row i)

theorem mixed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ε δ : ℝ)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    IsGreatest {d : ℝ | ∃ e u : ℕ → ℝ, (∀ j, |e j| ≤ ε) ∧ (∀ j, |u j| ≤ δ) ∧
      d = |rect a b (fun j => diff e j + u j)|} (4*ε + (a:ℝ)*b*δ) := by
  have split_sum (e u : ℕ → ℝ) :
      rect a b (fun j => diff e j + u j) =
        (e 0 - e a - e b + e (a+b)) + rect a b u := by
    unfold rect
    simp only [sum_add_distrib,rectangle]
  constructor
  · let e := fun i : ℕ => if i = 0 ∨ i = a+b then ε else -ε
    refine ⟨e,fun _ => δ,fun j => ?_,fun _ => (abs_of_nonneg hd).le,?_⟩
    · unfold e
      split <;> simp [abs_of_nonneg he]
    · rw [split_sum]
      have v : rect a b (fun _ => δ) = (a:ℝ)*b*δ := by simp [rect,mul_assoc]
      rw [v,show e 0 = ε by simp [e],show e a = -ε by
        simp [e,ha.ne',hb.ne'],show e b = -ε by
        simp [e,hb.ne',ha.ne'],show e (a+b) = ε by simp [e]]
      rw [show ε - -ε - -ε + ε = 4*ε by ring,abs_of_nonneg (by positivity)]
  · rintro d ⟨e,u,h,k,rfl⟩
    rw [split_sum]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ((gain a b δ hd).2 ⟨u,k,rfl⟩)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h 0),abs_le.mp (h a),abs_le.mp (h b),
      abs_le.mp (h (a+b))]

#print axioms mixed
#print axioms onto
#print axioms all_inputs
#print axioms gain
end
end NativeHopfReadout
