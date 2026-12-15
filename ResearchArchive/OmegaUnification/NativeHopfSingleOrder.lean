import NativeHopfUnknownOrder
namespace NativeHopfSingleOrder
open NativeWords NativeHopfQuadrature NativeHopfArcMetric NativeHopfCanonical NativeHopfNormal
open NativeHopfFinitePhase NativeHopfLogPhase NativeHopfUnknownOrder Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

theorem circular_le (x : ℝ) : circular x ≤ |x| := by
  have hb : BddBelow (Set.range (fun m : ℤ => |x - 256*(m:ℝ)|)) :=
    ⟨0,by rintro _ ⟨m,rfl⟩; exact abs_nonneg _⟩
  unfold circular
  simpa using ciInf_le hb (0 : ℤ)

theorem propagate (d : ℕ) (f b : ℕ → ℝ) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    test d (view f b g p) → test (d+1) (view f b g p) := by
  induction d generalizing f b with
  | succ d ih =>
    unfold test at *
    simp only [Function.iterate_succ_apply,step _ _ _ _ hp]
    simpa only [Function.iterate_succ_apply,step _ _ _ _ hp] using ih (delta2 f) (delta2 b)
  | zero =>
    have origin : sample 0 1 0 = (1,0) := by simp [coordinates _ _ (map_one _)]
    simp only [test,Function.iterate_succ_apply,Function.iterate_zero_apply,step _ _ _ _ hp]
    simp only [view,← origin,shortest _ _ _ _ (hp _) (map_one _),sub_zero,nearest,controlled,abs_abs]
    rintro ⟨C,hC,h⟩
    obtain ⟨D,hD,t⟩ := forward (fun n => reduceArc (f n+b n)) ⟨C,hC,h⟩
    refine ⟨D,hD,?_⟩
    filter_upwards [t] with n i
    rw [← nearest,← circular_shift _ (branch (f (2*n)+b (2*n))-branch (f n+b n))]
    apply (circular_le _).trans
    convert i using 2
    unfold delta2 reduceArc
    push_cast
    ring

theorem single (S : Finset ℕ) (b : ℕ → ℝ) (hb : ∃ d, phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    (∃ m, test m (view (threeScale (observed S blockBase)) b g p)) ↔
      RiemannHypothesis := by
  rw [← unknown S b hb g p hp]
  constructor
  · rintro ⟨m,h⟩
    apply eventually_atTop.2
    refine ⟨m,?_⟩
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact propagate i _ _ _ _ hp ih
  · exact fun h => h.exists

#print axioms single
#print axioms propagate
end
end NativeHopfSingleOrder
