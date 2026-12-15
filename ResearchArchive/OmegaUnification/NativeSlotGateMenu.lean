import NativeSlotBlind
namespace NativeSlotGateMenu
open Filter NativeSlotZoom NativeSlotAdaptive NativeSlotUniform
open scoped Topology
noncomputable section

abbrev Address := Fin 8 × Fin 8
abbrev Table (I : Type) := ℕ → I → ℝ
variable {I : Type} [Fintype I]

def data (s : ℕ → I → S) (A : Run) : Table I :=
  fun n i => readout A (s n i) n

def fits (s : ℕ → I → S) (A : Run) (z : Table I) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |z n i-data s A n i| < ε

omit [Fintype I] in
theorem exactData (s : ℕ → I → S) (A : Run) : fits s A (data s A) := by
  intro ε p
  exact Eventually.of_forall (fun n i => by simpa using p)

theorem overlap (rh : RiemannHypothesis) (s : ℕ → I → S) :
    ∃ A : Run, (∀ n, 1/4 ≤ |gap A (twice A) n|) ∧ fits s (twice A) (data s A) := by
  let e := Fintype.equivFin I
  obtain ⟨A,h,w⟩ := NativeSlotBlind.blind rh (Fintype.card I) (fun n j => s n (e.symm j))
  refine ⟨A,h,fun ε p => ?_⟩
  apply eventually_all.mpr
  intro i
  simpa only [Real.dist_eq,sub_zero,Equiv.symm_apply_apply,data] using
    Metric.tendsto_nhds.mp (w (e i)) ε p

def robust (s : ℕ → I → S) (decideSame : Table I → Table I → Prop) :=
  ∀ (A B : Run) (u v : Table I), fits s A u → fits s B v →
    (decideSame u v ↔ Tendsto (gap A B) atTop (𝓝 0))

theorem impossible (rh : RiemannHypothesis) (s : ℕ → I → S)
    (decideSame : Table I → Table I → Prop) : ¬robust s decideSame := by
  intro r
  obtain ⟨A,h,v⟩ := overlap rh s
  have a := exactData s A
  have eq : decideSame (data s A) (data s A) := by
    apply (r A A _ _ a a).mpr
    apply tendsto_const_nhds.congr
    intro n
    simp [gap]
  have t := (r A (twice A) _ _ a v).mp eq
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp t (1/4) (by norm_num)).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (h n).not_gt hn

theorem gateLimit (rh : RiemannHypothesis) (s : ℕ → Address → S)
    (test : Table Address → Table Address → Prop) : ¬robust s test :=
  impossible rh s test

#print axioms gateLimit
#print axioms overlap
end
end NativeSlotGateMenu
