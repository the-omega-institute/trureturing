import NativeSlotNoisyTranscript
namespace NativeSlotAdaptive
open Real Filter Set NativeSlotNoisyTranscript NativeSlotIsolatedHit
open scoped Topology

inductive Action (S : Type) where
  | done (answer : Bool)
  | ask (f : ℝ → ℝ) (tol : ℝ) (next : ℝ → S)

variable {S : Type} (policy : S → Action S)

inductive Halt (y : ℝ) : S → Bool → Prop where
  | stop {s b} (d : policy s = .done b) : Halt y s b
  | step {s f tol next r b} (d : policy s = .ask f tol next)
      (ok : |r - f y| < tol) (rest : Halt y (next r) b) : Halt y s b

def Regular (x : ℝ) :=
  ∀ s f tol next, policy s = .ask f tol next → ContinuousAt f x

theorem replay {x : ℝ} (reg : Regular policy x) {s : S} {b : Bool}
    (run : Halt policy x s b) : ∀ᶠ y in 𝓝 x, Halt policy y s b := by
  induction run with
  | stop d => exact Eventually.of_forall (fun _ => .stop d)
  | @step s f tol next r b d ok _ ih =>
    have c : ContinuousAt (fun y => |r - f y|) x :=
      (continuousAt_const.sub (reg s f tol next d)).abs
    filter_upwards [c.eventually (gt_mem_nhds ok),ih] with y hy rest
    exact .step d hy rest

theorem soundCannotHalt (h : ℝ) (p : 0 < h) (q : h < log 2)
    (reg : Regular policy (log 2-h)) (s : S)
    (sound : ∀ y : ℝ, 0 < y → y ≤ log 2-h → ∀ b, Halt policy y s b →
      (Hit y h 1 ↔ b = true)) :
    ∀ b, ¬ Halt policy (log 2-h) s b := by
  intro b run
  obtain ⟨hit,miss⟩ := ambiguity (ι := Unit) h p q (fun _ _ => 0)
    (fun _ => continuousAt_const) (fun _ => 1) (fun _ => zero_lt_one)
  have yes := (sound _ (sub_pos.mpr q) le_rfl b run).mp hit
  have ev := (replay policy reg run).filter_mono
    (nhdsWithin_le_nhds (s := Iio (log 2-h)))
  have low : ∀ᶠ y in 𝓝[<] (log 2-h), y < log 2-h := self_mem_nhdsWithin
  obtain ⟨y,⟨pos,no,_⟩,r,l⟩ := (miss.and (ev.and low)).exists
  exact no ((sound y pos l.le b r).mpr yes)

#print axioms replay
#print axioms soundCannotHalt
end NativeSlotAdaptive
