/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Redraw and replacement of the signal registers. -/

import D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall

open Finset
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.Replacement

private def weight (n : ℕ) (a b : Side) : ℂ :=
  ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ)

/-- Fixed realized word acts on the signal while leaving the reference untouched. -/
private def gateAction {R : Type*} (ab : Side × Side) (X : (Axis × R) → (Axis × R) → ℂ)
    (i j : Axis) (u v : R) : ℂ :=
  ∑ k : Axis, ∑ l : Axis,
    ((gateEntry ab i k * gateEntry ab j l : ℚ) : ℂ) * X (k,u) (l,v)

private theorem gateColumns_rat :
    ∀ (ab : Side × Side) (k l : Axis),
      ∑ i : Axis, gateEntry ab i k * gateEntry ab i l = if k = l then 1 else 0 := by
  decide +kernel

private theorem gateColumns (ab : Side × Side) (k l : Axis) :
    ∑ i : Axis, ((gateEntry ab i k * gateEntry ab i l : ℚ) : ℂ) = if k = l then 1 else 0 := by
  have h := gateColumns_rat ab k l
  by_cases hk : k = l
  · rw [ite_eq_left hk] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right hk] at h ⊢
    exact_mod_cast h

/-- Losing the first signal erases the effect of its fixed realized unitary. -/
private theorem gateAction_partialTrace {R : Type*} (ab : Side × Side)
    (X : (Axis × R) → (Axis × R) → ℂ) (u v : R) :
    ∑ i : Axis, gateAction ab X i i u v = ∑ k : Axis, X (k,u) (k,v) := by
  unfold gateAction
  calc
    _ = ∑ k : Axis, ∑ i : Axis, ∑ l : Axis,
        ((gateEntry ab i k * gateEntry ab i l : ℚ) : ℂ) * X (k,u) (l,v) := Finset.sum_comm
    _ = ∑ k : Axis, ∑ l : Axis, ∑ i : Axis,
        ((gateEntry ab i k * gateEntry ab i l : ℚ) : ℂ) * X (k,u) (l,v) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      simp only [← Finset.sum_mul, gateColumns, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        mem_univ, ite_true]

private theorem average_gateAction {R : Type*} (n : ℕ)
    (X : (Axis × R) → (Axis × R) → ℂ) (i j : Axis) (u v : R) :
    (∑ a : Side, ∑ b : Side, weight n a b * gateAction (a,b) X i j u v) =
      physicalChannelAtDepth n X i j u v := by
  unfold gateAction physicalChannelAtDepth
  let term (a b : Side) (k l : Axis) :=
    (weight n a b * ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) * X (k,u) (l,v)
  calc
    _ = ∑ a : Side, ∑ b : Side, ∑ k : Axis, ∑ l : Axis, term a b k l := by
      simp only [term, Finset.mul_sum, mul_assoc]
    _ = ∑ a : Side, ∑ k : Axis, ∑ l : Axis, ∑ b : Side, term a b k l := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k : Axis, ∑ a : Side, ∑ l : Axis, ∑ b : Side, term a b k l :=
      Finset.sum_comm
    _ = ∑ k : Axis, ∑ l : Axis, ∑ a : Side, ∑ b : Side, term a b k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by simp only [term, weight, Finset.sum_mul]

/-- Both signals after independent redraw are depolarized by two independent
endpoint averages. The reference retains the original two-signal partial trace. -/
theorem redraw_output {R : Type*} (n : ℕ)
    (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (i j k l : Axis) (u v : R) :
    physicalChannelAtDepth n
      (fun x y => physicalChannelAtDepth n X x.2.1 y.2.1 (x.1,x.2.2) (y.1,y.2.2)) k l (i,u) (j,v) =
      if i = j ∧ k = l then (∑ a : Axis, ∑ b : Axis, X (a,b,u) (a,b,v))/16 else 0 := by
  rw [physical_positive_depth_one_call]
  by_cases hk : k = l
  · rw [ite_eq_left hk]
    simp only [physical_positive_depth_one_call, hk, and_true]
    by_cases hi : i = j
    · simp only [hi, ite_true, div_eq_mul_inv, ← Finset.sum_mul]
      rw [show (∑ a : Axis, ∑ b : Axis, X (b,a,u) (b,a,v)) =
        ∑ a : Axis, ∑ b : Axis, X (a,b,u) (a,b,v) from Finset.sum_comm]
      ring
    · simp [hi]
  · simp [hk]

/-- After tracing out the first signal, the shared-word experiment has a
completely depolarized second signal, independently of the depth. -/
private theorem reuse_first_loss_marginal {R : Type*} (n : ℕ)
    (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (k l : Axis) (u v : R) :
    (∑ a : Side, ∑ b : Side, weight n a b *
      gateAction (a,b) (fun x y => ∑ i : Axis, gateAction (a,b) X i i x y) k l u v) =
      if k = l then (∑ j : Axis, ∑ i : Axis, X (i,j,u) (i,j,v))/4 else 0 := by
  simp only [gateAction_partialTrace]
  rw [average_gateAction, physical_positive_depth_one_call]


/-- The computational entries of the common two-signal output after both
signals depolarize. The remaining state is their joint reference marginal. -/
def commonOutput {R : Type*} (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (i j k l : Axis) (u v : R) : ℂ :=
  if i = j ∧ k = l then (∑ a : Axis, ∑ b : Axis, X (a,b,u) (a,b,v))/16 else 0

/-- Replacing the first signal by its maximally mixed state after shared
queries gives exactly the independently redrawn output at any depth. -/
theorem replace_first_eq_redraw {R : Type*} (n : ℕ)
    (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (i j k l : Axis) (u v : R) :
    (if i = j then
      (∑ a : Side, ∑ b : Side, weight n a b *
        gateAction (a,b) (fun x y => ∑ s : Axis, gateAction (a,b) X s s x y) k l u v)/4
      else 0) = commonOutput X i j k l u v := by
  rw [reuse_first_loss_marginal]
  unfold commonOutput
  by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi,hk]
  rw [show (∑ a : Axis, ∑ b : Axis, X (b,a,u) (b,a,v)) =
    ∑ a : Axis, ∑ b : Axis, X (a,b,u) (a,b,v) from Finset.sum_comm]
  ring

/-- Swapping the signals gives the same common channel when the second one is
replaced. -/
theorem common_output_swap {R : Type*}
    (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (i j k l : Axis) (u v : R) :
    commonOutput (fun x y => X (x.2.1,x.1,x.2.2) (y.2.1,y.1,y.2.2)) k l i j u v =
      commonOutput X i j k l u v := by
  unfold commonOutput
  by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi,hk]
  rw [show (∑ a : Axis, ∑ b : Axis, X (b,a,u) (b,a,v)) =
    ∑ a : Axis, ∑ b : Axis, X (a,b,u) (a,b,v) from Finset.sum_comm]

/-- The common output is fixed by discarding and replacing either signal.
Thus the double replacement branch also gives the same output. -/
theorem common_output_replace_again {R : Type*}
    (X : (Axis × (Axis × R)) → (Axis × (Axis × R)) → ℂ)
    (i j k l : Axis) (u v : R) :
    (if k = l then (∑ w : Axis, commonOutput X i j w w u v)/4 else 0) =
      commonOutput X i j k l u v := by
  unfold commonOutput
  by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi,hk]


end D5.S3.Quantum.AURICOmega.QuantumDepth.Replacement
