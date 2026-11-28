module

import OmegaMath.Combinatorics.Graph.SeymourSharpness.Functional
import OmegaMath.Combinatorics.Graph.SeymourSharpness.Circulant
import D5.S3.Combinatorics.Graph.SeymourSharpness.Family

/-! Exact event and inhabited infinite-index checks. -/

open Omega.Combinatorics.Graph.SeymourSharpness

universe u v

inductive EventWalk {V : Type*} (R : V → V → Prop) : V → ℕ → V → Prop
  | zero (x : V) : EventWalk R x 0 x
  | step {x y z : V} {k : ℕ} :
      EventWalk R y k z → R x y → EventWalk R x (k + 1) z

private theorem event_walk {V : Type*} {R : V → V → Prop} {k : ℕ} {x y : V}
    (h : Walk R k x y) : EventWalk R x k y := by
  induction h with
  | nil x => exact EventWalk.zero x
  | cons hxy hyz ih => exact EventWalk.step ih hxy

example {I : Type u} {C : I → Type v} [∀ i, Finite (C i)]
    (σ : I → I) (A : (i : I) → C i → C i → Prop)
    (hfixed : ∀ i, σ i ≠ i) (hdigon : ∀ i, σ (σ i) ≠ i)
    (hinh : ∀ i, Nonempty (C i))
    (hA : ∀ i, ∀ ⦃a b⦄, A i a b → ¬ A i b a)
    (hbalance : ∀ i a, Nat.card {b // A i a b} =
      Nat.card {b // b ≠ a ∧ ¬ A i a b ∧ ∃ c, A i a c ∧ A i c b})
    (i : I) (a : C i) :
    let R : (Σ i, C i) → (Σ i, C i) → Prop := fun x y =>
      y.1 = σ x.1 ∨ ∃ h : y.1 = x.1, A x.1 x.2 (h ▸ y.2)
    (∀ w, Nat.card {y // R ⟨i,a⟩ y} ≤ Nat.card {y // R w y}) →
      ∃ k w, k ≤ Nat.card {y // R ⟨i,a⟩ y} / 3 - Nat.card {b // A i a b} ∧
        EventWalk R ⟨i,a⟩ k w ∧
        Nat.card {y // R w y} ≤
          Nat.card {z // z ≠ w ∧ ¬ R w z ∧ ∃ y, R w y ∧ R y z} := by
  dsimp only
  intro hmin
  obtain ⟨k,w,hk,hw,hg⟩ :=
    functional_minimum_root_bound σ A hdigon hinh hA hbalance i a hmin
  exact ⟨k,w,hk,event_walk hw,hg⟩

private def advancing (n : ℕ) : ℕ := if n = 0 then 3 else n + 2

private theorem advancing_gt (n : ℕ) : n < advancing n := by
  unfold advancing
  split_ifs <;> omega

example : ¬ Function.Injective advancing ∧ ¬ Function.Surjective advancing ∧
    (∀ n, advancing n ≠ n) ∧ (∀ n, advancing (advancing n) ≠ n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have := h (show advancing 0 = advancing 1 from by decide)
    omega
  · intro h
    obtain ⟨n,hn⟩ := h 0
    have := advancing_gt n
    omega
  · intro n
    exact (advancing_gt n).ne'
  · intro n
    have h := advancing_gt n
    have h' := advancing_gt (advancing n)
    omega

private def infiniteComposition : (Σ _ : ℕ, ZMod 3) → (Σ _ : ℕ, ZMod 3) → Prop :=
  composition (fun i j => j = advancing i) (fun _ => circulant 3)

example : Nonempty (Σ _ : ℕ, ZMod 3) := ⟨⟨0,0⟩⟩

example : Infinite (Σ _ : ℕ, ZMod 3) :=
  Infinite.of_injective (fun n : ℕ => (⟨n,0⟩ : Σ _ : ℕ, ZMod 3))
    (fun _ _ h => congrArg Sigma.fst h)

private theorem infinite_degrees (x : Σ _ : ℕ, ZMod 3) :
    outDegree infiniteComposition x = 4 ∧ secondDegree infiniteComposition x = 4 := by
  rcases x with ⟨i,a⟩
  have h₂ (n : ℕ) : advancing (advancing n) ≠ n := by
    have := advancing_gt n
    have := advancing_gt (advancing n)
    omega
  have hd := functional_degrees (C := fun _ : ℕ => ZMod 3) advancing
    (fun _ => circulant 3) h₂ (fun _ => inferInstance) i a
  have hc := circulant_degrees 3 a
  simpa [infiniteComposition, hc.1, hc.2, Nat.card_zmod, half] using hd

example (i : ℕ) (a : ZMod 3) :
    (∀ (_j : ℕ), ∀ ⦃b c : ZMod 3⦄, circulant 3 b c → ¬ circulant 3 c b) ∧
    (∀ (_j : ℕ) (b : ZMod 3), outDegree (circulant 3) b = secondDegree (circulant 3) b) ∧
    outDegree (circulant 3) a = 1 ∧
    (∀ w, outDegree infiniteComposition ⟨i,a⟩ ≤ outDegree infiniteComposition w) ∧
    ∃ k w, k ≤ outDegree infiniteComposition ⟨i,a⟩ / 3 - outDegree (circulant 3) a ∧
      Walk infiniteComposition k ⟨i,a⟩ w ∧ Good infiniteComposition w := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j b c hbc hcb
    exact circulant_asymm 3 hbc hcb
  · intro j b
    exact (circulant_degrees 3 b).1.trans (circulant_degrees 3 b).2.symm
  · simpa [half] using (circulant_degrees 3 a).1
  · intro w
    rw [(infinite_degrees _).1, (infinite_degrees _).1]
  · have h₂ (n : ℕ) : advancing (advancing n) ≠ n := by
      have := advancing_gt n
      have := advancing_gt (advancing n)
      omega
    exact functional_minimum_root_bound advancing (fun _ => circulant 3) h₂
      (fun _ => inferInstance) (fun _ => circulant_asymm 3)
      (fun _ b => (circulant_degrees 3 b).1.trans (circulant_degrees 3 b).2.symm)
      i a (fun w => by
        change outDegree infiniteComposition ⟨i,a⟩ ≤ outDegree infiniteComposition w
        rw [(infinite_degrees _).1, (infinite_degrees _).1])

example (i : ℕ) (a : ZMod 3) :
    Good infiniteComposition ⟨i,a⟩ ∧ Walk infiniteComposition 0 ⟨i,a⟩ ⟨i,a⟩ ∧
      0 = outDegree infiniteComposition ⟨i,a⟩ / 3 - outDegree (circulant 3) a := by
  have hc : outDegree (circulant 3) a = 1 := by
    simpa [half] using (circulant_degrees 3 a).1
  refine ⟨?_, Walk.nil _, ?_⟩
  · unfold Good
    rw [(infinite_degrees _).1, (infinite_degrees _).2]
  · rw [(infinite_degrees _).1, hc]

#print axioms functional_minimum_root_bound
#print axioms functional_walk_lift
#print axioms D5.S3.Combinatorics.Graph.SeymourSharpness.family_sharpness
#print axioms D5.S3.Combinatorics.Graph.SeymourSharpness.exists_sharpness
#check @functional_minimum_root_bound

