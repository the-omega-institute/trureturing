/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Five biplane classes suffice for the involution packing bound. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FourRowCount
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TenPointCover

/-! Conditional reduction from Research 23, comment 7800245763. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

def weight56 (x : ℕ) : ℕ := ((List.range 56).filter x.testBit).length

def validMasks (L : List ℕ) : Prop :=
  L.length = 56 ∧ (∀ x ∈ L, x < 2^56 ∧ weight56 x = 11) ∧
    L.Pairwise fun x y => weight56 (x &&& y) = 2

def examples : Fin 5 → List ℕ := ![supportA,supportB,supportC,supportD,supportE]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
-- Reduce all five row and pair tests in the kernel.
theorem examples_valid : ∀ i, validMasks (examples i) := by
  unfold validMasks
  decide +kernel

def MaskIso (L K : List ℕ) : Prop :=
  ∃ (σ : Equiv.Perm ℕ) (f : ℕ → ℕ), (∀ a i, (f a).testBit (σ i) = a.testBit i) ∧
    (L.map f).Perm K

theorem examples_separate (i j : Fin 5) (iso : MaskIso (examples i) (examples j)) : i = j := by
  let counts : Fin 5 → ℕ := ![630,278,174,342,234]
  have distinct : ∀ a b, counts a = counts b → a = b := by decide
  have values : ∀ k, fourCount (examples k) = counts k := by
    obtain ⟨ha,hb,hc,hd,he⟩ := four_values
    simp only [Fin.forall_fin_succ]
    exact ⟨ha,hb,hc,hd,he, fun i => Fin.elim0 i⟩
  obtain ⟨σ,f,h,perm⟩ := iso
  apply distinct
  rw [← values i, ← values j, ← four_columns σ f h (examples i)]
  exact four_perm perm

def Realizes {W : Type*} (M : List ℕ) (P : Finset W) (R : Finset (Finset W)) : Prop :=
  ∃ (r : Fin 56 → Finset W) (c : Fin 56 → W),
    Function.Injective r ∧ Function.Injective c ∧
    (∀ i, r i ∈ R) ∧ (∀ j, c j ∈ P) ∧
    ∀ i j : Fin 56, (M[i.val]?.getD 0).testBit (55 - j.val) = true ↔ c j ∈ r i

/-- Six presentations, the last given directly by its points and blocks. -/
def AtMostFive (W : Type*) [DecidableEq W] : Prop :=
  ∀ (M : Fin 5 → List ℕ), (∀ i, validMasks (M i)) →
    ∀ (P : Finset W) (R : Finset (Finset W)), P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    (∃ i j, i ≠ j ∧ MaskIso (M i) (M j)) ∨ ∃ i, Realizes (M i) P R

theorem five_cover {W : Type*} [DecidableEq W] (bound : AtMostFive W) : TenCover W := by
  intro P R np nr sub sz pair
  rcases bound examples examples_valid P R np nr sub sz pair with
    ⟨i,j,ne,iso⟩ | ⟨i,r,c,ir,ic,hr,hc,h⟩
  · exact (ne (examples_separate i j iso)).elim
  · refine transport_ten P R (examples i) ?_ r c ir ic hr hc (fun a b => (h a b).mp)
    have listed : ∀ k, examples k = supportA ∨ examples k = supportB ∨
        examples k = supportC ∨ examples k = supportD ∨ examples k = supportE := by
      decide +kernel
    exact listed i

theorem five_bound {V : Type*} [Fintype V] [DecidableEq V]
    (bound : AtMostFive (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : C.card ≤ 102 :=
  ten_cover_bound (five_cover bound) hv C hk hl f inv free act

end CPECCBridge.Biplane
