/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Centered triple kernels, their pairings, and their two-copy contraction. -/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.LinearAlgebra
import Mathlib.Data.Rat.Cast.Defs

/-! Centered triple kernels, their pairings, and their two-copy contraction. -/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

abbrev TripleKernel (K X : Type*) := X → X → X → K

def DistinctTriple {X : Type*} (a b c : X) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a

def CyclicKernel {K X : Type*} (f : TripleKernel K X) : Prop :=
  ∀ a b c, f b c a = f a b c

def ZeroRightMean {K X : Type*} [AddCommMonoid K] [Fintype X]
    (f : TripleKernel K X) : Prop :=
  ∀ a b, (∑ c, f a b c) = 0

def SignedKernel {K X : Type*} [Ring K] (T : TripleKernel K X) : Prop :=
  (∀ a b c, ¬ DistinctTriple a b c → T a b c = 0) ∧
  (∀ a b c, DistinctTriple a b c → T a b c = 1 ∨ T a b c = -1)

/-- Cyclicity identifies the three positions of the exact two-equal pattern.
The two signed values are tested only on pairwise distinct triples. -/
def KernelClassValues {K X : Type*} [Ring K]
    (T f : TripleKernel K X) : Prop :=
  ∃ diagonal repeated positive negative : K,
    (∀ a, f a a a = diagonal) ∧
    (∀ a b, a ≠ b → f a a b = repeated) ∧
    (∀ a b c, DistinctTriple a b c → T a b c = 1 → f a b c = positive) ∧
    (∀ a b c, DistinctTriple a b c → T a b c = -1 → f a b c = negative)

section Equality
variable {X : Type*}

def eqIndicator (K : Type*) [Zero K] [One K] [DecidableEq X] (a b : X) : K :=
  if a = b then 1 else 0

/-- The centered equality kernel in the normalization used for the nilpotent block. -/
def equalityKernel (K : Type*) [Field K] [Fintype X] [DecidableEq X] (a b c : X) : K :=
  (Fintype.card X : K) * eqIndicator K a c * eqIndicator K b c -
    eqIndicator K a b - eqIndicator K b c - eqIndicator K c a + 2 / Fintype.card X

variable {K : Type*} [Field K] [DecidableEq X]

theorem eqIndicator_comm (a b : X) :
    eqIndicator K a b = eqIndicator K b a := by
  simp [eqIndicator, eq_comm]

variable [Fintype X]

theorem equalityKernel_cycle : CyclicKernel (equalityKernel K (X := X)) := by
  intro a b c
  have h : eqIndicator K b a * eqIndicator K c a =
      eqIndicator K a c * eqIndicator K b c := by
    by_cases hac : a = c
    · subst c
      simp [eqIndicator]
    · simp [eqIndicator, hac, Ne.symm hac]
  unfold equalityKernel
  rw [mul_assoc, mul_assoc, h]
  ring

theorem equalityKernel_swap (a b c : X) : equalityKernel K b a c = equalityKernel K a b c := by
  unfold equalityKernel
  rw [eqIndicator_comm b a, eqIndicator_comm c b, eqIndicator_comm c a]
  ring

theorem equalityKernel_distinct {a b c : X} (h : DistinctTriple a b c) :
    equalityKernel K a b c = 2 / Fintype.card X := by
  simp [equalityKernel, eqIndicator, h.1, h.2.1, h.2.2, Ne.symm h.2.2]

theorem equalityKernel_two_equal {a b : X} (h : a ≠ b) :
    equalityKernel K a a b = 2 / Fintype.card X - 1 := by
  simp [equalityKernel, eqIndicator, h, Ne.symm h]
  ring

theorem equalityKernel_diagonal (a : X) :
    equalityKernel K a a a = (Fintype.card X : K) - 3 + 2 / Fintype.card X := by
  simp [equalityKernel, eqIndicator]
  ring

theorem equalityKernel_rightMean (hn : (Fintype.card X : K) ≠ 0) :
    ZeroRightMean (equalityKernel K (X := X)) := by
  intro a b
  have h (x : X) : (∑ c : X, eqIndicator K x c) = 1 := by
    simp [eqIndicator, Finset.sum_ite_eq]
  have hab : (∑ c : X, eqIndicator K a c * eqIndicator K b c) = eqIndicator K a b := by
    simp [eqIndicator, Finset.sum_ite_eq]
  unfold equalityKernel
  simp only [mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hab,
    eqIndicator_comm (K := K) _ a, h, sum_const, card_univ, nsmul_eq_mul]
  have hconst : (Fintype.card X : K) * (2 / Fintype.card X) = 2 := by
    field_simp
  rw [hconst]
  ring

private theorem sum_repeats {a b : X} (hab : a ≠ b) (g : X → K) (x : K)
    (ha : g a = x) (hb : g b = x) (hc : ∀ c, c ≠ a → c ≠ b → g c = 0) :
    (∑ c, g c) = x + x := by
  calc
    _ = ∑ c : X, ((if c = a then x else 0) + (if c = b then x else 0)) := by
      apply sum_congr rfl
      intro c _
      by_cases hca : c = a
      · subst c
        simp [ha, hab]
      by_cases hcb : c = b
      · subst c
        simp [hb, hca]
      simp [hca, hcb, hc c hca hcb]
    _ = x + x := by simp [sum_add_distrib]

/-- For a cyclic kernel, zero right mean suffices. The only values needed
from the signing kernel are zero on repeats and ±1 on pairwise distinct triples. -/
theorem kernel_span {T f : TripleKernel K X}
    (hn : (Fintype.card X : K) ≠ 0) (h₂ : (2 : K) ≠ 0) (hs : SignedKernel T)
    (hTc : CyclicKernel T) (hTm : ZeroRightMean T)
    (hfc : CyclicKernel f) (hfm : ZeroRightMean f) (hclasses : KernelClassValues T f) :
    ∃ α β : K, ∀ a b c, f a b c = α * equalityKernel K a b c + β * T a b c := by
  obtain ⟨d, r, p, m, hd, hr, hp, hm⟩ := hclasses
  let α := ((p + m) / 2) / (2 / (Fintype.card X : K))
  let β := (p - m) / 2
  let g a b c := f a b c - (α * equalityKernel K a b c + β * T a b c)
  have hα : α * (2 / (Fintype.card X : K)) = (p + m) / 2 :=
    div_mul_cancel₀ _ (div_ne_zero h₂ hn)
  have hp' : α * (2 / (Fintype.card X : K)) + β = p := by
    rw [hα]
    dsimp [β]
    field_simp
    ring
  have hm' : α * (2 / (Fintype.card X : K)) - β = m := by
    rw [hα]
    dsimp [β]
    field_simp
    ring
  have hgc : CyclicKernel g := by
    intro a b c
    simp only [g, hfc a b c, hTc a b c, equalityKernel_cycle a b c]
  have hgm : ZeroRightMean g := by
    intro a b
    simp only [g, sum_sub_distrib, sum_add_distrib, ← mul_sum, hfm a b, hTm a b,
      equalityKernel_rightMean hn a b, mul_zero, add_zero, sub_zero]
  have hgdistinct (a b c : X) (h : DistinctTriple a b c) : g a b c = 0 := by
    dsimp only [g]
    rw [equalityKernel_distinct (K := K) h]
    rcases hs.2 a b c h with hpos | hneg
    · rw [hp a b c h hpos, hpos, mul_one, hp', sub_self]
    · rw [hm a b c h hneg, hneg, mul_neg_one, ← sub_eq_add_neg, hm', sub_self]
  let r' := r - α * (2 / (Fintype.card X : K) - 1)
  have hgrepeat (a b : X) (h : a ≠ b) : g a a b = r' := by
    have haz : T a a b = 0 := hs.1 a a b (fun hdist => hdist.1 rfl)
    simp [g, r', hr a b h, equalityKernel_two_equal h, haz]
  have hgrepeat_zero (a b : X) (h : a ≠ b) : g a a b = 0 := by
    have hsum := sum_repeats h (g a b) r'
      ((hgc a a b).trans (hgrepeat a b h))
      ((hgc a b b).symm.trans (hgrepeat b a h.symm))
      (fun c hca hcb => hgdistinct a b c ⟨h, hcb.symm, hca⟩)
    rw [hgm a b, ← two_mul] at hsum
    rw [hgrepeat a b h, (mul_eq_zero.mp hsum.symm).resolve_left h₂]
  have hgdiag (a : X) : g a a a = 0 := by
    calc
      g a a a = ∑ c : X, if c = a then g a a a else 0 := by simp
      _ = ∑ c : X, g a a c := by
        apply sum_congr rfl
        intro c _
        by_cases h : c = a
        · subst c
          simp
        · simp [h, hgrepeat_zero a c (Ne.symm h)]
      _ = 0 := hgm a a
  refine ⟨α, β, fun a b c => sub_eq_zero.mp ?_⟩
  change g a b c = 0
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      exact hgdiag a
    · exact hgrepeat_zero a c hac
  by_cases hbc : b = c
  · subst c
    exact (hgc a b b).symm.trans (hgrepeat_zero b a (Ne.symm hab))
  by_cases hca : c = a
  · subst c
    exact (hgc a a b).trans (hgrepeat_zero a b hab)
  exact hgdistinct a b c ⟨hab, hbc, hca⟩

end Equality
end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

section Pairing

variable {K X : Type*} [Field K] [Fintype X]

def triplePairing (f g : TripleKernel K X) : K :=
  ∑ c, ∑ a, ∑ b, f a b c * g a b c

theorem triplePairing_combo (h f g : TripleKernel K X) (α β : K) :
    triplePairing h (fun a b c => α * f a b c + β * g a b c) =
      α * triplePairing h f + β * triplePairing h g := by
  simp only [triplePairing, mul_add, sum_add_distrib, mul_left_comm _ α,
    mul_left_comm _ β, mul_sum]

theorem triplePairing_comm (f g : TripleKernel K X) :
    triplePairing f g = triplePairing g f := by
  simp only [triplePairing, mul_comm]

variable [DecidableEq X]

theorem triplePairing_equality_signed (T : TripleKernel K X) (h₂ : (2 : K) ≠ 0)
    (hswap : ∀ a b c, T b a c = -T a b c) :
    triplePairing (equalityKernel K) T = 0 := by
  have h : triplePairing (equalityKernel K) T = -triplePairing (equalityKernel K) T := by
    unfold triplePairing
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro c _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    rw [equalityKernel_swap b a c, hswap b a c, mul_neg]
  exact (mul_eq_zero.mp (show 2 * triplePairing (equalityKernel K) T = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h)).resolve_left h₂

theorem triplePairing_signed_self (T : TripleKernel K X) (hs : SignedKernel T) :
    triplePairing T T =
      (Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  let n : K := Fintype.card X
  have h (a b c : X) : T a b c * T a b c =
      if a = b then 0 else 1 - eqIndicator K a c - eqIndicator K b c := by
    by_cases hab : a = b
    · rw [hs.1 a b c (fun hd => hd.1 hab)]
      simp [hab]
    by_cases hac : a = c
    · rw [hs.1 a b c (fun hd => hd.2.2 hac.symm)]
      subst c
      simp [hab, eqIndicator, Ne.symm hab]
    by_cases hbc : b = c
    · rw [hs.1 a b c (fun hd => hd.2.1 hbc)]
      subst c
      simp [hab, eqIndicator]
    rcases hs.2 a b c ⟨hab, hbc, Ne.symm hac⟩ with hp | hm
    · simp [hp, hab, hac, hbc, eqIndicator]
    · simp [hm, hab, hac, hbc, eqIndicator]
  have hsum (a b : X) : (∑ c, T a b c * T a b c) =
      (1 - eqIndicator K a b) * (n - 2) := by
    simp_rw [h]
    by_cases hab : a = b
    · simp [hab, eqIndicator]
    · simp [hab, eqIndicator, n, sum_sub_distrib, Finset.sum_ite_eq]
      ring
  unfold triplePairing
  rw [sum_comm]
  simp_rw [sum_comm (f := fun c b => T _ b c * T _ b c), hsum]
  simp only [← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hind (a : X) : (∑ b : X, eqIndicator K a b) = 1 := by
    simp [eqIndicator, Finset.sum_ite_eq]
  simp only [hind]
  rw [sum_const, card_univ, nsmul_eq_mul]
  dsimp [n]
  ring

private theorem sum_indicator_mul (a : X) (f : X → K) :
    (∑ b : X, eqIndicator K b a * f b) = f a := by
  simp [eqIndicator, ite_mul]

theorem triplePairing_equality_left (f : TripleKernel K X)
    (h₁ : ∀ b c, ∑ a, f a b c = 0)
    (h₂ : ∀ a c, ∑ b, f a b c = 0)
    (h₃ : ZeroRightMean f) :
    triplePairing (equalityKernel K) f = (Fintype.card X : K) * ∑ c, f c c c := by
  let n : K := Fintype.card X
  have htop (a c : X) :
      (∑ b, n * eqIndicator K a c * eqIndicator K b c * f a b c) =
        n * (eqIndicator K a c * f a c c) := by
    simp only [mul_assoc, ← mul_sum, sum_indicator_mul]
  have hab (a c : X) : (∑ b, eqIndicator K a b * f a b c) = f a a c := by
    simp only [eqIndicator_comm a, sum_indicator_mul]
  have hbc (a c : X) : (∑ b, eqIndicator K b c * f a b c) = f a c c :=
    sum_indicator_mul c _
  have hca (a c : X) : (∑ b, eqIndicator K c a * f a b c) = 0 := by
    rw [← mul_sum, h₂, mul_zero]
  have hconst (a c : X) : (∑ b, (2 / n) * f a b c) = 0 := by
    rw [← mul_sum, h₂, mul_zero]
  have htrace₁ : (∑ c : X, ∑ a : X, f a a c) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun a _ => h₃ a a
  have htrace₂ : (∑ c : X, ∑ a : X, f a c c) = 0 := by simp [h₁]
  change (∑ c : X, ∑ a : X, ∑ b : X,
    (n * eqIndicator K a c * eqIndicator K b c - eqIndicator K a b -
      eqIndicator K b c - eqIndicator K c a + 2 / n) * f a b c) = _
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, htop, hab, hbc, hca,
    hconst, add_zero, sub_zero, ← mul_sum, sum_indicator_mul, htrace₁, htrace₂]
  rfl

theorem triplePairing_equality_self (hn : (Fintype.card X : K) ≠ 0) :
    triplePairing (equalityKernel K) (equalityKernel K (X := X)) =
      (Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  have hm := equalityKernel_rightMean (K := K) hn
  have h₁ (b c : X) : (∑ a, equalityKernel K a b c) = 0 := by
    calc
      _ = ∑ a, equalityKernel K b c a := sum_congr rfl fun a _ =>
        (equalityKernel_cycle (K := K) a b c).symm
      _ = 0 := hm b c
  have h₂ (a c : X) : (∑ b, equalityKernel K a b c) = 0 := by
    calc
      _ = ∑ b, equalityKernel K c a b := sum_congr rfl fun b _ =>
        equalityKernel_cycle (K := K) c a b
      _ = 0 := hm c a
  rw [triplePairing_equality_left _ h₁ h₂ hm]
  simp only [equalityKernel_diagonal, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

end Pairing

section Block

variable {K X : Type*} [Field K]

/-- Apply the source-row operator in the first two coordinates for each fixed third coordinate. -/
def actKernel (B : Module.End K ((X × X) → K)) (f : TripleKernel K X) :
    TripleKernel K X := fun a b c => B (fun p => f p.1 p.2 c) (a, b)

def sumCoordinates (K : Type*) [Field K] [Fintype X] : (X → K) →ₗ[K] K where
  toFun f := ∑ c, f c
  map_add' f g := sum_add_distrib
  map_smul' α f := by simp [mul_sum]

abbrev MeanZero (K : Type*) [Field K] [Fintype X] := (sumCoordinates (X := X) K).ker

variable [Fintype X]

/-- Contraction of a pair of kernels against two functions of zero mean. -/
def contractPair (U T : TripleKernel K X) :
    MeanZero (X := X) K × MeanZero (X := X) K →ₗ[K] ((X × X) → K) where
  toFun f p := ∑ c, (U p.1 p.2 c * (f.1 : X → K) c + T p.1 p.2 c * (f.2 : X → K) c)
  map_add' f g := by
    ext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, mul_add,
      Pi.add_apply, sum_add_distrib]
    ring
  map_smul' α f := by
    ext p
    change (∑ c, (U p.1 p.2 c * ((α • f.1 : MeanZero K) : X → K) c +
      T p.1 p.2 c * ((α • f.2 : MeanZero K) : X → K) c)) = _
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    ring

theorem actKernel_contractPair (B : Module.End K ((X × X) → K))
    (U T : TripleKernel K X) (x y : MeanZero (X := X) K) :
    B (contractPair U T (x, y)) = contractPair (actKernel B U) (actKernel B T) (x, y) := by
  have hex :
      contractPair U T (x, y) =
        ∑ c : X, ((x : X → K) c • (fun p : X × X => U p.1 p.2 c) +
          (y : X → K) c • (fun p : X × X => T p.1 p.2 c)) := by
    ext p
    simp [contractPair, Finset.sum_apply, mul_comm]
  rw [hex, map_sum]
  ext p
  simp [contractPair, actKernel, Finset.sum_apply, mul_comm]

variable [DecidableEq X]

/-- Four coefficients recover the two columns of the literal source-row block
once both images satisfy cyclicity, centering and class constancy. -/
theorem two_copy_block_of_coefficients
    (B : Module.End K ((X × X) → K)) (T : TripleKernel K X)
    (hn : (Fintype.card X : K) ≠ 0) (h₂ : (2 : K) ≠ 0)
    (hs : SignedKernel T) (htc : CyclicKernel T) (htm : ZeroRightMean T)
    (hswap : ∀ a b c, T b a c = -T a b c) (d ε : K)
    (hgram : (Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2) ≠ 0)
    (hcyc : CyclicKernel (actKernel B (equalityKernel K)) ∧ CyclicKernel (actKernel B T))
    (hmean : ZeroRightMean (actKernel B (equalityKernel K)) ∧ ZeroRightMean (actKernel B T))
    (hclass : KernelClassValues T (actKernel B (equalityKernel K)) ∧
      KernelClassValues T (actKernel B T))
    (hUU : triplePairing (equalityKernel K) (actKernel B (equalityKernel K)) =
      d * ((Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2)))
    (hUT : triplePairing (equalityKernel K) (actKernel B T) =
      d * ε * ((Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2)))
    (hTU : triplePairing T (actKernel B (equalityKernel K)) =
      -(d * ε) * ((Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2)))
    (hTT : triplePairing T (actKernel B T) =
      -d * ((Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2))) :
    ∀ x y, B (contractPair (equalityKernel K) T (x, y)) =
      contractPair (equalityKernel K) T (d • (x + ε • y), -(d • (ε • x + y))) := by
  let U := equalityKernel K (X := X)
  let N : K := (Fintype.card X : K) * (Fintype.card X - 1) * (Fintype.card X - 2)
  have horth : triplePairing U T = 0 := triplePairing_equality_signed T h₂ hswap
  have horth' : triplePairing T U = 0 := (triplePairing_comm T U).trans horth
  have hu : triplePairing U U = N := triplePairing_equality_self hn
  have ht : triplePairing T T = N := triplePairing_signed_self T hs
  have hrecover (f : TripleKernel K X) (hc : CyclicKernel f) (hm : ZeroRightMean f)
      (hcl : KernelClassValues T f) (a b : K)
      (ha : triplePairing U f = a * N) (hb : triplePairing T f = b * N) :
      ∀ i j k, f i j k = a * U i j k + b * T i j k := by
    obtain ⟨α, β, he⟩ := kernel_span hn h₂ hs htc htm hc hm hcl
    have he' : f = fun i j k => α * U i j k + β * T i j k := funext fun i =>
      funext fun j => funext fun k => he i j k
    rw [he', triplePairing_combo, hu, horth, mul_zero, add_zero] at ha
    rw [he', triplePairing_combo, horth', ht, mul_zero, zero_add] at hb
    rw [mul_right_cancel₀ hgram ha, mul_right_cancel₀ hgram hb] at he
    exact he
  have hU := hrecover _ hcyc.1 hmean.1 hclass.1 d (-(d * ε)) hUU hTU
  have hT := hrecover _ hcyc.2 hmean.2 hclass.2 (d * ε) (-d) hUT hTT
  change ∀ x y, B (contractPair U T (x, y)) =
    contractPair U T (d • (x + ε • y), -(d • (ε • x + y)))
  change ∀ i j k, actKernel B U i j k = _ at hU
  intro x y
  rw [actKernel_contractPair]
  ext p
  change (∑ c, (actKernel B U p.1 p.2 c * (x : X → K) c +
    actKernel B T p.1 p.2 c * (y : X → K) c)) = _
  unfold contractPair
  apply sum_congr rfl
  intro c _
  simp only [hU, hT, Submodule.coe_smul, Submodule.coe_add, Submodule.coe_neg,
    Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

end Block
end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

section Contraction

variable {K X : Type*} [Field K] [Fintype X]

theorem meanZero_sum (f : MeanZero (X := X) K) : ∑ c, (f : X → K) c = 0 :=
  f.property

theorem finrank_meanZero [Nonempty X] :
    Module.finrank K (MeanZero (X := X) K) = Fintype.card X - 1 := by
  classical
  let f := sumCoordinates (X := X) K
  have hf : Function.Surjective f := by
    intro x
    let a : X := Classical.arbitrary X
    exact ⟨fun c => if c = a then x else 0, by simp [f, sumCoordinates]⟩
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self, Module.finrank_pi] at hd
  simpa [f, MeanZero] using (show Module.finrank K f.ker = Fintype.card X - 1 by omega)

theorem actKernel_rightMean (B : Module.End K ((X × X) → K))
    {f : TripleKernel K X} (hf : ZeroRightMean f) : ZeroRightMean (actKernel B f) := by
  intro a b
  have h : (∑ c : X, fun p : X × X => f p.1 p.2 c) = 0 := by
    ext p
    simpa only [Finset.sum_apply, Pi.zero_apply] using hf p.1 p.2
  have hb := congrFun (congrArg B h) (a, b)
  simpa only [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply, actKernel] using hb

variable [DecidableEq X]

theorem equalityKernel_contract_diagonal (x : MeanZero (X := X) K) (a : X) :
    (∑ c, equalityKernel K a a c * (x : X → K) c) =
      ((Fintype.card X : K) - 2) * (x : X → K) a := by
  have he (c : X) : equalityKernel K a a c =
      ((Fintype.card X : K) - 2) * eqIndicator K c a + (2 / Fintype.card X - 1) := by
    by_cases h : c = a
    · subst c
      rw [equalityKernel_diagonal]
      simp [eqIndicator]
      ring
    · rw [equalityKernel_two_equal (Ne.symm h)]
      simp [eqIndicator, h]
  simp_rw [he, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, meanZero_sum x, mul_zero,
    add_zero]
  congr 1
  simp [eqIndicator, ite_mul]

/-- A diagonal evaluation recovers the equality copy. The second copy is recovered
by any injectivity proof for contraction by the signing kernel. -/
theorem contractPair_injective_of_signed_contraction (T : TripleKernel K X)
    (hcard : (Fintype.card X : K) - 2 ≠ 0)
    (hdiag : ∀ a c, T a a c = 0)
    (hT : ∀ y : MeanZero (X := X) K, (∀ a b, ∑ c, T a b c * (y : X → K) c = 0) → y = 0) :
    Function.Injective (contractPair (equalityKernel K) T) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  have h (a b : X) :
      (∑ c, (equalityKernel K a b c * (x : X → K) c + T a b c * (y : X → K) c)) = 0 :=
    congrFun (LinearMap.mem_ker.mp hxy) (a, b)
  have hx : x = 0 := by
    apply Subtype.ext
    funext a
    have ha := h a a
    simp only [hdiag, zero_mul, add_zero, equalityKernel_contract_diagonal] at ha
    exact (mul_eq_zero.mp ha).resolve_left hcard
  have hy : y = 0 := hT y fun a b => by
    simpa only [hx, Submodule.coe_zero, Pi.zero_apply, mul_zero, zero_add] using h a b
  simp [hx, hy]

end Contraction

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
