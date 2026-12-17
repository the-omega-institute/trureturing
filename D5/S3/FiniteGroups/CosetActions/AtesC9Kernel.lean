/- GID: D5/S3/FiniteGroups/CosetActions/AtesC9Kernel
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/AtesC9Kernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eighteen nonpreserving cyclic-nine families and the kernels of their original cube presentations. -/

import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Ateş, Problem 7.1(b) for C₉, H = 3C₉, and n = 3

The mixed relators are equation (2) of arXiv:2612.18299v1. The outputs
use equation (9) with right coset representatives 0, 1, 2. The additional
relators are the cubes of all three states, as in the definition of M₃.
-/

namespace D5.S3.FiniteGroups.CosetActions.AtesC9Kernel

/-- Reduction modulo three. Its zero fiber is the subgroup H. -/
def red : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

private def rep (i : ZMod 3) : ZMod 9 := i.val

private theorem red_rep (i : ZMod 3) : red (rep i) = i := by
  revert i
  letI : DecidableEq (ZMod 3) := ZMod.decidableEq 3
  decide

private theorem red_eq_zero_iff (g : ZMod 9) :
    red g = 0 ↔ g = 0 ∨ g = 3 ∨ g = 6 := by
  revert g
  letI : DecidableEq (ZMod 9) := ZMod.decidableEq 9
  decide

private theorem red_three : red (3 : ZMod 9) = 0 := by decide

private def transversal (u v : Fin 3) (i : ZMod 3) : ZMod 9 :=
  if i = 0 then 0 else if i = 1 then 2 + 3 * (u.val : ZMod 9)
  else 1 + 3 * (v.val : ZMod 9)

private theorem red_transversal (u v : Fin 3) (i : ZMod 3) :
    red (transversal u v i) = -i := by
  fin_cases i
  · change red (0 : ZMod 9) = -(0 : ZMod 3)
    decide
  · change red (2 + 3 * (u.val : ZMod 9)) = -(1 : ZMod 3)
    fin_cases u <;> decide
  · change red (1 + 3 * (v.val : ZMod 9)) = -(2 : ZMod 3)
    fin_cases v <;> decide

private def signed (invert : Bool) (x : ZMod 9) : ZMod 9 :=
  if invert then -x else x

private theorem signed_add (invert : Bool) (x y : ZMod 9) :
    signed invert (x + y) = signed invert x + signed invert y := by
  cases invert
  · rfl
  · change -(x + y) = -x + -y
    abel

private theorem signed_injective (invert : Bool) : Function.Injective (signed invert) := by
  cases invert
  · exact fun _ _ h => h
  · intro x y h
    change -x = -y at h
    simpa only [neg_neg] using congrArg (fun t : ZMod 9 => -t) h

private theorem red_signed_zero (invert : Bool) {x : ZMod 9} (h : red x = 0) :
    red (signed invert x) = 0 := by
  cases invert <;> simp [signed, h]

/-- The sign controls the restriction to H. The other parameters select
the values 2 + 3u and 1 + 3v on the two nonzero coset representatives. -/
def kappa (invert : Bool) (u v : Fin 3) (g : ZMod 9) : ZMod 9 :=
  transversal u v (red g) + signed invert (g - rep (red g))

private theorem kappa_rep (invert : Bool) (u v : Fin 3) (i : ZMod 3) :
    kappa invert u v (rep i) = transversal u v i := by
  cases invert <;> simp [kappa, red_rep, signed]

private theorem kappa_on_H (invert : Bool) (u v : Fin 3) {h : ZMod 9} (hh : red h = 0) :
    kappa invert u v h = signed invert h := by
  have hrep : rep 0 = 0 := rfl
  simp [kappa, hh, transversal, hrep]

private theorem red_kappa (invert : Bool) (u v : Fin 3) (g : ZMod 9) :
    red (kappa invert u v g) = -red g := by
  have hh : red (g - rep (red g)) = 0 := by simp [red_rep]
  rw [kappa, map_add, red_transversal, red_signed_zero invert hh, add_zero]

private theorem kappa_bijective (invert : Bool) (u v : Fin 3) :
    Function.Bijective (kappa invert u v) := by
  have hinj : Function.Injective (kappa invert u v) := by
    intro x y hxy
    have hr := congrArg (fun g => red g) hxy
    rw [red_kappa, red_kappa] at hr
    have hs : red x = red y := by
      simpa only [neg_neg] using congrArg (fun i : ZMod 3 => -i) hr
    unfold kappa at hxy
    rw [hs] at hxy
    have hd := signed_injective invert (add_left_cancel hxy)
    simpa only [sub_add_cancel] using congrArg (fun t : ZMod 9 => t + rep (red y)) hd
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

private theorem kappa_covariant (invert : Bool) (u v : Fin 3)
    (h : ZMod 9) (hh : red h = 0) (g : ZMod 9) :
    kappa invert u v (h + g) = kappa invert u v h + kappa invert u v g := by
  have hr : red (h + g) = red g := by rw [map_add, hh, zero_add]
  rw [kappa_on_H invert u v hh]
  unfold kappa
  rw [hr, show h + g - rep (red g) = h + (g - rep (red g)) by abel, signed_add]
  abel

/-- The output at the right coset represented by `i`, as in equation (9). -/
def output (invert : Bool) (u v : Fin 3) (i : ZMod 3) (g : ZMod 9) : ZMod 9 :=
  kappa invert u v (rep i + g) - kappa invert u v (rep i)

private theorem output_admissible (invert : Bool) (u v : Fin 3) :
    (∀ i, Function.Bijective (output invert u v i)) ∧
      ∀ i g t, output invert u v i (g + t) =
        output invert u v i g + output invert u v (i + red g) t := by
  constructor
  · intro i
    let k := kappa invert u v
    have hk := kappa_bijective invert u v
    have hinj : Function.Injective (output invert u v i) := by
      intro a b hab
      change k (rep i + a) - k (rep i) = k (rep i + b) - k (rep i) at hab
      have h := congrArg (fun x : ZMod 9 => x + k (rep i)) hab
      exact add_left_cancel (hk.1 (by simpa only [sub_add_cancel] using h))
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  · intro i g t
    let j := i + red g
    let h := rep i + g - rep j
    have hj : red (rep i + g) = j := by simp [j, red_rep]
    have hh : red h = 0 := by simp [h, hj, red_rep]
    have hsplit : rep i + g = h + rep j := (sub_add_cancel _ _).symm
    let k := kappa invert u v
    have hg : k (rep i + g) = k h + k (rep j) := by
      rw [hsplit]
      exact kappa_covariant invert u v h hh (rep j)
    have ht : k (rep i + (g + t)) = k h + k (rep j + t) := by
      rw [← add_assoc, hsplit, add_assoc]
      exact kappa_covariant invert u v h hh (rep j + t)
    change k (rep i + (g + t)) - k (rep i) =
      (k (rep i + g) - k (rep i)) + (k (rep j + t) - k (rep j))
    rw [ht, hg]
    abel

private theorem red_output (invert : Bool) (u v : Fin 3) (i : ZMod 3) (g : ZMod 9) :
    red (output invert u v i g) = -red g := by
  unfold output
  rw [map_sub, red_kappa, red_kappa, map_add, red_rep]
  abel

private theorem output_moves_coset (invert : Bool) (u v : Fin 3) :
    ∃ g, red (output invert u v 0 g) ≠ red g := by
  refine ⟨1, ?_⟩
  rw [red_output]
  decide

open Function in
private theorem output_cube_ne_id (invert : Bool) (u v : Fin 3) (i : ZMod 3) :
    (output invert u v i)^[3] ≠ id := by
  intro h
  have h₁ : output invert u v i (output invert u v i (output invert u v i 1)) = 1 :=
    congrFun h 1
  have hr := congrArg (fun g => red g) h₁
  rw [red_output, red_output, red_output, neg_neg] at hr
  exact (by decide : -red (1 : ZMod 9) ≠ red 1) hr

/-- The conditions on the base output in equation (9), with the
non-coset-preservation branch of Problem 7.1(b). -/
private def Nonpreserving (κ : ZMod 9 → ZMod 9) : Prop :=
  Function.Bijective κ ∧
    (∀ h, red h = 0 → ∀ g, κ (h + g) = κ h + κ g) ∧
    ∃ g, red (κ g) ≠ red g

private theorem neg_of_nonpreserving_permutation (σ : ZMod 3 → ZMod 3)
    (hinj : Function.Injective σ) (h0 : σ 0 = 0) (hm : ∃ i, σ i ≠ i) :
    ∀ i, σ i = -i := by
  have h1 : σ 1 ≠ 0 := fun h => (by decide : (1 : ZMod 3) ≠ 0) (hinj (h.trans h0.symm))
  have h2 : σ 2 ≠ 0 := fun h => (by decide : (2 : ZMod 3) ≠ 0) (hinj (h.trans h0.symm))
  have h12 : σ 1 ≠ σ 2 := fun h => (by decide : (1 : ZMod 3) ≠ 2) (hinj h)
  have hmove : σ 1 ≠ 1 ∨ σ 2 ≠ 2 := by
    obtain ⟨i, hi⟩ := hm
    fin_cases i
    · exact (hi h0).elim
    · exact Or.inl hi
    · exact Or.inr hi
  have hswap : σ 1 = 2 ∧ σ 2 = 1 :=
    (by decide : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a ≠ 1 ∨ b ≠ 2) → a = 2 ∧ b = 1) _ _ h1 h2 h12 hmove
  intro i
  fin_cases i
  · exact h0
  · exact hswap.1
  · exact hswap.2

/-- Inversion on H and the choices of the images of the representatives 1 and 2. -/
abbrev Parameters := Bool × Fin 3 × Fin 3

private def parameterValues (p : Parameters) : ZMod 9 × ZMod 9 × ZMod 9 :=
  let k := kappa p.1 p.2.1 p.2.2
  (k 3, k 1, k 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem parameterValues_injective : Function.Injective parameterValues := by
  change ∀ p q : Parameters, parameterValues p = parameterValues q → p = q
  decide

/-- All and only the eighteen parameter choices yield the nonpreserving
base outputs of equation (9). Their associated outputs have nonidentity
cubes by `output_cube_ne_id`. -/
private theorem family_classification (κ : ZMod 9 → ZMod 9) :
    Nonpreserving κ ↔ ∃! p : Parameters, κ = kappa p.1 p.2.1 p.2.2 := by
  constructor
  · rintro ⟨hbij, hcov, hmove⟩
    have hk0 : κ 0 = 0 := by
      have h : κ 0 + 0 = κ 0 + κ 0 := by
        simpa only [zero_add, add_zero] using hcov 0 (map_zero red) 0
      exact (add_left_cancel h).symm
    have hk6 : κ 6 = κ 3 + κ 3 := hcov 3 red_three 3
    have hsum : (0 : ZMod 9) = κ 3 + (κ 3 + κ 3) := by
      have h : κ 0 = κ 3 + κ 6 := hcov 3 red_three 6
      rw [hk0, hk6] at h
      exact h
    have hnz : κ 3 ≠ 0 := fun h =>
      (by decide : (3 : ZMod 9) ≠ 0) (hbij.1 (h.trans hk0.symm))
    have hs : κ 3 = 3 ∨ κ 3 = 6 :=
      (by decide : ∀ a : ZMod 9, a ≠ 0 → 0 = a + (a + a) → a = 3 ∨ a = 6) _ hnz hsum
    have hsign : ∃ invert : Bool, ∀ h : ZMod 9, red h = 0 → κ h = signed invert h := by
      rcases hs with h3 | h3
      · refine ⟨false, ?_⟩
        intro h hh
        rcases (red_eq_zero_iff h).mp hh with rfl | rfl | rfl
        · exact hk0
        · exact h3
        · exact hk6.trans (congrArg (fun x : ZMod 9 => x + x) h3)
      · refine ⟨true, ?_⟩
        intro h hh
        rcases (red_eq_zero_iff h).mp hh with rfl | rfl | rfl
        · exact hk0
        · exact h3
        · exact hk6.trans (congrArg (fun x : ZMod 9 => x + x) h3)
    obtain ⟨invert, hinvert⟩ := hsign
    have hzero (g : ZMod 9) : red (g - rep (red g)) = 0 := by simp [red_rep]
    have hformula (g : ZMod 9) :
        κ g = κ (rep (red g)) + signed invert (g - rep (red g)) := by
      calc
        κ g = κ ((g - rep (red g)) + rep (red g)) :=
          congrArg κ (sub_add_cancel _ _).symm
        _ = κ (g - rep (red g)) + κ (rep (red g)) := hcov _ (hzero g) _
        _ = _ := by rw [hinvert _ (hzero g), add_comm]
    have hred (g : ZMod 9) : red (κ g) = red (κ (rep (red g))) := by
      rw [hformula g, map_add, red_signed_zero invert (hzero g), add_zero]
    let σ (i : ZMod 3) := red (κ (rep i))
    have hsurj : Function.Surjective σ := by
      intro i
      obtain ⟨g, hg⟩ := hbij.2 (rep i)
      refine ⟨red g, ?_⟩
      change red (κ (rep (red g))) = i
      rw [← hred g, hg, red_rep]
    have hσ0 : σ 0 = 0 := by
      change red (κ 0) = 0
      rw [hk0, map_zero]
    have hσmove : ∃ i, σ i ≠ i := by
      obtain ⟨g, hg⟩ := hmove
      refine ⟨red g, ?_⟩
      change red (κ (rep (red g))) ≠ red g
      rwa [← hred g]
    have hσ := neg_of_nonpreserving_permutation σ
      (Finite.injective_iff_surjective.mpr hsurj) hσ0 hσmove
    obtain ⟨u, hu⟩ :=
      (by decide : ∀ a : ZMod 9, red a = 2 →
        ∃ u : Fin 3, a = 2 + 3 * (u.val : ZMod 9)) _ (hσ 1)
    obtain ⟨v, hv⟩ :=
      (by decide : ∀ a : ZMod 9, red a = 1 →
        ∃ v : Fin 3, a = 1 + 3 * (v.val : ZMod 9)) _ (hσ 2)
    have hrep (i : ZMod 3) : κ (rep i) = transversal u v i := by
      fin_cases i
      · exact hk0
      · exact hu
      · exact hv
    have hκ : κ = kappa invert u v := by
      funext g
      rw [hformula g, hrep] <;> rfl
    refine ⟨(invert, u, v), hκ, ?_⟩
    intro q hq
    apply parameterValues_injective
    have he : kappa q.1 q.2.1 q.2.2 = kappa invert u v := hq.symm.trans hκ
    unfold parameterValues
    rw [he]
  · rintro ⟨⟨invert, u, v⟩, rfl, _⟩
    refine ⟨kappa_bijective invert u v, kappa_covariant invert u v, 1, ?_⟩
    rw [red_kappa]
    decide

/-- Every admissible nonpreserving output family in equation (1) is
recovered from its base output and has a unique parameter triple. -/
private theorem output_family_classification (θ : ZMod 3 → ZMod 9 → ZMod 9)
    (hbij : ∀ i, Function.Bijective (θ i))
    (hcocycle : ∀ i g t, θ i (g + t) = θ i g + θ (i + red g) t)
    (hmove : ∃ g, red (θ 0 g) ≠ red g) :
    ∃! p : Parameters, θ = output p.1 p.2.1 p.2.2 := by
  have hcov : ∀ h, red h = 0 → ∀ g, θ 0 (h + g) = θ 0 h + θ 0 g := by
    intro h hh g
    simpa only [hh, zero_add] using hcocycle 0 h g
  obtain ⟨⟨invert, u, v⟩, hk, hunique⟩ :=
    (family_classification (θ 0)).mp ⟨hbij 0, hcov, hmove⟩
  have hθ : θ = output invert u v := by
    funext i g
    have h := hcocycle 0 (rep i) g
    rw [red_rep, zero_add] at h
    unfold output
    rw [← hk, h]
    abel
  refine ⟨(invert, u, v), hθ, ?_⟩
  intro p hp
  apply hunique
  funext g
  have h : θ 0 g = output p.1 p.2.1 p.2.2 0 g := congrFun (congrFun hp 0) g
  have hk0 : kappa p.1 p.2.1 p.2.2 0 = 0 := by
    rw [kappa_on_H p.1 p.2.1 p.2.2 (map_zero red)] <;> simp [signed]
  change θ 0 g = kappa p.1 p.2.1 p.2.2 (0 + g) - kappa p.1 p.2.1 p.2.2 0 at h
  simpa only [zero_add, hk0, sub_zero] using h

open Function in
/-- The two branch conditions of Problem 7.1(b), together with admissibility,
pick out exactly the eighteen families for this group, subgroup, and exponent. -/
theorem problem71b_family_iff (θ : ZMod 3 → ZMod 9 → ZMod 9) :
    ((∀ i, Function.Bijective (θ i)) ∧
      (∀ i g t, θ i (g + t) = θ i g + θ (i + red g) t) ∧
      (∃ g, red (θ 0 g) ≠ red g) ∧
      (∃ i, (θ i)^[3] ≠ id)) ↔
      ∃! p : Parameters, θ = output p.1 p.2.1 p.2.2 := by
  constructor
  · rintro ⟨hbij, hcocycle, hmove, _⟩
    exact output_family_classification θ hbij hcocycle hmove
  · rintro ⟨⟨invert, u, v⟩, rfl, _⟩
    obtain ⟨hbij, hcocycle⟩ := output_admissible invert u v
    exact ⟨hbij, hcocycle, output_moves_coset invert u v, ⟨0, output_cube_ne_id invert u v 0⟩⟩

abbrev Generator := Sum (ZMod 9) (ZMod 3)

private abbrev A (g : ZMod 9) : FreeGroup Generator := FreeGroup.of (.inl g)
private abbrev X (i : ZMod 3) : FreeGroup Generator := FreeGroup.of (.inr i)

/-- The full group table of C₉, the mixed relations, and the three state cubes. -/
inductive Relator (invert : Bool) (u v : Fin 3) : FreeGroup Generator → Prop
  | zero : Relator invert u v (A 0)
  | add (g h : ZMod 9) : Relator invert u v ((A g * A h) * (A (g + h))⁻¹)
  | cross (i : ZMod 3) (g : ZMod 9) :
      Relator invert u v ((X i * A g) * (A (output invert u v i g) * X (i + red g))⁻¹)
  | cube (i : ZMod 3) : Relator invert u v (X i ^ 3)

def relators (invert : Bool) (u v : Fin 3) : Set (FreeGroup Generator) :=
  {r | Relator invert u v r}

/-- The universal group defined by these relators for the specified family. -/
abbrev M₃ (invert : Bool) (u v : Fin 3) := PresentedGroup (relators invert u v)

/-- The group-table generators define the natural map from C₉ into M₃. -/
def iota (invert : Bool) (u v : Fin 3) : Multiplicative (ZMod 9) →* M₃ invert u v where
  toFun g := PresentedGroup.of (.inl g.toAdd)
  map_one' := PresentedGroup.one_of_mem (rels := relators invert u v) Relator.zero
  map_mul' g h := by
    have hr := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators invert u v)
      (Relator.add g.toAdd h.toAdd)
    change (PresentedGroup.of (.inl (g.toAdd + h.toAdd)) : M₃ invert u v) = _
    simpa only [PresentedGroup.of, map_mul] using hr.symm

private abbrev state {invert : Bool} {u v : Fin 3} (i : ZMod 3) : M₃ invert u v :=
  PresentedGroup.of (.inr i)

private theorem cross_eq (invert : Bool) (u v : Fin 3) (i : ZMod 3) (g : ZMod 9) :
    state i * iota invert u v (Multiplicative.ofAdd g) =
      iota invert u v (Multiplicative.ofAdd (output invert u v i g)) * state (i + red g) := by
  have hr := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators invert u v)
    (Relator.cross i g)
  change PresentedGroup.mk (relators invert u v) (X i) *
      PresentedGroup.mk (relators invert u v) (A g) =
    PresentedGroup.mk (relators invert u v) (A (output invert u v i g)) *
      PresentedGroup.mk (relators invert u v) (X (i + red g))
  simpa only [map_mul] using hr

private theorem state_cube (invert : Bool) (u v : Fin 3) (i : ZMod 3) :
    (state i : M₃ invert u v) ^ 3 = 1 := by
  have hr := PresentedGroup.one_of_mem (rels := relators invert u v) (Relator.cube i)
  simpa only [state, PresentedGroup.of, map_pow] using hr

private def liftPresentation {T : Type*} [Group T] {invert : Bool} {u v : Fin 3}
    (f : Generator → T)
    (hzero : f (.inl 0) = 1)
    (hadd : ∀ g h, f (.inl g) * f (.inl h) = f (.inl (g + h)))
    (hcross : ∀ i g, f (.inr i) * f (.inl g) =
      f (.inl (output invert u v i g)) * f (.inr (i + red g)))
    (hcube : ∀ i, f (.inr i) ^ 3 = 1) : M₃ invert u v →* T :=
  PresentedGroup.toGroup (f := f) (by
    intro r hr
    change Relator invert u v r at hr
    cases hr with
    | zero => simpa only [A, FreeGroup.lift_apply_of] using hzero
    | add g h => simp only [A, map_mul, map_inv, FreeGroup.lift_apply_of, hadd, mul_inv_cancel]
    | cross i g =>
        simp only [A, X, map_mul, map_inv, FreeGroup.lift_apply_of, hcross, mul_inv_cancel]
    | cube i => simp only [X, map_pow, FreeGroup.lift_apply_of, hcube])

private def quotientGenerator : Generator → Multiplicative (ZMod 3)
  | .inl g => Multiplicative.ofAdd (red g)
  | .inr i => Multiplicative.ofAdd (-i)

private def quotientWitness (invert : Bool) (u v : Fin 3) :
    M₃ invert u v →* Multiplicative (ZMod 3) := by
  refine liftPresentation quotientGenerator ?_ ?_ ?_ ?_
  · exact map_zero red
  · intro g h
    exact (map_add red g h).symm
  · intro i g
    change -i + red g = red (output invert u v i g) + -(i + red g)
    rw [red_output]
    generalize red g = t
    fin_cases i <;> fin_cases t <;> decide
  · intro i
    change (Multiplicative.ofAdd (-i)) ^ 3 = 1
    fin_cases i <;> decide

private theorem quotientWitness_iota (invert : Bool) (u v : Fin 3)
    (g : Multiplicative (ZMod 9)) :
    quotientWitness invert u v (iota invert u v g) = Multiplicative.ofAdd (red g.toAdd) := by
  change quotientWitness invert u v (PresentedGroup.of (.inl g.toAdd)) = _
  unfold quotientWitness liftPresentation
  simp only [PresentedGroup.toGroup.of, quotientGenerator]

private theorem inversion_three (u v : Fin 3) :
    iota true u v (Multiplicative.ofAdd (3 : ZMod 9)) = 1 := by
  let y : M₃ true u v := state 0
  let z := iota true u v (Multiplicative.ofAdd (3 : ZMod 9))
  have hy : y ^ 3 = 1 := state_cube true u v 0
  have hz : z ^ 3 = 1 := by
    change (iota true u v (Multiplicative.ofAdd (3 : ZMod 9))) ^ 3 = 1
    rw [← map_pow, show (Multiplicative.ofAdd (3 : ZMod 9)) ^ 3 = 1 by decide, map_one]
  have hout : output true u v 0 3 = -3 := by
    have hk0 : kappa true u v 0 = 0 := kappa_on_H true u v (map_zero red)
    change kappa true u v 3 - kappa true u v 0 = -3
    rw [hk0, sub_zero]
    exact kappa_on_H true u v red_three
  have hcross := cross_eq true u v 0 3
  rw [hout, red_three, add_zero] at hcross
  change y * z = iota true u v ((Multiplicative.ofAdd (3 : ZMod 9))⁻¹) * y at hcross
  rw [map_inv] at hcross
  change y * z = z⁻¹ * y at hcross
  have hc : MulAut.conj y z = z⁻¹ := by
    rw [MulAut.conj_apply, hcross, mul_assoc, mul_inv_cancel, mul_one]
  have hc₂ : MulAut.conj y (MulAut.conj y z) = z := by
    rw [hc, map_inv, hc, inv_inv]
  have hc₃ : MulAut.conj y (MulAut.conj y (MulAut.conj y z)) = z := by
    calc
      _ = (MulAut.conj y ^ (3 : ℕ)) z := by
        simp only [pow_succ, pow_zero, MulAut.mul_apply, MulAut.one_apply]
      _ = z := by rw [← map_pow, hy, map_one, MulAut.one_apply]
  have hinv : z⁻¹ = z := by rwa [hc₂, hc] at hc₃
  have hsq : z * z = 1 := by
    calc
      z * z = z * z⁻¹ := congrArg (fun x => z * x) hinv.symm
      _ = 1 := mul_inv_cancel z
  calc
    z = z ^ 3 := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two, hsq, one_mul]
    _ = 1 := hz

private theorem inversion_kills_H (u v : Fin 3) (g : ZMod 9) (hg : red g = 0) :
    iota true u v (Multiplicative.ofAdd g) = 1 := by
  rcases (red_eq_zero_iff g).mp hg with rfl | rfl | rfl
  · exact map_one _
  · exact inversion_three u v
  · rw [show Multiplicative.ofAdd (6 : ZMod 9) =
        (Multiplicative.ofAdd (3 : ZMod 9)) ^ 2 by decide,
      map_pow, inversion_three, one_pow]

section MatrixWitness

private abbrev SL := Matrix.SpecialLinearGroup (Fin 3) (ZMod 19)

private def D : SL := by
  refine ⟨!![4, 0, 0; 0, 4, 0; 0, 0, 6], ?_⟩
  rw [Matrix.det_fin_three]
  decide

private def P : SL := by
  refine ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], ?_⟩
  rw [Matrix.det_fin_three]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem D_pow_nine : D ^ 9 = 1 := by decide

private def powerOfD : Multiplicative (ZMod 9) →* SL where
  toFun g := D ^ g.toAdd.val
  map_one' := pow_zero _
  map_mul' g h := by
    change D ^ (g.toAdd + h.toAdd).val = D ^ g.toAdd.val * D ^ h.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ D_pow_nine).symm

private abbrev d (g : ZMod 9) : SL := powerOfD (Multiplicative.ofAdd g)

private theorem d_add (g h : ZMod 9) : d (g + h) = d g * d h :=
  map_mul powerOfD (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem d_eq_one_iff (g : ZMod 9) : d g = 1 ↔ g = 0 := by
  change D ^ g.val = 1 ↔ g = 0
  revert g
  letI : DecidableEq (ZMod 9) := ZMod.decidableEq 9
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem d_mul_P_cube (g : ZMod 9) : (d g * P) ^ 3 = 1 := by
  change (D ^ g.val * P) ^ 3 = 1
  fin_cases g <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem P_commutes_with_H (g : ZMod 9) (hg : red g = 0) :
    P * d g = d g * P := by
  rcases (red_eq_zero_iff g).mp hg with rfl | rfl | rfl <;> decide

private def matrixGenerator (u v : Fin 3) : Generator → SL
  | .inl g => d g
  | .inr i => d (-transversal u v i) * P * d (rep i)

private theorem matrix_cross (u v : Fin 3) (i : ZMod 3) (g : ZMod 9) :
    matrixGenerator u v (.inr i) * matrixGenerator u v (.inl g) =
      matrixGenerator u v (.inl (output false u v i g)) *
        matrixGenerator u v (.inr (i + red g)) := by
  let j := i + red g
  let h := rep i + g - rep j
  let ki := transversal u v i
  let kj := transversal u v j
  have hj : red (rep i + g) = j := by simp [j, red_rep]
  have hh : red h = 0 := by simp [h, hj, red_rep]
  have hsplit : h + rep j = rep i + g := sub_add_cancel _ _
  have hk : kappa false u v (rep i + g) = kj + h := by
    unfold kappa
    rw [hj] <;> rfl
  have hout : -ki + h = output false u v i g + -kj := by
    unfold output
    rw [hk, kappa_rep]
    change -ki + h = kj + h - ki + -kj
    abel
  change (d (-ki) * P * d (rep i)) * d g =
    d (output false u v i g) * (d (-kj) * P * d (rep j))
  calc
    _ = d (-ki) * P * d (rep i + g) := by rw [d_add, mul_assoc]
    _ = d (-ki) * P * d h * d (rep j) := by
      rw [← hsplit, d_add h (rep j)]
      simp only [mul_assoc]
    _ = (d (-ki) * d h) * P * d (rep j) := by
      rw [mul_assoc (d (-ki)) P (d h), P_commutes_with_H h hh,
        ← mul_assoc (d (-ki)) (d h) P]
    _ = _ := by
      rw [← d_add (-ki) h, hout, d_add]
      simp only [mul_assoc]

private theorem matrix_cube (u v : Fin 3) (i : ZMod 3) : matrixGenerator u v (.inr i) ^ 3 = 1 := by
  have hc : MulAut.conj (d (rep i)) (matrixGenerator u v (.inr i)) =
      d (rep i - transversal u v i) * P := by
    rw [sub_eq_add_neg, d_add]
    simp only [MulAut.conj_apply, matrixGenerator, mul_assoc, mul_inv_cancel, mul_one]
  apply (MulAut.conj (d (rep i))).injective
  rw [map_pow, hc, map_one]
  exact d_mul_P_cube _

private def matrixWitness (u v : Fin 3) : M₃ false u v →* SL :=
  liftPresentation (matrixGenerator u v) (map_one powerOfD)
    (fun g h => (d_add g h).symm) (matrix_cross u v) (matrix_cube u v)

private theorem matrixWitness_iota (u v : Fin 3) (g : Multiplicative (ZMod 9)) :
    matrixWitness u v (iota false u v g) = d g.toAdd := by
  change matrixWitness u v (PresentedGroup.of (.inl g.toAdd)) = _
  unfold matrixWitness liftPresentation
  simp only [PresentedGroup.toGroup.of, matrixGenerator]

/-- For the original relative presentation with the state cubes imposed,
the natural map has kernel H in the inversion case and zero in the
identity case. -/
theorem ates71b_c9 (invert : Bool) (u v : Fin 3) (g : Multiplicative (ZMod 9)) :
    iota invert u v g = 1 ↔ if invert then red g.toAdd = 0 else g.toAdd = 0 := by
  cases invert
  · change iota false u v g = 1 ↔ g.toAdd = 0
    constructor
    · intro h
      have hm := congrArg (matrixWitness u v) h
      rw [matrixWitness_iota, map_one] at hm
      exact (d_eq_one_iff _).mp hm
    · intro h
      have hg : g = 1 := Multiplicative.toAdd.injective h
      rw [hg, map_one]
  · change iota true u v g = 1 ↔ red g.toAdd = 0
    constructor
    · intro h
      have hq := congrArg (quotientWitness true u v) h
      rw [quotientWitness_iota, map_one] at hq
      exact congrArg Multiplicative.toAdd hq
    · exact inversion_kills_H u v g.toAdd

end MatrixWitness

end D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
