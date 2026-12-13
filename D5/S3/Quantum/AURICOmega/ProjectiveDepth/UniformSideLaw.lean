/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw
   generality: S
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform positive-depth Hurwitz gate side law and its three axis residues. -/

import D5.S3.Quantum.AURICOmega.HurwitzChiralParity
import D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Omega original.

Each native step applies one of eight unit quaternion rotors. Projective composition
uses the twelve Hurwitz classes. The action on unsigned coordinate axes gives three
residues, and uniform positive-depth words are uniform within each residue.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.HurwitzChiralParity (doubledRotor)
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (axisI axisJ axisK twoSided)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

/-- The native spinor at the lexicographically ordered trigram label. -/
def trigram (j : Fin 8) : ℍ[ℚ] :=
  let z := doubledRotor (j.val / 4 != 0) (j.val / 2 % 2 != 0) (j.val % 2 != 0)
  ⟨(z.re : ℚ)/2, (z.imI : ℚ)/2, (z.imJ : ℚ)/2, (z.imK : ℚ)/2⟩

/-- The four axis classes and the eight trigram classes. -/
def projectiveHurwitz (j : Fin 4 ⊕ Fin 8) : ℍ[ℚ] :=
  match j with
  | .inl a => (![1,axisI,axisJ,axisK] : Fin 4 → ℍ[ℚ]) a
  | .inr b => trigram b

private instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr,hi,hj,hk⟩ => Quaternion.ext a b hr hi hj hk, fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

/-- Equality of the projective classes of unit rational quaternions. -/
def sameProjectiveClass (a b : ℍ[ℚ]) : Bool := decide (a = b ∨ a = -b)

abbrev Side := Fin 4 ⊕ Fin 8

def isAxisClass : Side → Bool
  | .inl _ => true
  | .inr _ => false

/-- The residue in the three-cycle action on the unsigned coordinate axes. -/
def rotationResidue (s : Side) : ZMod 3 :=
  let p := projectiveHurwitz s
  let a := twoSided p p axisI
  if sameProjectiveClass a axisI then 0
  else if sameProjectiveClass a axisJ then 1 else 2

/-- The 12 representatives are closed under multiplication up to sign, with a unique class. -/
theorem all_products_unique : ∀ p : Side × Side,
    ∃! j : Side, sameProjectiveClass (projectiveHurwitz p.2 * projectiveHurwitz p.1)
      (projectiveHurwitz j) := by
  have h : ∀ p : Side × Side, (univ.filter (fun j : Side =>
      sameProjectiveClass (projectiveHurwitz p.2 * projectiveHurwitz p.1) (projectiveHurwitz j))).card = 1 := by
    decide +kernel
  intro p
  simpa only [mem_filter, Finset.mem_univ, true_and] using card_eq_one_iff_existsUnique.mp (h p)

/-- Composition adds the two residues modulo three. -/
theorem residue_add : ∀ (p : Side × Side) (j : Side),
    sameProjectiveClass (projectiveHurwitz p.2 * projectiveHurwitz p.1) (projectiveHurwitz j) →
      rotationResidue j = rotationResidue p.2 + rotationResidue p.1 := by
  decide +kernel

/-- Exactly four projective side classes have each residue. -/
theorem residue_population : ∀ d : ZMod 3,
    (univ.filter (fun s : Side => rotationResidue s = d)).card = 4 := by
  decide +kernel

/-- A uniform native step has four of each nonzero residue. -/
theorem native_residue_population : ∀ d : ZMod 3,
    (univ.filter (fun s : Fin 8 => rotationResidue (.inr s) = d)).card = if d = 0 then 0 else 4 := by
  decide +kernel

/-- For a given native step and output, the input class solving the multiplication
has the residue of the output minus that of the step. -/
theorem predecessor_population : ∀ (p : Fin 8 × Side) (d : ZMod 3),
    (univ.filter (fun s : Side => rotationResidue s = d ∧
      sameProjectiveClass (trigram p.1 * projectiveHurwitz s) (projectiveHurwitz p.2))).card =
    if d = rotationResidue p.2 - rotationResidue (.inr p.1) then 1 else 0 := by
  decide +kernel

/-- One uniform native letter is supported on the eight trigram classes. -/
def oneStepSideLaw : Side → ℝ
  | .inl _ => 0
  | .inr _ => 1/8

/-- The two independent gate sides use the same one-side law. -/
def independentLaw (side : Side → ℝ) (pair : Side × Side) : ℝ := side pair.1 * side pair.2

/-- Push a side law through one independent uniform native step on the left. -/
def sideAdvance (p : Side → ℝ) (j : Side) : ℝ :=
  ∑ a : Fin 8, ∑ s : Side,
    if sameProjectiveClass (trigram a * projectiveHurwitz s) (projectiveHurwitz j)
    then p s / 8 else 0

private def residueAdvance (f : ZMod 3 → ℝ) (j : ZMod 3) : ℝ :=
  (f (j-1) + f (j-2)) / 2

private theorem predecessor_residue {a : Fin 8} {s j : Side}
    (hs : sameProjectiveClass (trigram a * projectiveHurwitz s) (projectiveHurwitz j)) :
    rotationResidue s = rotationResidue j - rotationResidue (.inr a) := by
  have he := residue_add (s, .inr a) j hs
  exact (eq_sub_iff_add_eq).mpr (by simpa [add_comm] using he.symm)

/-- A law constant on each residue stays constant there after a uniform native step. -/
theorem sideAdvance_of_residue_law (f : ZMod 3 → ℝ) (j : Side) :
    sideAdvance (f ∘ rotationResidue) j = residueAdvance f (rotationResidue j) := by
  classical
  let d := rotationResidue j
  let r (a : Fin 8) := rotationResidue (.inr a)
  have hpoint (a : Fin 8) : (∑ s : Side,
      if sameProjectiveClass (trigram a * projectiveHurwitz s) (projectiveHurwitz j)
        then (f (rotationResidue s) / 8) else 0) = f (d-r a) / 8 := by
    let P (s : Side) := sameProjectiveClass (trigram a * projectiveHurwitz s) (projectiveHurwitz j) = true
    rw [← Finset.sum_filter]
    have hfilter : (univ.filter P) = univ.filter (fun s : Side => rotationResidue s = d-r a ∧ P s) := by
      ext s
      simp only [mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hs => ⟨predecessor_residue hs,hs⟩, And.right⟩
    have hc : (univ.filter P).card = 1 := by
      rw [hfilter]
      simpa only [d,r,P,ite_true] using predecessor_population (a,j) (d-r a)
    calc
      _ = ∑ _s ∈ univ.filter P, f (d-r a) / 8 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [predecessor_residue (mem_filter.mp hs).2]
      _ = _ := by simp [hc]
  unfold sideAdvance
  simp only [Function.comp_apply, hpoint]
  rw [← Finset.sum_fiberwise (univ : Finset (Fin 8)) r]
  have hcounts (x : ZMod 3) : (∑ a ∈ univ.filter (fun i => r i = x), f (d-r a) / 8) =
      if x = 0 then 0 else f (d-x) / 2 := by
    calc
      _ = ∑ _a ∈ univ.filter (fun i => r i = x), f (d-x) / 8 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2]
      _ = _ := by
        rw [Finset.sum_const, show (univ.filter (fun i : Fin 8 => r i = x)).card =
          if x = 0 then 0 else 4 from native_residue_population x]
        split_ifs <;> simp [nsmul_eq_mul] <;> ring
  simp only [hcounts, residueAdvance]
  have hZ : (univ : Finset (ZMod 3)) = {0,1,2} := by decide +kernel
  rw [hZ]
  norm_num [Finset.sum_insert, show (1 : ZMod 3) ≠ 2 by decide,
    show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 0 by decide, d]
  ring

/-- The total probability of residue zero after d independent uniform native steps. -/
def zeroResidueMass : ℕ → ℝ
  | 0 => 1
  | n+1 => (1-zeroResidueMass n)/2

theorem zeroResidueMass_formula (n : ℕ) :
    zeroResidueMass n = (1+2*(-(1/2 : ℝ))^n)/3 := by
  induction n with
  | zero => norm_num [zeroResidueMass]
  | succ n h => rw [zeroResidueMass,h,pow_succ]; ring


def residueWeight (p : ℝ) (x : ZMod 3) : ℝ :=
  if x = 0 then p / 4 else (1-p) / 8

private theorem residueAdvance_weight (p : ℝ) (x : ZMod 3) :
    residueAdvance (residueWeight p) x = residueWeight ((1-p)/2) x := by
  have ht : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
  rcases ht x with h | h | h <;> rw [h] <;> norm_num [residueAdvance, residueWeight,
    show (0-1 : ZMod 3) ≠ 0 by decide, show (0-2 : ZMod 3) ≠ 0 by decide,
    show (1-2 : ZMod 3) ≠ 0 by decide, show (2-1 : ZMod 3) ≠ 0 by decide,
    show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide] <;> ring

private theorem residue_zero_iff_axis : ∀ s : Side,
    rotationResidue s = 0 ↔ isAxisClass s = true := by
  decide +kernel

/-- Depth n+1 uses one initial uniform native letter and n independent subsequent letters. -/
def sideLawAfterMore : ℕ → Side → ℝ
  | 0 => oneStepSideLaw
  | n+1 => sideAdvance (sideLawAfterMore n)

/-- At every positive depth, each of the three residue classes is internally uniform. -/
theorem sideLawAfterMore_formula (n : ℕ) (s : Side) :
    sideLawAfterMore n s = residueWeight (zeroResidueMass (n+1)) (rotationResidue s) := by
  induction n generalizing s with
  | zero =>
    have ht := residue_zero_iff_axis s
    cases s with
    | inl a =>
      rw [ht.mpr rfl]
      norm_num [sideLawAfterMore,oneStepSideLaw,residueWeight,zeroResidueMass]
    | inr a =>
      have hne : rotationResidue (.inr a) ≠ 0 := fun h => by cases ht.mp h
      norm_num [sideLawAfterMore,oneStepSideLaw,residueWeight,zeroResidueMass,hne]
  | succ n hn =>
    rw [sideLawAfterMore, show sideLawAfterMore n = residueWeight (zeroResidueMass (n+1)) ∘ rotationResidue
      from funext hn, sideAdvance_of_residue_law, residueAdvance_weight]
    rfl


theorem zeroResidueMass_unitInterval (n : ℕ) : 0 ≤ zeroResidueMass n ∧ zeroResidueMass n ≤ 1 := by
  induction n with
  | zero => norm_num [zeroResidueMass]
  | succ n hn => rw [zeroResidueMass]; constructor <;> linarith [hn.1,hn.2]

theorem zeroResidueMass_succ_bounds (n : ℕ) : zeroResidueMass (n+1) ≤ 1/2 := by
  rw [zeroResidueMass]
  linarith [(zeroResidueMass_unitInterval n).1]

theorem sideLawAfterMore_by_axis (n : ℕ) (s : Side) :
    sideLawAfterMore n s =
      if isAxisClass s then zeroResidueMass (n+1) / 4 else (1-zeroResidueMass (n+1))/8 := by
  rw [sideLawAfterMore_formula]
  simp only [residueWeight, residue_zero_iff_axis]

theorem sideLawAfterMore_mass (n : ℕ) : ∑ s : Side, sideLawAfterMore n s = 1 := by
  simp only [sideLawAfterMore_by_axis,Fintype.sum_sum_type,isAxisClass,ite_true,Bool.false_eq_true,ite_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
