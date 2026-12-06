/- GID: D5/S3/Combinatorics/Compositions/PrellbergFourPartClassifier
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergFourPartClassifier
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: Four-point chains for the noncoprime four-part Gaussian quotient. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier

/-- Integer cut coordinates, with the lattice inequalities imposed separately. -/
structure Cut where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def Lattice (L : ℤ) (p : Cut) : Prop :=
  0 ≤ p.x ∧ p.x ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ L

def Residual (L : ℤ) (p : Cut) : Prop :=
  Lattice L p ∧ ¬ (p.y = p.z ∧ 2 * p.y ≤ L) ∧
    ¬ (p.x = p.y ∧ 2 * p.x ≤ L) ∧
    ¬ (p.z = L ∧ 2 * p.x ≤ L ∧ 1 ≤ p.y - p.x ∧ p.y - p.x ≤ 4)

private instance (L : ℤ) (p : Cut) : Decidable (Residual L p) := by
  unfold Residual Lattice
  infer_instance

private def translate (o p : Cut) : Cut := ⟨o.x + p.x, o.y + p.y, o.z + p.z⟩
private def relative (o p : Cut) : Cut := ⟨p.x - o.x, p.y - o.y, p.z - o.z⟩

private theorem translate_relative (o p : Cut) : translate o (relative o p) = p := by
  cases o
  cases p
  simp [translate, relative]

private theorem relative_translate (o p : Cut) : relative o (translate o p) = p := by
  cases o
  cases p
  simp [translate, relative]

def Step (p q : Cut) : Prop :=
  (q.x = p.x + 1 ∧ q.y = p.y ∧ q.z = p.z) ∨
  (q.x = p.x ∧ q.y = p.y + 1 ∧ q.z = p.z) ∨
  (q.x = p.x ∧ q.y = p.y ∧ q.z = p.z + 1)

private instance (p q : Cut) : Decidable (Step p q) := by
  unfold Step
  infer_instance

private theorem step_translate (o : Cut) {p q : Cut} (h : Step p q) :
    Step (translate o p) (translate o q) := by
  unfold Step translate at *
  dsimp at *
  omega

private abbrev Path := Fin 4 → Cut

private inductive Kind where
  | base
  | lower (B c : ℤ)
  | lowerTop
  | upper (B : ℤ)
  | later (c : ℤ)
  | straightY
  | straightZ
  deriving DecidableEq

private def Allowed : Kind → Prop
  | .base | .lowerTop | .straightY | .straightZ => True
  | .lower B c => (B = 6 ∨ B = 8) ∧ 2 ≤ c ∧ c ≤ B ∧ c % 2 = 0
  | .upper B => B = 2 ∨ B = 4
  | .later c => c = 0 ∨ c = 2 ∨ c = 4

private def Domain (k : Kind) (p : Cut) : Prop :=
  match k with
  | .base => Residual 8 p
  | .lower B c => 1 ≤ p.x ∧ p.x ≤ 2 ∧ p.x < p.y ∧ p.y ≤ p.z ∧ p.z ≤ B ∧
      ¬ (p.y = p.z ∧ p.y ≤ c)
  | .lowerTop => 1 ≤ p.x ∧ p.x ≤ 2 ∧ p.x < p.y ∧ p.y ≤ p.z ∧ p.z ≤ 8 ∧
      ¬ (p.y = p.z ∧ p.y ≤ 2) ∧ ¬ (p.z = 8 ∧ p.y - p.x ≤ 4)
  | .upper B => 1 ≤ p.x ∧ p.x ≤ 2 ∧ p.x ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ B
  | .later c => 1 ≤ p.x ∧ p.x ≤ 2 ∧ 1 ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ 4 ∧
      ¬ (p.y = p.z ∧ p.y ≤ c)
  | .straightY => p.x = 0 ∧ p.z = 0 ∧ 0 ≤ p.y ∧ p.y ≤ 3
  | .straightZ => p.x = 0 ∧ p.y = 0 ∧ 0 ≤ p.z ∧ p.z ≤ 3

private instance (k : Kind) (p : Cut) : Decidable (Domain k p) := by
  cases k <;> unfold Domain <;> infer_instance

-- Each row is an ordered saturated path in the indicated local domain.
private def templates : Kind → List Path
  | .base => [
      ![⟨0, 1, 2⟩, ⟨0, 1, 3⟩, ⟨0, 2, 3⟩, ⟨1, 2, 3⟩],
      ![⟨0, 1, 4⟩, ⟨0, 1, 5⟩, ⟨0, 1, 6⟩, ⟨0, 1, 7⟩],
      ![⟨0, 2, 4⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨0, 2, 5⟩, ⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩],
      ![⟨0, 2, 6⟩, ⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩],
      ![⟨0, 2, 7⟩, ⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩],
      ![⟨0, 3, 4⟩, ⟨0, 3, 5⟩, ⟨0, 3, 6⟩, ⟨0, 3, 7⟩],
      ![⟨0, 4, 5⟩, ⟨1, 4, 5⟩, ⟨2, 4, 5⟩, ⟨3, 4, 5⟩],
      ![⟨0, 4, 6⟩, ⟨1, 4, 6⟩, ⟨2, 4, 6⟩, ⟨3, 4, 6⟩],
      ![⟨0, 4, 7⟩, ⟨1, 4, 7⟩, ⟨2, 4, 7⟩, ⟨3, 4, 7⟩],
      ![⟨0, 5, 5⟩, ⟨0, 5, 6⟩, ⟨0, 5, 7⟩, ⟨0, 5, 8⟩],
      ![⟨0, 6, 6⟩, ⟨0, 6, 7⟩, ⟨0, 7, 7⟩, ⟨0, 7, 8⟩],
      ![⟨0, 6, 8⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨2, 7, 8⟩],
      ![⟨0, 8, 8⟩, ⟨1, 8, 8⟩, ⟨2, 8, 8⟩, ⟨3, 8, 8⟩],
      ![⟨1, 5, 5⟩, ⟨1, 5, 6⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩],
      ![⟨1, 6, 6⟩, ⟨1, 6, 7⟩, ⟨1, 7, 7⟩, ⟨2, 7, 7⟩],
      ![⟨2, 5, 5⟩, ⟨3, 5, 5⟩, ⟨4, 5, 5⟩, ⟨5, 5, 5⟩],
      ![⟨2, 5, 6⟩, ⟨3, 5, 6⟩, ⟨4, 5, 6⟩, ⟨5, 5, 6⟩],
      ![⟨2, 6, 6⟩, ⟨2, 6, 7⟩, ⟨3, 6, 7⟩, ⟨3, 7, 7⟩],
      ![⟨3, 5, 7⟩, ⟨4, 5, 7⟩, ⟨5, 5, 7⟩, ⟨5, 5, 8⟩],
      ![⟨3, 6, 6⟩, ⟨4, 6, 6⟩, ⟨5, 6, 6⟩, ⟨6, 6, 6⟩],
      ![⟨4, 6, 7⟩, ⟨4, 7, 7⟩, ⟨5, 7, 7⟩, ⟨5, 7, 8⟩],
      ![⟨5, 6, 7⟩, ⟨6, 6, 7⟩, ⟨6, 7, 7⟩, ⟨7, 7, 7⟩],
      ![⟨5, 6, 8⟩, ⟨6, 6, 8⟩, ⟨6, 7, 8⟩, ⟨7, 7, 8⟩],
      ![⟨5, 8, 8⟩, ⟨6, 8, 8⟩, ⟨7, 8, 8⟩, ⟨8, 8, 8⟩]
    ]
  | .lower 6 2 => [
      ![⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨2, 3, 3⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 4, 5⟩, ⟨1, 5, 5⟩, ⟨2, 5, 5⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨2, 6, 6⟩]
    ]
  | .lower 6 4 => [
      ![⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 4, 5⟩, ⟨1, 5, 5⟩, ⟨2, 5, 5⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨2, 6, 6⟩]
    ]
  | .lower 6 6 => [
      ![⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 4, 5⟩, ⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨2, 5, 6⟩]
    ]
  | .lower 8 2 => [
      ![⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨2, 3, 3⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩, ⟨2, 4, 7⟩],
      ![⟨1, 2, 8⟩, ⟨1, 3, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩],
      ![⟨1, 4, 5⟩, ⟨1, 5, 5⟩, ⟨2, 5, 5⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨2, 6, 6⟩],
      ![⟨1, 4, 7⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩, ⟨2, 6, 7⟩],
      ![⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 5, 8⟩, ⟨2, 6, 8⟩],
      ![⟨1, 6, 7⟩, ⟨1, 7, 7⟩, ⟨2, 7, 7⟩, ⟨2, 7, 8⟩],
      ![⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 8, 8⟩]
    ]
  | .lower 8 4 => [
      ![⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩, ⟨2, 4, 7⟩],
      ![⟨1, 2, 8⟩, ⟨1, 3, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩],
      ![⟨1, 4, 5⟩, ⟨1, 5, 5⟩, ⟨2, 5, 5⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨2, 6, 6⟩],
      ![⟨1, 4, 7⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩, ⟨2, 6, 7⟩],
      ![⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 5, 8⟩, ⟨2, 6, 8⟩],
      ![⟨1, 6, 7⟩, ⟨1, 7, 7⟩, ⟨2, 7, 7⟩, ⟨2, 7, 8⟩],
      ![⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 8, 8⟩]
    ]
  | .lower 8 6 => [
      ![⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩, ⟨2, 4, 7⟩],
      ![⟨1, 2, 8⟩, ⟨1, 3, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩],
      ![⟨1, 4, 5⟩, ⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 7⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩, ⟨2, 6, 7⟩],
      ![⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 5, 8⟩, ⟨2, 6, 8⟩],
      ![⟨1, 6, 7⟩, ⟨1, 7, 7⟩, ⟨2, 7, 7⟩, ⟨2, 7, 8⟩],
      ![⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 8, 8⟩]
    ]
  | .lower 8 8 => [
      ![⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩, ⟨2, 4, 7⟩],
      ![⟨1, 2, 8⟩, ⟨1, 3, 8⟩, ⟨2, 3, 8⟩, ⟨2, 4, 8⟩],
      ![⟨1, 4, 5⟩, ⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 7⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩, ⟨2, 6, 7⟩],
      ![⟨1, 4, 8⟩, ⟨1, 5, 8⟩, ⟨2, 5, 8⟩, ⟨2, 6, 8⟩],
      ![⟨1, 6, 7⟩, ⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨2, 7, 8⟩]
    ]
  | .lowerTop => [
      ![⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨2, 3, 3⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩],
      ![⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 5⟩],
      ![⟨1, 2, 6⟩, ⟨1, 3, 6⟩, ⟨2, 3, 6⟩, ⟨2, 4, 6⟩],
      ![⟨1, 2, 7⟩, ⟨1, 3, 7⟩, ⟨2, 3, 7⟩, ⟨2, 4, 7⟩],
      ![⟨1, 4, 5⟩, ⟨1, 5, 5⟩, ⟨2, 5, 5⟩, ⟨2, 5, 6⟩],
      ![⟨1, 4, 6⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨2, 6, 6⟩],
      ![⟨1, 4, 7⟩, ⟨1, 5, 7⟩, ⟨2, 5, 7⟩, ⟨2, 6, 7⟩],
      ![⟨1, 6, 7⟩, ⟨1, 7, 7⟩, ⟨2, 7, 7⟩, ⟨2, 7, 8⟩],
      ![⟨1, 6, 8⟩, ⟨1, 7, 8⟩, ⟨1, 8, 8⟩, ⟨2, 8, 8⟩]
    ]
  | .upper 2 => [
      ![⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩]
    ]
  | .upper 4 => [
      ![⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩],
      ![⟨1, 1, 3⟩, ⟨1, 2, 3⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩],
      ![⟨1, 1, 4⟩, ⟨1, 2, 4⟩, ⟨2, 2, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 3, 3⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩]
    ]
  | .later 0 => [
      ![⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩],
      ![⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 2, 3⟩, ⟨2, 2, 3⟩],
      ![⟨1, 1, 3⟩, ⟨2, 1, 3⟩, ⟨2, 1, 4⟩, ⟨2, 2, 4⟩],
      ![⟨1, 1, 4⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩],
      ![⟨1, 3, 3⟩, ⟨2, 3, 3⟩, ⟨2, 3, 4⟩, ⟨2, 4, 4⟩]
    ]
  | .later 2 => [
      ![⟨1, 1, 2⟩, ⟨2, 1, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 3⟩],
      ![⟨1, 1, 3⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨2, 3, 3⟩],
      ![⟨1, 1, 4⟩, ⟨2, 1, 4⟩, ⟨2, 2, 4⟩, ⟨2, 3, 4⟩],
      ![⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 4⟩, ⟨2, 4, 4⟩]
    ]
  | .later 4 => [
      ![⟨1, 1, 2⟩, ⟨2, 1, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 3⟩],
      ![⟨1, 1, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩],
      ![⟨1, 1, 4⟩, ⟨2, 1, 4⟩, ⟨2, 2, 4⟩, ⟨2, 3, 4⟩]
    ]
  | .straightY => [![⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩]]
  | .straightZ => [![⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩]]
  | _ => []

private def localPath (k : Kind) (p : Cut) : Path :=
  ((templates k).find? (fun f => (List.ofFn f).contains p)).getD (fun _ => p)

def Good (D : Cut → Prop) (select : Cut → Path) (p : Cut) : Prop :=
  (∃ j, select p j = p) ∧
    (∀ j, D (select p j)) ∧
    (∀ j : Fin 3, Step (select p j.castSucc) (select p j.succ)) ∧
    (∀ j, select (select p j) = select p)

private instance (k : Kind) (p : Cut) : Decidable (Good (Domain k) (localPath k) p) := by
  unfold Good
  infer_instance

private theorem template_bounds {k : Kind} (hk : Allowed k) {p : Cut}
    (hp : Domain k p) :
    0 ≤ p.x ∧ p.x ≤ 8 ∧ 0 ≤ p.y ∧ p.y ≤ 8 ∧ 0 ≤ p.z ∧ p.z ≤ 8 := by
  cases k <;> simp only [Allowed, Domain, Residual, Lattice] at * <;> omega

-- The certificate checks all bounded local coordinates; the bounds lemma
-- is what permits its use for integer coordinates.
private theorem template_certificate (k : Kind) (hk : Allowed k) :
    ∀ x y z : Fin 9, Domain k ⟨x, y, z⟩ →
      Good (Domain k) (localPath k) ⟨x, y, z⟩ := by
  cases k with
  | base => decide +kernel
  | lower B c =>
    simp only [Allowed] at hk
    rcases hk.1 with h | h <;> subst B <;>
      have hc : c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 := by omega
    all_goals rcases hc with h | h | h | h <;> subst c <;>
      first | (exfalso; omega) | decide +kernel
  | lowerTop => decide +kernel
  | upper B =>
    simp only [Allowed] at hk
    rcases hk with h | h <;> subst B <;> decide +kernel
  | later c =>
    simp only [Allowed] at hk
    rcases hk with h | h | h <;> subst c <;> decide +kernel
  | straightY => decide +kernel
  | straightZ => decide +kernel

private theorem localPath_good {k : Kind} (hk : Allowed k) {p : Cut}
    (hp : Domain k p) : Good (Domain k) (localPath k) p := by
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := template_bounds hk hp
  let x : Fin 9 := ⟨p.x.toNat, by omega⟩
  let y : Fin 9 := ⟨p.y.toNat, by omega⟩
  let z : Fin 9 := ⟨p.z.toNat, by omega⟩
  have he : (⟨(x : ℕ), (y : ℕ), (z : ℕ)⟩ : Cut) = p := by
    cases p
    simp_all [x, y, z]
  have h := template_certificate k hk x y z
  rw [he] at h
  exact h hp

private def pairBase (x : ℤ) : ℤ := 2 * ((x - 1) / 2)

private def firstWidth (L a : ℤ) : ℤ :=
  if a < L / 2 then
    if (L - a) % 4 = 0 then 8 else 6
  else
    if (L - a) % 4 = 0 then 4 else 2

private def intervalBase (B w : ℤ) : ℤ := B + 4 * ((w - B - 1) / 4)

private def tooth (L a s : ℤ) (p : Cut) : Prop :=
  a < L / 2 ∧ s + 4 = L - a ∧ 1 ≤ p.y - p.x ∧ p.y - p.x ≤ 4

private instance (L a s : ℤ) (p : Cut) : Decidable (tooth L a s p) := by
  unfold tooth
  infer_instance

private def firstKind (L a B : ℤ) : Kind :=
  if a < L / 2 then
    if B = L - a then .lowerTop else .lower B (min (L / 2 - a) B)
  else .upper B

private def pairedChart (L a B s : ℤ) (p : Cut) : Kind × Cut :=
  if p.z - a ≤ B then (firstKind L a B, ⟨a, a, a⟩)
  else if s < p.y - a then
    (.later (max 0 (min 4 (L / 2 - a - s))), ⟨a, a + s, a + s⟩)
  else if tooth L a s p then (.straightY, ⟨p.x, p.x + 1, p.z⟩)
  else (.straightZ, ⟨p.x, p.y, a + s + 1⟩)

private def chartAt (L : ℤ) (p : Cut) : Kind × Cut :=
  let a := pairBase p.x
  let B := firstWidth L a
  pairedChart L a B (intervalBase B (p.z - a)) p

private theorem pairBase_eq {a x : ℤ} (ha : a % 2 = 0) (hx : a + 1 ≤ x)
    (hx' : x ≤ a + 2) : pairBase x = a := by
  unfold pairBase
  omega

private theorem intervalBase_eq {B s w : ℤ} (hs : (s - B) % 4 = 0)
    (hw : s + 1 ≤ w) (hw' : w ≤ s + 4) : intervalBase B w = s := by
  unfold intervalBase
  omega

private theorem width_properties {L a : ℤ} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L) :
    let B := firstWidth L a
    B ≤ L - a ∧ (L - a - B) % 4 = 0 ∧
      (a < L / 2 → (B = 6 ∨ B = 8) ∧
        2 ≤ L / 2 - a ∧ (L / 2 - a) % 2 = 0 ∧
        (B = L - a → L = 12 ∧ a = 4)) ∧
      (L / 2 ≤ a → B = 2 ∨ B = 4) := by
  dsimp [firstWidth]
  split <;> split <;> omega

private theorem chartAt_first {L a : ℤ} {p : Cut} (ha : a % 2 = 0)
    (hx : a + 1 ≤ p.x) (hx' : p.x ≤ a + 2)
    (hz : p.z - a ≤ firstWidth L a) :
    chartAt L p = (firstKind L a (firstWidth L a), ⟨a, a, a⟩) := by
  simp [chartAt, pairBase_eq ha hx hx', pairedChart, hz]

private theorem chartAt_later {L a s : ℤ} {p : Cut} (ha : a % 2 = 0)
    (hx : a + 1 ≤ p.x) (hx' : p.x ≤ a + 2)
    (_hs : firstWidth L a ≤ s) (hmod : (s - firstWidth L a) % 4 = 0)
    (hz : s + 1 ≤ p.z - a) (hz' : p.z - a ≤ s + 4) :
    chartAt L p = pairedChart L a (firstWidth L a) s p := by
  simp [chartAt, pairBase_eq ha hx hx', intervalBase_eq hmod hz hz']

-- The three first-interval domains agree with the residual lattice under translation.
private theorem first_domain {L a : ℤ} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L) :
    let B := firstWidth L a
    let k := firstKind L a B
    Allowed k ∧ ∀ q : Cut, (Domain k q ↔
      (Residual L (translate ⟨a, a, a⟩ q) ∧ 1 ≤ q.x ∧ q.x ≤ 2 ∧ q.z ≤ B)) := by
  dsimp only
  obtain ⟨hB, hBm, hlo, hup⟩ := width_properties hL hm ha he hb
  by_cases hl : a < L / 2
  · obtain ⟨hw, hh, hhm, ht⟩ := hlo hl
    by_cases htop : firstWidth L a = L - a
    · obtain ⟨rfl, rfl⟩ := ht htop
      simp only [firstKind, ite_eq_left hl, ite_eq_left htop, Allowed, true_and, Domain]
      intro q
      unfold Residual Lattice translate
      dsimp at *
      omega
    · simp only [firstKind, ite_eq_left hl, ite_eq_right htop, Allowed, Domain]
      constructor
      · omega
      · intro q
        unfold Residual Lattice translate
        dsimp
        omega
  · have hw := hup (by omega)
    simp only [firstKind, ite_eq_right hl, Allowed, Domain]
    refine ⟨hw, ?_⟩
    intro q
    unfold Residual Lattice translate
    dsimp
    omega

private theorem later_domain {L a s : ℤ} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L)
    (hs : firstWidth L a ≤ s) (hsm : (s - firstWidth L a) % 4 = 0)
    (hsM : s + 4 ≤ L - a) :
    let c := max 0 (min 4 (L / 2 - a - s))
    Allowed (.later c) ∧ ∀ q : Cut, (Domain (.later c) q ↔
      (Residual L (translate ⟨a, a + s, a + s⟩ q) ∧
        1 ≤ q.x ∧ q.x ≤ 2 ∧ 1 ≤ q.y ∧ q.z ≤ 4)) := by
  obtain ⟨hB, hBm, hlo, hup⟩ := width_properties hL hm ha he hb
  by_cases hl : a < L / 2
  · obtain ⟨hw, hh, hhm, _⟩ := hlo hl
    simp only [Allowed, Domain]
    constructor
    · omega
    · intro q
      unfold Residual Lattice translate
      dsimp
      omega
  · have hw := hup (by omega)
    simp only [Allowed, Domain]
    constructor
    · omega
    · intro q
      unfold Residual Lattice translate
      dsimp
      omega

-- A chart determines its local domain and is recovered at every point of that domain.
private def ChartGood (L : ℤ) (p : Cut) (k : Kind) (o : Cut) : Prop :=
  Allowed k ∧ Domain k (relative o p) ∧
    ∀ q, Domain k q → Residual L (translate o q) ∧
      0 < (translate o q).x ∧ chartAt L (translate o q) = (k, o)

private theorem chart_first_good {L a : ℤ} {p : Cut} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L) (hp : Residual L p)
    (hx : a + 1 ≤ p.x) (hx' : p.x ≤ a + 2) (hz : p.z - a ≤ firstWidth L a) :
    ChartGood L p (chartAt L p).1 (chartAt L p).2 := by
  rw [chartAt_first he hx hx' hz]
  obtain ⟨hk, hD⟩ := first_domain hL hm ha he hb
  refine ⟨hk, ?_, ?_⟩
  · apply (hD _).mpr
    rw [translate_relative]
    exact ⟨hp, by dsimp [relative]; omega, by dsimp [relative]; omega, hz⟩
  · intro q hq
    obtain ⟨hr, h1, h2, h3⟩ := (hD q).mp hq
    exact ⟨hr, by dsimp [translate]; omega, chartAt_first he (by dsimp [translate]; omega)
      (by dsimp [translate]; omega) (by dsimp [translate]; omega)⟩

private theorem chart_later_good {L a s : ℤ} {p : Cut} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L) (hp : Residual L p)
    (hx : a + 1 ≤ p.x) (hx' : p.x ≤ a + 2)
    (hs : firstWidth L a ≤ s) (hmod : (s - firstWidth L a) % 4 = 0)
    (hsM : s + 4 ≤ L - a)
    (hz : s + 1 ≤ p.z - a) (hz' : p.z - a ≤ s + 4) (hy : s < p.y - a) :
    ChartGood L p (chartAt L p).1 (chartAt L p).2 := by
  rw [chartAt_later he hx hx' hs hmod hz hz', pairedChart, ite_eq_right (by omega : ¬p.z - a ≤ firstWidth L a),
    ite_eq_left hy]
  obtain ⟨hk, hD⟩ := later_domain hL hm ha he hb hs hmod hsM
  refine ⟨hk, ?_, ?_⟩
  · apply (hD _).mpr
    rw [translate_relative]
    exact ⟨hp, by dsimp [relative]; omega, by dsimp [relative]; omega,
      by dsimp [relative]; omega, by dsimp [relative]; omega⟩
  · intro q hq
    obtain ⟨hr, h1, h2, h3, h4⟩ := (hD q).mp hq
    have hqz : q.y ≤ q.z := by
      unfold Residual Lattice translate at hr
      dsimp at hr
      omega
    refine ⟨hr, by dsimp [translate]; omega, ?_⟩
    rw [chartAt_later he (by dsimp [translate]; omega) (by dsimp [translate]; omega)
      hs hmod (by dsimp [translate]; omega) (by dsimp [translate]; omega)]
    have hlate : ¬(translate ⟨a, a + s, a + s⟩ q).z - a ≤ firstWidth L a := by
      dsimp [translate]; omega
    have hv : s < (translate ⟨a, a + s, a + s⟩ q).y - a := by
      dsimp [translate]; omega
    simp only [pairedChart, ite_eq_right hlate, ite_eq_left hv]

private theorem chart_cross_good {L a s : ℤ} {p : Cut} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (ha : 0 ≤ a) (he : a % 2 = 0) (hb : a + 2 ≤ L) (hp : Residual L p)
    (hx : a + 1 ≤ p.x) (hx' : p.x ≤ a + 2)
    (hs : firstWidth L a ≤ s) (hmod : (s - firstWidth L a) % 4 = 0)
    (hsM : s + 4 ≤ L - a)
    (hz : s + 1 ≤ p.z - a) (hz' : p.z - a ≤ s + 4) (hy : p.y - a ≤ s) :
    ChartGood L p (chartAt L p).1 (chartAt L p).2 := by
  have hlate : ¬p.z - a ≤ firstWidth L a := by omega
  have hcross : ¬s < p.y - a := by omega
  rw [chartAt_later he hx hx' hs hmod hz hz', pairedChart, ite_eq_right hlate,
    ite_eq_right hcross]
  obtain ⟨hB, hBm, hlo, hup⟩ := width_properties hL hm ha he hb
  by_cases ht : tooth L a s p
  · rw [ite_eq_left ht]
    have ht' := ht
    unfold tooth at ht'
    obtain ⟨hl, hlast, hd, hd'⟩ := ht'
    obtain ⟨hw, hh, hhm, _⟩ := hlo hl
    have hbelow : p.z < L := by
      unfold Residual Lattice at hp
      omega
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Domain, relative]
      omega
    · intro q hq
      change Domain .straightY q at hq
      obtain ⟨hqx, hqz, hqy, hqy'⟩ := hq
      let t := translate ⟨p.x, p.x + 1, p.z⟩ q
      have htx : t.x = p.x := by dsimp [t, translate]; omega
      have htz : t.z = p.z := by dsimp [t, translate]; omega
      have hty : p.x + 1 ≤ t.y ∧ t.y ≤ p.x + 4 := by dsimp [t, translate]; omega
      have htD : Residual L t := by
        unfold Residual Lattice
        omega
      change Residual L t ∧ 0 < t.x ∧ chartAt L t = _
      refine ⟨htD, by omega, ?_⟩
      have htooth : tooth L a s t := by unfold tooth; omega
      rw [chartAt_later he (by omega : a + 1 ≤ t.x) (by omega : t.x ≤ a + 2)
        hs hmod (by omega : s + 1 ≤ t.z - a) (by omega : t.z - a ≤ s + 4),
        pairedChart, ite_eq_right (by omega : ¬t.z - a ≤ firstWidth L a),
        ite_eq_right (by omega : ¬s < t.y - a), ite_eq_left htooth]
      simp [htx, htz]
  · rw [ite_eq_right ht]
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Domain, relative]
      omega
    · intro q hq
      change Domain .straightZ q at hq
      obtain ⟨hqx, hqy, hqz, hqz'⟩ := hq
      let t := translate ⟨p.x, p.y, a + s + 1⟩ q
      have htx : t.x = p.x := by dsimp [t, translate]; omega
      have hty : t.y = p.y := by dsimp [t, translate]; omega
      have htz : s + 1 ≤ t.z - a ∧ t.z - a ≤ s + 4 := by dsimp [t, translate]; omega
      have htD : Residual L t := by
        unfold Residual Lattice at hp ⊢
        unfold tooth at ht
        omega
      change Residual L t ∧ 0 < t.x ∧ chartAt L t = _
      refine ⟨htD, by omega, ?_⟩
      have htooth : ¬tooth L a s t := by unfold tooth at ht ⊢; omega
      rw [chartAt_later he (by omega : a + 1 ≤ t.x) (by omega : t.x ≤ a + 2)
        hs hmod htz.1 htz.2,
        pairedChart, ite_eq_right (by omega : ¬t.z - a ≤ firstWidth L a),
        ite_eq_right (by omega : ¬s < t.y - a), ite_eq_right htooth]
      simp [htx, hty]

private theorem paired_chart_good {L : ℤ} {p : Cut} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (hp : Residual L p) (hx : 0 < p.x) :
    ChartGood L p (chartAt L p).1 (chartAt L p).2 := by
  let a := pairBase p.x
  have ha : 0 ≤ a ∧ a % 2 = 0 ∧ a + 1 ≤ p.x ∧ p.x ≤ a + 2 := by
    dsimp [a, pairBase]
    omega
  have hb : a + 2 ≤ L := by
    have := hp.1
    unfold Lattice at this
    omega
  by_cases hf : p.z - a ≤ firstWidth L a
  · exact chart_first_good hL hm ha.1 ha.2.1 hb hp ha.2.2.1 ha.2.2.2 hf
  · let s := intervalBase (firstWidth L a) (p.z - a)
    have hs : firstWidth L a ≤ s ∧ (s - firstWidth L a) % 4 = 0 ∧
        s + 1 ≤ p.z - a ∧ p.z - a ≤ s + 4 := by
      dsimp [s, intervalBase]
      omega
    have hw := width_properties hL hm ha.1 ha.2.1 hb
    have hsM : s + 4 ≤ L - a := by
      have := hp.1
      unfold Lattice at this
      dsimp at hw
      omega
    by_cases hy : s < p.y - a
    · exact chart_later_good hL hm ha.1 ha.2.1 hb hp ha.2.2.1 ha.2.2.2
        hs.1 hs.2.1 hsM hs.2.2.1 hs.2.2.2 hy
    · exact chart_cross_good hL hm ha.1 ha.2.1 hb hp ha.2.2.1 ha.2.2.2
        hs.1 hs.2.1 hsM hs.2.2.1 hs.2.2.2 (by omega)

private def pairedPath (L : ℤ) (p : Cut) : Path :=
  let (k,o) := chartAt L p
  fun j => translate o (localPath k (relative o p) j)

private theorem pairedPath_good {L : ℤ} {p : Cut} (hL : 12 ≤ L) (hm : L % 4 = 0)
    (hp : Residual L p) (hx : 0 < p.x) :
    Good (fun q => Residual L q ∧ 0 < q.x) (pairedPath L) p := by
  generalize hc : chartAt L p = chart
  obtain ⟨k', o'⟩ := chart
  have h := paired_chart_good hL hm hp hx
  rw [hc] at h
  obtain ⟨hk, hD, hr⟩ := h
  dsimp only at hk hD hr
  obtain ⟨⟨j,hj⟩, hdom, hstep, hsame⟩ := localPath_good hk hD
  have hpath : pairedPath L p = fun j => translate o' (localPath k' (relative o' p) j) := by
    simp [pairedPath, hc]
  refine ⟨⟨j, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpath]
    change translate o' (localPath k' (relative o' p) j) = p
    rw [hj, translate_relative]
  · intro i
    rw [hpath]
    exact ⟨(hr _ (hdom i)).1, (hr _ (hdom i)).2.1⟩
  · intro i
    rw [hpath]
    exact step_translate o' (hstep i)
  · intro i
    rw [hpath]
    have heq := (hr _ (hdom i)).2.2
    funext j
    simp only [pairedPath, heq, relative_translate]
    rw [hsame i]

-- The Ferrers ribbon is described by its content and the moving even bead.
private def content (L : ℤ) (p : Cut) : ℤ := p.y + p.z - L

private def diagonalEnd (L c : ℤ) : ℤ :=
  max 0 (min (L / 2 - 1) ((L - c) / 2)) +
  max 0 (min (L - 2) ((L - 1 - c) / 2) - L / 2 + 1) +
  max 0 (-c - L + 2)

private def firstBead (c : ℤ) : ℤ := max 2 (2 * ((c + 1) / 2))

private def diagonalShift (c : ℤ) : ℤ := max 0 ((1 - c) / 2)

private theorem firstBead_even (c : ℤ) : firstBead c % 2 = 0 := by
  unfold firstBead
  omega

private theorem diagonal_formula {L c : ℤ} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (hc : 3 - L ≤ c) (hc' : c ≤ L - 2) :
    diagonalEnd L c + firstBead c / 2 = L / 2 + diagonalShift c := by
  unfold diagonalEnd firstBead diagonalShift
  omega

-- This simplification is algebraically equal to the beta-number rule on all
-- occupied contents, including both ends of each selected ribbon.
private def bead (L : ℤ) (p : Cut) : ℤ :=
  2 * (L / 2 + diagonalShift (content L p) - (L - p.z))

private def stop (L : ℤ) (p : Cut) : ℤ :=
  content L p + (bead L p - content L p) % 4

private def ribbonRow (L b c : ℤ) : ℤ :=
  L / 2 + diagonalShift c - b / 2

private def ribbonPoint (L b c : ℤ) : Cut :=
  ⟨0, c + ribbonRow L b c, L - ribbonRow L b c⟩

private theorem ribbon_bead_formula {L : ℤ} {p : Cut} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (hc : 3 - L ≤ content L p) (hc' : content L p ≤ L - 2) :
    bead L p = firstBead (content L p) +
      2 * (diagonalEnd L (content L p) - (L - p.z)) := by
  have hf := diagonal_formula hmin hm hc hc'
  have he := firstBead_even (content L p)
  unfold bead
  omega

private theorem ribbon_row_formula {L b c : ℤ} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (hc : 3 - L ≤ c) (hc' : c ≤ L - 2) (hb : b % 2 = 0) :
    ribbonRow L b c = diagonalEnd L c - (b - firstBead c) / 2 := by
  have hf := diagonal_formula hmin hm hc hc'
  have he := firstBead_even c
  unfold ribbonRow
  omega

private def ribbonPath (L : ℤ) (p : Cut) : Path :=
  fun j => ribbonPoint L (bead L p) (stop L p - 3 + j.val)

private theorem ribbon_source {L : ℤ} {p : Cut} (hp : Residual L p)
    (hx : p.x = 0) (hz : p.z < L) (hm : L % 4 = 0) :
    2 ≤ bead L p ∧ bead L p ≤ L - 2 ∧ bead L p % 2 = 0 ∧
      bead L p - L + 4 ≤ stop L p ∧ stop L p ≤ bead L p ∧
      stop L p - 3 ≤ content L p ∧ content L p ≤ stop L p ∧
      ribbonPoint L (bead L p) (content L p) = p := by
  have hr := hp
  unfold Residual Lattice at hr
  have hbead : 2 ≤ bead L p ∧ bead L p ≤ L - 2 ∧ bead L p % 2 = 0 := by
    unfold bead diagonalShift content
    omega
  refine ⟨hbead.1, hbead.2.1, hbead.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stop, bead, content, diagonalShift]
    omega
  · simp only [stop, bead, content, diagonalShift]
    omega
  · unfold stop
    omega
  · unfold stop
    omega
  · cases p
    simp only [ribbonPoint, ribbonRow, bead, content] at *
    congr 1 <;> omega

private theorem ribbon_vertex {L b ν c : ℤ} (hm : L % 4 = 0)
    (hb : 2 ≤ b) (hb' : b ≤ L - 2) (he : b % 2 = 0)
    (hn : b - L + 4 ≤ ν) (hn' : ν ≤ b) (hnm : (b - ν) % 4 = 0)
    (hc : ν - 3 ≤ c) (hc' : c ≤ ν) :
    Residual L (ribbonPoint L b c) ∧ (ribbonPoint L b c).x = 0 ∧
      (ribbonPoint L b c).z < L ∧ bead L (ribbonPoint L b c) = b ∧
      stop L (ribbonPoint L b c) = ν := by
  have hcontent : content L (ribbonPoint L b c) = c := by
    unfold content ribbonPoint
    dsimp
    omega
  have hbead : bead L (ribbonPoint L b c) = b := by
    unfold bead
    rw [hcontent]
    unfold ribbonPoint ribbonRow
    dsimp
    omega
  refine ⟨?_, rfl, ?_, hbead, ?_⟩
  · unfold Residual Lattice ribbonPoint ribbonRow diagonalShift
    dsimp
    omega
  · unfold ribbonPoint ribbonRow diagonalShift
    dsimp
    omega
  · unfold stop
    rw [hcontent, hbead]
    omega

private theorem ribbon_step (L b c : ℤ) :
    Step (ribbonPoint L b c) (ribbonPoint L b (c + 1)) := by
  unfold Step ribbonPoint ribbonRow diagonalShift
  dsimp
  omega

private theorem ribbonPath_good {L : ℤ} {p : Cut} (hp : Residual L p)
    (hx : p.x = 0) (hz : p.z < L) (hm : L % 4 = 0) :
    Good (fun q => Residual L q ∧ q.x = 0 ∧ q.z < L) (ribbonPath L) p := by
  obtain ⟨hb, hb', he, hn, hn', hc, hc', hp'⟩ := ribbon_source hp hx hz hm
  have hnm : (bead L p - stop L p) % 4 = 0 := by unfold stop; omega
  have vertices (i : Fin 4) :
      Residual L (ribbonPath L p i) ∧ (ribbonPath L p i).x = 0 ∧
        (ribbonPath L p i).z < L ∧ bead L (ribbonPath L p i) = bead L p ∧
        stop L (ribbonPath L p i) = stop L p := by
    have hi := i.isLt
    exact ribbon_vertex hm hb hb' he hn hn' hnm (by omega) (by omega)
  refine ⟨?_, fun i => ⟨(vertices i).1, (vertices i).2.1, (vertices i).2.2.1⟩, ?_, ?_⟩
  · let i : Fin 4 := ⟨(content L p - (stop L p - 3)).toNat, by omega⟩
    refine ⟨i, ?_⟩
    have hi : stop L p - 3 + (i.val : ℤ) = content L p := by dsimp [i]; omega
    simp only [ribbonPath, hi, hp']
  · intro i
    have h := ribbon_step L (bead L p) (stop L p - 3 + (i.val : ℤ))
    unfold ribbonPath
    simpa only [Fin.val_castSucc, Fin.val_succ, Int.natCast_succ, add_assoc] using h
  · intro i
    have hv := vertices i
    funext j
    change ribbonPoint L (bead L (ribbonPath L p i)) (stop L (ribbonPath L p i) - 3 + j.val) = _
    rw [hv.2.2.2.1, hv.2.2.2.2]
    rfl

-- Direct formulas in terms of the original beta-number counts.
private def originalBead (L : ℤ) (p : Cut) : ℤ :=
  firstBead (content L p) + 2 * (diagonalEnd L (content L p) - (L - p.z))

private def originalRibbon (L : ℤ) (p : Cut) : Path :=
  let b := originalBead L p
  let ν := content L p + (b - content L p) % 4
  fun j =>
    let c := ν - 3 + j.val
    let i := diagonalEnd L c - (b - firstBead c) / 2
    ⟨0, c + i, L - i⟩

private theorem originalRibbon_eq {L : ℤ} {p : Cut} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (hp : Residual L p) (hx : p.x = 0) (hz : p.z < L) :
    originalRibbon L p = ribbonPath L p := by
  have hc : 3 - L ≤ content L p ∧ content L p ≤ L - 2 := by
    unfold content Residual Lattice at *
    omega
  have hb : originalBead L p = bead L p := (ribbon_bead_formula hmin hm hc.1 hc.2).symm
  obtain ⟨hbmin, hbmax, he, hn, hn', _, _, _⟩ := ribbon_source hp hx hz hm
  funext j
  have hj := j.isLt
  have hrow := ribbon_row_formula (b := bead L p) (c := stop L p - 3 + j.val)
    hmin hm (by omega) (by omega) he
  unfold originalRibbon ribbonPath
  rw [hb]
  change (⟨0, _, _⟩ : Cut) = ribbonPoint L (bead L p) (stop L p - 3 + j.val)
  unfold ribbonPoint
  rw [hrow]
  rfl

private def topStart (p : Cut) : ℤ := p.y - (p.y - 5) % 4

private def topPath (L : ℤ) (p : Cut) : Path :=
  fun j => ⟨0, topStart p + j.val, L⟩

private theorem topPath_good {L : ℤ} {p : Cut} (hm : L % 4 = 0)
    (hp : Residual L p) (hx : p.x = 0) (hz : p.z = L) :
    Good (fun q => Residual L q ∧ q.x = 0 ∧ q.z = L) (topPath L) p := by
  have hy : 5 ≤ p.y ∧ p.y ≤ L := by unfold Residual Lattice at hp; omega
  have hstart : 5 ≤ topStart p ∧ topStart p + 3 ≤ L ∧ (topStart p - 5) % 4 = 0 := by
    unfold topStart
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · let i : Fin 4 := ⟨(p.y - topStart p).toNat, by unfold topStart; omega⟩
    refine ⟨i, ?_⟩
    have hi : topStart p + (i.val : ℤ) = p.y := by
      dsimp [i, topStart]
      omega
    cases p
    simp_all [topPath]
  · intro i
    have hi := i.isLt
    simp only [topPath, Residual, Lattice]
    dsimp
    simp only [true_and, and_true]
    omega
  · intro i
    unfold Step topPath
    dsimp
    omega
  · intro i
    have hi := i.isLt
    funext j
    have hs : topStart (topPath L p i) = topStart p := by
      change topStart p + (i.val : ℤ) - (topStart p + i.val - 5) % 4 = topStart p
      omega
    change (⟨0, topStart (topPath L p i) + j.val, L⟩ : Cut) = _
    rw [hs]
    rfl

/-- The selected four-point path in the residual lattice, using the finite
base template, paired positive layers and the zero-layer ribbons. -/
def select (L : ℤ) (p : Cut) : Fin 4 → Cut :=
  if L = 8 then localPath .base p
  else if p.x = 0 then
    if p.z = L then topPath L p else originalRibbon L p
  else pairedPath L p

/-- Every residual vertex selects a saturated path of four residual vertices,
and each vertex of that path selects the same absolute path. -/
theorem select_good {L : ℤ} {p : Cut} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (hp : Residual L p) :
    Good (Residual L) (select L) p := by
  by_cases hbase : L = 8
  · subst L
    have h := localPath_good (k := .base) trivial hp
    have he : select 8 = localPath .base := by funext q; simp [select]
    rw [he]
    exact h
  · have hL : 12 ≤ L := by omega
    by_cases hx : p.x = 0
    · by_cases hz : p.z = L
      · obtain ⟨hmem, hv, hstep, hsame⟩ := topPath_good hm hp hx hz
        have hsel : select L p = topPath L p := by simp [select, hbase, hx, hz]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hsel]; exact hmem
        · rw [hsel]; exact fun i => (hv i).1
        · rw [hsel]; exact hstep
        · intro i
          rw [hsel]
          simp only [select, ite_eq_right hbase, ite_eq_left (hv i).2.1,
            ite_eq_left (hv i).2.2]
          exact hsame i
      · have hlt : p.z < L := by have := hp.1; unfold Lattice at this; omega
        obtain ⟨hmem, hv, hstep, hsame⟩ := ribbonPath_good hp hx hlt hm
        have hsel : select L p = ribbonPath L p := by
          simp [select, hbase, hx, hz, originalRibbon_eq hmin hm hp hx hlt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hsel]; exact hmem
        · rw [hsel]; exact fun i => (hv i).1
        · rw [hsel]; exact hstep
        · intro i
          rw [hsel]
          have hne : (ribbonPath L p i).z ≠ L := by have := (hv i).2.2; omega
          simp only [select, ite_eq_right hbase, ite_eq_left (hv i).2.1, ite_eq_right hne]
          rw [originalRibbon_eq hmin hm (hv i).1 (hv i).2.1 (hv i).2.2]
          exact hsame i
    · have hpos : 0 < p.x := by have := hp.1; unfold Lattice at this; omega
      obtain ⟨hmem, hv, hstep, hsame⟩ := pairedPath_good hL hm hp hpos
      have hsel : select L p = pairedPath L p := by simp [select, hbase, hx]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsel]; exact hmem
      · rw [hsel]; exact fun i => (hv i).1
      · rw [hsel]; exact hstep
      · intro i
        rw [hsel]
        have hne : (pairedPath L p i).x ≠ 0 := by have := (hv i).2; omega
        simp [select, hbase, hne, hsame i]

end D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier
