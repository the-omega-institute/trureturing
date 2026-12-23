/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzTransferKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.tangent_certificate; instance=D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.K; result=D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.tangent_certificate
   digest: Certify symmetry and cubic trace data for the actual uniform signed Hurwitz transfers. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Quaternion BigOperators

namespace D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel

open D5.S3.Quantum.AURICOmega
open NativeCyclicSpinObstruction (axisI axisJ axisK)
open TerminalTangentBearing (dot transport)

abbrev Ray := Fin 12
abbrev Axis := Fin 3
abbrev TangentIndex := Fin 36

/-- The coordinate axes followed by the eight positive-real Hurwitz rotors. -/
def rayLift (r : Ray) : ℍ[ℚ] :=
  if h : r.val < 4 then ![1, axisI, axisJ, axisK] ⟨r.val, h⟩
  else HurwitzGateRelation.rotor ⟨r.val - 4, by omega⟩

/-- Flat tangent index order, with three consecutive components per ray. -/
def tangentRay (p : TangentIndex) : Ray := ⟨p.val / 3, by omega⟩

def tangentAxis (p : TangentIndex) : Axis := ⟨p.val % 3, by omega⟩

/-- The frame given by right multiplication by i, j and k in that order. -/
def rightFrame (x : ℍ[ℚ]) (a : Axis) : ℍ[ℚ] := x * ![axisI, axisJ, axisK] a

/-- The sign making the first nonzero scalar-first coordinate positive. -/
def liftSign (x : ℍ[ℚ]) : ℚ :=
  let leading :=
    if x.re ≠ 0 then x.re
    else if x.imI ≠ 0 then x.imI
    else if x.imJ ≠ 0 then x.imJ
    else x.imK
  if leading < 0 then -1 else 1

def canonicalLift (x : ℍ[ℚ]) : ℍ[ℚ] := liftSign x • x

def signedEndpoint (x : Ray) (g : HurwitzGateRelation.Gate) : ℍ[ℚ] :=
  HurwitzGateRelation.action g (rayLift x)

/-- Round parallel transport to the signed endpoint, followed by projective identification. -/
def transportedFrame (x : Ray) (g : HurwitzGateRelation.Gate) (a : Axis) : ℍ[ℚ] :=
  let y := signedEndpoint x g
  liftSign y • transport (rayLift x) y (rightFrame (rayLift x) a)

private instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext a b hr hi hj hk,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private def endpointContribution (y x : Ray) (g : HurwitzGateRelation.Gate) : ℚ :=
  if canonicalLift (signedEndpoint x g) = rayLift y then 1 else 0

private def tangentContribution (y x : TangentIndex) (g : HurwitzGateRelation.Gate) : ℚ :=
  if canonicalLift (signedEndpoint (tangentRay x) g) = rayLift (tangentRay y) then
    dot (rightFrame (rayLift (tangentRay y)) (tangentAxis y))
      (transportedFrame (tangentRay x) g (tangentAxis x))
  else 0

/-- The uniform transfer on scalar endpoint values, with destination rows. -/
def P : Matrix Ray Ray ℚ :=
  Matrix.of fun y x => (List.ofFn (endpointContribution y x)).sum / 64

/-- The uniform transfer on tangent fields in the oriented right frames. -/
def K : Matrix TangentIndex TangentIndex ℚ :=
  Matrix.of fun y x => (List.ofFn (tangentContribution y x)).sum / 64

def endpointScaled : Matrix Ray Ray ℚ := (16 : ℚ) • P

def tangentScaled : Matrix TangentIndex TangentIndex ℚ := (32 : ℚ) • K

/-- The symmetry, cubic, and first two power traces of an integer-scale transfer. -/
abbrev TransferLaw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (t₁ t₂ : ℚ) : Prop :=
  B.transpose = B ∧ B ^ 3 = (20 : ℚ) • B ^ 2 - (64 : ℚ) • B ∧
    Matrix.trace B = t₁ ∧ Matrix.trace (B ^ 2) = t₂
private def gateLabels : Array (Array Nat) := #[
  #[0, 12, 16, 6, 10, 2, 4, 23, 18, 0, 4, 8, 7, 14, 21, 2, 14, 5, 0, 20, 2, 19, 8, 6, 7, 22, 10, 0, 17, 5, 2, 12, 20, 6, 3, 15, 0, 8, 18, 4, 3, 16, 13, 4, 22, 0, 7, 10, 5, 11, 22, 3, 12, 6, 0, 16, 9, 3, 7, 18, 5, 20, 14, 0],
  #[4, 10, 23, 2, 13, 7, 1, 17, 21, 7, 2, 14, 1, 9, 19, 5, 8, 2, 6, 19, 4, 21, 15, 1, 2, 17, 12, 5, 23, 1, 6, 11, 18, 0, 4, 8, 7, 14, 21, 2, 7, 22, 10, 0, 17, 5, 2, 12, 0, 12, 16, 6, 10, 2, 4, 23, 14, 5, 0, 20, 2, 19, 8, 6],
  #[6, 23, 11, 1, 16, 4, 3, 13, 8, 2, 6, 19, 4, 21, 15, 1, 20, 6, 3, 15, 0, 8, 18, 4, 0, 12, 16, 6, 10, 2, 4, 23, 15, 4, 1, 21, 3, 18, 9, 7, 4, 10, 23, 2, 13, 7, 1, 17, 3, 16, 13, 4, 22, 0, 7, 10, 18, 0, 4, 8, 7, 14, 21, 2],
  #[2, 17, 12, 5, 23, 1, 6, 11, 14, 5, 0, 20, 2, 19, 8, 6, 19, 1, 5, 9, 6, 15, 20, 3, 5, 11, 22, 3, 12, 6, 0, 16, 8, 2, 6, 19, 4, 21, 15, 1, 0, 12, 16, 6, 10, 2, 4, 23, 6, 23, 11, 1, 16, 4, 3, 13, 20, 6, 3, 15, 0, 8, 18, 4],
  #[8, 2, 6, 19, 4, 21, 15, 1, 10, 14, 8, 12, 21, 17, 23, 19, 12, 19, 20, 11, 8, 23, 16, 15, 14, 5, 0, 20, 2, 19, 8, 6, 16, 8, 15, 23, 18, 10, 13, 21, 18, 0, 4, 8, 7, 14, 21, 2, 20, 6, 3, 15, 0, 8, 18, 4, 22, 20, 18, 16, 14, 12, 10, 8],
  #[16, 8, 15, 23, 18, 10, 13, 21, 4, 10, 23, 2, 13, 7, 1, 17, 0, 12, 16, 6, 10, 2, 4, 23, 10, 14, 8, 12, 21, 17, 23, 19, 3, 16, 13, 4, 22, 0, 7, 10, 13, 18, 21, 10, 9, 22, 17, 14, 22, 20, 18, 16, 14, 12, 10, 8, 7, 22, 10, 0, 17, 5, 2, 12],
  #[10, 14, 8, 12, 21, 17, 23, 19, 7, 22, 10, 0, 17, 5, 2, 12, 2, 17, 12, 5, 23, 1, 6, 11, 17, 9, 14, 22, 19, 11, 12, 20, 0, 12, 16, 6, 10, 2, 4, 23, 22, 20, 18, 16, 14, 12, 10, 8, 12, 19, 20, 11, 8, 23, 16, 15, 5, 11, 22, 3, 12, 6, 0, 16],
  #[18, 0, 4, 8, 7, 14, 21, 2, 13, 18, 21, 10, 9, 22, 17, 14, 10, 14, 8, 12, 21, 17, 23, 19, 21, 7, 2, 14, 1, 9, 19, 5, 22, 20, 18, 16, 14, 12, 10, 8, 9, 3, 7, 18, 5, 20, 14, 0, 14, 5, 0, 20, 2, 19, 8, 6, 17, 9, 14, 22, 19, 11, 12, 20],
  #[12, 19, 20, 11, 8, 23, 16, 15, 0, 12, 16, 6, 10, 2, 4, 23, 5, 11, 22, 3, 12, 6, 0, 16, 22, 20, 18, 16, 14, 12, 10, 8, 6, 23, 11, 1, 16, 4, 3, 13, 16, 8, 15, 23, 18, 10, 13, 21, 11, 15, 9, 13, 20, 16, 22, 18, 3, 16, 13, 4, 22, 0, 7, 10],
  #[20, 6, 3, 15, 0, 8, 18, 4, 16, 8, 15, 23, 18, 10, 13, 21, 22, 20, 18, 16, 14, 12, 10, 8, 18, 0, 4, 8, 7, 14, 21, 2, 11, 15, 9, 13, 20, 16, 22, 18, 15, 4, 1, 21, 3, 18, 9, 7, 9, 3, 7, 18, 5, 20, 14, 0, 13, 18, 21, 10, 9, 22, 17, 14],
  #[14, 5, 0, 20, 2, 19, 8, 6, 22, 20, 18, 16, 14, 12, 10, 8, 17, 9, 14, 22, 19, 11, 12, 20, 9, 3, 7, 18, 5, 20, 14, 0, 12, 19, 20, 11, 8, 23, 16, 15, 20, 6, 3, 15, 0, 8, 18, 4, 19, 1, 5, 9, 6, 15, 20, 3, 11, 15, 9, 13, 20, 16, 22, 18],
  #[22, 20, 18, 16, 14, 12, 10, 8, 3, 16, 13, 4, 22, 0, 7, 10, 7, 22, 10, 0, 17, 5, 2, 12, 13, 18, 21, 10, 9, 22, 17, 14, 5, 11, 22, 3, 12, 6, 0, 16, 11, 15, 9, 13, 20, 16, 22, 18, 17, 9, 14, 22, 19, 11, 12, 20, 1, 13, 17, 7, 11, 3, 5, 22]
]

private def gateCounts : Array (Array Nat) := #[
  #[8, 0, 4, 4, 4, 4, 4, 4, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1],
  #[4, 4, 8, 0, 4, 4, 4, 4, 3, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 3, 1, 3, 1, 3],
  #[4, 4, 4, 4, 8, 0, 4, 4, 3, 1, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 1, 3, 1, 3],
  #[4, 4, 4, 4, 4, 4, 8, 0, 3, 1, 1, 3, 3, 1, 1, 3, 3, 1, 1, 3, 3, 1, 1, 3],
  #[3, 1, 3, 1, 3, 1, 3, 1, 8, 0, 3, 1, 3, 1, 4, 4, 3, 1, 4, 4, 4, 4, 1, 3],
  #[3, 1, 3, 1, 3, 1, 1, 3, 3, 1, 8, 0, 4, 4, 3, 1, 4, 4, 3, 1, 1, 3, 4, 4],
  #[3, 1, 3, 1, 1, 3, 3, 1, 3, 1, 4, 4, 8, 0, 3, 1, 4, 4, 1, 3, 3, 1, 4, 4],
  #[3, 1, 3, 1, 1, 3, 1, 3, 4, 4, 3, 1, 3, 1, 8, 0, 1, 3, 4, 4, 4, 4, 3, 1],
  #[3, 1, 1, 3, 3, 1, 3, 1, 3, 1, 4, 4, 4, 4, 1, 3, 8, 0, 3, 1, 3, 1, 4, 4],
  #[3, 1, 1, 3, 3, 1, 1, 3, 4, 4, 3, 1, 1, 3, 4, 4, 3, 1, 8, 0, 4, 4, 3, 1],
  #[3, 1, 1, 3, 1, 3, 3, 1, 4, 4, 1, 3, 3, 1, 4, 4, 3, 1, 4, 4, 8, 0, 3, 1],
  #[3, 1, 1, 3, 1, 3, 1, 3, 1, 3, 4, 4, 4, 4, 3, 1, 4, 4, 3, 1, 3, 1, 8, 0]
]

private def pTable : Array (Array Int) := #[
  #[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1],
  #[1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2],
  #[1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2],
  #[1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1],
  #[1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2],
  #[1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1],
  #[1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1],
  #[1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2]
]

private def pTableSq : Array (Array Int) := #[
  #[24, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20],
  #[24, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20],
  #[24, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20],
  #[24, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20],
  #[20, 20, 20, 20, 24, 20, 20, 24, 20, 24, 24, 20],
  #[20, 20, 20, 20, 20, 24, 24, 20, 24, 20, 20, 24],
  #[20, 20, 20, 20, 20, 24, 24, 20, 24, 20, 20, 24],
  #[20, 20, 20, 20, 24, 20, 20, 24, 20, 24, 24, 20],
  #[20, 20, 20, 20, 20, 24, 24, 20, 24, 20, 20, 24],
  #[20, 20, 20, 20, 24, 20, 20, 24, 20, 24, 24, 20],
  #[20, 20, 20, 20, 24, 20, 20, 24, 20, 24, 24, 20],
  #[20, 20, 20, 20, 20, 24, 24, 20, 24, 20, 20, 24]
]

private def kTable : Array (Array Int) := #[
  #[4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 0, 1, 0, -1, 1, -1, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0],
  #[0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 1, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0, 0, 1, 1, -1, 1, 0, 1, 1, 0, 0, 1, 1],
  #[0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 1, -1, 0, 1, 1, 0, 1, 0, 1, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 1, 0, 1],
  #[4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 0, 1, 0, -1, 1, -1, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, -1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, -1, 1, 1, 0, -1, 1, 0, 0, 1, -1],
  #[0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 1, 0, -1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, -1, 0, 1],
  #[0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, -1, 1, -1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, -1, 1, 0, 1, 1, -1, 0],
  #[0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 1, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0, 0, 1, 1, -1, 1, 0, 1, 1, 0, 0, 1, 1],
  #[0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 1, 0, -1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, -1, 0, 1],
  #[0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, -1, 1, -1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, -1, 1, 0, 1, 1, -1, 0],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, -1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, -1, 1, 1, 0, -1, 1, 0, 0, 1, -1],
  #[0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 1, -1, 0, 1, 1, 0, 1, 0, 1, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 1, 0, 1],
  #[1, 1, 0, 1, -1, 0, 1, 1, 0, 1, -1, 0, 4, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 1, 0, 1],
  #[0, 1, 1, 0, 1, -1, 0, 1, -1, 0, 1, 1, 0, 4, 0, -1, 1, 0, 1, 1, 0, 0, 4, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  #[1, 0, 1, 1, 0, 1, -1, 0, 1, -1, 0, 1, 0, 0, 4, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 4, 0, 0, 0, 0, 1, 1],
  #[1, 0, -1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 1, -1, 0, 4, 0, 0, 0, 0, 0, 1, -1, 0, 4, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
  #[1, 1, 0, 1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, 4, 0],
  #[0, -1, 1, 0, 1, 1, 0, -1, 1, 0, 1, 1, -1, 0, 1, 0, 0, 4, 0, 0, 4, 1, 0, 1, 0, 0, 0, 1, 0, 1, -1, 0, 1, 0, 0, 0],
  #[1, 0, 1, 1, 0, -1, 1, 0, -1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 4, 0, 0],
  #[-1, 1, 0, -1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 4, 0, 0, 1, -1, 0, 1, 1, 0, 0, 0],
  #[0, -1, 1, 0, 1, 1, 0, -1, 1, 0, 1, 1, -1, 0, 1, 0, 0, 4, 0, 0, 4, 1, 0, 1, 0, 0, 0, 1, 0, 1, -1, 0, 1, 0, 0, 0],
  #[1, -1, 0, 1, 1, 0, 1, -1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 4, 0, 0, 1, 0, -1, 4, 0, 0, 0, 0, 0, 1, 0, -1],
  #[0, 1, 1, 0, 1, -1, 0, 1, -1, 0, 1, 1, 0, 4, 0, -1, 1, 0, 1, 1, 0, 0, 4, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  #[-1, 0, 1, -1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, 0, 4, 0, 1, 1, 0, 0, 0, 0, 0, 4, 0, -1, 1],
  #[1, 0, -1, 1, 0, 1, 1, 0, 1, 1, 0, -1, 1, -1, 0, 4, 0, 0, 0, 0, 0, 1, -1, 0, 4, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
  #[-1, 1, 0, -1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 4, 0, 0, 1, -1, 0, 1, 1, 0, 0, 0],
  #[0, 1, 1, 0, -1, 1, 0, 1, 1, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 4, -1, 0, 1, 1, 0, 1, 0, 0, 4],
  #[1, -1, 0, 1, 1, 0, 1, -1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 4, 0, 0, 1, 0, -1, 4, 0, 0, 0, 0, 0, 1, 0, -1],
  #[0, 1, -1, 0, 1, 1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 0, 4, 0, -1, 1, 0],
  #[1, 0, 1, 1, 0, 1, -1, 0, 1, -1, 0, 1, 0, 0, 4, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 4, 0, 0, 0, 0, 1, 1],
  #[1, 1, 0, 1, -1, 0, 1, 1, 0, 1, -1, 0, 4, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 1, 0, 1],
  #[0, 1, -1, 0, 1, 1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 0, 4, 0, -1, 1, 0],
  #[-1, 0, 1, -1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, 0, 4, 0, 1, 1, 0, 0, 0, 0, 0, 4, 0, -1, 1],
  #[1, 0, 1, 1, 0, -1, 1, 0, -1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 4, 0, 0],
  #[1, 1, 0, 1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, 4, 0],
  #[0, 1, 1, 0, -1, 1, 0, 1, 1, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 4, -1, 0, 1, 1, 0, 1, 0, 0, 4]
]

private def kTableSq : Array (Array Int) := #[
  #[48, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 20, 20, 20, 0, 20, -20, 0, 20, 0, -20, 20, -20, 0, 20, 0, 20, 20, 0, -20, 20, 20, 0],
  #[0, 48, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 20, 20, 0, 0, 20, -20, 0, 20, -20, -20, 20, 0, 0, 20, 20, -20, 20, 0, 20, 20, 0, 0, 20, 20],
  #[0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 20, 20, -20, 0, 20, 20, 0, 20, 0, 20, 20, -20, 0, 20, 0, -20, 20, 0, -20, 20, 20, 0, 20],
  #[48, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 20, 20, 20, 0, 20, -20, 0, 20, 0, -20, 20, -20, 0, 20, 0, 20, 20, 0, -20, 20, 20, 0],
  #[0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 48, 0, -20, 20, 0, 0, 20, 20, 0, 20, 20, 20, 20, 0, 0, 20, -20, 20, 20, 0, -20, 20, 0, 0, 20, -20],
  #[0, 0, 0, 0, 0, 48, 0, 0, 48, 0, 0, 0, 0, -20, 20, 20, 0, 20, -20, 0, 20, 0, -20, 20, 20, 0, 20, 0, 20, 20, 0, 20, 20, -20, 0, 20],
  #[0, 0, 0, 0, 0, 0, 48, 0, 0, 48, 0, 0, 20, 0, -20, 20, -20, 0, 20, 20, 0, 20, 0, 20, 20, 20, 0, 20, 0, -20, 20, 0, 20, 20, -20, 0],
  #[0, 48, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 20, 20, 0, 0, 20, -20, 0, 20, -20, -20, 20, 0, 0, 20, 20, -20, 20, 0, 20, 20, 0, 0, 20, 20],
  #[0, 0, 0, 0, 0, 48, 0, 0, 48, 0, 0, 0, 0, -20, 20, 20, 0, 20, -20, 0, 20, 0, -20, 20, 20, 0, 20, 0, 20, 20, 0, 20, 20, -20, 0, 20],
  #[0, 0, 0, 0, 0, 0, 48, 0, 0, 48, 0, 0, 20, 0, -20, 20, -20, 0, 20, 20, 0, 20, 0, 20, 20, 20, 0, 20, 0, -20, 20, 0, 20, 20, -20, 0],
  #[0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 48, 0, -20, 20, 0, 0, 20, 20, 0, 20, 20, 20, 20, 0, 0, 20, -20, 20, 20, 0, -20, 20, 0, 0, 20, -20],
  #[0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 20, 20, -20, 0, 20, 20, 0, 20, 0, 20, 20, -20, 0, 20, 0, -20, 20, 0, -20, 20, 20, 0, 20],
  #[20, 20, 0, 20, -20, 0, 20, 20, 0, 20, -20, 0, 48, 0, 0, 20, 0, -20, 20, 0, -20, 0, 0, 0, 20, 0, 20, 0, 0, 0, 48, 0, 0, 20, 0, 20],
  #[0, 20, 20, 0, 20, -20, 0, 20, -20, 0, 20, 20, 0, 48, 0, -20, 20, 0, 20, 20, 0, 0, 48, 0, -20, 20, 0, 0, 0, 0, 0, 0, 0, 20, 20, 0],
  #[20, 0, 20, 20, 0, 20, -20, 0, 20, -20, 0, 20, 0, 0, 48, 0, 20, 20, 0, -20, 20, 0, 0, 0, 0, -20, 20, 0, 0, 48, 0, 0, 0, 0, 20, 20],
  #[20, 0, -20, 20, 0, 20, 20, 0, 20, 20, 0, -20, 20, -20, 0, 48, 0, 0, 0, 0, 0, 20, -20, 0, 48, 0, 0, 20, 20, 0, 20, 20, 0, 0, 0, 0],
  #[20, 20, 0, 20, 20, 0, -20, 20, 0, -20, 20, 0, 0, 20, 20, 0, 48, 0, 0, 0, 0, 0, 20, -20, 0, 0, 0, 0, 20, 20, 0, 20, -20, 0, 48, 0],
  #[0, -20, 20, 0, 20, 20, 0, -20, 20, 0, 20, 20, -20, 0, 20, 0, 0, 48, 0, 0, 48, 20, 0, 20, 0, 0, 0, 20, 0, 20, -20, 0, 20, 0, 0, 0],
  #[20, 0, 20, 20, 0, -20, 20, 0, -20, 20, 0, 20, 20, 20, 0, 0, 0, 0, 48, 0, 0, 20, 20, 0, 0, 0, 0, 20, -20, 0, 20, -20, 0, 48, 0, 0],
  #[-20, 20, 0, -20, 20, 0, 20, 20, 0, 20, 20, 0, 0, 20, -20, 0, 0, 0, 0, 48, 0, 0, 20, 20, 0, 48, 0, 0, 20, -20, 0, 20, 20, 0, 0, 0],
  #[0, -20, 20, 0, 20, 20, 0, -20, 20, 0, 20, 20, -20, 0, 20, 0, 0, 48, 0, 0, 48, 20, 0, 20, 0, 0, 0, 20, 0, 20, -20, 0, 20, 0, 0, 0],
  #[20, -20, 0, 20, 20, 0, 20, -20, 0, 20, 20, 0, 0, 0, 0, 20, 0, 20, 20, 0, 20, 48, 0, 0, 20, 0, -20, 48, 0, 0, 0, 0, 0, 20, 0, -20],
  #[0, 20, 20, 0, 20, -20, 0, 20, -20, 0, 20, 20, 0, 48, 0, -20, 20, 0, 20, 20, 0, 0, 48, 0, -20, 20, 0, 0, 0, 0, 0, 0, 0, 20, 20, 0],
  #[-20, 0, 20, -20, 0, 20, 20, 0, 20, 20, 0, 20, 0, 0, 0, 0, -20, 20, 0, 20, 20, 0, 0, 48, 0, 20, 20, 0, 0, 0, 0, 0, 48, 0, -20, 20],
  #[20, 0, -20, 20, 0, 20, 20, 0, 20, 20, 0, -20, 20, -20, 0, 48, 0, 0, 0, 0, 0, 20, -20, 0, 48, 0, 0, 20, 20, 0, 20, 20, 0, 0, 0, 0],
  #[-20, 20, 0, -20, 20, 0, 20, 20, 0, 20, 20, 0, 0, 20, -20, 0, 0, 0, 0, 48, 0, 0, 20, 20, 0, 48, 0, 0, 20, -20, 0, 20, 20, 0, 0, 0],
  #[0, 20, 20, 0, -20, 20, 0, 20, 20, 0, -20, 20, 20, 0, 20, 0, 0, 0, 0, 0, 0, -20, 0, 20, 0, 0, 48, -20, 0, 20, 20, 0, 20, 0, 0, 48],
  #[20, -20, 0, 20, 20, 0, 20, -20, 0, 20, 20, 0, 0, 0, 0, 20, 0, 20, 20, 0, 20, 48, 0, 0, 20, 0, -20, 48, 0, 0, 0, 0, 0, 20, 0, -20],
  #[0, 20, -20, 0, 20, 20, 0, 20, 20, 0, 20, -20, 0, 0, 0, 20, 20, 0, -20, 20, 0, 0, 0, 0, 20, 20, 0, 0, 48, 0, 0, 48, 0, -20, 20, 0],
  #[20, 0, 20, 20, 0, 20, -20, 0, 20, -20, 0, 20, 0, 0, 48, 0, 20, 20, 0, -20, 20, 0, 0, 0, 0, -20, 20, 0, 0, 48, 0, 0, 0, 0, 20, 20],
  #[20, 20, 0, 20, -20, 0, 20, 20, 0, 20, -20, 0, 48, 0, 0, 20, 0, -20, 20, 0, -20, 0, 0, 0, 20, 0, 20, 0, 0, 0, 48, 0, 0, 20, 0, 20],
  #[0, 20, -20, 0, 20, 20, 0, 20, 20, 0, 20, -20, 0, 0, 0, 20, 20, 0, -20, 20, 0, 0, 0, 0, 20, 20, 0, 0, 48, 0, 0, 48, 0, -20, 20, 0],
  #[-20, 0, 20, -20, 0, 20, 20, 0, 20, 20, 0, 20, 0, 0, 0, 0, -20, 20, 0, 20, 20, 0, 0, 48, 0, 20, 20, 0, 0, 0, 0, 0, 48, 0, -20, 20],
  #[20, 0, 20, 20, 0, -20, 20, 0, -20, 20, 0, 20, 20, 20, 0, 0, 0, 0, 48, 0, 0, 20, 20, 0, 0, 0, 0, 20, -20, 0, 20, -20, 0, 48, 0, 0],
  #[20, 20, 0, 20, 20, 0, -20, 20, 0, -20, 20, 0, 0, 20, 20, 0, 48, 0, 0, 0, 0, 0, 20, -20, 0, 0, 0, 0, 20, 20, 0, 20, -20, 0, 48, 0],
  #[0, 20, 20, 0, -20, 20, 0, 20, 20, 0, -20, 20, 20, 0, 20, 0, 0, 0, 0, 0, 0, -20, 0, 20, 0, 0, 48, -20, 0, 20, 20, 0, 20, 0, 0, 48]
]


-- The labels encode a ray in the quotient and a sign in the remainder.
private def signedLift (label : ℕ) : ℍ[ℚ] :=
  (if label % 2 = 0 then (1 : ℚ) else -1) • rayLift (Fin.ofNat 12 (label / 2))

private def gateLabel (x : Ray) (g : HurwitzGateRelation.Gate) : ℕ :=
  (gateLabels[x.val]!)[g.val]!

private def reflection (x y u : ℍ[ℚ]) : ℍ[ℚ] :=
  u - (2 * dot (x + y) u / dot (x + y) (x + y)) • (x + y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem gate_label_correct (x : Ray) : ∀ g,
    signedEndpoint x g = signedLift (gateLabel x g) := by
  fin_cases x <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem signed_lift_geometry (x : Ray) : ∀ label : Fin 24,
    ∀ a : Axis, Quaternion.normSq (rayLift x) = 1 →
    Quaternion.normSq (signedLift label) = 1 →
    dot (rayLift x) (rightFrame (rayLift x) a) = 0 →
    -1 < dot (rayLift x) (signedLift label) →
    transport (rayLift x) (signedLift label) (rightFrame (rayLift x) a) =
      reflection (rayLift x) (signedLift label) (rightFrame (rayLift x) a) := by
  fin_cases x <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem gate_has_short_arc (x : Ray) : ∀ g,
    gateLabel x g < 24 ∧ -1 < dot (rayLift x) (signedLift (gateLabel x g)) := by
  fin_cases x <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem signed_lift_canonical (i : Fin 24) :
    canonicalLift (signedLift i) = rayLift (Fin.ofNat 12 (i.val / 2)) ∧
      liftSign (signedLift i) = (if i.val % 2 = 0 then 1 else -1) ∧
      Quaternion.normSq (signedLift i) = 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem ray_lift_injective (i : Ray) : ∀ j : Ray, rayLift i = rayLift j ↔ i = j := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem frame_geometry (x : Ray) : ∀ a b : Axis,
    Quaternion.normSq (rayLift x) = 1 ∧
    dot (rayLift x) (rightFrame (rayLift x) a) = 0 ∧
    dot (rightFrame (rayLift x) a) (rightFrame (rayLift x) b) = (if a = b then 1 else 0) := by
  fin_cases x <;> decide +kernel

private def gateCount (x : Ray) (l : ℕ) : ℕ := (gateCounts[x.val]!)[l]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem gate_count_correct (x : Ray) : ∀ l : Fin 24,
    (List.ofFn (fun g : HurwitzGateRelation.Gate => if gateLabel x g = l.val then 1 else 0)).sum =
      gateCount x l := by
  fin_cases x <;> decide +kernel

private theorem rational_count (x : Ray) (l : ℕ) (hl : l < 24) :
    (∑ g : HurwitzGateRelation.Gate, if gateLabel x g = l then (1 : ℚ) else 0) =
      (gateCount x l : ℚ) := by
  have h := gate_count_correct x ⟨l, hl⟩
  rw [List.sum_ofFn] at h
  exact_mod_cast h

private theorem observed_label_iff (x y : Ray) (g : HurwitzGateRelation.Gate) :
    canonicalLift (signedEndpoint x g) = rayLift y ↔ gateLabel x g / 2 = y.val := by
  have hsize := (gate_has_short_arc x g).1
  have hlt : gateLabel x g / 2 < 12 := by omega
  rw [gate_label_correct, (signed_lift_canonical ⟨gateLabel x g, hsize⟩).1,
    ray_lift_injective]
  simp [Fin.ext_iff, Nat.mod_eq_of_lt hlt]

private theorem sum_label_weights (x y : Ray) (f : ℕ → ℚ) :
    (∑ g : HurwitzGateRelation.Gate,
      if gateLabel x g / 2 = y.val then f (gateLabel x g) else 0) =
      (gateCount x (2*y.val) : ℚ) * f (2*y.val) +
        (gateCount x (2*y.val + 1) : ℚ) * f (2*y.val + 1) := by
  let l := 2*y.val
  have hlo : l < 24 := by dsimp [l]; omega
  have hhi : l + 1 < 24 := by dsimp [l]; omega
  rw [← rational_count x l hlo, ← rational_count x (l+1) hhi,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hpos : gateLabel x g = l
  · have hdiv : l / 2 = y.val := by dsimp [l]; omega
    simp [hpos, hdiv, l]
  by_cases hneg : gateLabel x g = l + 1
  · have hdiv : (l+1) / 2 = y.val := by dsimp [l]; omega
    simp [hneg, hdiv, l]
  have hdiv : gateLabel x g / 2 ≠ y.val := by dsimp [l] at *; omega
  simp [hdiv, hpos, hneg]

private def labelledCoefficient (y x : TangentIndex) (l : ℕ) : ℚ :=
  let e := signedLift l
  let v := rayLift (tangentRay x)
  dot (rightFrame (rayLift (tangentRay y)) (tangentAxis y))
    (liftSign e • reflection v e (rightFrame v (tangentAxis x)))

private def endpointFromCounts (y x : Ray) : ℚ :=
  ((gateCount x (2*y.val) : ℚ) + (gateCount x (2*y.val+1) : ℚ)) / 4

private def tangentFromCounts (y x : TangentIndex) : ℚ :=
  let l := 2*(tangentRay y).val
  ((gateCount (tangentRay x) l : ℚ) * labelledCoefficient y x l +
    (gateCount (tangentRay x) (l+1) : ℚ) * labelledCoefficient y x (l+1)) / 2

private theorem endpoint_from_counts (y x : Ray) :
    endpointScaled y x = endpointFromCounts y x := by
  change 16 * ((List.ofFn (endpointContribution y x)).sum / 64) = _
  rw [List.sum_ofFn]
  simp only [endpointContribution, observed_label_iff]
  rw [sum_label_weights x y (fun _ => 1)]
  simp only [mul_one, endpointFromCounts]
  ring

private theorem tangent_from_counts (y x : TangentIndex) :
    tangentScaled y x = tangentFromCounts y x := by
  change 32 * ((List.ofFn (tangentContribution y x)).sum / 64) = _
  rw [List.sum_ofFn]
  unfold tangentFromCounts
  have h (g : HurwitzGateRelation.Gate) :
      tangentContribution y x g =
        if gateLabel (tangentRay x) g / 2 = (tangentRay y).val
        then labelledCoefficient y x (gateLabel (tangentRay x) g) else 0 := by
    unfold tangentContribution
    rw [if_congr (observed_label_iff _ _ _) rfl rfl]
    let r := tangentRay x
    let a := tangentAxis x
    let l : Fin 24 := ⟨gateLabel r g, (gate_has_short_arc r g).1⟩
    have hframe := frame_geometry r a a
    have hreflect := signed_lift_geometry r l a hframe.1
      (signed_lift_canonical l).2.2 hframe.2.1 (gate_has_short_arc r g).2
    simp only [transportedFrame, gate_label_correct, labelledCoefficient]
    change (if _ then dot _ (liftSign (signedLift l) •
      transport (rayLift r) (signedLift l) (rightFrame (rayLift r) a)) else 0) = _
    rw [hreflect]
  simp_rw [h]
  rw [sum_label_weights]
  ring

private def integerTable {n : ℕ} (data : Array (Array ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => (data[i.val]!)[j.val]!)

private def castEntries {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℚ :=
  C.map (Int.castRingHom ℚ)

/-- Entrywise conditions for an integral certificate of cubic transfer and trace data. -/
structure TransferChecks {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (t₁ t₂ : ℤ)
    (C D : Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries : ∀ i j, B i j = C i j
  symmetric : ∀ i j, C j i = C i j
  square : ∀ i j, (List.ofFn fun k => C i k * C k j).sum = D i j
  cube : ∀ i j, (List.ofFn fun k => D i k * C k j).sum = 20 * D i j - 64 * C i j
  trace : (List.ofFn fun i => C i i).sum = t₁
  traceSquare : (List.ofFn fun i => D i i).sum = t₂

/-- Integer entry and power checks certify the rational law for any finite square transfer. -/
theorem certify_transfer {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (t₁ t₂ : ℤ) (C D : Matrix (Fin n) (Fin n) ℤ) (h : TransferChecks B t₁ t₂ C D) :
    TransferLaw B t₁ t₂ := by
  have hB : B = castEntries C := Matrix.ext h.entries
  have hs : C ^ 2 = D := by
    ext i j
    rw [pow_two, Matrix.mul_apply, ← List.sum_ofFn]
    exact h.square i j
  have hD : B ^ 2 = castEntries D := by
    rw [hB, ← hs, pow_two, pow_two]
    exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  refine ⟨Matrix.ext (fun i j => ?_), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_apply, h.entries, h.entries, h.symmetric]
  · rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hD, hB]
    unfold castEntries
    rw [← Matrix.map_mul]
    ext i j
    have hd := h.cube i j
    rw [List.sum_ofFn] at hd
    simp only [Matrix.map_apply, Matrix.mul_apply, hd, Int.cast_sub, Int.cast_mul,
      Int.coe_castRingHom, Int.cast_ofNat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [hB]
    have ht := h.trace
    rw [List.sum_ofFn] at ht
    unfold castEntries
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Int.coe_castRingHom,
      ← Int.cast_sum, ht]
  · rw [hD]
    have ht := h.traceSquare
    rw [List.sum_ofFn] at ht
    unfold castEntries
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Int.coe_castRingHom,
      ← Int.cast_sum, ht]

private abbrev PB : Matrix Ray Ray ℤ := integerTable pTable
private abbrev PD : Matrix Ray Ray ℤ := integerTable pTableSq
private abbrev KB : Matrix TangentIndex TangentIndex ℤ := integerTable kTable
private abbrev KD : Matrix TangentIndex TangentIndex ℤ := integerTable kTableSq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem endpoint_matrix_entries (i : Ray) : ∀ j, endpointFromCounts i j = PB i j := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem tangent_matrix_entries (i : TangentIndex) :
    ∀ j, tangentFromCounts i j = KB i j := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem endpoint_checks : TransferChecks endpointScaled 24 288 PB PD where
  entries i j := (endpoint_from_counts i j).trans (endpoint_matrix_entries i j)
  symmetric i := by fin_cases i <;> decide +kernel
  square i := by fin_cases i <;> decide +kernel
  cube i := by fin_cases i <;> decide +kernel
  trace := by decide +kernel
  traceSquare := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 25000000 in
private theorem tangent_checks : TransferChecks tangentScaled 144 1728 KB KD where
  entries i j := (tangent_from_counts i j).trans (tangent_matrix_entries i j)
  symmetric i := by fin_cases i <;> decide +kernel
  square i := by fin_cases i <;> decide +kernel
  cube i := by fin_cases i <;> decide +kernel
  trace := by decide +kernel
  traceSquare := by decide +kernel

/-- The actual scalar transfer at scale 16 has the stated symmetry, cubic and traces. -/
theorem endpoint_certificate : TransferLaw endpointScaled 24 288 :=
  certify_transfer _ _ _ _ _ endpoint_checks

/-- The actual signed tangent transfer at scale 32 has the stated symmetry, cubic and traces. -/
theorem tangent_certificate : TransferLaw tangentScaled 144 1728 :=
  certify_transfer _ _ _ _ _ tangent_checks

end D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
