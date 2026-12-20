/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/IndexedCube
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube; premises=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover
   digest: The indexed cube computes incident sums and lifts modular separation to real scores. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal

abbrev Vertex := Fin 8
abbrev Edge := Fin 12
abbrev Residue := Fin 13
abbrev Labeling := Edge → ℕ

def ends (e : Edge) : Vertex × Vertex :=
  (#v[(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
    (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Vector (Vertex × Vertex) 12).get e

def incident (v : Vertex) (e : Edge) : Bool :=
  v == (ends e).1 || v == (ends e).2

def incidentSum (l : Labeling) (v : Vertex) : ℕ :=
  ∑ e : Edge, if incident v e then l e else 0

def valid (l : Labeling) : Prop :=
  Function.Injective l ∧ ∀ e, 1 ≤ l e ∧ l e ≤ 12

def residue (n : ℤ) : Residue :=
  ⟨(n % 13).toNat, by
    have hlo := Int.emod_nonneg n (by decide : (13 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 13)
    omega⟩

private theorem residue_nat (n : ℕ) : residue (n : ℤ) = Fin.ofNat 13 n := by
  apply Fin.ext
  simp [residue, Int.toNat_emod]

private theorem residue_add (a b : ℤ) : residue (a + b) = residue a + residue b := by
  apply Fin.ext
  change ((a + b) % 13).toNat = ((a % 13).toNat + (b % 13).toNat) % 13
  have ha := Int.emod_nonneg a (by decide : (13 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by decide : (13 : ℤ) ≠ 0)
  rw [Int.add_emod]
  rw [Int.toNat_emod (Int.add_nonneg ha hb) (by decide : (0 : ℤ) ≤ 13)]
  rw [Int.toNat_add ha hb]
  rfl

def normalized (w : Vertex → ℤ) (v : Vertex) : Residue :=
  residue (w v - w 0)

@[simp] theorem normalized_zero (w : Vertex → ℤ) : normalized w 0 = 0 := by
  simp [normalized, residue]

def separates (r : Vertex → Residue) (l : Labeling) : Prop :=
  Function.Injective fun v => r v + Fin.ofNat 13 (incidentSum l v)

private theorem integer_bridge (w : Vertex → ℤ) (l : Labeling) (h : separates (normalized w) l) :
    Function.Injective fun v => w v + (incidentSum l v : ℤ) := by
  intro i j hij
  apply h
  change residue (w i - w 0) + Fin.ofNat 13 (incidentSum l i) =
    residue (w j - w 0) + Fin.ofNat 13 (incidentSum l j)
  rw [← residue_nat, ← residue_nat, ← residue_add, ← residue_add]
  congr 1
  change w i + (incidentSum l i : ℤ) = w j + (incidentSum l j : ℤ) at hij
  omega

theorem real_bridge (w : Vertex → ℝ) (l : Labeling)
    (h : separates (normalized fun v => ⌊w v⌋) l) :
    Function.Injective fun v => w v + (incidentSum l v : ℝ) := by
  intro i j hij
  apply integer_bridge (fun v => ⌊w v⌋) l h
  change ⌊w i⌋ + (incidentSum l i : ℤ) = ⌊w j⌋ + (incidentSum l j : ℤ)
  rw [← Int.floor_add_intCast, ← Int.floor_add_intCast]
  simpa only [Int.cast_natCast] using congrArg Int.floor hij

def triple (v : Vertex) : Edge × Edge × Edge :=
  (#v[(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 5, 7),
      (2, 8, 9), (4, 8, 10), (6, 9, 11), (7, 10, 11)] :
    Vector (Edge × Edge × Edge) 8).get v

def fastSum (l : Labeling) (v : Vertex) : ℕ :=
  let (a, b, c) := triple v
  l a + l b + l c

set_option maxHeartbeats 1000000 in
theorem incidentSum_eq_fastSum (l : Labeling) (v : Vertex) :
    incidentSum l v = fastSum l v := by
  fin_cases v <;>
    simp (disch := decide) [incidentSum, Fin.sum_univ_succ, incident, ends, fastSum, triple, Vector.get, Nat.add_assoc]

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
