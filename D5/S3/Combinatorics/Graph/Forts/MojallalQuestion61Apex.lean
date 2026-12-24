/- GID: D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex
   mirror-E: none(waiver:finite-certificate-support-for-an-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Ten indexed forts in Mojallal's seed graph force total weight at least ten thirds. -/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# A fort certificate for Mojallal's seed graph

The vertex labels and edges follow Section 3 of [Mojallal, arXiv:2612.08785v1].
The indexed family uses the eight branch forts and two occurrences of the root
fort from Proposition 3.7.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61

open scoped BigOperators
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite

/-! ## The 17-vertex graph D -/

abbrev V17 := Fin 17

/-- The complement of a bit in the two-element branch index. -/
def flip (e : Fin 2) : Fin 2 := ⟨1 - e.val, by omega⟩

/-- The four named vertices in branch `i`, position `e`. -/
def a (i e : Fin 2) : V17 := ⟨1 + 8 * i.val + 4 * e.val, by omega⟩
def p (i e : Fin 2) : V17 := ⟨2 + 8 * i.val + 4 * e.val, by omega⟩
def b (i e : Fin 2) : V17 := ⟨3 + 8 * i.val + 4 * e.val, by omega⟩
def c (i e : Fin 2) : V17 := ⟨4 + 8 * i.val + 4 * e.val, by omega⟩
def root : V17 := 0

/-- An unordered edge with named endpoints. -/
def undirectedEdge (x y u v : V17) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private instance (x y u v : V17) : Decidable (undirectedEdge x y u v) :=
  inferInstanceAs (Decidable ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))

/-- The adjacency relation of the graph in (3.1) of the source paper. -/
def dAdj (x y : V17) : Prop :=
  (∃ i : Fin 2, undirectedEdge x y (a i 0) (a i 1)) ∨
    ∃ i : Fin 2, ∃ e : Fin 2,
      undirectedEdge x y (a i e) (p i e) ∨
      undirectedEdge x y (a i e) (b i e) ∨
      undirectedEdge x y (b i e) (c i e) ∨
      undirectedEdge x y root (a i e) ∨
      undirectedEdge x y root (c i e)

private instance : DecidableRel dAdj := fun x y => by
  unfold dAdj
  infer_instance

/-- The finite simple graph D. -/
def D : SimpleGraph V17 where
  Adj := dAdj
  symm := ⟨by
    intro x y
    revert x y
    decide +kernel⟩
  loopless := ⟨by
    intro x
    revert x
    decide +kernel⟩

instance : DecidableRel D.Adj := inferInstanceAs (DecidableRel dAdj)

/-- The branch vertex order is `a₀,p₀,b₀,c₀,a₁,p₁,b₁,c₁`. -/
def branchVertex (i : Fin 2) (x : Fin 8) : V17 :=
  ⟨1 + 8 * i.val + x.val, by omega⟩

/-- The named local forts in one branch pair. -/
def uFort (i e : Fin 2) : Finset V17 :=
  {a i e, c i e, p i e, p i (flip e)}

def vFort (i e : Fin 2) : Finset V17 :=
  {a i (flip e), c i (flip e), p i (flip e), b i e, c i e}

def rootFort : Finset V17 :=
  {root, b 0 0, b 0 1, b 1 0, b 1 1}

/-- The ten local certificate entries, with the root fort occurring twice. -/
def localCertificate : Fin 10 → Finset V17 :=
  ![uFort 0 0, uFort 0 1, uFort 1 0, uFort 1 1,
    vFort 0 0, vFort 0 1, vFort 1 0, vFort 1 1, rootFort, rootFort]

/-- The exact local incidence loads are 2 on `a` and the root, and 3 on
`p`, `b`, and `c`, as in the ten-fort certificate. -/
def localLoad (v : V17) : Nat :=
  (Finset.univ.filter fun q : Fin 10 => v ∈ localCertificate q).card

/-! ## Full fort weights and the finite certificate inequality -/

/-- A real weighting satisfying every fort inequality. -/
def FeasibleWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F, IsFort G F → 1 ≤ ∑ v ∈ F, w v

/-- The infimum of costs of nonnegative weights satisfying every fort constraint. -/
noncomputable def fractionalZeroForcing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {r | ∃ w : V → ℝ, FeasibleWeight G w ∧ (∑ x : V, w x) = r}

private theorem certificate_sum_bound (w : V17 → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    (∑ q : Fin 10, ∑ v ∈ localCertificate q, w v) ≤ 3 * ∑ v : V17, w v := by
  have hinner (q : Fin 10) :
      (∑ v ∈ localCertificate q, w v) =
        ∑ v : V17, if v ∈ localCertificate q then w v else 0 := by
    symm
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hfactor (v : V17) :
      (∑ q : Fin 10,
          if v ∈ localCertificate q then w v else 0) =
        (localLoad v : ℝ) * w v := by
    calc
      (∑ q : Fin 10,
          if v ∈ localCertificate q then w v else 0) =
          ∑ q : Fin 10,
            (if v ∈ localCertificate q then (1 : ℝ) else 0) *
              w v := by
            apply Finset.sum_congr rfl
            intro q hq
            by_cases h : v ∈ localCertificate q <;> simp [h]
      _ = (∑ q : Fin 10,
            if v ∈ localCertificate q then (1 : ℝ) else 0) *
              w v := by rw [Finset.sum_mul]
      _ = (localLoad v : ℝ) * w v := by
            rw [Finset.sum_boole, localLoad]
  calc
    ∑ q : Fin 10, ∑ v ∈ localCertificate q, w v = ∑ v : V17,
          (localLoad v : ℝ) * w v := by
          simp_rw [hinner]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v hv
          exact hfactor v
    _ ≤ ∑ v : V17, (3 : ℝ) * w v := by
          apply Finset.sum_le_sum
          intro v hv
          apply mul_le_mul_of_nonneg_right
          · have hload : ∀ x : V17, localLoad x ≤ 3 := by decide +kernel
            exact_mod_cast hload v
          · exact hw _
    _ = 3 * ∑ v : V17, w v := by rw [Finset.mul_sum]

/-- The ten certificate inequalities bound the weight in a single copy of D. -/
theorem local_certificate_weight_lower (w : V17 → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcert : ∀ q : Fin 10, (1 : ℝ) ≤ ∑ v ∈ localCertificate q, w v) :
    (10 : ℝ) ≤ 3 * ∑ v : V17, w v := by
  calc
    (10 : ℝ) = ∑ _ : Fin 10, (1 : ℝ) := by simp
    _ ≤ ∑ q : Fin 10, ∑ v ∈ localCertificate q, w v :=
      Finset.sum_le_sum (fun q _ => hcert q)
    _ ≤ 3 * ∑ v : V17, w v := certificate_sum_bound w hw

end D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61
