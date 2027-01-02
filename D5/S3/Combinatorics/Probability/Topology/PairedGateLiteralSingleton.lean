/- GID: D5/S3/Combinatorics/Probability/Topology/PairedGateLiteralSingleton
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/PairedGateLiteralSingleton
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Paired relative degree columns with a common unit budget gate force an exact singleton integral full literal fibre while retaining strictly positive real top support. -/
import D5.S3.Combinatorics.Probability.Topology.MultigradedLiteralFiber
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.PairedGateLiteralSingleton
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.MultigradedLiteralFiber
noncomputable section
set_option autoImplicit false
variable {X : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {R : ∀ i j : Fin 3, X i → X j → Prop} {k r n : ℕ}
variable {C : Chart R k r}

/-- Every relative piece is one of three slots of a gate. The original rows
have paired opposite degrees and the gate slot has zero original degree.
The declaration concerns the actual signed chart; geometry constructing it
from arbitrary presentation words is separate. -/
structure PairedGate (C : Chart R k r) (n : ℕ) where
  index : Fin r ≃ Fin n × Fin 3
  gate : Fin n → Fin k
  gate_injective : Function.Injective gate
  gate_degree : ∀ a b z,
    C.degree (gate a) (index.symm (b,z)) =
      if a=b then (if z=2 then 1 else 2) else 0
  paired_degree : ∀ j, (∀ a, gate a ≠ j) → ∀ a,
    C.degree j (index.symm (a,0)) + C.degree j (index.symm (a,1)) = 0 ∧
    C.degree j (index.symm (a,2)) = 0

variable (G : PairedGate C n)

def markerGrade (j : Fin k) : ℤ := if ∃ a, G.gate a = j then 1 else 0

def integerCoordinates (i : Fin r) : ℤ :=
  if (G.index i).2 = 2 then 1 else 0

def strictCoordinates (i : Fin r) : ℝ :=
  if (G.index i).2 = 2 then 1/2 else 1/8

private theorem reindex_sum {M : Type*} [AddCommMonoid M] (u : Fin r → M) :
    (∑ i, u i) = ∑ a : Fin n, ∑ z : Fin 3, u (G.index.symm (a,z)) := by
  calc
    (∑ i, u i) = ∑ x : Fin n × Fin 3, u (G.index.symm x) :=
      (Equiv.sum_comp G.index.symm u).symm
    _ = _ := Fintype.sum_prod_type (fun x => u (G.index.symm x))

theorem gate_row_int (u : Fin r → ℤ) (a : Fin n) :
    (∑ i, C.degree (G.gate a) i * u i) =
      2*u (G.index.symm (a,0)) + 2*u (G.index.symm (a,1)) + u (G.index.symm (a,2)) := by
  rw [reindex_sum G]
  simp_rw [G.gate_degree]
  rw [Finset.sum_eq_single a]
  · simp [Fin.sum_univ_three]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem singleton_coordinates (u : Fin r → ℤ)
    (hu : ∀ i, 0 ≤ u i)
    (hm : ∀ j, ∑ i, C.degree j i * u i = markerGrade G j) :
    u = integerCoordinates G := by
  funext i
  let a := (G.index i).1
  have h := hm (G.gate a)
  rw [gate_row_int G] at h
  have hmarker : markerGrade G (G.gate a) = 1 := by simp [markerGrade]
  rw [hmarker] at h
  have h0 := hu (G.index.symm (a,0))
  have h1 := hu (G.index.symm (a,1))
  have h2 := hu (G.index.symm (a,2))
  have hz : u (G.index.symm (a,0)) = 0 ∧ u (G.index.symm (a,1)) = 0 ∧
      u (G.index.symm (a,2)) = 1 := by omega
  have hh (z : Fin 3) : u (G.index.symm (a,z)) = integerCoordinates G (G.index.symm (a,z)) := by
    fin_cases z <;> simp [integerCoordinates,hz.1,hz.2.1,hz.2.2]
  simpa [a] using hh (G.index i).2

theorem integer_coordinates_nonneg (i : Fin r) :
    0 ≤ integerCoordinates G i ∧ integerCoordinates G i ≤ 2 := by
  unfold integerCoordinates
  split <;> omega

theorem integer_coordinates_grade (j : Fin k) :
    (∑ i, C.degree j i * integerCoordinates G i) = markerGrade G j := by
  by_cases hj : ∃ a, G.gate a = j
  · obtain ⟨a,rfl⟩ := hj
    rw [gate_row_int G]
    simp [integerCoordinates,markerGrade]
  · have hne : ∀ a, G.gate a ≠ j := by simpa using hj
    rw [reindex_sum G]
    simp_rw [Fin.sum_univ_three, integerCoordinates, Equiv.apply_symm_apply]
    have hh := G.paired_degree j hne
    simp [hh,markerGrade,hj]

theorem strict_coordinates_bounds (i : Fin r) :
    0 < strictCoordinates G i ∧ strictCoordinates G i < 2 := by
  unfold strictCoordinates
  split <;> norm_num

theorem strict_coordinates_grade (j : Fin k) :
    grade C (strictCoordinates G) j = (markerGrade G j : ℝ) := by
  unfold grade
  rw [reindex_sum G]
  by_cases hj : ∃ a, G.gate a = j
  · obtain ⟨a,rfl⟩ := hj
    simp_rw [G.gate_degree]
    rw [Finset.sum_eq_single a]
    · norm_num [Fin.sum_univ_three,strictCoordinates,markerGrade]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · have hne : ∀ a, G.gate a ≠ j := by simpa using hj
    simp [markerGrade,hj]
    apply Finset.sum_eq_zero
    intro a _
    rw [Fin.sum_univ_three]
    have ⟨h1,h2⟩ := G.paired_degree j hne a
    have hh : (C.degree j (G.index.symm (a,0)) : ℝ) +
      (C.degree j (G.index.symm (a,1)) : ℝ) = 0 := by exact_mod_cast h1
    norm_num [strictCoordinates,h2]
    linarith

def integerTable : Cell X → ℝ :=
    extendSupported R (encode C 1 (fun i => (integerCoordinates G i : ℝ)))

def strictTable : Cell X → ℝ :=
    extendSupported R (encode C 1 (strictCoordinates G))

theorem integer_table_valid :
    (∀ x, 0 ≤ integerTable G x) ∧ Integral (integerTable G) ∧
    (∀ e : Row X, marginal (integerTable G) e.1 e.2 =
      target C 1 (fun j => (markerGrade G j : ℝ)) e) := by
  have hb : ∀ i, 0 ≤ (integerCoordinates G i : ℝ) ∧ (integerCoordinates G i : ℝ) ≤ 2*1 := by
    intro i
    exact_mod_cast integer_coordinates_nonneg G i
  refine ⟨extend_supported_nonneg R _ ((box_iff C _ _).2 hb),
    ?_,?_⟩
  · unfold integerTable
    simpa using (integral_encode_iff C 1 (fun i => (integerCoordinates G i : ℝ))).2
      (fun i => ⟨integerCoordinates G i,rfl⟩)
  · intro e
    unfold integerTable
    rw [extend_supported_marginal]
    refine (encoded_rows C 1 _ e).trans ?_
    congr 1
    funext j
    change (∑ i, (C.degree j i : ℝ) * (integerCoordinates G i : ℝ)) = (markerGrade G j : ℝ)
    exact_mod_cast integer_coordinates_grade G j

/-- Whole full table singleton integral reconstruction, not just coordinates. -/
theorem unique_integer_table :
    ∃! w : Cell X → ℝ, (∀ x, 0 ≤ w x) ∧ Integral w ∧
      (∀ e : Row X, marginal w e.1 e.2 = target C 1 (fun j => (markerGrade G j : ℝ)) e) := by
  refine ⟨integerTable G,integer_table_valid G,?_⟩
  intro w hw
  have hm : ∀ e : Row X, marginal w e.1 e.2 = target C ((1:ℤ) : ℝ) (fun j => (markerGrade G j : ℝ)) e := by simpa using hw.2.2
  obtain ⟨u,⟨hb,hg,he⟩,_⟩ := (integer_literal_fibre C 1 (markerGrade G) w hw.1 hw.2.1).1 hm
  rw [singleton_coordinates G u (fun i => (hb i).1) hg] at he
  simpa [integerTable] using he

/-- Strictly positive weight on every literal permitted complete top cell. -/
theorem strict_table_positive (x : TopCell R) :
    0 < strictTable G x.val ∧ strictTable G x.val < 2 := by
  unfold strictTable
  rw [extend_supported_at]
  unfold encode
  split
  · exact strict_coordinates_bounds G _
  · have h := strict_coordinates_bounds G (C.piece x)
    constructor <;> linarith [h.1,h.2]

theorem strict_table_valid :
    (∀ x, 0 ≤ strictTable G x) ∧
    (∀ e : Row X, marginal (strictTable G) e.1 e.2 =
      target C 1 (fun j => (markerGrade G j : ℝ)) e) := by
  have hb : ∀ i, 0 ≤ strictCoordinates G i ∧ strictCoordinates G i ≤ 2*1 := by
    intro i
    have h := strict_coordinates_bounds G i
    constructor <;> linarith [h.1,h.2]
  refine ⟨extend_supported_nonneg R _ ((box_iff C _ _).2 hb),?_⟩
  intro e
  unfold strictTable
  rw [extend_supported_marginal]
  refine (encoded_rows C 1 _ e).trans ?_
  congr 1
  funext j
  exact strict_coordinates_grade G j

end
