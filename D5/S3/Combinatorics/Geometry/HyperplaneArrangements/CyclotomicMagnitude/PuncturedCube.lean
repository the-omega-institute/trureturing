/- GID: D5/S3/Combinatorics/Geometry/HyperplaneArrangements/CyclotomicMagnitude/PuncturedCube
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/HyperplaneArrangements/CyclotomicMagnitude/PuncturedCube
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Hamming geodesics and similarity rows of the four-cube with both constant patterns removed. -/
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

open scoped BigOperators
open Finset SimpleGraph

namespace KoizumiLiu

/-- The positive slots in the four dependent coordinates. -/
def Base := {s : Finset (Fin 4) // 0 < s.card ∧ s.card < 4}

instance : DecidableEq Base := inferInstanceAs (DecidableEq {s : Finset (Fin 4) // _})
instance : Fintype Base := inferInstanceAs (Fintype {s : Finset (Fin 4) // _})

abbrev Cube (t : ℕ) := Fin t → Bool

def baseSign (s : Base) (i : Fin 4) : Bool := decide (i ∈ s.val)

private theorem baseSign_injective : Function.Injective baseSign := by
  intro s u h
  apply Subtype.ext
  ext i
  have hi := congrFun h i
  simpa [baseSign, decide_eq_decide] using hi

def hammingGraph {α ι : Type} [Fintype ι] [DecidableEq α] (sign : α → ι → Bool) :
    SimpleGraph α where
  Adj x y := hammingDist (sign x) (sign y) = 1
  symm.symm x y := hammingDist_comm (sign x) (sign y) ▸ id
  loopless.irrefl x := by simp

instance {α ι : Type} [Fintype ι] [DecidableEq α] (sign : α → ι → Bool) :
    DecidableRel (hammingGraph sign).Adj := fun _ _ => inferInstanceAs (Decidable (_ = (1 : ℕ)))

abbrev baseGraph : SimpleGraph Base := hammingGraph baseSign
abbrev cubeGraph (t : ℕ) : SimpleGraph (Cube t) := hammingGraph id
abbrev modelGraph (t : ℕ) : SimpleGraph (Base × Cube t) := baseGraph □ cubeGraph t

private theorem hammingGraph_edist {α ι : Type} [Fintype ι] [DecidableEq α]
    (sign : α → ι → Bool) (hinj : Function.Injective sign)
    (step : ∀ x y, 0 < hammingDist (sign x) (sign y) →
      ∃ z, (hammingGraph sign).Adj x z ∧
        hammingDist (sign z) (sign y) + 1 = hammingDist (sign x) (sign y))
    (x y : α) :
    (hammingGraph sign).edist x y = (hammingDist (sign x) (sign y) : ℕ∞) := by
  have lower {u v : α} (p : (hammingGraph sign).Walk u v) :
      hammingDist (sign u) (sign v) ≤ p.length := by
    induction p with
    | nil => simp
    | @cons u w v huw p ih =>
      have h := hammingDist_triangle (sign u) (sign w) (sign v)
      change hammingDist (sign u) (sign w) = 1 at huw
      simp only [Walk.length_cons]
      omega
  have upper (n : ℕ) (u : α) (hn : hammingDist (sign u) (sign y) = n) :
      ∃ p : (hammingGraph sign).Walk u y, p.length = n := by
    induction n generalizing u with
    | zero =>
      have he := hinj (hammingDist_eq_zero.mp hn)
      subst u
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      obtain ⟨z, huz, hz⟩ := step u y (by omega)
      obtain ⟨p, hp⟩ := ih z (by omega)
      exact ⟨.cons huz p, by simp [hp]⟩
  obtain ⟨p, hp⟩ := upper _ x rfl
  obtain ⟨w, hw⟩ := p.reachable.exists_walk_length_eq_edist
  apply le_antisymm
  · exact hp ▸ edist_le p
  · rw [← hw]
    exact_mod_cast lower w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseStep : ∀ x y : Base, 0 < hammingDist (baseSign x) (baseSign y) →
    ∃ z : Base, baseGraph.Adj x z ∧
      hammingDist (baseSign z) (baseSign y) + 1 = hammingDist (baseSign x) (baseSign y) := by
  decide

private theorem cubeStep (t : ℕ) (x y : Cube t) (h : 0 < hammingDist x y) :
    ∃ z : Cube t, (cubeGraph t).Adj x z ∧ hammingDist z y + 1 = hammingDist x y := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp h)
  let z := Function.update x i (y i)
  refine ⟨z, ?_, ?_⟩
  · change hammingDist x z = 1
    have he : (univ.filter fun j => x j ≠ z j) = {i} := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [z, hi]
      · simp [z, Function.update_of_ne hj, hj]
    simp [hammingDist, he]
  · have he : (univ.filter fun j => z j ≠ y j) =
        (univ.filter fun j => x j ≠ y j).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [z]
      · simp [z, Function.update_of_ne hj, hj]
    unfold hammingDist
    rw [he]
    exact card_erase_add_one (by simp [hi])

/-- The graph metric counts sign disagreements in each of the independent factors. -/
theorem modelGraph_dist (t : ℕ) (x y : Base × Cube t) :
    (modelGraph t).dist x y =
      hammingDist (baseSign x.1) (baseSign y.1) + hammingDist x.2 y.2 := by
  rw [SimpleGraph.dist, edist_boxProd,
    hammingGraph_edist baseSign baseSign_injective baseStep,
    hammingGraph_edist id Function.injective_id (cubeStep t), ← Nat.cast_add]
  simp

/-- The size-one and size-two vertices in the punctured cube have unequal degree. -/
theorem modelGraph_nontransitive (t : ℕ) :
    ¬ ∀ x y : Base × Cube t, ∃ e : modelGraph t ≃g modelGraph t, e x = y := by
  let s : Base := ⟨{0}, by decide⟩
  let u : Base := ⟨{0, 1}, by decide⟩
  let z : Cube t := fun _ => false
  have hs : baseGraph.degree s = 3 := by decide
  have hu : baseGraph.degree u = 4 := by decide
  intro h
  obtain ⟨e, he⟩ := h (s, z) (u, z)
  have hd := e.degree_eq (s, z)
  rw [he, degree_boxProd, degree_boxProd, hs, hu] at hd
  omega

/-- The two rows of the compressed similarity matrix, with the size-two class second. -/
def middle (s : Base) : Bool := decide (s.val.card = 2)

private def countAt (s : Base) (b : Bool) (k : Fin 5) : ℕ :=
  (univ.filter fun u : Base => middle u = b ∧ hammingDist (baseSign s) (baseSign u) = k).card

private def rowCoefficients (a b : Bool) : Fin 5 → ℕ :=
  if a then
    if b then ![1, 0, 4, 0, 1] else ![0, 4, 0, 4, 0]
  else
    if b then ![0, 3, 0, 3, 0] else ![1, 0, 6, 0, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem countAt_eq : ∀ (s : Base) (b : Bool) (k : Fin 5),
    countAt s b k = rowCoefficients (middle s) b k := by decide

theorem base_row {R : Type*} [CommSemiring R] (q : R) (s : Base) (b : Bool) :
    ∑ u : Base, if middle u = b then q ^ hammingDist (baseSign s) (baseSign u) else 0 =
      if middle s then
        if b then 1 + 4 * q ^ 2 + q ^ 4 else 4 * q + 4 * q ^ 3
      else
        if b then 3 * q + 3 * q ^ 3 else 1 + 6 * q ^ 2 + q ^ 4 := by
  calc
    _ = ∑ k : Fin 5, ∑ u : Base,
          if middle u = b ∧ hammingDist (baseSign s) (baseSign u) = k then q ^ (k : ℕ)
          else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      let d : Fin 5 := ⟨hammingDist (baseSign s) (baseSign u),
        Nat.lt_succ_of_le (hammingDist_le_card_fintype _ _)⟩
      by_cases h : middle u = b
      · rw [if_pos h, sum_eq_single d]
        · simp [d, h]
        · intro k _ hk
          have hne : hammingDist (baseSign s) (baseSign u) ≠ (k : ℕ) :=
            fun he => hk (Fin.ext he.symm)
          simp [hne]
        · simp
      · simp [h]
    _ = ∑ k : Fin 5, (countAt s b k : R) * q ^ (k : ℕ) := by
      apply sum_congr rfl
      intro k _
      simp [countAt, sum_filter]
    _ = _ := by
      simp_rw [countAt_eq]
      cases ha : middle s <;> cases b <;> simp [ha, rowCoefficients, Fin.sum_univ_succ]

theorem base_class_count (b : Bool) :
    (univ.filter fun s : Base => middle s = b).card = if b then 6 else 8 := by
  cases b <;> decide

theorem cube_row {R : Type*} [CommSemiring R] (q : R) (t : ℕ) (x : Cube t) :
    ∑ y : Cube t, q ^ hammingDist x y = (1 + q) ^ t := by
  classical
  have factor (y : Cube t) : q ^ hammingDist x y =
      ∏ i, if x i = y i then 1 else q := by
    unfold hammingDist
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h]
  simp_rw [factor]
  rw [← Fintype.prod_sum]
  have bit (i : Fin t) : (∑ b : Bool, if x i = b then 1 else q) = 1 + q := by
    cases h : x i <;> simp [h, Fintype.sum_bool, add_comm]
  simp [bit]

end KoizumiLiu
