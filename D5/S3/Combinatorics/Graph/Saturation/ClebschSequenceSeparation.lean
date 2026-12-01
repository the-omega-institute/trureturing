/- GID: D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix]
   utility: none
   digest: Łuczak–Polcyn–Reiher Conjecture 5.3 holds via the 16-vertex Clebsch graph. -/
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The Clebsch graph separates the sequence properties D₃ and D₄ of
Łuczak, Polcyn, and Reiher, arXiv:2406.10745v1. -/

namespace D5.S3.Combinatorics.Graph.Saturation.ClebschSequenceSeparation

open Finset SimpleGraph
open scoped Matrix

/-- Definition 1.1 of Łuczak–Polcyn–Reiher. The filter counts sequence positions. -/
def HasD {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V,
    ∃ y : V, m + 1 ≤ (univ.filter fun i => G.Adj y (x i)).card

private theorem hasD_iff {V : Type*} (G : SimpleGraph V) [d : DecidableRel G.Adj] (k : ℕ) :
    HasD G k ↔ ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V,
      ∃ y : V, m + 1 ≤ (univ.filter fun i => G.Adj y (x i)).card := by
  unfold HasD
  rw [Subsingleton.elim (Classical.decRel G.Adj) d]

private def step (u v : Fin 16) : Prop :=
  u.val ^^^ v.val ∈ ({1, 2, 4, 8, 15} : Finset ℕ)

private instance : DecidableRel step := fun u v =>
  inferInstanceAs (Decidable (u.val ^^^ v.val ∈ ({1, 2, 4, 8, 15} : Finset ℕ)))

private def clebsch : SimpleGraph (Fin 16) where
  Adj := step
  symm := ⟨by
    intro u v
    have h : ∀ i j : Fin 16, step i j → step j i := by decide
    exact h u v⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel clebsch.Adj := inferInstanceAs (DecidableRel step)

private abbrev A : Matrix (Fin 16) (Fin 16) ℤ := clebsch.adjMatrix ℤ

private abbrev J : Matrix (Fin 16) (Fin 16) ℤ := fun _ _ => 1

private theorem degree_five : ∀ v : Fin 16, clebsch.degree v = 5 := by decide

private theorem adj_sq_entry :
    ∀ u v : Fin 16, (A * A) u v = 3 * (if u = v then 1 else 0) - 2 * A u v + 2 := by
  have certificate : ∀ u v : Fin 16, (∑ w : Fin 16,
      (if step u w then (1 : ℤ) else 0) * (if step w v then 1 else 0)) =
        3 * (if u = v then 1 else 0) - 2 * (if step u v then 1 else 0) + 2 := by
    decide
  exact certificate

private theorem maximal_triangle_free :
    Maximal (fun G : SimpleGraph (Fin 16) => G.CliqueFree 3) clebsch := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
    have hzero := adj_sq_entry u v
    rw [clebsch.adjMatrix_mul_apply] at hzero
    have hsum : ∑ z ∈ clebsch.neighborFinset u, A z v = 0 := by
      rw [hzero]
      simp [A, SimpleGraph.adjMatrix_apply, huv, huv.ne]
    have hle := single_le_sum (f := fun z => A z v)
      (s := clebsch.neighborFinset u)
      (fun z _ => by simp only [SimpleGraph.adjMatrix_apply]; split <;> omega)
      ((clebsch.mem_neighborFinset u w).mpr huw)
    rw [hsum] at hle
    simp only [A, SimpleGraph.adjMatrix_apply, ite_eq_left hvw.symm] at hle
    omega
  · intro H hH hle u v huv
    by_contra hmissing
    have htwo := adj_sq_entry u v
    rw [clebsch.adjMatrix_mul_apply] at htwo
    have hsum : ∑ w ∈ clebsch.neighborFinset u, A w v = 2 := by
      rw [htwo]
      simp [A, SimpleGraph.adjMatrix_apply, hmissing, huv.ne]
    have hcommon : ∃ w ∈ clebsch.neighborFinset u, clebsch.Adj w v := by
      by_contra! h
      have hzero : ∑ w ∈ clebsch.neighborFinset u, A w v = 0 :=
        sum_eq_zero fun w hw => by simp [SimpleGraph.adjMatrix_apply, h w hw]
      omega
    obtain ⟨w, hw, hwv⟩ := hcommon
    exact hH {u, v, w} (is3Clique_triple_iff.mpr
      ⟨huv, hle ((clebsch.mem_neighborFinset u w).mp hw), hle hwv.symm⟩)

private theorem sum_mulVec (c : Fin 16 → ℤ) : ∑ v, (A *ᵥ c) v = 5 * ∑ v, c v := by
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have hcolumn (v : Fin 16) : ∑ u, A u v = 5 := by
    calc
      ∑ u, A u v = ∑ u, A v u := by
        apply sum_congr rfl
        intro u _
        simp only [A, SimpleGraph.adjMatrix_apply]
        by_cases h : clebsch.Adj u v
        · simp only [ite_eq_left h, ite_eq_left h.symm]
        · have h' : ¬ clebsch.Adj v u := fun hvu => h hvu.symm
          simp only [ite_eq_right h, ite_eq_right h']
      _ = clebsch.degree v := by
        simp [SimpleGraph.adjMatrix_apply, clebsch.neighborFinset_eq_filter,
          ← clebsch.card_neighborFinset_eq_degree]
      _ = 5 := by simp [degree_five]
  simp_rw [hcolumn, mul_sum]

private theorem support_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℤ) (hb : ∀ v, b v = 0 ∨ b v = 1)
    (hdeg : ∀ v, b v = 1 → (∑ w ∈ G.neighborFinset v, b w) = 1) :
    ∃ n : ℕ, (∑ v, b v) = 2 * (n : ℤ) := by
  classical
  have indicator (v : V) : b v = if b v = 1 then 1 else 0 := by
    rcases hb v with h | h <;> simp [h]
  let B := {v : V // b v = 1}
  let K := G.induce {v | b v = 1}
  have hcard : (Fintype.card B : ℤ) = ∑ v, b v := by
    rw [Fintype.card_subtype]
    calc
      ((univ.filter (fun v => b v = 1)).card : ℤ) =
          ∑ v ∈ univ.filter (fun v => b v = 1), (1 : ℤ) := by simp
      _ = ∑ v, b v := by
        rw [sum_filter]
        exact sum_congr rfl fun v _ => (indicator v).symm
  have hdegree (v : B) : K.degree v = 1 := by
    have heq : (K.degree v : ℤ) = ∑ w ∈ G.neighborFinset v.val, b w := by
      rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter]
      calc
        ((univ.filter fun w : B => K.Adj v w).card : ℤ) =
            ∑ w : B, if G.Adj v.val w.val then (1 : ℤ) else 0 := by
          rw [← sum_filter]
          simp [K, SimpleGraph.induce]
        _ = ∑ w ∈ (univ.filter fun w : V => b w = 1),
            if G.Adj v.val w then (1 : ℤ) else 0 := by
          exact (sum_subtype (p := fun w => b w = 1) _ (fun w => by simp)
            (fun w => if G.Adj v.val w then (1 : ℤ) else 0)).symm
        _ = ∑ w ∈ G.neighborFinset v.val, b w := by
          rw [G.neighborFinset_eq_filter, sum_filter, sum_filter]
          apply sum_congr rfl
          intro w _
          by_cases h : G.Adj v.val w
          · simp only [ite_eq_left h]
            exact (indicator w).symm
          · simp only [ite_eq_right h, ite_self]
    exact_mod_cast heq.trans (hdeg v.val v.property)
  use K.edgeFinset.card
  rw [← hcard]
  have hand := K.sum_degrees_eq_twice_card_edges
  simp only [hdegree, sum_const, card_univ, nsmul_eq_mul, mul_one] at hand
  exact_mod_cast hand

private theorem hasD_three : HasD clebsch 3 := by
  apply (hasD_iff clebsch 3).mpr
  intro m hm hm₃ x
  by_contra! h
  let a : Fin 16 → ℤ := fun v => (univ.filter fun i => x i = v).card
  have ha (v : Fin 16) : 0 ≤ a v := Int.natCast_nonneg _
  have htotal : ∑ v, a v = 3 * (m : ℤ) := by
    simpa only [a, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, mem_univ, filter_true,
      card_univ, Fintype.card_fin] using congrArg (fun n : ℕ => (n : ℤ))
        (sum_card_fiberwise_eq_card_filter univ (univ : Finset (Fin 16)) x)
  have hcount (v : Fin 16) :
      (A *ᵥ a) v = ((univ.filter fun i => clebsch.Adj v (x i)).card : ℤ) := by
    rw [clebsch.adjMatrix_mulVec_apply]
    simpa only [a, Nat.cast_sum, clebsch.mem_neighborFinset] using
      congrArg (fun n : ℕ => (n : ℤ))
        (sum_card_fiberwise_eq_card_filter univ (clebsch.neighborFinset v) x)
  let b : Fin 16 → ℤ := (m : ℤ) • (1 : Fin 16 → ℤ) - A *ᵥ a
  have hb (v : Fin 16) : 0 ≤ b v := by
    have hv := h v
    simp only [b, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hcount]
    omega
  have hbsum : ∑ v, b v = (m : ℤ) := by
    simp only [b, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_mulVec, htotal]
    omega
  have hAb (v : Fin 16) : 0 ≤ (A *ᵥ b) v := by
    rw [clebsch.adjMatrix_mulVec_apply]
    exact sum_nonneg fun w _ => hb w
  have hregular : A *ᵥ (1 : Fin 16 → ℤ) = (5 : ℤ) • (1 : Fin 16 → ℤ) := by
    funext v
    rw [clebsch.adjMatrix_mulVec_apply]
    simp [clebsch.card_neighborFinset_eq_degree, degree_five]
  have hJ (v : Fin 16) : (J *ᵥ a) v = 3 * (m : ℤ) := by
    simpa [Matrix.mulVec_apply_eq_sum, J] using htotal
  have hsquare : A * A =
      (3 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) - (2 : ℤ) • A + (2 : ℤ) • J := by
    ext u v
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, J, mul_one] using adj_sq_entry u v
  have hdefect (v : Fin 16) : 3 * a v + 2 * b v + (A *ᵥ b) v = (m : ℤ) := by
    simp only [b, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsquare,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hregular,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, hJ, smul_eq_mul]
    omega
  by_cases hm₂ : m < 3
  · have hazero (v : Fin 16) : a v = 0 := by
      have := hdefect v
      have := ha v
      have := hb v
      have := hAb v
      omega
    simp [hazero] at htotal
    omega
  · have hm_eq : m = 3 := by omega
    have hbinary (v : Fin 16) : b v = 0 ∨ b v = 1 := by
      have := hdefect v
      have := ha v
      have := hb v
      have := hAb v
      omega
    have hBdeg (v : Fin 16) (hv : b v = 1) :
        ∑ w ∈ clebsch.neighborFinset v, b w = 1 := by
      rw [← clebsch.adjMatrix_mulVec_apply]
      change (A *ᵥ b) v = 1
      have := hdefect v
      have := ha v
      have := hAb v
      omega
    obtain ⟨n, hn⟩ := support_degree_sum clebsch b hbinary hBdeg
    omega

private def sequenceFour (i : Fin (3 * 4)) : Fin 16 := ⟨i.val + 4, by omega⟩

private theorem sequenceFour_count :
    ∀ y : Fin 16, (univ.filter fun i => clebsch.Adj y (sequenceFour i)).card =
      if y.val < 4 then 3 else 4 := by
  decide

/-- Łuczak–Polcyn–Reiher, *Strong Brandt–Thomassé Theorems*, Conjecture 5.3. -/
theorem luczak_polcyn_reiher_conjecture_5_3 :
    ∃ G : SimpleGraph (Fin 16), Maximal (fun H : SimpleGraph (Fin 16) => H.CliqueFree 3) G ∧
      HasD G 3 ∧ ¬ HasD G 4 := by
  refine ⟨clebsch, maximal_triangle_free, hasD_three, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := (hasD_iff clebsch 4).mp h 4 (by decide) (by decide) sequenceFour
  rw [sequenceFour_count] at hy
  split at hy <;> omega

end D5.S3.Combinatorics.Graph.Saturation.ClebschSequenceSeparation
