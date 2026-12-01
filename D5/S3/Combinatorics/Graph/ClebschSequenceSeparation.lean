/- GID: D5/S3/Combinatorics/Graph/ClebschSequenceSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ClebschSequenceSeparation
   mirror-E: none(waiver:structural-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum]
   utility: none
   digest: Łuczak–Polcyn–Reiher Conjecture 5.3 holds via the 16-vertex Clebsch graph. -/
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace D5.S3.Combinatorics.Graph.ClebschSequenceSeparation

open Finset SimpleGraph
open scoped Matrix

/-- Definition 1.1 of Łuczak–Polcyn–Reiher. The filter counts sequence positions. -/
def HasD {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V,
    ∃ y : V, m + 1 ≤ (univ.filter fun i => G.Adj y (x i)).card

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
    ∀ u v : Fin 16, (A * A) u v = (3 • (1 : Matrix (Fin 16) (Fin 16) ℤ) - 2 • A + 2 • J) u v := by
  decide

private theorem maximal_triangle_free :
    Maximal (fun G : SimpleGraph (Fin 16) => G.CliqueFree 3) clebsch := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
    have hzero := adj_sq_entry u v
    rw [clebsch.adjMatrix_mul_apply] at hzero
    have hvu := huv.ne
    have hsum : ∑ z ∈ clebsch.neighborFinset u, A z v = 0 := by
      simpa [Matrix.one_apply, SimpleGraph.adjMatrix_apply, huv, hvu] using hzero
    have hle := single_le_sum (f := fun z => A z v)
      (s := clebsch.neighborFinset u)
      (fun z _ => by simp only [SimpleGraph.adjMatrix_apply]; split <;> omega)
      ((clebsch.mem_neighborFinset u w).mpr huw)
    rw [hsum, clebsch.adjMatrix_apply, if_pos hvw.symm] at hle
    omega
  · intro H hH hle
    intro u v huv
    by_contra hmissing
    have htwo := adj_sq_entry u v
    rw [clebsch.adjMatrix_mul_apply] at htwo
    have hsum : ∑ w ∈ clebsch.neighborFinset u, A w v = 2 := by
      simpa [Matrix.one_apply, SimpleGraph.adjMatrix_apply, hmissing, huv.ne] using htwo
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
        rw [clebsch.adjMatrix_apply, clebsch.adjMatrix_apply, clebsch.adj_comm]
      _ = clebsch.degree v := by
        simp [SimpleGraph.adjMatrix_apply, ← sum_filter, clebsch.neighborFinset_eq_filter,
          ← clebsch.card_neighborFinset_eq_degree]
      _ = 5 := by rw [degree_five]
  simp_rw [hcolumn, mul_sum]

private theorem hasD_three : HasD clebsch 3 := by
  intro m hm hm₃ x
  by_contra! h
  let a : Fin 16 → ℤ := fun v => (univ.filter fun i => x i = v).card
  have ha (v : Fin 16) : 0 ≤ a v := Int.natCast_nonneg _
  have htotal : ∑ v, a v = 3 * (m : ℤ) := by
    exact_mod_cast (show ∑ v : Fin 16, (univ.filter fun i => x i = v).card = 3 * m by
      simpa using sum_card_fiberwise_eq_card_filter univ (univ : Finset (Fin 16)) x)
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
  have hregular : A *ᵥ (1 : Fin 16 → ℤ) = 5 • (1 : Fin 16 → ℤ) := by
    funext v
    rw [clebsch.adjMatrix_mulVec_apply]
    simp [clebsch.card_neighborFinset_eq_degree, degree_five]
  have hJ (v : Fin 16) : (J *ᵥ a) v = 3 * (m : ℤ) := by
    simpa [Matrix.mulVec_apply_eq_sum, J] using htotal
  have hsquare : A * A = 3 • (1 : Matrix (Fin 16) (Fin 16) ℤ) - 2 • A + 2 • J :=
    Matrix.ext adj_sq_entry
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
    have hindicator (v : Fin 16) : b v = if b v = 1 then 1 else 0 := by
      rcases hbinary v with hv | hv <;> simp [hv]
    let B := {v : Fin 16 // b v = 1}
    let K : SimpleGraph B := clebsch.induce {v | b v = 1}
    letI : DecidableRel K.Adj := fun u v =>
      inferInstanceAs (Decidable (clebsch.Adj u.val v.val))
    have hB : Fintype.card B = 3 := by
      have hcast : (Fintype.card B : ℤ) = ∑ v, b v := by
        rw [Fintype.card_subtype]
        simp only [← hbsum] at *
        calc
          ((univ.filter (fun v => b v = 1)).card : ℤ) =
              ∑ v ∈ univ.filter (fun v => b v = 1), (1 : ℤ) := by simp
          _ = ∑ v, b v := by rw [sum_filter]; exact sum_congr rfl fun v _ => (hindicator v).symm
      omega
    have hdegree (v : B) : K.degree v = 1 := by
      have hd : (A *ᵥ b) v.val = 1 := by
        have := hdefect v.val
        have := ha v.val
        have := hAb v.val
        have hv : b v.val = 1 := v.property
        omega
      have heq : (K.degree v : ℤ) = (A *ᵥ b) v.val := by
        rw [← K.card_neighborFinset_eq_degree, clebsch.adjMatrix_mulVec_apply]
        calc
          ((K.neighborFinset v).card : ℤ) =
              ∑ w : B, if clebsch.Adj v.val w.val then (1 : ℤ) else 0 := by
            rw [K.neighborFinset_eq_filter, ← sum_filter]
            simp [K, SimpleGraph.induce]
          _ = ∑ w ∈ (univ.filter fun w : Fin 16 => b w = 1),
              if clebsch.Adj v.val w then (1 : ℤ) else 0 := by
            exact (sum_subtype _ (by simp) _).symm
          _ = ∑ w ∈ clebsch.neighborFinset v.val, b w := by
            rw [clebsch.neighborFinset_eq_filter, sum_filter, sum_filter]
            apply sum_congr rfl
            intro w _
            rw [hindicator w]
            split <;> split <;> simp_all
      omega
    have hhand := K.sum_degrees_eq_twice_card_edges
    simp only [hdegree, sum_const, card_univ, nsmul_eq_mul, mul_one, hB] at hhand
    omega

private def sequenceFour (i : Fin (3 * 4)) : Fin 16 := ⟨i.val + 4, by omega⟩

private theorem sequenceFour_count :
    ∀ y : Fin 16, (univ.filter fun i => clebsch.Adj y (sequenceFour i)).card =
      if y.val < 4 then 3 else 4 := by
  decide

/-- Łuczak–Polcyn–Reiher, *Strong Brandt–Thomassé Theorems*, Conjecture 5.3. -/
theorem luczak_polcyn_reiher_conjecture_5_3 :
    ∃ G : SimpleGraph (Fin 16), Maximal (fun H : SimpleGraph (Fin 16) => H.CliqueFree 3) G ∧
      (letI : DecidableRel G.Adj := Classical.decRel _
       HasD G 3 ∧ ¬ HasD G 4) := by
  refine ⟨clebsch, maximal_triangle_free, ?_⟩
  rw [Subsingleton.elim (Classical.decRel clebsch.Adj) (inferInstance : DecidableRel clebsch.Adj)]
  refine ⟨hasD_three, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := h 4 (by decide) (by decide) sequenceFour
  rw [sequenceFour_count] at hy
  split at hy <;> omega

end D5.S3.Combinatorics.Graph.ClebschSequenceSeparation
