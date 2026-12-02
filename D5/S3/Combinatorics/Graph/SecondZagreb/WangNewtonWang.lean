/- GID: D5/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SecondZagreb/WangNewtonWang
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The balanced book is the unique second Zagreb maximizer at the explicit threshold. -/

import D5.S3.Combinatorics.Graph.SecondZagreb.ExteriorExclusion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The balanced book is the unique second Zagreb maximizer at the explicit threshold. -/

namespace WangNewtonWang

section Classification

open Matrix Finset

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem degree_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : V) : degree H (e i) = degree G i := by
  classical
  unfold degree
  exact_mod_cast e.degree_eq i

private theorem graphExcess_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphExcess G = graphExcess H := by
  classical
  unfold graphExcess
  rw [e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

variable [DecidableEq V] [DecidableEq W]

private theorem zagrebRadius_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    zagrebRadius G = zagrebRadius H := by
  classical
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv.symm
  have he : E ((zagreb H).map (algebraMap ℝ ℂ)) = (zagreb G).map (algebraMap ℝ ℂ) := by
    ext i j
    change algebraMap ℝ ℂ (zagreb H (e i) (e j)) = algebraMap ℝ ℂ (zagreb G i j)
    simp [zagreb, weightedAdj, e.map_adj_iff, degree_eq_of_iso e]
  unfold zagrebRadius
  rw [← he, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq E]

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- A graph with an adjacent vertex cover of size two and no isolated
vertices is a two-hub graph. The isomorphism identifies both hubs. -/
private theorem exists_hubGraph_iso [Nontrivial V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hc : G.Connected) (hz : exteriorEdges G u v = 0) :
    ∃ r a b : ℕ, ∃ e : hubGraph r a b ≃g G,
      e (Sum.inl 0) = u ∧ e (Sum.inl 1) = v := by
  classical
  let O := OutsideVertex u v
  have hno := (exteriorEdges_eq_zero_iff G u v).mp hz
  have hcover (i : O) : G.Adj u i.val ∨ G.Adj v i.val := by
    have hd := hc.preconnected.degree_pos_of_nontrivial i.val
    obtain ⟨j, hj⟩ := (G.degree_pos_iff_exists_adj i.val).mp hd
    by_cases hju : j = u
    · exact Or.inl (hju ▸ hj.symm)
    by_cases hjv : j = v
    · exact Or.inr (hjv ▸ hj.symm)
    exact (hno i.val i.property j (mem_outsideVertices.mpr ⟨hju, hjv⟩) hj).elim
  let Both := {i : O // G.Adj u i.val ∧ G.Adj v i.val}
  let Left := {i : O // G.Adj u i.val ∧ ¬ G.Adj v i.val}
  let Right := {i : O // ¬ G.Adj u i.val}
  let split : Both ⊕ Left ≃ {i : O // G.Adj u i.val} :=
    (Equiv.sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun i : O => G.Adj u i.val)
        (fun i : O => G.Adj v i.val)).symm
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun i : O => G.Adj u i.val)
        (fun i : O => ¬ G.Adj v i.val)).symm).trans
      (Equiv.sumCompl (fun i : {i : O // G.Adj u i.val} => G.Adj v i.val.val))
  let outside : Both ⊕ (Left ⊕ Right) ≃ O :=
    (Equiv.sumAssoc Both Left Right).symm.trans
      ((Equiv.sumCongr split (Equiv.refl Right)).trans
        (Equiv.sumCompl (fun i : O => G.Adj u i.val)))
  let r := Fintype.card Both
  let a := Fintype.card Left
  let b := Fintype.card Right
  let eB : Fin r ≃ Both := (Fintype.equivFin Both).symm
  let eL : Fin a ≃ Left := (Fintype.equivFin Left).symm
  let eR : Fin b ≃ Right := (Fintype.equivFin Right).symm
  let parts := Equiv.sumCongr eB (Equiv.sumCongr eL eR)
  let e : HubVertex r a b ≃ V :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (parts.trans outside)).trans (hubOutsideEquiv huv.ne)
  have e_hub (i : Fin 2) : e (.inl i) = hubVertex u v i := rfl
  have e_both (i : Fin r) : e (.inr (.inl i)) = (eB i).val.val := rfl
  have e_left (i : Fin a) : e (.inr (.inr (.inl i))) = (eL i).val.val := rfl
  have e_right (i : Fin b) : e (.inr (.inr (.inr i))) = (eR i).val.val := rfl
  have outside_mem (i : Fin r ⊕ (Fin a ⊕ Fin b)) : e (.inr i) ∈ outsideVertices u v :=
    (outside (parts i)).property
  have hub_adj (i : Fin 2) (j : Fin r ⊕ (Fin a ⊕ Fin b)) :
      G.Adj (e (.inl i)) (e (.inr j)) ↔ (hubGraph r a b).Adj (.inl i) (.inr j) := by
    rcases fin_two_cases i with rfl | rfl <;> rcases j with j | (j | j)
    all_goals rw [e_hub]
    · rw [e_both]
      simpa [hubVertex, hubGraph] using (eB j).property.1
    · rw [e_left]
      simpa [hubVertex, hubGraph] using (eL j).property.1
    · rw [e_right]
      simpa [hubVertex, hubGraph] using (eR j).property
    · rw [e_both]
      simpa [hubVertex, hubGraph] using (eB j).property.2
    · rw [e_left]
      simpa [hubVertex, hubGraph] using (eL j).property.2
    · rw [e_right]
      simpa [hubVertex, hubGraph] using (hcover (eR j).val).resolve_left (eR j).property
  refine ⟨r, a, b, ⟨e, ?_⟩, rfl, rfl⟩
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · rw [e_hub, e_hub]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp [hubVertex, hubGraph, huv, huv.symm]
  · exact hub_adj i j
  · rw [G.adj_comm, (hubGraph r a b).adj_comm]
    exact hub_adj j i
  · rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      exact iff_false_intro (hno _ (outside_mem _) _ (outside_mem _))

end Classification

section Determinant

/-- The determinant of the two-hub reduction, with hub degree sum `s`
and hub degree product `p`. The variable `l` is the spectral parameter. -/
private def hubPolynomial (q s l p : ℝ) : ℝ :=
  l^4 - (p^2 - (3*s + 6*q - 2)*p + s^3 + (3*q-1)*s^2)*l^2
      - 8*q*p^2*l + p^2*(p + (3*q-1)*s + (3*q-1)^2 - 16*q^2)

private theorem hubPolynomial_eq_det (q l a b : ℝ) :
    hubPolynomial q (a+b) l (a*b) =
      (l^2 - a^2*(a+3*q-1))*(l^2 - b^2*(b+3*q-1)) -
        ((l+4*q)*(a*b))^2 := by
  unfold hubPolynomial
  ring

/-- Strict decrease between any two feasible products below the spectral
parameter. The bound on the sum depends only on the cyclomatic number. -/
private theorem hubPolynomial_strictAnti {q s l p P : ℝ}
    (hq : 3 ≤ q) (hs : 4*(q+1) ≤ s)
    (hp : (q+1)*(s-q-1) ≤ p) (hpP : p < P) (hPl : P ≤ l) :
    hubPolynomial q s l P < hubPolynomial q s l p := by
  have hs0 : 0 < s := by linarith
  have hps : 3*s ≤ p := by
    have h₁ := mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ s-q-1 by linarith)
    have h₂ : 0 ≤ s-4*(q+1) := sub_nonneg.mpr hs
    nlinarith only [hp, h₁, h₂]
  have hp0 : 0 ≤ p := by linarith
  have hP0 : 0 < P := lt_of_le_of_lt hp0 hpP
  have hsum0 : 0 < P+p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hfirst : 0 ≤ P+p-3*s-6*q+2 := by linarith
  have hconst : (3*q-1)*s + (3*q-1)^2 - 16*q^2 ≤ q*P := by
    have h₁ := mul_nonneg hq0 (show 0 ≤ P-3*s by linarith)
    nlinarith only [h₁, sq_nonneg q, hq, hs0]
  have hquad : P^2+P*p+p^2 ≤ 2*P*(P+p) := by
    nlinarith only [sq_nonneg P, mul_nonneg hp0 (show 0 ≤ P-p by linarith)]
  have hqP : 0 < q*P := mul_pos (by linarith) hP0
  have hnegative : (2+q)*P < 8*q*l := by
    have h₁ := mul_nonneg hq0 (sub_nonneg.mpr hPl)
    have h₂ := mul_pos (show 0 < 7*q-2 by linarith) hP0
    nlinarith only [h₁, h₂]
  have hfactor : -(P+p-3*s-6*q+2)*l^2 - 8*q*(P+p)*l +
      (P^2+P*p+p^2) + ((3*q-1)*s+(3*q-1)^2-16*q^2)*(P+p) < 0 := by
    have h₁ := mul_nonneg hfirst (sq_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_right hconst hsum0.le
    have h₃ := mul_lt_mul_of_pos_right hnegative hsum0
    nlinarith only [h₁, h₂, h₃, hquad]
  have hdiff : hubPolynomial q s l P - hubPolynomial q s l p =
      (P-p)* (-(P+p-3*s-6*q+2)*l^2 - 8*q*(P+p)*l +
      (P^2+P*p+p^2) + ((3*q-1)*s+(3*q-1)^2-16*q^2)*(P+p)) := by
    unfold hubPolynomial
    ring
  exact sub_neg.mp (hdiff ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hpP) hfactor)

end Determinant

section BookSpectrum

open Matrix Finset
open scoped ENNReal

private abbrev BookOutside (q a b : ℕ) := Fin q ⊕ (Fin a ⊕ Fin b)

private noncomputable def bookCross (q a b : ℕ) : Matrix (Fin 2) (BookOutside q a b) ℝ :=
  (zagreb (hubGraph q a b)).submatrix Sum.inl Sum.inr

private theorem bookCross_gram (q a b : ℕ) :
    let A : ℝ := q + a + 1
    let B : ℝ := q + b + 1
    bookCross q a b * (bookCross q a b)ᵀ =
      !![A^2*(A+3*q-1), 4*q*(A*B); 4*q*(A*B), B^2*(B+3*q-1)] := by
  classical
  dsimp only
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp only [bookCross, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Fintype.sum_sum_type, zagreb, weightedAdj, hubGraph_degree_zero, hubGraph_degree_one,
      hubGraph_degree_common, hubGraph_degree_left, hubGraph_degree_right] <;>
    simp [hubGraph, nsmul_eq_mul] <;> ring

private theorem book_shift_blocks (q a b : ℕ) (l : ℝ) :
    let p : ℝ := ((q : ℝ)+a+1)*((q : ℝ)+b+1)
    let W := bookCross q a b
    l • (1 : Matrix (HubVertex q a b) (HubVertex q a b) ℝ) - zagreb (hubGraph q a b) =
      fromBlocks !![l, -p; -p, l] (-W) (-Wᵀ)
        (l • (1 : Matrix (BookOutside q a b) (BookOutside q a b) ℝ)) := by
  classical
  dsimp only
  ext (i | i) (j | j)
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [Matrix.sub_apply, zagreb, weightedAdj, hubGraph_degree_zero,
        hubGraph_degree_one] <;>
      simp [hubGraph, mul_comm]
  · simp [bookCross]
  · simp [bookCross, zagreb, weightedAdj,
      (hubGraph q a b).adj_comm (Sum.inr i) (Sum.inl j), mul_comm]
  · rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [Matrix.one_apply, zagreb, weightedAdj, hubGraph]

/-- The determinant of the shifted Zagreb matrix of a two-hub graph,
with the outside scalar factor displayed explicitly. -/
private theorem book_shift_det (q a b : ℕ) {l : ℝ} (hl : 0 < l) :
    let A : ℝ := q + a + 1
    let B : ℝ := q + b + 1
    l^2 * (l • (1 : Matrix (HubVertex q a b) (HubVertex q a b) ℝ) -
      zagreb (hubGraph q a b)).det =
        l^(Fintype.card (BookOutside q a b)) * hubPolynomial q (A+B) l (A*B) := by
  classical
  dsimp only
  let A : ℝ := q + a + 1
  let B : ℝ := q + b + 1
  let p := A*B
  let W := bookCross q a b
  let D : Matrix (BookOutside q a b) (BookOutside q a b) ℝ := l • 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![l, -p; -p, l]
  have hD : D.det = l^Fintype.card (BookOutside q a b) := by
    simp [D]
  let : Invertible D := Matrix.invertibleOfIsUnitDet D
    (hD ▸ (pow_pos hl _).ne' |> isUnit_iff_ne_zero.mpr)
  have hInv : ⅟D = l⁻¹ • 1 := by
    apply invOf_eq_right_inv
    simp [D, smul_smul, hl.ne']
  have hSchur : T - (-W) * ⅟D * (-Wᵀ) = T - l⁻¹ • (W * Wᵀ) := by
    rw [hInv, Matrix.mul_smul, Matrix.smul_mul]
    simp
  have hK : l • (T - l⁻¹ • (W * Wᵀ)) =
      !![l^2 - A^2*(A+3*q-1), -((l+4*q)*p);
        -((l+4*q)*p), l^2 - B^2*(B+3*q-1)] := by
    rw [show W * Wᵀ = !![A^2*(A+3*q-1), 4*q*p; 4*q*p, B^2*(B+3*q-1)] from
      bookCross_gram q a b, smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T] <;> ring
  have hScale : l^2 * (T - l⁻¹ • (W * Wᵀ)).det = hubPolynomial q (A+B) l p := by
    rw [← show (l • (T - l⁻¹ • (W * Wᵀ))).det =
        l^2 * (T - l⁻¹ • (W * Wᵀ)).det by simp,
      hK, Matrix.det_fin_two_of, hubPolynomial_eq_det]
    dsimp [p]
    ring
  change _ = l^Fintype.card (BookOutside q a b) * hubPolynomial q (A+B) l p
  rw [book_shift_blocks, Matrix.det_fromBlocks₂₂ T (-W) (-Wᵀ) D, hSchur, hD,
    mul_left_comm, hScale]

private theorem zagreb_shift_posSemidef {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {l : ℝ} (hl : zagrebRadius G ≤ l) :
    (l • (1 : Matrix V V ℝ) - zagreb G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_one.smul (star_trivial l)).sub (weightedAdj_hermitian G (degree G))) ?_
  intro x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  apply sub_nonneg.mpr
  exact (zagreb_rayleigh_le G x).trans
    (mul_le_mul_of_nonneg_right hl (by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)))

/-- At or above the actual spectral radius the two-hub polynomial is nonnegative. -/
private theorem book_polynomial_nonneg (q a b : ℕ) {l : ℝ} (hl : 0 < l)
    (hbound : zagrebRadius (hubGraph q a b) ≤ l) :
    let A : ℝ := q + a + 1
    let B : ℝ := q + b + 1
    0 ≤ hubPolynomial q (A+B) l (A*B) := by
  have hi : Nonempty (HubVertex q a b) := ⟨Sum.inl 0⟩
  have hdet := (zagreb_shift_posSemidef _ hbound).det_nonneg
  have hscaled := mul_nonneg (sq_nonneg l) hdet
  rw [book_shift_det q a b hl] at hscaled
  exact nonneg_of_mul_nonneg_right hscaled (pow_pos hl _)

/-- The positive actual spectral radius of a two-hub graph is a root of its
two-hub polynomial. -/
private theorem book_polynomial_radius (q a b : ℕ) (hl : 0 < zagrebRadius (hubGraph q a b)) :
    let A : ℝ := q + a + 1
    let B : ℝ := q + b + 1
    hubPolynomial q (A+B) (zagrebRadius (hubGraph q a b)) (A*B) = 0 := by
  have hi : Nonempty (HubVertex q a b) := ⟨Sum.inl 0⟩
  let G := hubGraph q a b
  let l := zagrebRadius G
  obtain ⟨r, z, hr, hz, he, hs, _⟩ := spectralRadius_exists_rayleigh
    (weightedAdj_hermitian G (degree G))
    (weightedAdj_nonneg G (fun i => by unfold degree; positivity))
  have hlr : l = r := by
    unfold l zagrebRadius zagreb
    rw [hs, ENNReal.toReal_ofReal hr]
  have hdet : (l • (1 : Matrix (HubVertex q a b) (HubVertex q a b) ℝ) - zagreb G).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨z, hz, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlr]
    change r • z - (weightedAdj G (degree G) *ᵥ z) = 0
    rw [he, sub_self]
  have h := book_shift_det q a b hl
  change l^2 * (l • 1 - zagreb G).det = _ at h
  rw [hdet, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hl.ne')

end BookSpectrum

section Uniqueness

private def swapHubs (q a b : ℕ) : hubGraph q a b ≃g hubGraph q b a where
  toEquiv := Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1)
    (Equiv.sumCongr (Equiv.refl (Fin q)) (Equiv.sumComm (Fin a) (Fin b)))
  map_rel_iff' := by
    rintro (i | (i | (i | i))) (j | (j | (j | j)))
    all_goals
      first
      | rfl
      | (try fin_cases i) <;> (try fin_cases j) <;> simp [hubGraph]

private theorem order_bounds {n q : ℕ} (hq : 3 ≤ q) (hn : 10^14*(q+1)^2 ≤ n) :
    4*(q+1) ≤ n := by
  have hqR : 3 ≤ (q : ℝ) := by exact_mod_cast hq
  have hnR : 10^14*((q : ℝ)+1)^2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : 4*((q : ℝ)+1) ≤ (n : ℝ) := by
    nlinarith only [hqR, hnR, sq_nonneg (q : ℝ)]
  exact_mod_cast h

private theorem book_optimal_split {n q a b : ℕ} (hq : 3 ≤ q) (hn : 10^14*(q+1)^2 ≤ n)
    (horder : 2+q+a+b = n)
    (hcompare : zagrebRadius (balancedHubGraph n q) ≤ zagrebRadius (hubGraph q a b)) :
    (a = upperLeaves n q ∧ b = lowerLeaves n q) ∨
      (a = lowerLeaves n q ∧ b = upperLeaves n q) := by
  let A : ℕ := q+a+1
  let B : ℕ := q+b+1
  let S : ℕ := n+q
  let P : ℕ := S^2/4
  let p : ℕ := A*B
  let l := zagrebRadius (hubGraph q a b)
  have hab : A+B = S := by dsimp [A, B, S]; omega
  have hle : p ≤ P := nat_hub_product_le hab
  have hlower := balancedHubGraph_rayleigh_lower hq hn
  have hPl : (P : ℝ) ≤ l := by
    change (P : ℝ) + 2*(n : ℝ)/5 < zagrebRadius (balancedHubGraph n q) at hlower
    dsimp [l]
    linarith only [hlower, hcompare, Nat.cast_nonneg (α := ℝ) n]
  have hl : 0 < l := by
    change (P : ℝ) + 2*(n : ℝ)/5 < zagrebRadius (balancedHubGraph n q) at hlower
    dsimp [l]
    linarith only [hlower, hcompare, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) n]
  have hqR : 3 ≤ (q : ℝ) := by exact_mod_cast hq
  have h4 := order_bounds hq hn
  have hsR : 4*((q : ℝ)+1) ≤ (S : ℝ) := by
    exact_mod_cast (show 4*(q+1) ≤ S by dsimp [S]; omega)
  have habR : (A : ℝ)+B = S := by exact_mod_cast hab
  have hpR : (p : ℝ) = (A : ℝ)*B := by simp [p]
  have hpmin : ((q : ℝ)+1)*((S : ℝ)-q-1) ≤ (p : ℝ) := by
    rw [hpR, ← habR]
    have ha : 0 ≤ (A : ℝ)-q-1 := by dsimp [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
    have hb : 0 ≤ (B : ℝ)-q-1 := by dsimp [B]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) b]
    nlinarith only [mul_nonneg ha hb]
  have hroot : hubPolynomial q S l p = 0 := by
    rw [hpR, ← habR]
    dsimp [A, B]
    push_cast
    exact book_polynomial_radius q a b hl
  have hnonneg : 0 ≤ hubPolynomial q S l P := by
    let a₀ := upperLeaves n q
    let b₀ := lowerLeaves n q
    have hsum : (q : ℝ)+a₀+1 + ((q : ℝ)+b₀+1) = (S : ℝ) := by
      dsimp [a₀, b₀, S, upperLeaves, lowerLeaves]
      exact_mod_cast (show q + (n-q-2+1)/2 + 1 + (q+(n-q-2)/2+1) = n+q by omega)
    have hprod : ((q : ℝ)+a₀+1)*((q : ℝ)+b₀+1) = (P : ℝ) := by
      simpa only [balancedHubGraph, hubGraph_degree_zero, hubGraph_degree_one] using
        balancedHubGraph_degree_product (n := n) (q := q) (by omega)
    have h := book_polynomial_nonneg q a₀ b₀ hl hcompare
    dsimp only at h
    rwa [hsum, hprod] at h
  have hpEq : p = P := by
    by_contra hne
    have hlt : (p : ℝ) < (P : ℝ) := by exact_mod_cast lt_of_le_of_ne hle hne
    have h := hubPolynomial_strictAnti hqR hsR hpmin hlt hPl
    linarith only [hroot, hnonneg, h]
  rcases (nat_hub_product_eq_iff hab).mp hpEq with ⟨ha,hb⟩ | ⟨ha,hb⟩
  all_goals
    dsimp [A, B, S] at ha hb
    dsimp [upperLeaves, lowerLeaves]
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- At every order past the explicit threshold the balanced book is feasible
and maximizes the second Zagreb radius with equality exactly up to isomorphism. -/
theorem balancedHubGraph_unique_maximizer {q n : ℕ} (hq : 3 ≤ q)
    (hn : 10^14*(q+1)^2 ≤ n) :
    let H := balancedHubGraph n q
    Fintype.card (HubVertex q (upperLeaves n q) (lowerLeaves n q)) = n ∧
    H.Connected ∧ graphExcess H = (q : ℤ) ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → graphExcess G = (q : ℤ) →
      zagrebRadius G ≤ zagrebRadius H ∧
      (zagrebRadius G = zagrebRadius H ↔ Nonempty (G ≃g H)) := by
  dsimp only
  have h4 := order_bounds hq hn
  have hfeasible := balancedHubGraph_feasible (n := n) (q := q) (by omega)
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨hfeasible.1, hfeasible.2.1, hfeasible.2.2, ?_⟩
  intro G hc he
  have hbest (hcompare : zagrebRadius (balancedHubGraph n q) ≤ zagrebRadius G) :
      Nonempty (G ≃g balancedHubGraph n q) := by
    obtain ⟨u,v,huv,_,_,hz⟩ :=
      exists_adj_degree_bounds_exteriorEdges_eq_zero_of_balanced_radius_le hq hn G hc he hcompare
    obtain ⟨r,a,b,e,_,_⟩ := exists_hubGraph_iso G huv hc hz
    have hr : r = q := by
      have hx := graphExcess_eq_of_iso e
      rw [hubGraph_excess, he] at hx
      exact_mod_cast hx
    subst r
    have horder := Fintype.card_congr e.toEquiv
    simp [HubVertex] at horder
    rw [← zagrebRadius_eq_of_iso e] at hcompare
    rcases book_optimal_split hq hn (by omega) hcompare with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨e.symm⟩
    · exact ⟨e.symm.trans (swapHubs _ _ _)⟩
  refine ⟨?_, ⟨fun h => hbest h.ge, ?_⟩⟩
  · by_contra! h
    obtain ⟨e⟩ := hbest h.le
    exact h.ne' (zagrebRadius_eq_of_iso e)
  · rintro ⟨e⟩
    exact zagrebRadius_eq_of_iso e

/-- The exact eventual extremal statement on labelled graphs of each order,
with the equality case given by graph isomorphism. -/
def ConjectureSixOne : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ N : ℕ, q + 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    let H := balancedHubGraph n q
    H.Connected ∧ graphExcess H = (q : ℤ) ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → graphExcess G = (q : ℤ) →
      zagrebRadius G ≤ zagrebRadius H ∧
      (zagrebRadius G = zagrebRadius H → Nonempty (G ≃g H))

/-- Wang–Newton–Wang, Conjecture 6.1. -/
private theorem conjectureSixOne : ConjectureSixOne := by
  intro q hq
  let N := 10^14*(q+1)^2
  have h4 := order_bounds hq (n := N) le_rfl
  refine ⟨N, by omega, ?_⟩
  intro n hn
  obtain ⟨_,hc,he,hmax⟩ := balancedHubGraph_unique_maximizer hq hn
  refine ⟨hc,he,?_⟩
  intro G hGc hGe
  exact ⟨(hmax G hGc hGe).1, (hmax G hGc hGe).2.mp⟩

end Uniqueness

#print axioms conjectureSixOne

end WangNewtonWang
