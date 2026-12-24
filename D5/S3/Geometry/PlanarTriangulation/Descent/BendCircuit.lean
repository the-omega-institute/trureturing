/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/BendCircuit
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal bend circuit lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.MeshBend
import D5.S3.Geometry.PlanarTriangulation.Flip.DiagonalSwap

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem affine_zero_sum {ι : Type*} [Fintype ι] (p : ι → Point)
    (f : Point →ᵃ[ℝ] ℝ) (d : ι → ℝ) (h0 : ∑ i, d i = 0)
    (hp : ∑ i, d i • p i = 0) : ∑ i, d i * f (p i) = 0 := by
  have fe (x : Point) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add,add_zero] using f.map_vadd (0 : Point) x
  have hs : (∑ i, d i * f.linear (p i)) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg f.linear hp
  calc
    _ = ∑ i, d i * (f.linear (p i) + f 0) :=
      sum_congr rfl (fun i _ => congrArg (d i * ·) (fe (p i)))
    _ = 0 := by simp only [mul_add,sum_add_distrib,← sum_mul,hs,h0,zero_mul,add_zero]

private theorem represents_of_one_negative (p : Fin 4 → Point) (d : Fin 4 → ℝ)
    (j : Fin 4) (hj : d j < 0) (ho : ∀ k ≠ j, 0 ≤ d k) (hs : ∑ i, d i = 0)
    (hp : ∑ i, d i • p i = 0) :
    ∃ w, represents p (p j) w ∧
      ∀ h : Fin 4 → ℝ,
        (∑ i, w i * h i) - h j = (-d j)⁻¹ * ∑ i, d i * h i := by
  let a := (-d j)⁻¹
  let v (i : Fin 4) := if i = j then (1 : ℝ) else 0
  let w (i : Fin 4) := a * d i + v i
  have ha : 0 < a := inv_pos.mpr (neg_pos.mpr hj)
  have hcancel : a * d j = -1 := by
    dsimp [a]
    calc
      _ = -((-d j)⁻¹ * (-d j)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ (neg_ne_zero.mpr hj.ne)]
  have hnonneg (i : Fin 4) : 0 ≤ w i := by
    by_cases he : i = j
    · subst i
      simp [w,v,hcancel]
    · rw [show w i = a * d i from by simp [w,v,he]]
      exact mul_nonneg ha.le (ho i he)
  refine ⟨w,⟨hnonneg,?_,?_⟩,?_⟩
  · simp only [w,v,sum_add_distrib,← mul_sum,hs,mul_zero,zero_add,sum_ite_eq',Finset.mem_univ,ite_true]
  · simp only [w,v,add_smul,mul_smul,sum_add_distrib,← smul_sum,hp,smul_zero,zero_add,
      ite_smul,one_smul,zero_smul,sum_ite_eq',Finset.mem_univ,ite_true]
  · intro h
    simp only [w,v,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul,one_mul,zero_mul,
      sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel_right,a]

/-- A downward bend between two triangular faces forces a crossing of
    diagonals and a lower interpolant when the shared edge is replaced. -/
theorem lower_crossing_of_bend (p : Fin 4 → Point)
    (hAI : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (h : Fin 4 → ℝ) (f g : Point →ᵃ[ℝ] ℝ)
    (hf : ∀ i ≠ 0, f (p i) = h i) (hg : ∀ i ≠ 1, g (p i) = h i)
    (hf0 : h 0 < f (p 0)) (hg1 : h 1 < g (p 1))
    (hexp : ∀ j w, represents p (p j) w → h j ≤ ∑ i, w i * h i) :
    ∃ d : Fin 4 → ℝ, 0 < d 0 ∧ 0 < d 1 ∧ d 2 < 0 ∧ d 3 < 0 ∧
      (∑ i, d i) = 0 ∧ (∑ i, d i • p i) = 0 ∧ (∑ i, d i * h i) < 0 ∧
      (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty := by
  classical
  have htop := hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Module.finrank_fintype_fun_eq_card])
  let b : AffineBasis (Fin 3) ℝ Point := ⟨fun i => p i.succ,hAI,htop⟩
  let d : Fin 4 → ℝ := Fin.cons 1 (fun i => -b.coord i (p 0))
  have hd0 : d 0 = 1 := rfl
  have hd0p : 0 < d 0 := by rw [hd0]; exact zero_lt_one
  have hs : ∑ i, d i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d,Fin.cons_zero,Fin.cons_succ,sum_neg_distrib,b.sum_coord_apply_eq_one,add_neg_cancel]
  have hvec : ∑ i, d i • p i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d,Fin.cons_zero,Fin.cons_succ,one_smul,neg_smul,sum_neg_distrib]
    have he := b.linear_combination_coord_eq_self (p 0)
    change (∑ i, b.coord i (p 0) • p i.succ) = p 0 at he
    rw [he,add_neg_cancel]
  have hcost : (∑ k, d k * h k) = d 0 * (h 0 - f (p 0)) := by
    rw [← sub_zero (∑ k, d k * h k), ← affine_zero_sum p f d hs hvec,
      ← sum_sub_distrib]
    have he : (∑ k, (d k * h k - d k * f (p k))) =
        d 0 * h 0 - d 0 * f (p 0) := by
      refine sum_eq_single 0 (fun k _ hk => by rw [hf k hk,sub_self]) (by simp)
    rw [he,mul_sub]
  have hcostlt : (∑ k, d k * h k) < 0 := by
    rw [hcost]
    exact mul_neg_of_pos_of_neg hd0p (sub_neg.mpr hf0)
  have hcost' : (∑ k, d k * h k) = d 1 * (h 1 - g (p 1)) := by
    rw [← sub_zero (∑ k, d k * h k), ← affine_zero_sum p g d hs hvec,
      ← sum_sub_distrib]
    have he : (∑ k, (d k * h k - d k * g (p k))) =
        d 1 * h 1 - d 1 * g (p 1) := by
      refine sum_eq_single 1 (fun k _ hk => by rw [hg k hk,sub_self]) (by simp)
    rw [he,mul_sub]
  have hd1p : 0 < d 1 := by
    by_contra! hn
    rw [hcost'] at hcostlt
    exact hcostlt.not_ge (mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr hg1.le))
  have no_single (j : Fin 4) (hj : d j < 0) (ho : ∀ k ≠ j, 0 ≤ d k) : False := by
    obtain ⟨w,hw,he⟩ := represents_of_one_negative p d j hj ho hs hvec
    have hc := he h
    exact (not_lt_of_ge (sub_nonneg.mpr (hexp j w hw)))
      (hc ▸ mul_neg_of_pos_of_neg (inv_pos.mpr (neg_pos.mpr hj)) hcostlt)
  rw [Fin.sum_univ_four] at hs
  have hd2 : d 2 < 0 := by
    by_contra! hn
    have h3 : d 3 < 0 := by linarith
    apply no_single 3 h3
    intro k hk
    fin_cases k
    · exact hd0p.le
    · exact hd1p.le
    · exact hn
    · contradiction
  have hd3 : d 3 < 0 := by
    by_contra! hn
    apply no_single 2 hd2
    intro k hk
    fin_cases k
    · exact hd0p.le
    · exact hd1p.le
    · contradiction
    · exact hn
  let a := d 0 + d 1
  have ha : 0 < a := add_pos hd0p hd1p
  have ha' : -d 2 + -d 3 = a := by dsimp [a]; linarith
  have hsum (c e : ℝ) (he : c + e = a) : c/a + e/a = 1 := by
    rw [← add_div,he,div_self ha.ne']
  rw [Fin.sum_univ_four] at hvec
  have hxy : (d 0/a) • p 0 + (d 1/a) • p 1 = (-d 2/a) • p 2 + (-d 3/a) • p 3 := by
    have he : d 0 • p 0 + d 1 • p 1 = (-d 2) • p 2 + (-d 3) • p 3 := by
      simp only [neg_smul]
      linear_combination hvec
    have hm := congrArg (fun x : Point => a⁻¹ • x) he
    simp only [smul_add,smul_smul] at hm
    simpa only [div_eq_mul_inv,mul_comm _ a⁻¹] using hm
  refine ⟨d,hd0p,hd1p,hd2,hd3,by rwa [Fin.sum_univ_four],?_,hcostlt,?_⟩
  · rwa [Fin.sum_univ_four]
  · refine ⟨_,⟨d 0/a,d 1/a,div_pos hd0p ha,div_pos hd1p ha,hsum _ _ rfl,rfl⟩,
      ⟨-d 2/a,-d 3/a,div_pos (neg_pos.mpr hd2) ha,div_pos (neg_pos.mpr hd3) ha,
       hsum _ _ ha',hxy.symm⟩⟩

end D5.S3.Geometry.PlanarTriangulation
