/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/GenericHeights
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal generic heights lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.VertexHeight

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

/-- The heights for which any fixed four points become coplanar lie
    in a proper linear hyperplane. -/
theorem generic_heights_dense {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Point)
    (hind : ∀ S : Finset ι, S.card = 3 → AffineIndependent ℝ (fun i : S => p i)) :
    Dense {h : ι → ℝ | GeneralHeights p h} := by
  classical
  have has_normal (S : Finset ι) (hc : S.card = 4) :
      ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧
        ∀ h : ι → ℝ, f h ≠ 0 → AffineIndependent ℝ (fun i : S => liftedPoint p h i) := by
    have hS : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨u,hu⟩ := hS
    let T := S.erase u
    have hT : T.card = 3 := by
      rw [card_erase_of_mem hu,hc]
    let j : S := ⟨u,hu⟩
    have hdep : ¬ AffineIndependent ℝ (fun i : S => p i) := by
      intro ha
      have hdim := ha.card_le_finrank_succ.trans (Nat.add_le_add_right
        (Submodule.finrank_le (vectorSpan ℝ (Set.range (fun i : S => p i)))) 1)
      have hh : S.card ≤ 3 := by simpa [Point,Module.finrank_fintype_fun_eq_card] using hdim
      omega
    have dependent : ∃ d : S → ℝ, (∑ i, d i) = 0 ∧ (∑ i, d i • p i) = 0 ∧ ∃ i, d i ≠ 0 := by
      simp only [affineIndependent_iff_of_fintype,not_forall] at hdep
      obtain ⟨d,hd1,hd2,hd3⟩ := hdep
      rw [Finset.weightedVSub_eq_linear_combination _ hd1] at hd2
      exact ⟨d,hd1,hd2,hd3⟩
    obtain ⟨d,hd1,hd2,i,hdi⟩ := dependent
    let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun h => ∑ i : S, d i * h i
        map_add' := fun a b => by simp [mul_add,sum_add_distrib]
        map_smul' := fun a b => by simp [Pi.smul_apply,smul_eq_mul,mul_left_comm,← mul_sum] }
    have hf : f ≠ 0 := by
      intro he
      let q (k : ι) : ℝ := if k = i.val then 1 else 0
      have hz := LinearMap.congr_fun he q
      change (∑ x : S, d x * q x) = 0 at hz
      have hs : (∑ x : S, d x * q x) = d i := by
        calc
          _ = ∑ x : S, if x = i then d x else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases h : x = i
            · subst x
              simp [q]
            · have hh : x.val ≠ i.val := fun e => h (Subtype.ext e)
              simp [q,h,hh]
          _ = _ := by simp
      exact hdi (hs ▸ hz)
    refine ⟨f,hf,?_⟩
    intro h hh
    apply (affineIndependent_iff_of_fintype _ _).mpr
    intro a ha hs
    rw [Finset.weightedVSub_eq_linear_combination _ ha] at hs
    have hplan : (∑ k : S, a k • p k) = 0 := by
      simpa only [Prod.fst_sum,Prod.fst_zero,Prod.smul_fst,liftedPoint] using congrArg Prod.fst hs
    have hhei : (∑ k : S, a k * h k) = 0 := by
      simpa only [Prod.snd_sum,Prod.snd_zero,Prod.smul_snd,smul_eq_mul,liftedPoint]
        using congrArg Prod.snd hs
    have vanishes (b : S → ℝ) (hb : ∑ k, b k = 0) (hp : ∑ k, b k • p k = 0)
        (hbj : b j = 0) : ∀ k, b k = 0 := by
      let V := (univ : Finset S).erase j
      let emb : T ↪ S := ⟨fun k => ⟨k,mem_of_mem_erase k.property⟩,fun _ _ e => Subtype.ext (congrArg (fun k : S => k.val) e)⟩
      have hm : (univ : Finset T).map emb = V := by
        ext k
        simp only [V,mem_erase,Finset.mem_univ,and_true,mem_map,true_and]
        constructor
        · rintro ⟨l,rfl⟩ he
          have hv := congrArg Subtype.val he
          exact (mem_erase.mp l.property).1 hv
        · intro hk
          refine ⟨⟨k.val,mem_erase.mpr ⟨fun he => hk (Subtype.ext he),k.property⟩⟩,rfl⟩
      have sb : (∑ k : T, b (emb k)) = 0 := by
        rw [← sum_map,hm,show (∑ k ∈ V, b k) = ∑ k : S, b k from
          sum_subset (subset_univ V) (fun k _ hk => by
            have he : k = j := by simpa [V] using hk
            rw [he,hbj]),hb]
      let g (k : S) : Point := b k • p k
      have sp : (∑ k : T, b (emb k) • p k) = 0 := by
        change (∑ k : T, g (emb k)) = 0
        rw [← sum_map,hm,show (∑ k ∈ V, g k) = ∑ k : S, g k from
          sum_subset (subset_univ V) (fun k _ hk => by
            have he : k = j := by simpa [V] using hk
            simp [g,he,hbj])]
        exact hp
      intro k
      by_cases hk : k = j
      · simpa only [hk] using hbj
      · let l : T := ⟨k.val,mem_erase.mpr ⟨fun he => hk (Subtype.ext he),k.property⟩⟩
        exact (hind T hT).eq_zero_of_sum_eq_zero sb sp l (Finset.mem_univ _)
    have hdj : d j ≠ 0 := fun he => hdi (vanishes d hd1 hd2 he i)
    let c := a j / d j
    let b (i : S) := a i - c * d i
    have hbj : b j = 0 := by dsimp [b,c]; field_simp; ring
    have hbS : (∑ i, b i) = 0 := by simp only [b,sum_sub_distrib,← mul_sum,ha,hd1,mul_zero,sub_self]
    have hbP : (∑ i : S, b i • p i) = 0 := by
      simp only [b,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hplan,hd2,smul_zero,sub_self]
    have he : ∀ i, a i = c * d i := fun i => sub_eq_zero.mp (vanishes b hbS hbP hbj i)
    have hsum : c * f h = 0 := by
      change c * (∑ i : S, d i * h i) = 0
      rw [mul_sum,← hhei]
      exact sum_congr rfl (fun i _ => by rw [he i,mul_assoc])
    have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_right hh
    intro i
    rw [he i,hc0,zero_mul]
  let cards := {S : Finset ι // S.card = 4}
  choose f hf hg using fun S : cards => has_normal S.val S.property
  have closed (S : cards) : IsClosed (LinearMap.ker (f S) : Set (ι → ℝ)) :=
    isClosed_eq (LinearMap.continuous_of_finiteDimensional (f S)) continuous_const
  have nowhere (S : cards) : IsNowhereDense (LinearMap.ker (f S) : Set (ι → ℝ)) := by
    apply (closed S).isNowhereDense_iff.mpr
    by_contra! he
    have hk := (LinearMap.ker (f S)).eq_top_of_nonempty_interior' he
    exact hf S (LinearMap.ker_eq_top.mp hk)
  have hC := isClosed_iUnion_of_finite closed
  have hN := IsNowhereDense.iUnion nowhere
  refine ((isClosed_isNowhereDense_iff_compl.mp ⟨hC,hN⟩).2).mono ?_
  intro h hm S hc
  apply hg ⟨S,hc⟩
  intro he
  exact hm (mem_iUnion.mpr ⟨⟨S,hc⟩,he⟩)

end D5.S3.Geometry.PlanarTriangulation
