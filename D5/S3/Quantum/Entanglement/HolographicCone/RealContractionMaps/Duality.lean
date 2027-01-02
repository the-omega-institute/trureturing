/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Counterexample graphs and exact real contraction criteria. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Coarea
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Farkas
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Flow


/-! Counterexample graphs and exact real contraction criteria. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

variable (s : Spec K P L R)

public theorem farkas_dual_counterexample_graph (hz : ZeroConsistent s)
    (hn : ¬ ∃ f, IsBoxRealContractionMap s f) :
    ∃ (g : Graph K P (Node P L)) (F : Fin R → Edge P L → K),
      g.b = Sum.inr ∧ Function.Injective g.b ∧
      (∀ j, Conserved (F j)) ∧ (∀ j e, |F j e| ≤ s.β j * g.w e) ∧
      (∑ i, s.α i * entropy g (s.I i)) ≤ (∑ e, g.w e * lengthE s e) ∧
      (∑ e, g.w e * lengthE s e) < (∑ j, flux (F j) (fun v => pot s 0 v j)) ∧
      (∑ j, flux (F j) (fun v => pot s 0 v j)) ≤ (∑ j, s.β j * entropy g (s.J j)) := by
  rcases farkas (row s) (row_affine s) with ⟨f, hf⟩ | ⟨m, hm, hp⟩
  · exact (hn (rows_to_rcm s hz f hf)).elim
  let g : Graph K P (Node P L) :=
    ⟨capacity m, fun _ => sum_nonneg fun _ _ => hm _, Sum.inr⟩
  have inj : Function.Injective g.b := Sum.inr_injective
  refine ⟨g, current s m, rfl, inj, kirchhoff s m hp, capacity_bound s m hm, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, s.α i * TV g.w (fun v => bits (label s v) i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((minimum_cut g (feasible_inj g inj _)).2 (fun v => label s v i) ?_) (s.ha i)
        exact fun _ => rfl
      _ = _ := exchange g.w s.α (fun v => bits (label s v))
  · exact sub_pos.mp ((dual_identity s m 0) ▸ hp 0 : 0 < total s m 0 - budget s m)
  · let c := fun v j => bit (K := K) (optimal g (s.J j) v)
    let f : Vars L R K := fun z => c (.inl z.1) z.2
    change total s m 0 ≤ _
    rw [← constant_total s m hp f]
    have he (v) (j) : pot s f v j = c v j := by
      cases v with
      | inl x => rfl
      | inr a => exact congrArg bit ((minimum_cut g (feasible_inj g inj (s.J j))).1 a).symm
    refine sum_le_sum fun j _ => ?_
    change flux _ _ ≤ s.β j * TV g.w (fun v => c v j)
    unfold flux TV
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    simp only [grad, he]
    apply le_trans (le_abs_self _)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (capacity_bound s m hm j e) (abs_nonneg _)

public theorem hei_valid_iff_exists_rcm (hz : ZeroConsistent s) :
    Valid s ↔ ∃ f, IsBoxRealContractionMap s f := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨g, _, _, inj, _, _, a, b, c⟩ := farkas_dual_counterexample_graph s hz hn
    exact (not_lt.mpr (h g inj)) (a.trans_lt (b.trans_le c))
  · rintro ⟨f, hf⟩
    exact rcm_valid s hf.1

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
