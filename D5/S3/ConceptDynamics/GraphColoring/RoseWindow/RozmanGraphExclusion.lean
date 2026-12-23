/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanGraphExclusion
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanNormalizedExclusion
import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseLabelTransport

namespace Rozman

private theorem kernel_of_neighbor_sums {t : ℕ} [NeZero t] {ε : ℤ}
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (f : Vertex (N t) → ℤ)
    (hz : NeighborSumsZero (rose (a t ε) (s t ε)) f) :
    KernelEquations (q t ε) (fun i => f (false, i)) (fun i => f (true, i)) := by
  constructor <;> intro i
  · have h := hz (false, i)
    rw [normalized_neighbor_sum hc] at h
    simp [Fin.sum_univ_succ, port, a, sub_eq_add_neg, add_assoc] at h ⊢
    rw [show (2 : ZMod (N t)) + q t ε = q t ε + (1 + 1) by ring] at h
    exact h
  · have h := hz (true, i)
    rw [normalized_neighbor_sum hc] at h
    simp [Fin.sum_univ_succ, port, a, s, sub_eq_add_neg, add_assoc] at h ⊢
    rw [show -q t ε + (-2) = -1 + (-1 + -q t ε) by ring] at h
    exact h

/-- The exclusion for the actual normalized rose graph and the four
automorphisms given by the graph representatives. -/
theorem no_normalized_representative_labeling {t : ℕ} [NeZero t] {ε : ℤ}
    (he : ε = 1 ∨ ε = -1) (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (j : Fin 4) :
    ¬ ∃ l : Vertex (N t) ≃ LabelValue (N t),
      NeighborSumsZero (rose (a t ε) (s t ε)) (fun v => (l v).val) ∧
      ∀ v, (l ((normalizedRepresentative hc j).val v)).val = -(l v).val := by
  rintro ⟨l, hz, hr⟩
  let Q : ℤ := 6 * ε * (t : ℤ)
  have hq : Q = 6 * (t : ℤ) ∨ Q = -(6 * (t : ℤ)) := by
    rcases he with h | h
    · left
      simp [Q, h]
    · right
      simp [Q, h]
  have hq24 : Q % 24 = 6 := by
    have h : (ε * (t : ℤ)) % 4 = 1 := hc
    dsimp [Q]
    rw [show 6 * ε * (t : ℤ) = 6 * (ε * (t : ℤ)) by ring]
    omega
  let e : LabelValue (N t) ≃ NormalizedLabelValue t :=
    { toFun := fun z => ⟨z.val, by simpa [N, Nat.cast_mul, ← mul_assoc] using z.prop⟩
      invFun := fun z => ⟨z.val, by simpa [N, Nat.cast_mul, ← mul_assoc] using z.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmaps (v : Vertex (N t)) :
      affineReversal Q j v = (normalizedRepresentative hc j).val v := by
    rw [normalizedRepresentative_apply hc]
    rcases v with ⟨d, i⟩
    cases d <;> fin_cases j <;>
      simp [affineReversal, packetInvolution, Q, a, s, q, b, halfShift, Nat.cast_mul,
        sub_eq_add_neg]
    all_goals (congr 1 <;> exact sub_eq_add_neg _ _)
  apply no_normalized_affine_labeling hq hq24 j
  refine ⟨l.trans e, kernel_of_neighbor_sums hc (fun v => (l v).val) hz, ?_⟩
  intro v
  change (l (affineReversal Q j (v : Vertex (N t)))).val = -(l v).val
  exact (congrArg (fun w : Vertex (N t) => (l w).val) (hmaps v)).trans (hr v)

end Rozman
