/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Distributional completeness and explicit Farkas-dual counterexample graphs. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Farkas


/-! Distributional completeness and explicit Farkas-dual graphs under zero-output consistency. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

variable (s : Spec K A X Y)
private theorem test (hz : ZeroConsistent s)
    (w : Pair X → K) (hw : ∀ e, 0 ≤ w e) (hv : Holds (dualGraph s w hw) s) :
    ∃ p : ∀ j, Part s j, (∑ j, s.β j * ∑ e : Pair X,
      w e * δ ((p j).val e.1) ((p j).val e.2)) ≤ ∑ e : Pair X, w e * dist s e.1 e.2 := by
  let D := ∑ e : Pair X, w e * dist s e.1 e.2
  have dn : 0 ≤ D := dual_budget_nonneg s w hw
  let M := ∑ j, (D+1) / s.β j
  have mn (j : J) : 0 ≤ (D+1) / s.β j := div_nonneg (by linarith) (s.hb j)
  let G := dualGraph s w hw
  have inj : Function.Injective G.b := Sum.inl_injective
  let f : A ⊕ Cube X → Cube X := Sum.elim s.x id
  have bound : (∑ j, s.β j * S G (fun a => s.y a j)) ≤ D := by
    refine hv.trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((minimum G inj (fun a => s.x a i)).2 (fun v => f v i) (fun _ => rfl)) (s.ha i)).trans_eq ?_)
    rw [exchange, Fintype.sum_sum_type]
    change D + (∑ a, M * dist s (s.x a) (s.x a)) = D
    simp [dist, δ]
  let c := fun j => opt G (fun a => s.y a j)
  have nn (j : J) (e : Pair X ⊕ A) :
      0 ≤ G.w e * δ (c j (G.l e)) (c j (G.r e)) :=
    mul_nonneg (G.hw _) (delta_nonneg _ _)
  have good (j : J) : ∃ p : Part s j, s.β j * (∑ e : Pair X,
      w e * δ (p.val e.1) (p.val e.2)) ≤ s.β j * S G (fun a => s.y a j) := by
    by_cases h : s.β j = 0
    · exact ⟨Classical.choice (hz j h), by simp [h]⟩
    have bd (a : A) : c j (.inr (s.x a)) = s.y a j := by
      by_contra bad
      have sm : M ≤ S G (fun a => s.y a j) := by
        have t := single_le_sum (fun e _ => nn j e) (mem_univ (.inr a))
        have eq : c j (.inl a) = s.y a j := (minimum G inj _).1 a
        change G.w (.inr a) * δ (c j (G.l (.inr a))) (c j (G.r (.inr a))) ≤ S G _ at t
        change M * δ (c j (.inl a)) (c j (.inr (s.x a))) ≤ _ at t
        simpa [δ, eq, Ne.symm bad] using t
      have up : s.β j * S G (fun a => s.y a j) ≤ D :=
        (single_le_sum (fun k _ => mul_nonneg (s.hb k)
          (show 0 ≤ S G (fun a => s.y a k) from sum_nonneg fun e _ => nn k e))
            (mem_univ j)).trans bound
      have low : (D+1) / s.β j ≤ M := single_le_sum (fun k _ => mn k) (mem_univ j)
      have t := (div_le_iff₀ (lt_of_le_of_ne (s.hb j) (Ne.symm h))).mp (low.trans sm)
      linarith
    refine ⟨⟨fun u => c j (.inr u), bd⟩, mul_le_mul_of_nonneg_left ?_ (s.hb j)⟩
    unfold S cut
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun a _ => nn j (.inr a))
  choose p hp using good
  exact ⟨p, (sum_le_sum fun j _ => hp j).trans bound⟩

public theorem farkas_counterexample (hz : ZeroConsistent s)
    (hn : ¬ ∃ m, IsDistributionalMulticontractionMap s m) :
    ∃ (w : Pair X → K) (hw : ∀ e, 0 ≤ w e),
      Function.Injective (dualGraph s w hw).b ∧ ¬ Holds (dualGraph s w hw) s := by
  rcases D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.farkas
    (row s) (row_affine s) with ⟨f, h⟩|⟨w, hw, pos⟩
  · exact (hn ⟨unpack s f, fun j p => neg_nonpos.mp (h (.inr (.inl ⟨j, p⟩))),
      fun j => le_antisymm (sub_nonpos.mp (h (.inr (.inr (.inl j)))))
        (sub_nonpos.mp (h (.inr (.inr (.inr j))))),
          fun u v => sub_nonpos.mp (h (.inl (u, v)))⟩).elim
  refine ⟨fun e => w (.inl e), fun _ => hw _, Sum.inl_injective, fun hv => ?_⟩
  obtain ⟨p, hp⟩ := test s hz (fun e => w (.inl e)) (fun _ => hw _) hv
  let f : Col s → K := fun c => atom (p c.1) c.2
  have h := pos f
  rw [Fintype.sum_sum_type] at h
  have neg : (∑ i : Col s ⊕ (J ⊕ J), w (.inr i) * row s (.inr i) f) ≤ 0 := by
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw _) ?_
    have norm (j : J) : ∑ q, unpack s f j q = 1 := by
      have z := atom_sum (p j) (fun _ => (1 : K))
      simp only [mul_one] at z
      exact z
    rcases i with c|j|j
    · simp only [row, Sum.elim_inr, Sum.elim_inl, Left.neg_nonpos_iff, ge_iff_le]
      exact atom_nonneg _ _
    · simp only [row, Sum.elim_inr, Sum.elim_inl, norm, sub_self, Std.le_refl]
    · simp only [row, Sum.elim_inr, norm, sub_self, Std.le_refl]
  have edge : (∑ e : Pair X, w (.inl e) * row s (.inl e) f) ≤ 0 := by
    simp only [row, Sum.elim_inl, sep, unpack, f, atom_sum, mul_sub, sum_sub_distrib, sub_nonpos]
    simp only [mul_sum] at hp ⊢
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => mul_left_comm _ _ _)) hp
  exact (not_lt_of_ge (add_nonpos edge neg) h).elim

public theorem hmec_valid_iff_exists_distributional_mcm (hz : ZeroConsistent s) :
    Valid s ↔ ∃ m, IsDistributionalMulticontractionMap s m := by
  refine ⟨fun hv => ?_, fun ⟨_, h⟩ => distributional_mcm_sound s h⟩
  by_contra hn
  obtain ⟨w, hw, hb, hbad⟩ := farkas_counterexample s hz hn
  exact hbad (hv _ hb)

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
