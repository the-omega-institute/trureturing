/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Finite coarea and real contraction soundness. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Basic


/-! Finite coarea and real contraction soundness. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

variable (g : Graph K P V)

omit [IsStrictOrderedRing K] in
public theorem threshold_gap {U : Type} (p : U → K) (s : Finset K) (a : K)
    (ha : 0 < a) (cover : ∀ v, p v < a → p v ∈ s) :
    ∃ b, 0 ≤ b ∧ b < a ∧ (0 < b → b ∈ s) ∧
      (∀ v, p v ≤ b ∨ a ≤ p v) ∧ ∀ v, p v < b → p v ∈ s.erase b := by
  obtain ⟨b, hb, hm⟩ := exists_max_image (insert 0 (s.filter (· < a))) id
    (insert_nonempty _ _)
  have hba : b < a := by
    rcases mem_insert.mp hb with e | m
    · exact e ▸ ha
    · exact (mem_filter.mp m).2
  refine ⟨b, hm 0 (mem_insert_self _ _), hba, fun h => ?_, fun v => ?_, fun v hv => ?_⟩
  · exact (mem_filter.mp ((mem_insert.mp hb).resolve_left h.ne')).1
  · refine or_iff_not_imp_right.mpr fun hn => ?_
    have hv := lt_of_not_ge hn
    exact hm _ (mem_insert_of_mem (mem_filter.mpr ⟨cover _ hv, hv⟩))
  · exact mem_erase.mpr ⟨hv.ne, cover _ (hv.trans hba)⟩

public theorem layer (x y a b : K) (hab : b ≤ a)
    (hx : x ≤ b ∨ a ≤ x) (hy : y ≤ b ∨ a ≤ y) :
    |min x a - min y a| = |min x b - min y b| +
      (a-b) * |(bit (decide (a ≤ x)) : K) - bit (decide (a ≤ y))| := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simp [min_eq_left hx, min_eq_left hy, min_eq_left (hx.trans hab),
      min_eq_left (hy.trans hab), bit, not_le.mpr (hx.trans_lt h), not_le.mpr (hy.trans_lt h)]
  · simp [min_eq_left hx, min_eq_left (hx.trans hab),
      min_eq_right (hab.trans hy), bit, not_le.mpr (hx.trans_lt h), hy,
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hx.trans hab))]
  · simp [min_eq_left hy, min_eq_left (hy.trans hab),
      min_eq_right (hab.trans hx), bit, not_le.mpr (hy.trans_lt h), hx,
      abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hab))]
  · simp [min_eq_right (hab.trans hx),
      min_eq_right (hab.trans hy), bit, hx, hy]

public theorem finite_coarea_cut_ge_minCut (A : SetP P) (p : V → K)
    (box : ∀ v, p v ∈ Set.Icc (0 : K) 1)
    (bd : ∀ a, p (g.b a) = bit (decide (a ∈ A))) :
    entropy g A ≤ TV g.w p := by
  have aux (s : Finset K) (a : K) (ha : a ∈ Set.Icc (0 : K) 1)
      (cover : ∀ v, p v < a → p v ∈ s) :
      a * entropy g A ≤ TV g.w (fun v => min (p v) a) := by
    induction s using Finset.strongInductionOn generalizing a with
    | _ s ih =>
      rcases ha.1.eq_or_lt with h | h
      · subst a
        simp [TV, min_eq_right (box _).1]
      obtain ⟨b, hb0, hba, hb, gap, below⟩ := threshold_gap p s a h cover
      have prev : b * entropy g A ≤ TV g.w (fun v => min (p v) b) := by
        rcases hb0.eq_or_lt with e | e
        · subst b
          simp [TV, min_eq_right (box _).1]
        exact ih (s.erase b) (erase_ssubset (hb e)) b ⟨hb0, hba.le.trans ha.2⟩ below
      let c := fun v => decide (a ≤ p v)
      have hc : Matches g A c := by
        intro i
        by_cases hi : i ∈ A
        · simp [c, bd, bit, hi, ha.2]
        · simp [c, bd, bit, hi, not_le.mpr h]
      have step := mul_le_mul_of_nonneg_left
        ((minimum_cut g ⟨c, hc⟩).2 c hc) (sub_nonneg.mpr hba.le)
      calc
        _ = b * entropy g A + (a-b) * entropy g A := by ring
        _ ≤ _ := add_le_add prev step
        _ = _ := by
          unfold cost TV
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          simp only [c, layer _ _ a b hba.le (gap e.1) (gap e.2)]
          ring
  simpa only [one_mul, min_eq_left (box _).2] using
    aux (univ.image p) 1 ⟨zero_le_one, le_rfl⟩ (fun v _ => mem_image_of_mem _ (mem_univ _))

omit [IsStrictOrderedRing K] in
public theorem exchange (w : V × V → K) (a : Fin L → K) (x : V → Fin L → K) :
    (∑ i, a i * TV w (fun v => x v i)) = ∑ e : V × V, w e * dist a (x e.1) (x e.2) :=
  weighted_sum_exchange a w (fun i e => |x e.1 i - x e.2 i|)

variable (s : Spec K P L R)

public theorem rcm_soundness {f : Cube L → Fin R → K} (hf : IsRealContractionMap s f)
    (feas : ∀ i, feasible g (s.I i)) :
    (∀ j, feasible g (s.J j)) ∧ Holds s g := by
  let F := fun u j => clamp (f u j)
  have hF : IsBoxRealContractionMap s F := clamp01_preserves_rcm s hf
  let x := fun v i => optimal g (s.I i) v
  have xb (a : Fin P) : x (g.b a) = occ s.I a :=
    funext fun i => (minimum_cut g (feas i)).1 a
  have bd (j : Fin R) (a : Fin P) :
      F (x (g.b a)) j = bit (decide (a ∈ s.J j)) := by
    rw [xb, hF.1.1]; rfl
  constructor
  · intro j
    refine ⟨fun v => decide (F (x v) j = 1), fun a => ?_⟩
    simp [bd, bit]
  calc
    _ ≤ ∑ j, s.β j * TV g.w (fun v => F (x v) j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (finite_coarea_cut_ge_minCut g _ _ (fun v => hF.2 (x v) j) (bd j)) (s.hb j)
    _ = _ := exchange g.w s.β (fun v => F (x v))
    _ ≤ ∑ e : V × V, g.w e * dist s.α (bits (x e.1)) (bits (x e.2)) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hF.1.2 _ _) (g.hw e)
    _ = _ := (exchange g.w s.α (fun v => bits (x v))).symm

public theorem rcm_valid {f : Cube L → Fin R → K} (hf : IsRealContractionMap s f) :
    Valid s := by
  intro W inst G hb
  exact (rcm_soundness G s hf fun _ => feasible_inj G hb _).2

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
