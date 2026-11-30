/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The circuit lower bound for Boolean selectors with one selected triple in every coordinate fiber. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Masks

set_option autoImplicit false

open MvPolynomial
namespace OmegaMatching

universe u

private theorem one_iff_unique {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = 1 ↔ ∃! a, p a := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h (i : A) : p i ↔ i = a := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        (show i ∈ Finset.univ.filter p ↔ i ∈ ({a} : Finset A) by rw [ha])
    exact ⟨a,(h a).2 rfl, fun i hi => (h i).1 hi⟩
  · rintro ⟨a,ha,hu⟩
    exact ⟨a, Finset.ext fun i => by simpa using (show p i ↔ i = a from ⟨hu i,fun e => e ▸ ha⟩)⟩

private theorem pair_iff_unique {A B : Type} (p : A → B → Prop)
    (hf : ∀ a b c, p a b → p a c → b = c) :
    (∃! ab : A × B, p ab.1 ab.2) ↔ ∃! a, ∃ b, p a b := by
  constructor
  · rintro ⟨⟨a,b⟩,h,hu⟩
    exact ⟨a,⟨b,h⟩,fun k ⟨l,hl⟩ => congrArg Prod.fst (hu (k,l) hl)⟩
  · rintro ⟨a,⟨b,h⟩,hu⟩
    refine ⟨(a,b),h,?_⟩
    rintro ⟨c,d⟩ hd
    have hc := hu c ⟨d,hd⟩
    subst c
    exact Prod.ext rfl (hf a d b hd h)

def Quotas {m : ℕ} (w : Mask m) : Prop :=
  (∀ i, (Finset.univ.filter (fun t => w i t = true)).card = 1) ∧
  (∀ j, (Finset.univ.filter (fun s : Fin m × Fin m => w s.1 (j,s.2) = true)).card = 1) ∧
  (∀ k, (Finset.univ.filter (fun s : Fin m × Fin m => w s.1 (s.2,k) = true)).card = 1)

theorem quotas_iff {m : ℕ} (w : Mask m) : Quotas w ↔ ValidMask w := by
  unfold Quotas ValidMask
  simp only [one_iff_unique]
  apply and_congr_right
  intro hr
  constructor <;> rintro ⟨hc,ht⟩
  · exact ⟨fun j => (pair_iff_unique _ (fun i b c hb hd => congrArg Prod.snd ((hr i).unique hb hd))).mp (hc j),
           fun k => (pair_iff_unique _ (fun i b c hb hd => congrArg Prod.fst ((hr i).unique hb hd))).mp (ht k)⟩
  · exact ⟨fun j => (pair_iff_unique _ (fun i b c hb hd => congrArg Prod.snd ((hr i).unique hb hd))).mpr (hc j),
           fun k => (pair_iff_unique _ (fun i b c hb hd => congrArg Prod.fst ((hr i).unique hb hd))).mpr (ht k)⟩

noncomputable def quotaPolyOver (R : Type u) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) R := by
  classical
  exact ∑ w : {w : Mask m // Quotas w}, ∏ i, ∏ t : Fin m × Fin m,
    if w.val i t then X (i,t) else 1

/-- The rational instance used in the exact matching-polynomial reduction. -/
noncomputable abbrev quotaPoly (m : ℕ) := quotaPolyOver ℚ m

theorem quota_eq_mask_over (R : Type u) [CommSemiring R] (m : ℕ) : quotaPolyOver R m = maskPolyOver R m := by
  classical
  unfold quotaPolyOver maskPolyOver
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight quotas_iff) _ _ (fun _ => rfl)

theorem quota_eq_mask (m : ℕ) : quotaPoly m = maskPoly m :=
  quota_eq_mask_over ℚ m

/-- Fixed-coefficient circuit bound over all fields of the given characteristic. -/
theorem quota_lower_bound_over (p : ℕ) (hp : p = 0 ∨ p.Prime) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      Statement.Computes (quotaPolyOver F m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  simpa only [quota_eq_mask_over] using mask_lower_bound_over.{u} p hp hne

/-- One threshold works for all five polynomial families over every field of the given characteristic. -/
theorem permanent_matching_quota_bounds (p : ℕ) (hp : p = 0 ∨ p.Prime) (hne : p ≠ 2) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (Statement.Computes (Statement.perm F m) s ∨ Statement.Computes (matchingOver F m) s ∨
       Statement.Computes (coverPolyOver F m) s ∨ Statement.Computes (maskPolyOver F m) s ∨
       Statement.Computes (quotaPolyOver F m) s) → Statement.Beyond (1 / 1600 ^ 2) m s := by
  obtain ⟨m₀, h⟩ := permanent_lower_bound_over.{u} p hp hne
  refine ⟨m₀, fun F _ _ m hm s hs => h F m hm s ?_⟩
  rcases hs with hs | hs
  · exact hs
  · have hmatch : Statement.Computes (matchingOver F m) s := by
      simpa only [quota_eq_mask_over, mask_eq_cover_over, cover_eq_matching_over, or_self] using hs
    simpa only [project_matching_over] using computes_project (diagonalOver F m) hmatch

/-- The explicit rational bound at the coefficient obtained over all fields. -/
theorem quota_lower_bound_fixed : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (quotaPoly m) s → Statement.Beyond (1 / 1600 ^ 2) m s := by
  obtain ⟨m₀, h⟩ := quota_lower_bound_over.{0} 0 (Or.inl rfl) (by decide)
  exact ⟨m₀, h ℚ⟩

theorem quota_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (quotaPoly m) s → Statement.Beyond c m s := by
  exact ⟨1 / 1600 ^ 2, by norm_num, quota_lower_bound_fixed⟩

end OmegaMatching
