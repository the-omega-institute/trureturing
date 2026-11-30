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

noncomputable def quotaPoly (m : ℕ) : MvPolynomial (Fin m × Fin m × Fin m) ℚ := by
  classical
  exact ∑ w : {w : Mask m // Quotas w}, ∏ i, ∏ t : Fin m × Fin m,
    if w.val i t then X (i,t) else 1

theorem quota_eq_mask (m : ℕ) : quotaPoly m = maskPoly m := by
  classical
  unfold quotaPoly maskPoly
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight quotas_iff) _ _ (fun _ => rfl)

theorem quota_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (quotaPoly m) s → Statement.Beyond c m s := by
  simpa only [quota_eq_mask] using mask_lower_bound

end OmegaMatching
