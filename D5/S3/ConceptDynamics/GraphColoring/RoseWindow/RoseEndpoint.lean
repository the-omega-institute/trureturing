/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseEndpoint
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseInvolutions

namespace Rozman

def halfShift (t : ℕ) : ZMod (N t) := ((12*t : ℕ) : ZMod (N t))

private theorem halfShift_double (t : ℕ) : halfShift t + halfShift t = 0 := by
  rw [halfShift, ← Nat.cast_add, show 12*t + 12*t = N t by unfold N; omega, ZMod.natCast_self]

private theorem halfShift_mod24 {t : ℕ} (ho : Odd t) : index24 t (halfShift t) = 12 := by
  obtain ⟨k, rfl⟩ := ho
  rw [halfShift, map_natCast, show 12*(2*k+1) = 24*k+12 by omega, Nat.cast_add, Nat.cast_mul]
  rw [show ((24 : ℕ) : ZMod 24) = 0 by decide, zero_mul, zero_add]
  rfl

abbrev NormalizedAut (t : ℕ) (ε : ℤ) := Aut (rose (a t ε) (s t ε))
abbrev NormalizedFibreAut (t : ℕ) (ε : ℤ) :=
  FibreAut (rose (a t ε) (s t ε)) (project (t := t))

section
variable {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])

def normalizedRepresentative (j : Fin 4) : NormalizedAut t ε :=
  representative (a t ε) (s t ε) (halfShift t) (b t) (s_square hc) (s_mul_a hc) j

theorem normalizedRepresentative_apply (x : Vertex (N t)) :
    (∀ j : Fin 4, (normalizedRepresentative hc j).val x =
      (![ (x.1, x.2 + halfShift t),
           (x.1, if x.1 then 1 - a t ε - x.2 else 1 - x.2),
           (!x.1, -s t ε * x.2),
           (!x.1, if x.1 then b t + s t ε * x.2 else b t - a t ε + s t ε * x.2) ] :
        Fin 4 → Vertex (N t)) j) := by
  have reflect (v : Vertex (N t)) :
      (reflection (a t ε) (s t ε)).val v = reflectionMap (a t ε) v := rfl
  have swap (v : Vertex (N t)) :
      (exchange (a t ε) (s t ε) (s_square hc) (s_mul_a hc)).val v =
        exchangeMap (s t ε) v := rfl
  rcases x with ⟨d, i⟩
  intro j
  cases d <;> fin_cases j <;>
    simp [normalizedRepresentative, representative, rotation, reflect, swap,
      reflectionMap, exchangeMap, Subgroup.coe_mul, Equiv.Perm.mul_apply]
  all_goals
    first | (ring; done) | linear_combination s_mul_a hc

private theorem qRepresentative_apply : ∀ (j : Fin 4) (x : QV),
    (qRepresentative j).val x =
      (![ (x.1, x.2 + 12),
           (x.1, if x.1 then 1 - 16 - x.2 else 1 - x.2),
           (!x.1, -19 * x.2),
           (!x.1, if x.1 then 2 + 19 * x.2 else 2 - 16 + 19 * x.2) ] :
        Fin 4 → QV) j := by
  intro j x
  exact normalizedRepresentative_apply (t := 1) (ε := 1) (by decide) x j

private theorem normalizedRepresentative_project (ho : Odd t) (j : Fin 4) (x : Vertex (N t)) :
    project ((normalizedRepresentative hc j).val x) = (qRepresentative j).val (project x) := by
  rw [normalizedRepresentative_apply hc x j, qRepresentative_apply]
  rcases x with ⟨d, i⟩
  cases d <;> fin_cases j <;>
    simp [project, halfShift_mod24 ho, a_mod24 hc, s_mod24 hc, b_mod24 ho]

def normalizedRepresentativeLift (ho : Odd t) (j : Fin 4) : NormalizedFibreAut t ε :=
  liftToFibre _ _ (normalizedRepresentative_project hc ho j)

theorem normalizedRepresentative_square [NeZero t] (ho : Odd t) (he : ε = 1 ∨ ε = -1)
    (j : Fin 4) : (normalizedRepresentativeLift hc ho j) ^ 2 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨d, i⟩
  change (normalizedRepresentative hc j).val ((normalizedRepresentative hc j).val (d,i)) = (d,i)
  rw [normalizedRepresentative_apply hc (d,i) j]
  rw [normalizedRepresentative_apply hc _ j]
  have h1 := halfShift_double t
  have h2 := b_equation he hc
  have h3 := s_square hc
  have h4 := s_mul_a hc
  cases d <;> fin_cases j <;> simp
  all_goals
    first
    | (ring; done)
    | linear_combination h1
    | linear_combination i*h3
    | linear_combination h2 + i*h3
    | linear_combination h2 + i*h3 - h4

include hc in
theorem normalized_fibreAut_card [NeZero t] :
    Nat.card (NormalizedFibreAut t ε) = 384 * t := by
  let π := roseDescent (a_mod24 hc) (s_mod24 hc)
  have heq := Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective π (normalized_descent_surjective hc)).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker, heq,
    quotient_aut_card, rose_deck_card]

/-- The full automorphism order bound sufficient to force preservation of the fibers. -/
def FullAutomorphismOrderUpperBound (t : ℕ) (ε : ℤ) : Prop :=
  Nat.card (NormalizedAut t ε) ≤ 384 * t

include hc in
theorem normalized_fibreAut_eq_top [NeZero t] (h : FullAutomorphismOrderUpperBound t ε) :
    NormalizedFibreAut t ε = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [normalized_fibreAut_card hc]
  exact Nat.le_antisymm
    (by
      rw [← normalized_fibreAut_card hc]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    h

include hc in
/-- Every fixed-point-free square-one automorphism in the fibre-permuting group
is conjugate there to one of the four explicit maps. -/
theorem normalized_fibre_involutions [NeZero t] (ho : Odd t) (he : ε = 1 ∨ ε = -1)
    (g : NormalizedFibreAut t ε) (hg : g ^ 2 = 1) (hf : ∀ x, g.val.val x ≠ x) :
    ∃ (j : Fin 4) (k : NormalizedFibreAut t ε),
      k * g * k⁻¹ = normalizedRepresentativeLift hc ho j := by
  let π := roseDescent (a_mod24 hc) (s_mod24 hc)
  have hop : (π g) ^ 2 = 1 := by rw [← map_pow, hg, map_one]
  have hfp : ∀ y, (π g).val y ≠ y :=
    (descend_fixedPointFree_iff (project_isCover (a_mod24 hc) (s_mod24 hc)) ho g hg).mpr hf
  obtain ⟨j, u, hu⟩ := quotient_involution_exhaustion (π g) hop hfp
  obtain ⟨v, hv⟩ := normalized_descent_surjective hc u
  have hrep : π (normalizedRepresentativeLift hc ho j) = qRepresentative j :=
    liftToFibre_descends (a_mod24 hc) (s_mod24 hc) _ _ _
  rw [← hv, ← hrep] at hu
  obtain ⟨k, hk⟩ := conjugate_of_image_conjugate
    (rose_deck_card (a_mod24 hc) (s_mod24 hc)) ho hg
    (normalizedRepresentative_square hc ho he j) hu
  exact ⟨j, k, hk⟩

/-- The upper bound on the full group extends the conjugacy classification to it. -/
theorem normalized_all_involutions [NeZero t] (ho : Odd t) (he : ε = 1 ∨ ε = -1)
    (horder : FullAutomorphismOrderUpperBound t ε)
    (g : NormalizedAut t ε) (hg : g ^ 2 = 1) (hf : ∀ x, g.val x ≠ x) :
    ∃ (j : Fin 4) (k : NormalizedAut t ε), k * g * k⁻¹ = normalizedRepresentative hc j := by
  have hm : g ∈ NormalizedFibreAut t ε := by
    rw [normalized_fibreAut_eq_top hc horder]
    exact Subgroup.mem_top g
  let g' : NormalizedFibreAut t ε := ⟨g, hm⟩
  have hg' : g' ^ 2 = 1 := Subtype.ext hg
  obtain ⟨j, k, hk⟩ := normalized_fibre_involutions hc ho he g' hg' hf
  exact ⟨j, k.val, congrArg Subtype.val hk⟩

end

end Rozman
