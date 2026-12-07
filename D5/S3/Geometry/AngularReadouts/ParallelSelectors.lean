/- GID: D5/S3/Geometry/AngularReadouts/ParallelSelectors
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ParallelSelectors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite families of native two-mode selectors can realize prescribed rational endpoint weights simultaneously, including all baseline factors and the physical scalar tail. -/
import D5.S3.Geometry.AngularReadouts.OrbitMultiplier

namespace D5.S3.Geometry.AngularReadouts.ParallelSelectors
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.CenterLeafFilter
open D5.S3.Geometry.AngularReadouts.SupportExtension (center)
open D5.S3.Geometry.AngularReadouts.OrbitMultiplier (multiplier)
set_option autoImplicit false

/-- Attach a raw edge of parameter one and then a free leaf of parameter v. -/
def tail (v : ℚ) (i : Address) : ℚ := ∑ j, coupling 1 i j * leaf j v

def tailParameter (q : ℚ) : ℚ := 1+(q-4096)/(∑ j : Address, rowSum j)

theorem tailParameter_eq (q : ℚ) (i : Address) : tail (tailParameter q) i = q := by
  let S := ∑ j : Address, rowSum j
  have hs : S ≠ 0 := by decide +kernel
  unfold tailParameter
  have ones (j : Address) : coupling 1 i j = 1 := by simp [coupling]
  simp_rw [tail,ones,one_mul,leaf_affine]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  change (∑ _ : Address, (64:ℚ)) + (1+(q-4096)/S-1)*S = q
  simp [hs]
  ring

theorem tail_scalar (q : ℚ) : ∃ v : ℚ, ∀ i, tail v i = q :=
  ⟨tailParameter q,tailParameter_eq q⟩

/-- The middle address of a series composition carries one tunable free leaf. -/
def seriesLeaf (L R : Address → Address → ℚ) (t : ℚ) (i j : Address) : ℚ :=
  ∑ u, L i u * R u j * leaf u t

/-- Removing the center summand leaves only addresses with the reference leaf
response. The noncenter mass is the sum of the original tensor products. -/
theorem two_modes (L R : Address → Address → ℚ) (i j : Address)
    (modes : ∀ u, u ≠ center → L i u * R u j ≠ 0 → rowSum u = rowSum 1) (t : ℚ) :
    seriesLeaf L R t i j = L i center * R center j * leaf center t +
      (∑ u ∈ Finset.univ.erase center, L i u * R u j) * leaf 1 t := by
  unfold seriesLeaf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ center), Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : L i u * R u j = 0
  · simp [h]
  · rw [leaf_affine,leaf_affine,modes u (Finset.mem_erase.mp hu).1 h]

variable {O : Type*} [Fintype O] [DecidableEq O]
/-- Each ordered pair has a label. The center baseline may vary across labels;
the remaining contribution is supported on the one selected label. -/
structure SelectorData (tag : Address → Address → O) where
  left : O → Address → Address → ℚ
  right : O → Address → Address → ℚ
  base : O → O → ℚ
  extra : O → ℚ
  base_pos : ∀ o k, 0 < base o k
  extra_pos : ∀ o, 0 < extra o
  center_mass : ∀ o i j, left o i center * right o center j = base o (tag i j)
  reference : ∀ o i j u, u ≠ center → left o i u * right o u j ≠ 0 → rowSum u = rowSum 1
  noncenter_mass : ∀ o i j, (∑ u ∈ Finset.univ.erase center, left o i u * right o u j) =
    if tag i j = o then extra o else 0

variable {tag : Address → Address → O}
omit [Fintype O] in
private theorem selector_factor (S : SelectorData tag) (o : O) (t : ℚ) (hn : leaf center t ≠ 0)
    (i j : Address) : seriesLeaf (S.left o) (S.right o) t i j =
      (leaf center t * S.base o (tag i j)) *
        (if tag i j = o then multiplier (S.extra o / S.base o o) t else 1) := by
  rw [two_modes _ _ _ _ (S.reference o i j),S.center_mass,S.noncenter_mass]
  by_cases e : tag i j = o
  · simp only [e,ite_true,multiplier]
    field_simp [hn,(S.base_pos o o).ne']
  · simp [e,mul_comm]

/-- A physical normalization tail followed by parallel pairs of series graphs. -/
def assembly (S : SelectorData tag) (s t : O → ℚ) (v : ℚ) (i j : Address) : ℚ :=
  tail v i * ∏ o, (seriesLeaf (S.left o) (S.right o) (s o) i j *
                    seriesLeaf (S.left o) (S.right o) (t o) i j)

/-- The rational target may vary independently at every label. Zero and negative
entries use the same finite construction. -/
theorem synthesize (S : SelectorData tag) (M : O → ℚ) :
    ∃ (s t : O → ℚ) (v : ℚ), ∀ i j, assembly S s t v i j = M (tag i j) := by
  classical
  let B (k : O) := ∏ o, (S.base o k)^2
  have hB (k : O) : B k ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun o _ => pow_ne_zero _ (S.base_pos o k).ne')
  let w (o : O) := S.extra o / S.base o o
  choose s t hs ht hm using fun o => OrbitMultiplier.two (w o) (M o / B o)
    (div_pos (S.extra_pos _) (S.base_pos _ _))
  let L := ∏ o, (leaf center (s o) * leaf center (t o))
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun o _ => mul_ne_zero (hs o) (ht o))
  obtain ⟨v,hv⟩ := tail_scalar L⁻¹
  refine ⟨s,t,v,?_⟩
  intro i j
  let k := tag i j
  have point (o : O) : seriesLeaf (S.left o) (S.right o) (s o) i j *
      seriesLeaf (S.left o) (S.right o) (t o) i j =
      (leaf center (s o) * leaf center (t o)) * (S.base o k)^2 *
        (if k = o then M k / B k else 1) := by
    rw [selector_factor S o _ (hs o),selector_factor S o _ (ht o)]
    change (leaf center (s o) * S.base o k * (if k = o then multiplier (w o) (s o) else 1)) *
        (leaf center (t o) * S.base o k * (if k = o then multiplier (w o) (t o) else 1)) = _
    by_cases eq : k = o
    · simp only [eq,ite_true]
      rw [← hm o]
      ring
    · simp only [eq,ite_false,mul_one]
      ring
  simp only [assembly,hv,point,Finset.prod_mul_distrib]
  rw [← Finset.prod_mul_distrib]
  change L⁻¹ * ((L * B k) * ∏ o, if k = o then M k / B k else 1) = M k
  rw [Finset.prod_ite_eq]
  simp only [Finset.mem_univ,ite_true]
  field_simp [hL,hB k]

end D5.S3.Geometry.AngularReadouts.ParallelSelectors
