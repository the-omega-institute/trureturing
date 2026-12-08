/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice
   mirror-E: none
   anchors: []
   utility: none
   digest: Affine Bell weights, concurrence slices and the ordered CHSH sector. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.DiskTriangle
import Mathlib.LinearAlgebra.Basis.Fin
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation

/-! The positive concurrence slice in the Bell correlation tetrahedron. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (concurrence)
open scoped ENNReal

/-- The weights in Bell order `Φ⁺, Φ⁻, Ψ⁺, Ψ⁻`, for signed correlations. -/
noncomputable def weights (x y z : ℝ) : Fin 4 → ℝ :=
  ![(1+x-y+z)/4, (1-x+y+z)/4, (1+x+y-z)/4, (1-x-y-z)/4]

/-- The squared spectral score for the diagonal correlation matrix. -/
def scoreSq (x y z : ℝ) : ℝ :=
  max (x ^ 2 + y ^ 2) (max (x ^ 2 + z ^ 2) (y ^ 2 + z ^ 2))

/-- A physical Bell-diagonal correlation triple has nonnegative Bell weights. -/
def physical (x y z : ℝ) : Prop := ∀ i, 0 ≤ weights x y z i

private theorem weights_sum (x y z : ℝ) : ∑ i, weights x y z i = 1 := by
  simp [Fin.sum_univ_succ, weights]
  ring

private theorem concurrence_eq_of_weight {p : Fin 4 → ℝ} {i : Fin 4} {c : ℝ}
    (h : 0 < c) (hi : p i = (1 + c) / 2) (hn : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) : concurrence p = c := by
  have hm : Finset.univ.sup' Finset.univ_nonempty p = p i := by
    apply le_antisymm _ (Finset.le_sup' p (Finset.mem_univ i))
    apply Finset.sup'_le
    intro j _
    by_cases he : j = i
    · simp [he]
    · have hh : p j + p i ≤ 1 := by
        rw [← hs]
        simpa [he] using (Finset.sum_le_sum_of_subset_of_nonneg
          (s := {j, i}) (t := Finset.univ) (Finset.subset_univ _) (fun k _ _ => hn k))
      linarith
  unfold concurrence
  rw [hm, hi, max_eq_right (by linarith)]
  ring

/-- In the selected corner a positive concurrence fixes one weight and leaves exactly
the indicated triangle of nonnegative remaining weights. -/
theorem corner_slice_iff {c x y z : ℝ} (hc : 0 < c) :
    (physical x (-y) z ∧ concurrence (weights x (-y) z) = c ∧
      weights x (-y) z 0 = Finset.univ.sup' Finset.univ_nonempty (weights x (-y) z)) ↔
    c ≤ x ∧ c ≤ y ∧ c ≤ z ∧ x + y + z = 1 + 2*c := by
  constructor
  · rintro ⟨hn, h, hw⟩
    have hp : weights x (-y) z 0 = (1 + c) / 2 := by
      unfold concurrence at h
      rw [← hw] at h
      rcases max_choice (0 : ℝ) (2 * weights x (-y) z 0 - 1) with ht | ht
      · linarith
      · linarith
    have hs : x + y + z = 1 + 2*c := by simp [weights] at hp; linarith
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    simp [weights] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, hs⟩
  · rintro ⟨hx, hy, hz, hs⟩
    have hn : physical x (-y) z := by
      intro i
      fin_cases i <;> simp [weights] <;> linarith
    have hp : weights x (-y) z 0 = (1 + c) / 2 := by simp [weights]; linarith
    have h := concurrence_eq_of_weight hc hp hn (weights_sum x (-y) z)
    refine ⟨hn, h, le_antisymm (Finset.le_sup' _ (Finset.mem_univ _)) ?_⟩
    apply Finset.sup'_le
    intro i _
    fin_cases i <;> simp [weights] <;> linarith

theorem corner_weights {c x y z : ℝ} (h : x + y + z = 1 + 2*c) :
    weights x (-y) z = ![(1+c)/2, (z-c)/2, (x-c)/2, (y-c)/2] := by
  funext i
  fin_cases i <;> simp [weights] <;> linarith

/-- Chart of the positive concurrence plane, using its first two unsigned coordinates. -/
def third (c : ℝ) (p : ℝ × ℝ) : ℝ := 1 + 2*c - p.1 - p.2

def slice (c : ℝ) : Set (ℝ × ℝ) :=
  {p | c ≤ p.1 ∧ c ≤ p.2 ∧ c ≤ third c p}

def ordered (c : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ slice c | third c p ≤ p.2 ∧ p.2 ≤ p.1}

noncomputable def lower (c : ℝ) : ℝ := Real.sqrt 2 * (1 + 2*c) / 3
noncomputable def right (c : ℝ) : ℝ := (1+c) / Real.sqrt 2
noncomputable def upper (c : ℝ) : ℝ := Real.sqrt (1+c^2)

/-- The orthogonal change of coordinates on the projected plane. -/
noncomputable def rotate (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1+p.2) / Real.sqrt 2, (p.1-p.2) / Real.sqrt 2)

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := by norm_num

theorem rotate_involutive : Function.Involutive rotate := by
  rintro ⟨x,y⟩
  have h := sqrt_two_sq
  have hp : 0 < Real.sqrt 2 := by positivity
  apply Prod.ext <;> dsimp [rotate] <;> field_simp <;> rw [h] <;> ring

theorem rotate_score (p : ℝ × ℝ) : (rotate p).1 ^ 2 + (rotate p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hr : 0 < Real.sqrt 2 := by positivity
  simp only [rotate, div_pow, sqrt_two_sq]
  ring

theorem ordered_iff_rotate {c : ℝ} {p : ℝ × ℝ} :
    p ∈ ordered c ↔ rotate p ∈ triangle (lower c) (right c) 3 := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hl : lower c = (2 * (1+2*c) / 3) / Real.sqrt 2 := by
    unfold lower
    field_simp
    rw [sqrt_two_sq]
  rw [hl]
  change ((c ≤ p.1 ∧ c ≤ p.2 ∧ c ≤ third c p) ∧ third c p ≤ p.2 ∧ p.2 ≤ p.1) ↔
    ((2 * (1+2*c) / 3) / Real.sqrt 2 ≤ (p.1+p.2)/Real.sqrt 2 ∧
      (p.1+p.2)/Real.sqrt 2 ≤ (1+c)/Real.sqrt 2) ∧
    0 ≤ (p.1-p.2)/Real.sqrt 2 ∧
      (p.1-p.2)/Real.sqrt 2 ≤ 3 * ((p.1+p.2)/Real.sqrt 2 - (2 * (1+2*c) / 3)/Real.sqrt 2)
  rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hr,
    div_le_div_iff_of_pos_right hr, le_div_iff₀ hr, div_le_div_iff_of_pos_right hr]
  unfold third
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,hzy,hyx⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hu,hv⟩,hw,hh⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩

theorem scoreSq_ordered {c : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ} (hp : p ∈ ordered c) :
    scoreSq p.1 (-p.2) (third c p) = p.1 ^ 2 + p.2 ^ 2 := by
  obtain ⟨⟨hx,hy,hz⟩,hzy,hyx⟩ := hp
  have hz2 := (sq_le_sq₀ (hc.trans hz) (hc.trans hy)).2 hzy
  have hy2 := (sq_le_sq₀ (hc.trans hy) (hc.trans hx)).2 hyx
  unfold scoreSq
  simp only [even_two.neg_pow]
  rw [max_eq_left (max_le (by linarith) (by linarith))]


/-- A real two-by-two matrix acting on the plane chart. -/
def planeLinear (a b d e : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a*p.1+b*p.2, d*p.1+e*p.2)
  map_add' p q := by apply Prod.ext <;> simp <;> ring
  map_smul' t p := by apply Prod.ext <;> simp <;> ring

theorem volume_planeAffine (a b d e : ℝ) (q : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume ((fun p => planeLinear a b d e p + q) '' S) =
      ENNReal.ofReal |a*e-b*d| * volume S := by
  have hdet : LinearMap.det (planeLinear a b d e) = a*e-b*d := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one]
    change ((Module.Basis.finTwoProd ℝ).repr _) 0 * ((Module.Basis.finTwoProd ℝ).repr _) 1 -
      ((Module.Basis.finTwoProd ℝ).repr _) 0 * ((Module.Basis.finTwoProd ℝ).repr _) 1 = _
    simp [Module.Basis.coe_finTwoProd_repr, planeLinear]
  rw [← image_image (fun p : ℝ × ℝ => p + q), image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, hdet]

theorem volume_rotate (S : Set (ℝ × ℝ)) : volume (rotate '' S) = volume S := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, sqrt_two_sq, one_pow]
  have he : (fun p => planeLinear (1 / Real.sqrt 2) (1 / Real.sqrt 2)
      (1 / Real.sqrt 2) (-1 / Real.sqrt 2) p + (0 : ℝ × ℝ)) = rotate := by
    funext p
    apply Prod.ext <;> simp [planeLinear, rotate] <;> ring
  rw [← he, volume_planeAffine]
  have hd : (1 / Real.sqrt 2) * (-1 / Real.sqrt 2) -
      (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = -1 := by
    rw [neg_div, mul_neg, ← pow_two, h]
    norm_num
  rw [hd, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

theorem lower_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ lower c := by unfold lower; positivity

theorem right_sub_lower (c : ℝ) : right c - lower c = (1-c) / (3 * Real.sqrt 2) := by
  have h : 0 < Real.sqrt 2 := by positivity
  unfold right lower
  field_simp
  rw [sqrt_two_sq]
  ring

theorem right_radial (c : ℝ) :
    right c ^ 2 + (3 * (right c - lower c)) ^ 2 = 1+c^2 := by
  rw [right_sub_lower, right]
  have h : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [sqrt_two_sq]
  ring

/-- The sublevel set of the spin spectral score on the ordered sector. -/
noncomputable def orderedSublevel (c r : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ ordered c | Real.sqrt (scoreSq p.1 (-p.2) (third c p)) ≤ r}

theorem image_ordered (c : ℝ) : rotate '' ordered c = triangle (lower c) (right c) 3 := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ordered_iff_rotate.mp hq
  · intro hp
    have he := rotate_involutive p
    refine ⟨rotate p, ordered_iff_rotate.mpr ?_, he⟩
    rwa [he]

theorem image_orderedSublevel {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    rotate '' orderedSublevel c r = triangle (lower c) (right c) 3 ∩ disk r := by
  ext p
  constructor
  · rintro ⟨q,⟨hq,hs⟩,rfl⟩
    exact ⟨ordered_iff_rotate.mp hq, by
      change (rotate q).1 ^ 2 + (rotate q).2 ^ 2 ≤ r ^ 2
      rw [rotate_score]
      rw [Real.sqrt_le_iff, scoreSq_ordered hc hq] at hs
      exact hs.2⟩
  · rintro ⟨hp, hd⟩
    have he := rotate_involutive p
    have hq : rotate p ∈ ordered c := ordered_iff_rotate.mpr (by rwa [he])
    refine ⟨rotate p, ⟨hq, ?_⟩, he⟩
    rw [Real.sqrt_le_iff, scoreSq_ordered hc hq]
    exact ⟨hr, by rwa [← rotate_score (rotate p), he]⟩

theorem volume_ordered {c : ℝ} (hc : c < 1) :
    volume (ordered c) = ENNReal.ofReal ((1-c)^2 / 12) := by
  have h : 0 < Real.sqrt 2 := by positivity
  have hab : lower c ≤ right c := sub_nonneg.mp (by rw [right_sub_lower]; positivity)
  rw [← volume_rotate, image_ordered, volume_triangle hab (by norm_num), right_sub_lower,
    div_pow, mul_pow, sqrt_two_sq]
  apply congrArg ENNReal.ofReal
  ring


/-- The six coordinate permutations in the plane chart. -/
def permute (c : ℝ) (j : Fin 6) (p : ℝ × ℝ) : ℝ × ℝ :=
  ![p, (p.2,p.1), (p.1,third c p), (third c p,p.1), (p.2,third c p), (third c p,p.2)] j

theorem continuous_permute (c : ℝ) (j : Fin 6) : Continuous (permute c j) := by
  have hz : Continuous (third c) := by unfold third; fun_prop
  fin_cases j
  · exact continuous_id
  · exact continuous_snd.prodMk continuous_fst
  · exact continuous_fst.prodMk hz
  · exact hz.prodMk continuous_fst
  · exact continuous_snd.prodMk hz
  · exact hz.prodMk continuous_snd

theorem volume_permute (c : ℝ) (j : Fin 6) (S : Set (ℝ × ℝ)) :
    volume (permute c j '' S) = volume S := by
  have h (a b d e : ℝ) (q : ℝ × ℝ) (he : |a*e-b*d| = 1) :
      volume ((fun p => planeLinear a b d e p + q) '' S) = volume S := by
    rw [volume_planeAffine, he, ENNReal.ofReal_one, one_mul]
  have hp (a b d e : ℝ) (q : ℝ × ℝ)
      (he : permute c j = (fun p => planeLinear a b d e p + q))
      (hd : |a*e-b*d| = 1) : volume (permute c j '' S) = volume S := he ▸ h a b d e q hd
  fin_cases j
  · refine hp 1 0 0 1 (0,0) ?_ (by norm_num)
    funext p
    simp [permute, planeLinear]
  · refine hp 0 1 1 0 (0,0) ?_ (by norm_num)
    funext p
    simp [permute, planeLinear]
  · refine hp 1 0 (-1) (-1) (0,1+2*c) ?_ (by norm_num)
    funext p
    apply Prod.ext <;> simp [permute, planeLinear, third]; ring
  · refine hp (-1) (-1) 1 0 (1+2*c,0) ?_ (by norm_num)
    funext p
    apply Prod.ext <;> simp [permute, planeLinear, third]; ring
  · refine hp 0 1 (-1) (-1) (0,1+2*c) ?_ (by norm_num)
    funext p
    apply Prod.ext <;> simp [permute, planeLinear, third]; ring
  · refine hp (-1) (-1) 0 1 (1+2*c,0) ?_ (by norm_num)
    funext p
    apply Prod.ext <;> simp [permute, planeLinear, third]; ring

private def permuteInv (j : Fin 6) : Fin 6 := ![0, 1, 2, 4, 3, 5] j

private theorem permute_inv (c : ℝ) (j : Fin 6) (p : ℝ × ℝ) :
    permute c j (permute c (permuteInv j) p) = p := by
  fin_cases j <;> apply Prod.ext <;> simp [permute, permuteInv, third] <;> ring

theorem volume_preimage_permute (c : ℝ) (j : Fin 6) (S : Set (ℝ × ℝ)) :
    volume (permute c j ⁻¹' S) = volume S := by
  have h : Function.Surjective (permute c j) :=
    fun p => ⟨permute c (permuteInv j) p, permute_inv c j p⟩
  rw [← volume_permute c j, h.image_preimage]

theorem permute_mem_slice (c : ℝ) (j : Fin 6) (p : ℝ × ℝ) :
    permute c j p ∈ slice c ↔ p ∈ slice c := by
  have h₁ : third c (p.2,p.1) = third c p := by unfold third; dsimp; ring
  have h₂ : third c (p.1,third c p) = p.2 := by unfold third; dsimp; ring
  have h₃ : third c (third c p,p.1) = p.2 := by unfold third; dsimp; ring
  have h₄ : third c (p.2,third c p) = p.1 := by unfold third; dsimp; ring
  have h₅ : third c (third c p,p.2) = p.1 := by unfold third; dsimp; ring
  fin_cases j <;> simp [permute, slice, h₁, h₂, h₃, h₄, h₅] <;> tauto

private theorem third_permute (c : ℝ) (j : Fin 6) (p : ℝ × ℝ) :
    third c (permute c j p) = ![third c p, third c p, p.2, p.2, p.1, p.1] j := by
  fin_cases j <;> simp [permute, third] <;> ring

theorem permute_score (c : ℝ) (j : Fin 6) (p : ℝ × ℝ) :
    scoreSq (permute c j p).1 (-(permute c j p).2) (third c (permute c j p)) =
      scoreSq p.1 (-p.2) (third c p) := by
  rw [third_permute]
  fin_cases j <;>
    simp [permute, scoreSq, even_two.neg_pow, add_comm, max_comm, max_left_comm]

theorem slice_measurable (c : ℝ) : MeasurableSet (slice c) := by
  have hz : Continuous (third c) := by unfold third; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_const hz.measurable))

theorem ordered_measurable (c : ℝ) : MeasurableSet (ordered c) := by
  have hz : Continuous (third c) := by unfold third; fun_prop
  exact (slice_measurable c).inter ((measurableSet_le hz.measurable measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst))

private theorem some_ordered (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ slice c) :
    ∃ j, permute c j p ∈ ordered c := by
  have h (j : Fin 6) : permute c j p ∈ ordered c ↔
      third c (permute c j p) ≤ (permute c j p).2 ∧ (permute c j p).2 ≤ (permute c j p).1 :=
    ⟨fun hm => hm.2, fun hm => ⟨(permute_mem_slice c j p).mpr hp,hm⟩⟩
  obtain hxy | hyx := le_total p.1 p.2
  · obtain hxz | hzx := le_total p.1 (third c p)
    · obtain hyz | hzy := le_total p.2 (third c p)
      · exact ⟨5, (h 5).mpr (by rw [third_permute]; simpa [permute] using And.intro hxy hyz)⟩
      · exact ⟨4, (h 4).mpr (by rw [third_permute]; simpa [permute] using And.intro hxz hzy)⟩
    · exact ⟨1, (h 1).mpr (by rw [third_permute]; simpa [permute] using And.intro hzx hxy)⟩
  · obtain hyz | hzy := le_total p.2 (third c p)
    · obtain hxz | hzx := le_total p.1 (third c p)
      · exact ⟨3, (h 3).mpr (by rw [third_permute]; simpa [permute] using And.intro hyx hxz)⟩
      · exact ⟨2, (h 2).mpr (by rw [third_permute]; simpa [permute] using And.intro hyz hzx)⟩
    · exact ⟨0, (h 0).mpr (by rw [third_permute]; simpa [permute] using And.intro hzy hyx)⟩

private def ties (c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = p.2} ∪ ({p | p.1 = third c p} ∪ {p | p.2 = third c p})

private theorem volume_ties (c : ℝ) : volume (ties c) = 0 := by
  refine measure_union_null ?_ (measure_union_null ?_ ?_)
  · have he : {p : ℝ × ℝ | p.1 = p.2} =
        (fun p => planeLinear 1 0 1 0 p + (0 : ℝ × ℝ)) '' univ := by
      ext ⟨x,y⟩
      constructor
      · intro h
        exact ⟨(x,0), mem_univ _, by simpa [planeLinear] using h⟩
      · rintro ⟨⟨a,b⟩,_,heq⟩
        rw [← heq]
        simp [planeLinear]
    rw [he, volume_planeAffine]
    norm_num
  · have he : {p : ℝ × ℝ | p.1 = third c p} =
        (fun p => planeLinear 1 0 (-2) 0 p + (0,1+2*c)) '' univ := by
      ext ⟨x,y⟩
      constructor
      · intro h
        change x = 1+2*c-x-y at h
        refine ⟨(x,0), mem_univ _, Prod.ext (by simp [planeLinear]) ?_⟩
        simp [planeLinear]
        linarith
      · rintro ⟨⟨a,b⟩,_,heq⟩
        rw [← heq]
        simp [planeLinear, third]
        ring
    rw [he, volume_planeAffine]
    norm_num
  · have he : {p : ℝ × ℝ | p.2 = third c p} =
        (fun p => planeLinear (-2) 0 1 0 p + (1+2*c,0)) '' univ := by
      ext ⟨x,y⟩
      constructor
      · intro h
        change y = 1+2*c-x-y at h
        refine ⟨(y,0), mem_univ _, Prod.ext ?_ (by simp [planeLinear])⟩
        simp [planeLinear]
        linarith
      · rintro ⟨⟨a,b⟩,_,heq⟩
        rw [← heq]
        simp [planeLinear, third]
        ring
    rw [he, volume_planeAffine]
    norm_num

private theorem ordered_overlap (c : ℝ) {i j : Fin 6} (hij : i ≠ j)
    {p : ℝ × ℝ} (hi : permute c i p ∈ ordered c) (hj : permute c j p ∈ ordered c) :
    p ∈ ties c := by
  have hi' := hi.2
  have hj' := hj.2
  fin_cases i <;> fin_cases j <;> (try contradiction) <;>
    simp only [third_permute] at hi' hj' <;>
    simp [permute] at hi' hj' <;>
    obtain ⟨hi₁, hi₂⟩ := hi' <;> obtain ⟨hj₁, hj₂⟩ := hj' <;>
    change (p.1 = p.2 ∨ p.1 = third c p ∨ p.2 = third c p) <;>
    first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (by linarith))

/-- A permutation-invariant measurable set occupies six times its area in one sector. -/
theorem volume_slice_inter (c : ℝ) {S : Set (ℝ × ℝ)} (hm : MeasurableSet S)
    (hinv : ∀ j p, permute c j p ∈ S ↔ p ∈ S) :
    volume (slice c ∩ S) = 6 * volume (ordered c ∩ S) := by
  let T := fun j : Fin 6 => permute c j ⁻¹' (ordered c ∩ S)
  have hset : slice c ∩ S = ⋃ j, T j := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨hp,hs⟩
      obtain ⟨j,hj⟩ := some_ordered c hp
      exact ⟨j,hj,(hinv j p).mpr hs⟩
    · rintro ⟨j,hj,hs⟩
      exact ⟨(permute_mem_slice c j p).mp hj.1,(hinv j p).mp hs⟩
  have hd : Pairwise (Function.onFun (AEDisjoint volume) T) := by
    intro i j hij
    change volume (T i ∩ T j) = 0
    exact measure_mono_null (fun _ hp => ordered_overlap c hij hp.1.1 hp.2.1) (volume_ties c)
  rw [hset, measure_iUnion₀ hd]
  · simp only [T, volume_preimage_permute, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · intro j
    exact (((ordered_measurable c).inter hm).preimage (continuous_permute c j).measurable).nullMeasurableSet

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
