/- GID: D5/S3/VertexAlgebra/StateField/C48VacuumWard
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48VacuumWard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Virasoro vacuum Ward calculation for grade-three one-point traces at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48LowerPairTrace

/-! Positive-mode Ward pairings and the Virasoro vacuum Gram recurrence. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48VacuumWard

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades OddPrimaryModes)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V}

local notation "μ" => modesOfStateField F.stateField

/-- A vacuum word is written in operator order, with positive entries recording
the negatives of the creating mode indices. -/
noncomputable def vacuumWord (F : StateFieldVertexAlgebra V) (ω : V) : List ℤ → V
  | [] => F.vacuum
  | r :: rs => modesOfStateField F.stateField (1 - r) ω (vacuumWord F ω rs)

/-- The adjoint word acts by positive modes in the order in which the indices
appear in the list. -/
noncomputable def positiveWord (F : StateFieldVertexAlgebra V) (ω : V) :
    List ℤ → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | r :: rs => (positiveWord F ω rs).comp (modesOfStateField F.stateField (r + 1) ω)

/-- The coefficient of the shifted mode after commuting the positive word to
the right across a primary field. -/
def wardFactor (h j : ℤ) : List ℤ → ℤ
  | [] => 1
  | r :: rs => ((r + 1) * (h - 1) - j) * wardFactor h (r + j) rs

/-- Iterating the positive primary commutator on the actual iterate state gives
a single shifted mode, with the index updated at every commutation. -/
theorem positiveWord_on_primary_iterate {ω a b : V} {h : ℤ}
    (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
    (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (rs : List ℤ) (hrs : ∀ r ∈ rs, 0 < r) (j : ℤ) :
    positiveWord F ω rs (μ j a b) =
      (wardFactor h j rs : ℂ) • μ (rs.sum + j) a b := by
  induction rs generalizing j with
  | nil => simp [positiveWord, wardFactor]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have step := comm r hr j
    rw [primary r hr, map_zero, sub_zero] at step
    simp only [positiveWord, LinearMap.comp_apply, step, map_smul, wardFactor,
      Int.cast_mul, List.sum_cons]
    rw [ih (fun s hs => hrs s (by simp [hs])), smul_smul]
    rw [show rs.sum + (r + j) = r + rs.sum + j by omega]

private theorem positiveWord_projection {ω : V} (π : V →ₗ[ℂ] V)
    (comm : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (rs : List ℤ) (hrs : ∀ r ∈ rs, 0 < r) (v : V) :
    positiveWord F ω rs (π v) = π (positiveWord F ω rs v) := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    simp only [positiveWord, LinearMap.comp_apply, comm r (hrs r (by simp))]
    exact ih (fun s hs => hrs s (by simp [hs])) _

/-- The Ward pairing of a projected primary iterate uses its unprojected
top vacuum pairing. The adjoint law supplies the sign of that scalar. -/
theorem projected_vacuum_pairing_of_top {G : Grading F} {ω a b : V} {form : BilinForm ℂ V}
    {h k : ℤ} (grades : LowerGrades G ω form) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    {top : ℂ} (topPair : form (μ (h + k - 1) a b) F.vacuum = top)
    (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
    (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (rs : List ℤ) (hrs : ∀ r ∈ rs, 0 < r) (j : ℤ) (hw : rs.sum + j = h + k - 1) :
    form F.vacuum (positiveWord F ω rs (π (μ j a b))) =
      (wardFactor h j rs : ℂ) * top := by
  rw [positiveWord_projection π intertwine rs hrs,
    positiveWord_on_primary_iterate comm primary rs hrs,
    hw, map_smul, map_smul, smul_eq_mul]
  have topGrade : μ (h + k - 1) a b ∈ G.grade 0 := by
    simpa only [show h + k - (h + k - 1) - 1 = 0 by omega] using
      G.mode_mem ha hb (h + k - 1)
  rw [grades.vacuum_span, Submodule.mem_span_singleton] at topGrade
  obtain ⟨z, hz⟩ := topGrade
  have fixTop : π (μ (h + k - 1) a b) = μ (h + k - 1) a b := by
    rw [← hz, map_smul, fix]
  rw [fixTop, grades.symmetric.eq F.vacuum, topPair]

/-- The odd-primary Ward pairing, with the signed creation mode at index
`h - k - 1` in the top pairing. -/
theorem projected_vacuum_pairing {G : Grading F} {ω a b : V} {form : BilinForm ℂ V}
    {h k : ℤ} (grades : LowerGrades G ω form) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (aModes : OddPrimaryModes F ω form h a)
    (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
    (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (rs : List ℤ) (hrs : ∀ r ∈ rs, 0 < r) (j : ℤ) (hw : rs.sum + j = h + k - 1) :
    form F.vacuum (positiveWord F ω rs (π (μ j a b))) =
      (wardFactor h j rs : ℂ) * (-form b (μ (h - k - 1) a F.vacuum)) := by
  have topPair := aModes.adjoint (h + k - 1) b F.vacuum
  rw [show 2 * h - 2 - (h + k - 1) = h - k - 1 by omega] at topPair
  exact projected_vacuum_pairing_of_top grades ha hb topPair comm primary π fix
    intertwine rs hrs j hw

section Gram

/-- The c=48 central term in the integer-index Virasoro commutator. -/
def central (m n : ℤ) : ℤ := if m + n = 0 then 4 * (m ^ 3 - m) else 0

/-- Commute a single mode to the right. Modes below -1 are already creation
modes. The three terms in the other branch are the passed mode, the
commutator mode and the central term. -/
def actOnWord (m : ℤ) (rs : List ℤ) : List (ℤ × List ℤ) :=
  if m < -1 then [(1, -m :: rs)] else
    match rs with
    | [] => []
    | r :: tail =>
      (actOnWord m tail).map (fun (c, word) => (c, r :: word)) ++
      (actOnWord (m - r) tail).map (fun (c, word) => ((m + r) * c, word)) ++
      [(central m (-r), tail)]

private theorem actOnWord_indices (m : ℤ) (rs : List ℤ)
    (hrs : ∀ r ∈ rs, 1 < r) (term : ℤ × List ℤ) (ht : term ∈ actOnWord m rs) :
    ∀ r ∈ term.2, 1 < r := by
  induction rs generalizing m term with
  | nil =>
    rw [actOnWord] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      simp only [List.mem_singleton, forall_eq]
      omega
    · simp at ht
  | cons r rs ih =>
    rw [actOnWord] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact hrs s (by simp [hs])
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
      have tail (s : ℤ) (hs : s ∈ rs) := hrs s (by simp [hs])
      rcases ht with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hrs _ (by simp)
        · exact ih _ tail _ ht s hs
      · exact ih _ tail t ht
      · exact tail

private theorem vacuum_mode_zero {ω : V} (m : ℤ) (hm : -1 ≤ m) :
    μ (m + 1) ω F.vacuum = 0 :=
  F.creativity ω (m + 1) (by omega)

private theorem actOnWord_sound {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (m : ℤ) (rs : List ℤ) :
    μ (m + 1) ω (vacuumWord F ω rs) =
      ((actOnWord m rs).map (fun (c, word) => (c : ℂ) • vacuumWord F ω word)).sum := by
  induction rs generalizing m with
  | nil =>
    rw [actOnWord]
    split
    · simp [vacuumWord, show 1 - -m = m + 1 by omega]
    · simpa [vacuumWord] using (vacuum_mode_zero (F := F) (ω := ω) m (by omega))
  | cons r rs ih =>
    rw [actOnWord]
    split
    · simp [vacuumWord, show 1 - -m = m + 1 by omega]
    · have h := vir m (-r) (vacuumWord F ω rs)
      simp only [show -r + 1 = 1 - r by omega, ← vacuumWord.eq_2,
        show m + -r + 1 = m - r + 1 by omega, sub_neg_eq_add] at h
      rw [h, ih m, ih (m - r)]
      simp only [List.map_append, List.map_map, List.sum_append, map_list_sum, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 2
      · congr 1
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        change μ (1 - r) ω ((c : ℂ) • vacuumWord F ω word) =
          (c : ℂ) • μ (1 - r) ω (vacuumWord F ω word)
        exact map_smul _ _ _
      · rw [List.smul_sum]
        congr 1
        simp only [List.map_map]
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        change ((m + r : ℤ) : ℂ) • ((c : ℂ) • vacuumWord F ω word) =
          (((m + r) * c : ℤ) : ℂ) • vacuumWord F ω word
        rw [smul_smul, Int.cast_mul, Int.cast_add]

/-- Vacuum coefficient after applying the positive modes in the listed order.
Only a word of length zero contributes to the final vacuum pairing. -/
def vacuumGram (positive negative : List ℤ) : ℤ :=
  match positive with
  | [] => if negative.isEmpty then 1 else 0
  | r :: rs =>
    ((actOnWord r negative).map (fun (c, word) => c * vacuumGram rs word)).sum

/-- The integer recurrence computes the normalized vacuum matrix element
`B(1, positiveWord(P)(vacuumWord(Q)))` using the vacuum adjoint identity
`B(1, L_{-r} x) = B(L_r 1, x)`. Full Virasoro adjointness identifies this
matrix element with the bilinear pairing of the two created words. -/
theorem vacuumGram_eq_pairing {ω : V} {form : BilinForm ℂ V}
    (norm : form F.vacuum F.vacuum = 1)
    (adj : ∀ (r : ℤ) (x : V),
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x)
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (positive negative : List ℤ) (valid : ∀ r ∈ negative, 1 < r) :
    form F.vacuum (positiveWord F ω positive (vacuumWord F ω negative)) =
      (vacuumGram positive negative : ℂ) := by
  induction positive generalizing negative with
  | nil =>
    cases negative with
    | nil => simpa [positiveWord, vacuumWord, vacuumGram] using norm
    | cons r rs =>
      rw [positiveWord, LinearMap.id_apply, vacuumWord, adj,
        vacuum_mode_zero r (by have := valid r (by simp); omega)]
      simp [vacuumGram]
  | cons r rs ih =>
    rw [positiveWord, LinearMap.comp_apply, actOnWord_sound vir, map_list_sum, map_list_sum,
      vacuumGram, Int.cast_list_sum]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro term ht
    obtain ⟨c, word⟩ := term
    change form F.vacuum (positiveWord F ω rs ((c : ℂ) • vacuumWord F ω word)) =
      ((c * vacuumGram rs word : ℤ) : ℂ)
    rw [map_smul, map_smul, smul_eq_mul, ih _ (actOnWord_indices r negative valid _ ht),
      Int.cast_mul]

end Gram

/-- A vacuum word is homogeneous of weight equal to the sum of its indices. -/
theorem vacuumWord_mem_grade (G : Grading F) {ω : V}
    (homega : ω ∈ G.grade 2) (hvac : F.vacuum ∈ G.grade 0) (rs : List ℤ) :
    vacuumWord F ω rs ∈ G.grade rs.sum := by
  induction rs with
  | nil => exact hvac
  | cons r rs ih =>
    simpa only [vacuumWord, List.sum_cons,
      show (2 : ℤ) + rs.sum - (1 - r) - 1 = r + rs.sum by omega] using
      G.mode_mem homega ih (1 - r)

#print axioms positiveWord_on_primary_iterate
#print axioms projected_vacuum_pairing_of_top
#print axioms projected_vacuum_pairing
#print axioms vacuumGram_eq_pairing

end D5.S3.VertexAlgebra.StateField.C48VacuumWard
