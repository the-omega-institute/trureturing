/- GID: D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vacuum-word zero-mode actions and the grade-three trace certificate at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FinCases

/-! The rational dual columns come from the exact c=48 vacuum certificate
(sshx 6b0b3309c88bcf6d64ea5413). Lean checks them against the Virasoro recurrence. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48VacuumWard

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades OddPrimaryModes)
open C48PrimaryGradeThree (VirasoroRelations)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V}

local notation "μ" => modesOfStateField F.stateField

section Descendants

open StateFieldResidueReconstruction (integerBinomial epsilon)

/-- Negative Virasoro modes applied in operator order to a highest-weight vector. -/
noncomputable def descendant (F : StateFieldVertexAlgebra V) (ω x : V) : List ℤ → V
  | [] => x
  | r :: rs => modesOfStateField F.stateField (1 - r) ω (descendant F ω x rs)

/-- The vacuum word is the corresponding descendant of the vacuum. -/
theorem descendant_vacuum_eq_word (ω : V) (rs : List ℤ) :
    descendant F ω F.vacuum rs = vacuumWord F ω rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [descendant, vacuumWord, ih]

/-- Commute a mode through a negative-mode word on a primary of weight `h`.
The three terms are the passed mode, the bracket, and the central term. -/
def primaryWordAction (h m : ℤ) (ks : List ℤ) : List (ℤ × List ℤ) :=
  if m < 0 then [(1, -m :: ks)] else
    match ks with
    | [] => if m = 0 then [(h, [])] else []
    | k :: tail =>
      (primaryWordAction h m tail).map (fun (c, w) => (c, k :: w)) ++
      (primaryWordAction h (m - k) tail).map (fun (c, w) => ((m + k) * c, w)) ++
      [(central m (-k), tail)]

/-- The integer recurrence evaluates the actual mode action on a primary word. -/
theorem primaryWordAction_sound {ω u : V} {h : ℤ} (vir : VirasoroRelations F ω)
    (weight : μ 1 ω u = (h : ℂ) • u) (highest : ∀ n > (0 : ℤ), μ (n + 1) ω u = 0)
    (m : ℤ) (ks : List ℤ) :
    μ (m + 1) ω (descendant F ω u ks) =
      ((primaryWordAction h m ks).map fun (c, w) => (c : ℂ) • descendant F ω u w).sum := by
  induction ks generalizing m with
  | nil =>
    rw [primaryWordAction]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · split
      · rename_i _ hm
        subst m
        simpa [descendant] using weight
      · rename_i hn hz
        simpa [descendant] using highest m (by omega)
  | cons k ks ih =>
    rw [primaryWordAction]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · have step := vir m (-k) (descendant F ω u ks)
      simp only [show -k + 1 = 1 - k by omega, ← descendant.eq_2,
        show m + -k + 1 = m - k + 1 by omega, sub_neg_eq_add] at step
      rw [step, ih m, ih (m - k)]
      simp only [List.map_append, List.map_map, List.sum_append, map_list_sum, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 2
      · congr 1
        apply List.map_congr_left
        rintro ⟨c, w⟩ -
        change μ (1 - k) ω ((c : ℂ) • descendant F ω u w) =
          (c : ℂ) • μ (1 - k) ω (descendant F ω u w)
        exact map_smul _ _ _
      · rw [List.smul_sum]
        congr 1
        simp only [List.map_map]
        apply List.map_congr_left
        rintro ⟨c, w⟩ -
        change ((m + k : ℤ) : ℂ) • ((c : ℂ) • descendant F ω u w) =
          (((m + k) * c : ℤ) : ℂ) • descendant F ω u w
        rw [smul_smul, Int.cast_mul, Int.cast_add]

private theorem primaryWordAction_positive {h m : ℤ} {rs : List ℤ}
    (valid : ∀ r ∈ rs, 0 < r) {term : ℤ × List ℤ}
    (member : term ∈ primaryWordAction h m rs) : ∀ r ∈ term.2, 0 < r := by
  induction rs generalizing m term with
  | nil =>
    rw [primaryWordAction] at member
    split at member
    · obtain rfl := List.mem_singleton.mp member
      simpa using (show 0 < -m by omega)
    · split at member
      · obtain rfl := List.mem_singleton.mp member
        simp
      · simp at member
  | cons r rs ih =>
    rw [primaryWordAction] at member
    split at member
    · obtain rfl := List.mem_singleton.mp member
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact valid s hs
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at member
      have tail (s : ℤ) (hs : s ∈ rs) := valid s (List.mem_cons_of_mem _ hs)
      rcases member with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact valid _ (by simp)
        · exact ih tail ht s hs
      · exact fun s hs => ih tail ht s hs
      · exact tail

private def addWordTerm (term : ℤ × List ℤ) :
    List (ℤ × List ℤ) → List (ℤ × List ℤ)
  | [] => [term]
  | head :: rest =>
    if term.2 = head.2 then (term.1 + head.1, head.2) :: rest
    else head :: addWordTerm term rest

private theorem sum_addWordTerm (term : ℤ × List ℤ) (terms : List (ℤ × List ℤ))
    (f : List ℤ → ℤ) :
    ((addWordTerm term terms).map (fun (c, w) => c * f w)).sum =
      term.1 * f term.2 + (terms.map (fun (c, w) => c * f w)).sum := by
  rcases term with ⟨c, w⟩
  induction terms with
  | nil => simp [addWordTerm]
  | cons head rest ih =>
    rcases head with ⟨d, v⟩
    by_cases same : w = v
    · subst v
      simp only [addWordTerm, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [add_mul, add_assoc]
    · simp only [addWordTerm, same, ↓reduceIte, List.map_cons, List.sum_cons] at *
      rw [ih, add_left_comm]

/-- Collect equal descendant words before further Gram recursion. -/
private def collectWordTerms : List (ℤ × List ℤ) → List (ℤ × List ℤ)
  | [] => []
  | term :: rest =>
    if term.1 = 0 then collectWordTerms rest else addWordTerm term (collectWordTerms rest)

private theorem sum_collectWordTerms (terms : List (ℤ × List ℤ)) (f : List ℤ → ℤ) :
    ((collectWordTerms terms).map (fun (c, w) => c * f w)).sum =
      (terms.map (fun (c, w) => c * f w)).sum := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨c, w⟩
    by_cases hc : c = 0
    · simp [collectWordTerms, hc, ih]
    · simp [collectWordTerms, hc, sum_addWordTerm, ih]

/-- The coefficient of the primary after commuting the adjoint word through
the negative modes. The head has `L₀` eigenvalue `h`. -/
def primaryGram (h : ℤ) (positive negative : List ℤ) : ℤ :=
  match positive with
  | [] => if negative.isEmpty then 1 else 0
  | r :: rs =>
    ((collectWordTerms (primaryWordAction h r negative)).map
      (fun (c, word) => c * primaryGram h rs word)).sum

/-- Both descendant words pair by an integer Gram coefficient times the pairing
of their highest-weight heads. The recurrence uses the right head's eigenvalue. -/
theorem descendant_pair_eq_primaryGram {ω a b : V} {h : ℤ} {form : BilinForm ℂ V}
    (vir : VirasoroRelations F ω)
    (adj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (ha : ∀ m > (0 : ℤ), μ (m + 1) ω a = 0)
    (hb : ∀ m > (0 : ℤ), μ (m + 1) ω b = 0)
    (weight : μ 1 ω b = (h : ℂ) • b)
    (rs ts : List ℤ) (valid : ∀ t ∈ ts, 0 < t) :
    form (descendant F ω a rs) (descendant F ω b ts) =
      (primaryGram h rs ts : ℂ) * form a b := by
  induction rs generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [descendant, primaryGram]
    | cons t ts =>
      have step := adj (-t) a (descendant F ω b ts)
      rw [show 1 - -t = t + 1 by omega, ha t (valid t (by simp)), map_zero,
        LinearMap.zero_apply, show -t + 1 = 1 - t by omega] at step
      simpa [descendant, primaryGram] using step.symm
  | cons r rs ih =>
    rw [descendant, adj, primaryWordAction_sound vir weight hb, map_list_sum, primaryGram,
      sum_collectWordTerms, Int.cast_list_sum]
    simp only [List.map_map]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, word⟩ ht
    change form (descendant F ω a rs) ((c : ℂ) • descendant F ω b word) =
      ((c * primaryGram h rs word : ℤ) : ℂ) * form a b
    rw [map_smul, smul_eq_mul, ih _ (primaryWordAction_positive valid ht), Int.cast_mul, mul_assoc]

/-- Descendant words from distinct highest weights are orthogonal, including
when both descendants lie in the same grade. -/
theorem descendant_pair_zero_of_ne_head_weights {ω a b : V} {g h : ℤ} {form : BilinForm ℂ V}
    (vir : VirasoroRelations F ω)
    (adj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (ha : ∀ m > (0 : ℤ), μ (m + 1) ω a = 0)
    (hb : ∀ m > (0 : ℤ), μ (m + 1) ω b = 0)
    (wa : μ 1 ω a = (g : ℂ) • a) (wb : μ 1 ω b = (h : ℂ) • b) (hne : g ≠ h)
    (rs ts : List ℤ) (valid : ∀ t ∈ ts, 0 < t) :
    form (descendant F ω a rs) (descendant F ω b ts) = 0 := by
  have step := adj 0 a b
  simp only [sub_zero, zero_add, wa, wb, map_smul, LinearMap.smul_apply, smul_eq_mul] at step
  have scalar : (g : ℂ) - (h : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have pair : form a b = 0 := (mul_eq_zero.mp (show
      ((g : ℂ) - (h : ℂ)) * form a b = 0 by rw [sub_mul, step, sub_self])).resolve_left scalar
  rw [descendant_pair_eq_primaryGram vir adj ha hb wb rs ts valid, pair, mul_zero]

#print axioms descendant_pair_eq_primaryGram
#print axioms descendant_pair_zero_of_ne_head_weights

/-- The level-`d` span uses all negative-mode words of total degree `d`. -/
noncomputable def descendantLevel (F : StateFieldVertexAlgebra V) (ω x : V)
    (d : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ rs : List ℤ, (∀ r ∈ rs, 0 < r) ∧
    rs.sum = d ∧ descendant F ω x rs = y}

private theorem vacuumWord_append_one {ω : V} (rs : List ℤ) :
    vacuumWord F ω (rs ++ [1]) = 0 := by
  induction rs with
  | nil =>
    rw [List.nil_append, vacuumWord, vacuumWord, show (1 : ℤ) - 1 = 0 by decide]
    exact F.creativity ω 0 (by decide)
  | cons r rs ih => simp only [List.cons_append, vacuumWord, ih, map_zero]

private theorem descendant_swap {ω x : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (pre : List ℤ) (r t : ℤ) (rs : List ℤ) (hr : 0 < r) (ht : 0 < t) :
    descendant F ω x (pre ++ r :: t :: rs) =
      descendant F ω x (pre ++ t :: r :: rs) +
        ((t - r : ℤ) : ℂ) • descendant F ω x (pre ++ (r + t) :: rs) := by
  induction pre with
  | nil =>
    have h := vir (-r) (-t) (descendant F ω x rs)
    have hc : central (-r) (-t) = 0 := by
      simp only [central, show -r + -t ≠ 0 by omega, ↓reduceIte]
    simpa only [List.nil_append, descendant, hc, Int.cast_zero, zero_smul, add_zero,
      show -r + 1 = 1 - r by omega, show -t + 1 = 1 - t by omega,
      show -r - -t = t - r by omega, show -r + -t + 1 = 1 - (r + t) by omega] using h
  | cons a pre ih => simp only [List.cons_append, descendant, ih, map_add, map_smul]

private theorem descendant_sub_mem_of_perm {ω x : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (S : Submodule ℂ V) {rs ts : List ℤ} (perm : rs.Perm ts)
    (pre : List ℤ) (positive : ∀ r ∈ pre ++ rs, 0 < r)
    (shorter : ∀ us : List ℤ, (∀ r ∈ us, 0 < r) → us.sum = (pre ++ rs).sum →
      us.length < (pre ++ rs).length → descendant F ω x us ∈ S) :
    descendant F ω x (pre ++ rs) - descendant F ω x (pre ++ ts) ∈ S := by
  induction perm generalizing pre with
  | nil => rw [sub_self]; exact S.zero_mem
  | cons a perm ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a])
        (by simpa only [List.append_assoc, List.singleton_append] using positive)
        (by simpa only [List.append_assoc, List.singleton_append] using shorter)
  | swap t r tail =>
    have hr := positive r (by simp)
    have ht := positive t (by simp)
    rw [descendant_swap vir pre r t tail hr ht, add_sub_cancel_left]
    apply S.smul_mem
    apply shorter
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact positive q (List.mem_append_left _ hq)
      · rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact positive q (List.mem_append_right _ (by simp [hq]))
    · simp only [List.sum_append, List.sum_cons]
      omega
    · simp
  | trans p q ihp ihq =>
    have sameSum := (p.append_left pre).sum_eq
    have sameLength := (p.append_left pre).length_eq
    have hy := ihq pre
      (fun r hr => positive r ((p.append_left pre).mem_iff.mpr hr))
      (fun us hu hsum hlen => shorter us hu (hsum.trans sameSum.symm) (sameLength ▸ hlen))
    simpa only [sub_add_sub_cancel] using S.add_mem (ihp pre positive shorter) hy

private theorem descendant_mem_of_sorted {ω x : V}
    (vir : VirasoroRelations F ω) (S : Submodule ℂ V) (d : ℤ)
    (ordered : ∀ rs : List ℤ, (∀ r ∈ rs, 0 < r) → rs.sum = d →
      rs.Pairwise (· ≥ ·) → descendant F ω x rs ∈ S)
    (rs : List ℤ) (hp : ∀ r ∈ rs, 0 < r) (hs : rs.sum = d) :
    descendant F ω x rs ∈ S := by
  induction hlen : rs.length using Nat.strong_induction_on generalizing rs with
  | h k ih =>
    let ts := rs.mergeSort (· ≥ ·)
    have perm : rs.Perm ts := (List.mergeSort_perm _ _).symm
    have hts := ordered ts (fun r hr => hp r (perm.mem_iff.mpr hr))
      (perm.sum_eq.symm.trans hs) List.sortedGE_mergeSort.pairwise
    have diff := descendant_sub_mem_of_perm vir S perm [] (by simpa using hp)
      (fun us hu hsum hlt => ih us.length (by simpa [hlen] using hlt) us hu
        (by simpa [hs] using hsum) rfl)
    simpa only [List.nil_append, sub_add_cancel] using S.add_mem diff hts

/-- Virasoro commutation orders the descendants of any head at each level. -/
theorem descendantLevel_eq_span_ordered_words {ω x : V} (vir : VirasoroRelations F ω)
    (d : ℤ) :
    descendantLevel F ω x d = Submodule.span ℂ
      {v | ∃ rs : List ℤ, (∀ r ∈ rs, 0 < r) ∧ rs.Pairwise (· ≥ ·) ∧
        rs.sum = d ∧ descendant F ω x rs = v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, hs, rfl⟩
    apply descendant_mem_of_sorted vir _ d _ rs hp hs
    intro ts ht tsSum tsOrd
    exact Submodule.subset_span ⟨ts, ht, tsOrd, tsSum, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, _, hs, rfl⟩
    exact Submodule.subset_span ⟨rs, hp, hs, rfl⟩

/-- Virasoro commutation orders the vacuum descendants at each weight. A
commutator shortens the word, and any ordered word ending in `L₋₁` vanishes. -/
theorem descendantLevel_eq_span_ordered {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (d : ℤ) :
    descendantLevel F ω F.vacuum d = Submodule.span ℂ
      {v | ∃ rs : List ℤ, (∀ r ∈ rs, 1 < r) ∧ rs.Pairwise (· ≥ ·) ∧
        rs.sum = d ∧ vacuumWord F ω rs = v} := by
  let S := Submodule.span ℂ
    {v | ∃ rs : List ℤ, (∀ r ∈ rs, 1 < r) ∧ rs.Pairwise (· ≥ ·) ∧
      rs.sum = d ∧ vacuumWord F ω rs = v}
  have ordered (rs : List ℤ) (hp : ∀ r ∈ rs, 0 < r) (hs : rs.sum = d)
      (ho : rs.Pairwise (· ≥ ·)) : vacuumWord F ω rs ∈ S := by
    rcases rs.eq_nil_or_concat' with rfl | ⟨pre, r, rfl⟩
    · exact Submodule.subset_span ⟨[], by simp, by simp, hs, rfl⟩
    have hr := hp r (by simp)
    by_cases h : r = 1
    · rw [h, vacuumWord_append_one]
      exact S.zero_mem
    · refine Submodule.subset_span ⟨pre ++ [r], ?_, ho, hs, rfl⟩
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · have htr := (List.pairwise_append.mp ho).2.2 t ht r (by simp)
        omega
      · have : t = r := List.mem_singleton.mp ht
        omega
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, hs, rfl⟩
    rw [descendant_vacuum_eq_word]
    rw [← descendant_vacuum_eq_word]
    apply descendant_mem_of_sorted vir S d _ rs hp hs
    intro ts hp' hs' ho
    rw [descendant_vacuum_eq_word]
    exact ordered ts hp' hs' ho
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, _, hs, rfl⟩
    exact Submodule.subset_span ⟨rs, fun r hr => lt_trans (by decide) (hp r hr), hs,
      descendant_vacuum_eq_word ω rs⟩

/-- Any family covering the ordered words of a level and consisting of valid
words at that level spans the vacuum descendants. -/
theorem descendantLevel_eq_span_word_family {ω : V} {ι : Type*}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    {d : ℤ} (word : ι → List ℤ)
    (valid : ∀ i r, r ∈ word i → 1 < r) (weight : ∀ i, (word i).sum = d)
    (cover : ∀ rs : List ℤ, (∀ r ∈ rs, 1 < r) → rs.Pairwise (· ≥ ·) →
      rs.sum = d → rs ∈ Set.range word) :
    descendantLevel F ω F.vacuum d = Submodule.span ℂ
      (Set.range fun i => vacuumWord F ω (word i)) := by
  apply le_antisymm
  · rw [descendantLevel_eq_span_ordered vir]
    apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, ho, hs, rfl⟩
    obtain ⟨i, rfl⟩ := cover rs hp ho hs
    exact Submodule.subset_span ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨word i, fun r hr => lt_trans (by decide)
      (valid i r hr), weight i, descendant_vacuum_eq_word ω _⟩

/-- Each descendant level is finite dimensional. Positive word entries at
level `d` bound both the word length and every entry by `d`. -/
theorem finiteDimensional_descendantLevel (F : StateFieldVertexAlgebra V) (ω x : V)
    (d : ℤ) : FiniteDimensional ℂ (descendantLevel F ω x d) := by
  classical
  apply FiniteDimensional.span_of_finite
  let I := Fin (d.toNat + 1)
  let value : I → ℤ := fun i => (i.val : ℤ)
  have bounded : ∀ rs : List ℤ, (∀ r ∈ rs, 0 < r) →
      (rs.length : ℤ) ≤ rs.sum ∧ ∀ r ∈ rs, r ≤ rs.sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro hrs
      obtain ⟨hlen, hentry⟩ := ih (fun s hs => hrs s (by simp [hs]))
      have hr := hrs r (by simp)
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · have := hentry s hs
        omega
  refine ((List.finite_length_le I d.toNat).image
    (fun rs => descendant F ω x (rs.map value))).subset ?_
  rintro _ ⟨rs, hrs, hsum, rfl⟩
  obtain ⟨hlen, hentry⟩ := bounded rs hrs
  let lift (r : ℤ) (hr : 0 < r ∧ r ≤ d) : I :=
    ⟨r.toNat, by omega⟩
  have h (r : ℤ) (hr : r ∈ rs) : 0 < r ∧ r ≤ d :=
    ⟨hrs r hr, hsum ▸ hentry r hr⟩
  refine ⟨rs.pmap lift h, by simp only [Set.mem_ofPred_eq, List.length_pmap]; omega, ?_⟩
  apply congrArg (descendant F ω x)
  rw [List.map_pmap]
  calc
    _ = rs.pmap (fun r _ => r) h := by
      apply List.pmap_congr_left
      intro r _ hr _
      exact Int.toNat_of_nonneg hr.1.le
    _ = rs := by simp [List.pmap_eq_map]

private theorem descendantLevel_word {ω x : V} (rs : List ℤ)
    (hrs : ∀ r ∈ rs, 0 < r) :
    descendant F ω x rs ∈ descendantLevel F ω x rs.sum :=
  Submodule.subset_span ⟨rs, hrs, rfl, rfl⟩

private theorem descendantLevel_nonpositive {ω x y : V} {d : ℤ} (hd : d ≤ 0)
    (hy : y ∈ descendantLevel F ω x d) :
    y ∈ if d = 0 then Submodule.span ℂ {x} else ⊥ := by
  classical
  refine (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨rs, hrs, hsum, rfl⟩
  cases rs with
  | nil =>
    simp only [List.sum_nil] at hsum
    simp [← hsum, descendant, Submodule.mem_span_singleton_self]
  | cons r rs =>
    have hr := hrs r (by simp)
    have htail : 0 ≤ rs.sum :=
      List.sum_nonneg fun s hs => (hrs s (by simp [hs])).le
    simp only [List.sum_cons] at hsum
    omega

/-- A negative Virasoro mode raises a descendant level by the opposite of its index. -/
theorem negative_mode_mem_descendantLevel {ω x y : V} {d m : ℤ} (hm : m < 0)
    (hy : y ∈ descendantLevel F ω x d) :
    μ (m + 1) ω y ∈ descendantLevel F ω x (d - m) := by
  change y ∈ (descendantLevel F ω x (d - m)).comap (μ (m + 1) ω)
  refine (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨rs, hrs, rfl, rfl⟩
  have h := descendantLevel_word (F := F) (ω := ω) (x := x) (-m :: rs) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact hrs r hr)
  rwa [descendant, List.sum_cons, show 1 - -m = m + 1 by omega,
    show -m + rs.sum = rs.sum - m by omega] at h

/-- Every Virasoro mode shifts the descendant level by its negative index. -/
theorem virasoro_mode_mem_descendantLevel {ω x : V} {h : ℤ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (h : ℂ) • x)
    (m d : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ (m + 1) ω y ∈ descendantLevel F ω x (d - m) := by
  suffices words : ∀ (rs : List ℤ), (∀ r ∈ rs, 0 < r) → ∀ m : ℤ,
      μ (m + 1) ω (descendant F ω x rs) ∈ descendantLevel F ω x (rs.sum - m) by
    change y ∈ (descendantLevel F ω x (d - m)).comap (μ (m + 1) ω)
    refine (Submodule.span_le.mpr ?_) hy
    rintro _ ⟨rs, hrs, rfl, rfl⟩
    exact words rs hrs m
  intro rs
  induction rs with
  | nil =>
    intro _ m
    have hx := descendantLevel_word (F := F) (ω := ω) (x := x) [] (by simp)
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact negative_mode_mem_descendantLevel hm hx
    · simp only [List.sum_nil, sub_zero, zero_add, descendant] at *
      rw [weight]
      exact Submodule.smul_mem _ _ hx
    · rw [descendant, highest m hm]
      exact Submodule.zero_mem _
  | cons r rs ih =>
    intro hrs m
    have hr := hrs r (by simp)
    have tail : ∀ s ∈ rs, 0 < s := fun s hs => hrs s (by simp [hs])
    rw [descendant, List.sum_cons, show 1 - r = -r + 1 by omega, vir]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · have pass := negative_mode_mem_descendantLevel
        (show -r < 0 by omega) (ih tail m)
      simpa only [show rs.sum - m - -r = r + rs.sum - m by omega] using pass
    · apply Submodule.smul_mem
      simpa only [show m + -r = m - r by omega,
        show rs.sum - (m - r) = r + rs.sum - m by omega] using ih tail (m - r)
    · by_cases hm : m + -r = 0
      · rw [show r + rs.sum - m = rs.sum by omega]
        exact Submodule.smul_mem _ _ (descendantLevel_word rs tail)
      · simp [central, hm]

/-- Descendants of a homogeneous head lie in the grade given by the head and level. -/
theorem descendantLevel_le_grade {G : Grading F} {ω b : V} {k : ℤ}
    (hω : ω ∈ G.grade 2) (hb : b ∈ G.grade k) (d : ℤ) :
    descendantLevel F ω b d ≤ G.grade (k + d) := by
  have word (rs : List ℤ) : descendant F ω b rs ∈ G.grade (k + rs.sum) := by
    induction rs with
    | nil => simpa only [descendant, List.sum_nil, add_zero] using hb
    | cons r rs ih =>
      simpa only [descendant, List.sum_cons, show -r + 1 = 1 - r by omega,
        show k + rs.sum - -r = k + (r + rs.sum) by omega] using
        G.virasoroMode_mem hω ih (-r)
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, _, rfl, rfl⟩
  exact word rs

/-- In a Virasoro highest-weight module at central charge 48, vanishing
ordinary zero-mode traces of its primary through grade `N` propagate to
every homogeneous descendant on that same grade prefix. -/
theorem descendantLevel_trace_zero {G : Grading F} {ω b : V} {k N : ℕ}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k)
    (translate : F.translation = μ 0 ω)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω b = 0)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (vanish : ∀ n ≤ N, LinearMap.trace ℂ (G.grade n) (G.modeBlock hb n n) = 0)
    (d : ℕ) {w : V} (hw : w ∈ descendantLevel F ω b d) (n : ℕ) (hn : n ≤ N) :
    G.zeroModeTraceAt n ((k : ℤ) + d) w = 0 := by
  have weight : μ 1 ω b = ((k : ℤ) : ℂ) • b := by
    simpa only [Int.cast_natCast] using energy k hb
  suffices all : ∀ e : ℕ, ∀ t ≤ N,
      descendantLevel F ω b e ≤ LinearMap.ker (G.zeroModeTraceAt t ((k : ℤ) + e)) by
    exact LinearMap.mem_ker.mp (all d n hn hw)
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro t ht
    apply Submodule.span_le.mpr
    rintro _ ⟨rs, hrs, hsum, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases rs with
    | nil =>
      have he : e = 0 := by simp only [List.sum_nil] at hsum; omega
      subst e
      simpa only [descendant, Nat.cast_zero, add_zero, G.zeroModeTraceAt_eq t hb] using vanish t ht
    | cons r rs =>
      have hr := hrs r (by simp)
      have tailPos : ∀ s ∈ rs, 0 < s := fun s hs => hrs s (by simp [hs])
      have sumNonneg : 0 ≤ rs.sum := List.sum_nonneg fun s hs => (tailPos s hs).le
      simp only [List.sum_cons] at hsum
      let l := rs.sum.toNat
      have hl : (l : ℤ) = rs.sum := Int.toNat_of_nonneg sumNonneg
      have hlt : l < e := by omega
      let y := descendant F ω b rs
      have hy : y ∈ descendantLevel F ω b l := hl ▸ descendantLevel_word rs tailPos
      have hyGrade : y ∈ G.grade (↑(k + l) : ℤ) := by
        rw [Nat.cast_add]
        exact descendantLevel_le_grade hω hb l hy
      have lowerTrace (a : ℤ) (ha : a < (e : ℤ)) {v : V}
          (hv : v ∈ descendantLevel F ω b a) (u : ℕ) (hu : u ≤ N) :
          G.zeroModeTraceAt u ((k : ℤ) + a) v = 0 := by
        by_cases hnneg : 0 ≤ a
        · have cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hnneg
          have zero := ih a.toNat (by omega) u hu
          rw [cast] at zero
          exact LinearMap.mem_ker.mp (zero hv)
        · have zero := descendantLevel_nonpositive (show a ≤ 0 by omega) hv
          simp only [ite_eq_right (show a ≠ 0 by omega), Submodule.mem_bot] at zero
          rw [zero, map_zero]
      have traceY (u : ℕ) (hu : u ≤ N) :
          LinearMap.trace ℂ (G.grade u) (G.modeBlock hyGrade u u) = 0 := by
        have z := lowerTrace l (by omega) hy u hu
        rw [← Nat.cast_add, G.zeroModeTraceAt_eq u hyGrade] at z
        exact z
      have positive (u : ℕ) (hu : u ≤ N) (j : ℕ) (_ : j < 2 + (k + l)) (hj : 2 ≤ j) :
          LinearMap.trace ℂ (G.grade u) (G.iterateBlock hω hyGrade (j + 1) u) = 0 := by
        have closed := virasoro_mode_mem_descendantLevel vir highest weight ((j : ℤ) - 1) l hy
        rw [sub_add_cancel] at closed
        have z := lowerTrace ((l : ℤ) - (j - 1)) (by omega) closed u hu
        have hjGrade : μ j ω y ∈ G.grade ((k : ℤ) + ((l : ℤ) - (j - 1))) :=
          descendantLevel_le_grade hω hb _ closed
        rw [G.zeroModeTraceAt_eq u hjGrade] at z
        have block : G.iterateBlock hω hyGrade (j + 1) u = G.modeBlock hjGrade u u := by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          change μ (2 + ↑(k + l) - ↑(j + 1) + u - u - 1)
              (μ (↑(j + 1) - 1) ω y) x =
            μ ((k : ℤ) + ((l : ℤ) - (j - 1)) + u - u - 1) (μ j ω y) x
          rw [show (↑(j + 1) : ℤ) - 1 = j by push_cast; omega,
            show (2 : ℤ) + ↑(k + l) - ↑(j + 1) + u - u - 1 =
              k + ((l : ℤ) - (j - 1)) + u - u - 1 by push_cast; omega]
        rwa [block]
      let m := (r - 1).toNat
      have rindex : -(m : ℤ) - 1 = -r := by
        dsimp [m]
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have z := G.negative_virasoro_trace_zero hω hyGrade translate energy traceY positive m t ht
      have descendantGrade : descendant F ω b (r :: rs) ∈ G.grade ((k : ℤ) + e) :=
        descendantLevel_le_grade hω hb _ (hsum ▸ descendantLevel_word (r :: rs) hrs)
      rw [G.zeroModeTraceAt_eq t descendantGrade]
      have block :
          G.modeBlock descendantGrade t t =
            G.modeBlock (G.virasoroMode_mem hω hyGrade (-(m : ℤ) - 1)) t t := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change μ ((k : ℤ) + e + t - t - 1) (μ (1 - r) ω y) x =
          μ (↑(k + l) - (-(m : ℤ) - 1) + t - t - 1) (μ (-(m : ℤ) - 1 + 1) ω y) x
        rw [rindex, show -r + 1 = 1 - r by omega, Nat.cast_add,
          show (k : ℤ) + e + t - t - 1 = (k : ℤ) + l - -r + t - t - 1 by omega]
      rwa [block]

#print axioms descendantLevel_trace_zero

set_option backward.isDefEq.respectTransparency false in
private theorem vacuum_mode_apply (j : ℤ) (y : V) :
    μ j F.vacuum y = if j = -1 then y else 0 := by
  classical
  change (VertexOperator.ncoeff (F.stateField F.vacuum) j) y = _
  rw [F.vacuum_field, FieldNormalProduct.identityField, VertexOperator.ncoeff_of_coeff]
  by_cases hj : j = -1
  · simp [hj]
  · simp [hj, show -j - 1 ≠ 0 by omega]

/-- The ordinary iterate formula obtained by setting the first Borcherds index to zero. -/
theorem borcherds_iterate_zero (a u x : V) (j k : ℤ) :
    μ j (μ k a u) x = ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial k i) •
      (μ (k - i) a (μ (j + i) u x) -
        epsilon k • μ (j + k - i) u (μ i a x)) := by
  have raw := (F.borcherds a u x 0 j k).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial 0 i • μ (0 + j - i) (μ (k + i) a u) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial k i) •
      (μ (0 + k - i) a (μ (j + i) u x) -
        epsilon k • μ (j + k - i) u (μ (0 + i) a x)) at raw
  rw [finsum_eq_single _ 0] at raw
  · simpa only [integerBinomial, Ring.choose_zero_right, Int.cast_one,
      Nat.cast_zero, add_zero, zero_add, sub_zero, one_smul] using raw
  · intro i hi
    rw [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi), Int.cast_zero, zero_smul]

/-- Every mode of a vacuum word preserves the Virasoro descendants of a
highest-weight vector, with the shift given by the word's weight and mode index. -/
theorem vacuumWord_mode_mem_descendantLevel {ω x : V} {h : ℤ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (h : ℂ) • x)
    (rs : List ℤ) (d j : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ j (vacuumWord F ω rs) y ∈ descendantLevel F ω x (d + rs.sum - j - 1) := by
  classical
  induction rs generalizing d j y with
  | nil =>
    simp only [vacuumWord, List.sum_nil, add_zero]
    rw [vacuum_mode_apply]
    split
    · rename_i hj
      simpa [hj] using hy
    · exact Submodule.zero_mem _
  | cons r rs ih =>
    rw [vacuumWord, borcherds_iterate_zero, List.sum_cons]
    have term (i : ℕ) :
        ((-1 : ℂ) ^ i * integerBinomial (1 - r) i) •
          (μ (1 - r - i) ω (μ (j + i) (vacuumWord F ω rs) y) -
            epsilon (1 - r) • μ (j + (1 - r) - i) (vacuumWord F ω rs) (μ i ω y)) ∈
          descendantLevel F ω x (d + (r + rs.sum) - j - 1) := by
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      · have hf := virasoro_mode_mem_descendantLevel vir highest weight
          (-r - i) _ (ih d (j + i) hy)
        simpa only [show -r - (i : ℤ) + 1 = 1 - r - i by omega,
          show d + rs.sum - (j + (i : ℤ)) - 1 - (-r - i) = d + (r + rs.sum) - j - 1 by
            omega] using hf
      · have hs := virasoro_mode_mem_descendantLevel vir highest weight ((i : ℤ) - 1) d hy
        rw [sub_add_cancel] at hs
        have hg := ih _ (j + (1 - r) - i) hs
        simpa only [show d - ((i : ℤ) - 1) + rs.sum - (j + (1 - r) - i) - 1 =
          d + (r + rs.sum) - j - 1 by omega] using hg
    rw [finsum_def]
    split
    · exact Submodule.sum_mem _ fun i _ => term i
    · exact Submodule.zero_mem _

end Descendants

section Certificate

/-- The block index is the weight minus four. Each row lists the descending
partitions into parts at least two. -/
def words (block : Fin 7) : List (List ℤ) :=
  match block.val with
  | 0 => [[4], [2, 2]]
  | 1 => [[5], [3, 2]]
  | 2 => [[6], [4, 2], [3, 3], [2, 2, 2]]
  | 3 => [[7], [5, 2], [4, 3], [3, 2, 2]]
  | 4 => [[8], [6, 2], [5, 3], [4, 4], [4, 2, 2], [3, 3, 2], [2, 2, 2, 2]]
  | 5 => [[9], [7, 2], [6, 3], [5, 4], [5, 2, 2], [4, 3, 2], [3, 3, 3], [3, 2, 2, 2]]
  | 6 => [[10], [8, 2], [7, 3], [6, 4], [6, 2, 2], [5, 5], [5, 3, 2], [4, 4, 2], [4, 3, 3], [4,
        2, 2, 2], [3, 3, 2, 2], [2, 2, 2, 2, 2]]
  | _ => []

def word (block : Fin 7) (p : Fin (words block).length) : List ℤ :=
  (words block).get p

/-- The dual coefficients for the zero mode on a weight-three primary. -/
def primaryDual (block : Fin 7) (p : Fin (words block).length) : ℚ :=
  let coefficients : List ℚ := match block.val with
    | 0 => [69 / 2096, 1 / 131]
    | 1 => [-23 / 1048, -1 / 131]
    | 2 => [3601 / 251389, 2027 / 502778, 15353 / 8044448, 919 / 3016668]
    | 3 => [-10803 / 1005556, -5405 / 2011112, -8109 / 4022224, -919 / 2011112]
    | 4 => [1381327 / 171950076, 453509 / 257925114, 5546231 / 4126801824, 61019 / 114633384,
        249551 / 1031700456, 29468 / 128962557, 27737 / 3095101368]
    | 5 => [-90907 / 14329173, -170060 / 128962557, -113389 / 128962557, -61019 / 85975038,
        -41585 / 257925114, -31199 / 128962557, -78595 / 2063400912, -27737 / 1547550684]
    | 6 => [865093 / 171950076, 2036441 / 2063400912, 907043 / 1375600608, 159643 / 343900152,
        12115 / 114633384, 30511 / 128962557, 166369 / 1031700456, 88073 / 1375600608,
        41609 / 687800304, 19613 / 2063400912, 365 / 27150012, 12859 / 61902027360]
    | _ => []
  coefficients[p.val]?.getD 0

/-- The scalar of a vacuum word on the highest-weight-three line. -/
def primaryEigenvalue : List ℤ → ℤ
  | [] => 1
  | r :: rs =>
    (if r % 2 = 0 then 1 else -1) * (rs.sum + 3 * (r - 1)) * primaryEigenvalue rs

open StateFieldResidueReconstruction (integerBinomial epsilon)

private theorem primary_zero_mode_step {ω x u : V} {r w : ℤ}
    (translate : F.translation = μ 0 ω)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (3 : ℂ) • x)
    (above : ∀ j ≥ w, μ j u x = 0) (hr : 1 < r) :
    μ (r + w - 1) (μ (1 - r) ω u) x =
      (((if r % 2 = 0 then 1 else -1) * (w + 3 * (r - 1)) : ℤ) : ℂ) •
        μ (w - 1) u x := by
  classical
  have cov := F.covariance u w
  change F.translation * μ w u - μ w u * F.translation = -(w : ℂ) • μ (w - 1) u at cov
  have covx := LinearMap.congr_fun cov x
  simp only [LinearMap.sub_apply, Module.End.mul_apply,
    above w le_rfl, map_zero, zero_sub, translate, neg_smul] at covx
  have move : μ w u (μ 0 ω x) = (w : ℂ) • μ (w - 1) u x := neg_injective covx
  let sign : ℂ := if r % 2 = 0 then 1 else -1
  have eps : epsilon (1 - r) = -sign := by
    rw [epsilon, neg_one_zpow_eq_ite]
    by_cases parity : r % 2 = 0
    · have odd : ¬ Even (1 - r) := by rw [Int.even_iff]; omega
      simp [sign, parity, odd]
    · have even : Even (1 - r) := by rw [Int.even_iff]; omega
      simp [sign, parity, even]
  rw [borcherds_iterate_zero]
  have simplify (i : ℕ) :
      μ (1 - r - i) ω (μ (r + w - 1 + i) u x) -
        epsilon (1 - r) • μ (r + w - 1 + (1 - r) - i) u (μ i ω x) =
      sign • μ (w - i) u (μ i ω x) := by
    rw [above _ (by omega), map_zero, eps, neg_smul, zero_sub, neg_neg,
      show r + w - 1 + (1 - r) - (i : ℤ) = w - i by omega]
  simp_rw [simplify]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, one_mul, integerBinomial, Ring.choose_zero_right,
      Ring.choose_one_right, Int.cast_one, Nat.cast_zero, sub_zero,
      Nat.cast_one, move, weight, map_smul, smul_smul, ← add_smul]
    apply congrArg (fun c : ℂ => c • μ (w - 1) u x)
    push_cast
    change sign * (w : ℂ) + (-1 * (1 - (r : ℂ))) * sign * 3 =
      sign * ((w : ℂ) + 3 * ((r : ℂ) - 1))
    ring
  · intro i hi
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hi ?_)
    dsimp only
    rw [show (i : ℤ) = ((i : ℤ) - 1) + 1 by omega,
      highest ((i : ℤ) - 1) (by omega), map_zero, smul_zero, smul_zero]

/-- The zero mode of a vacuum word acts on every weight-three highest-weight
vector by the integer scalar used in the primary trace certificate. -/
theorem vacuumWord_zero_mode_on_primary {ω x : V}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (3 : ℂ) • x)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
    μ (rs.sum - 1) (vacuumWord F ω rs) x = (primaryEigenvalue rs : ℂ) • x := by
  induction rs with
  | nil => simp [vacuumWord, primaryEigenvalue, vacuum_mode_apply]
  | cons r rs ih =>
    have hx := descendantLevel_word (F := F) (ω := ω) (x := x) [] (by simp)
    change x ∈ descendantLevel F ω x 0 at hx
    have above (j : ℤ) (hj : rs.sum ≤ j) : μ j (vacuumWord F ω rs) x = 0 := by
      have mem := vacuumWord_mode_mem_descendantLevel vir highest (h := 3)
        (by simpa only [Int.cast_ofNat] using weight) rs 0 j hx
      have low := descendantLevel_nonpositive (by omega) mem
      have neg : (0 : ℤ) + rs.sum - j - 1 ≠ 0 := by omega
      simpa [neg, show rs.sum - j - 1 ≠ 0 by omega] using low
    rw [List.sum_cons, vacuumWord, primary_zero_mode_step translate highest weight above
      (valid r (by simp)), ih (fun s hs => valid s (by simp [hs])),
      primaryEigenvalue, smul_smul]
    push_cast
    rfl

/-- The trace on grade three is the vacuum-line scalar plus the dimension
of the primary summand times the Borcherds-derived scalar. -/
theorem vacuumWord_trace_grade_three {G : Grading F} {ω : V}
    {P : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ (p : P) (m : ℤ), 0 < m → μ (m + 1) ω (iP p) = 0)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r)
    (hw : vacuumWord F ω rs ∈ G.grade rs.sum) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hw 3 3) =
      (e.symm (G.modeBlock hw 3 3 (e (0, 1)))).2 +
        (Module.finrank ℂ P : ℂ) * (primaryEigenvalue rs : ℂ) := by
  let a := (primaryEigenvalue rs : ℂ)
  let T := e.symm.conj (G.modeBlock hw 3 3)
  let v := T (0, 1)
  have primary (p : P) : T (p, 0) = (a • p, 0) := by
    apply e.injective
    dsimp only [T, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.coe_coe]
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change μ (rs.sum + 3 - 3 - 1) (vacuumWord F ω rs) (e (p, 0)) =
      (e (a • p, 0) : V)
    rw [add_sub_cancel_right, coords, coords]
    simp only [zero_smul, add_zero, map_smul]
    exact vacuumWord_zero_mode_on_primary vir translate (highest p) (weightThree p) rs valid
  have matrix : T = LinearMap.prodMap (a • LinearMap.id) (v.2 • LinearMap.id) +
      (LinearMap.snd ℂ P ℂ).smulRight (v.1, (0 : ℂ)) := by
    apply LinearMap.ext
    intro z
    have split : z = (z.1, (0 : ℂ)) + z.2 • ((0 : P), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [split, map_add, map_smul, primary]
    change (a • z.1, (0 : ℂ)) + z.2 • v =
      (a • z.1, v.2 * z.2) + z.2 • (v.1, (0 : ℂ))
    ext <;> simp [mul_comm v.2]
  rw [← LinearMap.trace_conj' (G.modeBlock hw 3 3) e.symm, show e.symm.conj _ = T from rfl,
    matrix, map_add, LinearMap.trace_prodMap', LinearMap.trace_smulRight,
    map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id, Module.finrank_self,
    Nat.cast_one, smul_eq_mul, smul_eq_mul, mul_one]
  change a * (Module.finrank ℂ P : ℂ) + v.2 + 0 =
    v.2 + (Module.finrank ℂ P : ℂ) * a
  ring

private theorem vacuum_descendant_mode (ω u : V) (n : ℤ) (hn : 1 ≤ n) :
    μ n (μ (-2) ω F.vacuum) u = -(n : ℂ) • μ (n - 1) ω u := by
  classical
  have binom (i : ℕ) : (-1 : ℂ)^i * integerBinomial (-2) i = (i : ℂ) + 1 := by
    rw [integerBinomial, Ring.choose_neg', Ring.multichoose_two]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [borcherds_iterate_zero]
  have first (i : ℕ) : μ (n + i) F.vacuum u = 0 := by
    rw [vacuum_mode_apply]
    simp [show n + (i : ℤ) ≠ -1 by omega]
  simp_rw [binom, first, map_zero, zero_sub, vacuum_mode_apply]
  let k := (n - 1).toNat
  rw [finsum_eq_single _ k]
  · have hk : (k : ℤ) = n - 1 := by dsimp [k]; omega
    simp only [hk, show n + (-2) - (n - 1) = -1 by omega, ↓reduceIte,
      epsilon, show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_smul, smul_neg]
    have scalar : (k : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (show (k : ℤ) + 1 = n by omega)
    rw [scalar]
    simp [neg_smul]
  · intro i hi
    have term : n + (-2) - (i : ℤ) ≠ -1 := by
      intro h
      apply hi
      dsimp [k]
      omega
    simp [term]

/-- Skew symmetry reduces the zero mode on `L₋₃1` to two positive
Virasoro modes when grade one vanishes and grade zero is the vacuum line. -/
theorem zero_mode_on_vacuum_descendant {G : Grading F} {ω u : V} {w : ℤ}
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum}) :
    μ (w - 1) u (μ (-2) ω F.vacuum) =
      epsilon w • (-(w - 1 : ℤ) : ℂ) • μ (w - 2) ω u +
        epsilon w • (w : ℂ) • F.translation (μ (w - 1) ω u) := by
  classical
  have h := ((SkewSymmetry.skew_symmetry F u (μ (-2) ω F.vacuum)).1 (w - 1)).2
  change μ (w - 1) u (μ (-2) ω F.vacuum) =
    ∑ᶠ i : ℕ, (((-1 : ℂ) ^ (w - 1 + i + 1)) / (i.factorial : ℂ)) •
      (F.translation ^ i) (μ (w - 1 + i) (μ (-2) ω F.vacuum) u) at h
  have coefficient (i : ℕ) :
      μ (w - 1 + i) (μ (-2) ω F.vacuum) u =
        -((w - 1 + (i : ℤ) : ℤ) : ℂ) • μ (w - 2 + i) ω u := by
    rw [vacuum_descendant_mode _ _ _ (by omega),
      show w - 1 + (i : ℤ) - 1 = w - 2 + i by omega]
  simp_rw [coefficient] at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)] at h
  · rw [h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.factorial_zero, Nat.factorial_one, div_one, add_zero, pow_zero,
      pow_one, Module.End.one_apply, map_smul, epsilon, sub_add_cancel]
    rw [show w - 2 + 1 = w - 1 by omega,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    simp [smul_smul]
  · intro i hi
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h₂ => hi ?_)
    dsimp only
    have hgrade := G.mode_mem homega hu (w - 2 + i)
    rw [show (2 : ℤ) + w - (w - 2 + (i : ℤ)) - 1 = 3 - i by omega] at hgrade
    rcases lt_trichotomy i 3 with hlo | rfl | hhi
    · have heq : i = 2 := by omega
      subst i
      change μ (w - 2 + 2) ω u ∈ G.grade 1 at hgrade
      rw [gradeOne, Submodule.mem_bot] at hgrade
      norm_num only [Nat.cast_ofNat]
      rw [hgrade, smul_zero, map_zero, smul_zero]
    · change μ (w - 2 + 3) ω u ∈ G.grade 0 at hgrade
      rw [gradeZero, Submodule.mem_span_singleton] at hgrade
      norm_num only [Nat.cast_ofNat]
      obtain ⟨c, hc⟩ := hgrade
      have ht : (F.translation ^ (3 : ℕ)) F.vacuum = 0 := by
        rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Module.End.mul_apply,
          F.translation_vacuum, map_zero]
      rw [← hc, map_smul, map_smul, ht, smul_zero, smul_zero, smul_zero]
    · rw [G.negative _ (by omega), Submodule.mem_bot] at hgrade
      rw [hgrade, smul_zero, map_zero, smul_zero]

private theorem vacuum_descendant_ward_readout {G : Grading F} {ω u : V} {w : ℤ}
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (translate : F.translation = μ 0 ω)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (γ : V →ₗ[ℂ] ℂ) :
    γ (μ 4 ω (μ (w - 1) u (μ (-2) ω F.vacuum))) / 96 =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * γ (μ 4 ω (μ (w - 2) ω u)) / 96 +
        epsilon w * (w : ℂ) * γ (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  let y := μ (w - 1) ω u
  have hy : y ∈ G.grade 2 := by
    simpa only [show (2 : ℤ) + w - (w - 1) - 1 = 2 by omega] using
      G.mode_mem homega hu (w - 1)
  have down := G.mode_mem homega hy 4
  have hz : μ 4 ω y = 0 := by
    rwa [show (2 : ℤ) + 2 - 4 - 1 = -1 by decide, G.negative _ (by decide),
      Submodule.mem_bot] at down
  have move : μ 4 ω (F.translation y) = (4 : ℂ) • μ 3 ω y := by
    rw [translate]
    have step := vir 3 (-1) y
    norm_num [central] at step
    simpa [hz] using step
  rw [zero_mode_on_vacuum_descendant homega hu hw gradeOne gradeZero]
  simp only [y] at move
  simp only [map_add, map_smul, move, smul_eq_mul]
  ring

/-- The vacuum diagonal entry of a weight-`w` zero mode on grade three is
the two-row Ward readout given by skew symmetry. -/
theorem zero_mode_vacuum_coordinate {G : Grading F} {ω u : V} {w : ℤ}
    {P : Type*} [AddCommGroup P] [Module ℂ P]
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (highest : ∀ p : P, μ 4 ω (iP p) = 0)
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (translate : F.translation = μ 0 ω)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (γ : V →ₗ[ℂ] ℂ) (norm : γ F.vacuum = 1) :
    (e.symm (G.modeBlock hu 3 3 (e (0, 1)))).2 =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * γ (μ 4 ω (μ (w - 2) ω u)) / 96 +
        epsilon w * (w : ℂ) * γ (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  let v := G.modeBlock hu 3 3 (e (0, 1))
  have v_apply : (v : V) = μ (w - 1) u (μ (-2) ω F.vacuum) := by
    change μ (w + 3 - 3 - 1) u (e (0, 1)) = _
    rw [add_sub_cancel_right, coords]
    simp
  have t0 : μ 4 ω (μ (-2) ω F.vacuum) = (96 : ℂ) • F.vacuum := by
    have step := vir 3 (-3) F.vacuum
    norm_num [central] at step
    have a : μ 4 ω F.vacuum = 0 := F.creativity ω 4 (by decide)
    have b : μ 1 ω F.vacuum = 0 := F.creativity ω 1 (by decide)
    simpa [a, b] using step
  have read (z : P × ℂ) : γ (μ 4 ω (e z)) / 96 = z.2 := by
    rw [coords, map_add, highest, zero_add, map_smul, t0, map_smul, map_smul, norm]
    simp only [smul_eq_mul, mul_one]
    ring
  have equality := read (e.symm v)
  rw [LinearEquiv.apply_symm_apply, v_apply] at equality
  exact equality.symm.trans
    (vacuum_descendant_ward_readout homega hu hw gradeOne gradeZero translate vir γ)

def weight (block : Fin 7) : ℤ := (block.val : ℤ) + 4

/-- The vacuum-line contribution from skew symmetry. The first two weights
use the Virasoro reordering of the row for L₃ L_(w-3). -/
def vacuumDual (w : ℤ) : List (ℚ × List ℤ) :=
  let sign : ℚ := if w % 2 = 0 then 1 else -1
  let first := -(w - 1 : ℤ) / (96 : ℚ) * sign
  let second := (w : ℚ) / 24 * sign
  let firstRows := if w = 4 then [(2 * first, [4])]
    else if w = 5 then [(first, [3, 2]), (first, [5])]
    else [(first, [w - 3, 3])]
  firstRows ++ [(second, [w - 2, 2])]

private theorem vacuumDual_eq_readout {G : Grading F} {ω u : V} {w : ℤ}
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (γ : V →ₗ[ℂ] ℂ) :
    ((vacuumDual w).map (fun (d, rs) => (d : ℂ) * γ (positiveWord F ω rs u))).sum =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * γ (μ 4 ω (μ (w - 2) ω u)) / 96 +
        epsilon w * (w : ℂ) * γ (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  have eps : epsilon w = (if w % 2 = 0 then 1 else -1 : ℂ) := by
    simp [epsilon, neg_one_zpow_eq_ite, Int.even_iff]
  rcases eq_or_ne w 4 with rfl | h4
  · have hz : μ 4 ω u = 0 := by
      have h := G.mode_mem homega hu 4
      norm_num at h
      rwa [gradeOne, Submodule.mem_bot] at h
    have step := vir 3 1 u
    norm_num [central] at step
    simp only [hz, map_zero, zero_add] at step
    simp [vacuumDual, positiveWord, epsilon, step, smul_eq_mul]
    ring
  rcases eq_or_ne w 5 with rfl | h5
  · have step := vir 3 2 u
    norm_num [central] at step
    simp [vacuumDual, positiveWord, epsilon, step]
    ring
  simp [vacuumDual, h4, h5, positiveWord, eps,
    show w - 3 + 1 = w - 2 by omega, show w - 2 + 1 = w - 1 by omega]
  split_ifs <;> push_cast <;> ring

/-- The grade-three trace functional, represented as a sum of positive-mode
vacuum pairings. -/
def traceDual (block : Fin 7) : List (ℚ × List ℤ) :=
  vacuumDual (weight block) ++
    (List.ofFn fun p : Fin (words block).length => (42987519 * primaryDual block p, word block p))

def wardCoefficient (block : Fin 7) (h j : ℤ) : ℚ :=
  ((traceDual block).map (fun (d, rs) => d * -(wardFactor h j rs : ℚ))).sum

/-- The checked dual equation for the whole primary part of the trace. The
entries on the left are evaluated by the Virasoro Gram recurrence. -/
theorem primary_dual_certificate :
    ∀ (block : Fin 7) (q : Fin (words block).length),
      (∑ p : Fin (words block).length,
        primaryDual block p * (vacuumGram (word block p) (word block q) : ℚ)) =
        (primaryEigenvalue (word block q) : ℚ) := by
  decide +kernel

/-- The eight scalar coefficients obtained from the Ward RHS and the two
trace contributions, with the sign of the odd primary vacuum coefficient. -/
theorem one_point_scalar_table :
    wardCoefficient 2 3 (-1) = -83044419 / 4 ∧
    wardCoefficient 1 3 0 = 19196720 ∧
    wardCoefficient 0 3 1 = -17658520 ∧
    wardCoefficient 6 5 (-1) = -453849967 / 6 ∧
    wardCoefficient 5 5 0 = 67135600 ∧
    wardCoefficient 4 5 1 = -473517825 / 8 ∧
    wardCoefficient 3 5 2 = 621461275 / 12 ∧
    wardCoefficient 2 5 3 = -538994525 / 12 := by
  decide +kernel

private theorem word_valid (block : Fin 7) (p : Fin (words block).length) :
    (word block p).all (fun r => decide (1 < r)) = true := by
  revert block p
  decide +kernel

/-- The certificate columns have the homogeneous weight of their block. -/
theorem word_weight (block : Fin 7) (q : Fin (words block).length) :
    (word block q).sum = weight block := by
  revert block q
  decide +kernel

/-- Positive-part compositions with bounded length, including the empty
composition of zero. -/
private def primaryCompositions : ℕ → ℕ → List (List ℤ)
  | 0, d => if d = 0 then [[]] else []
  | k + 1, d => if d = 0 then [[]] else
      (List.range d).flatMap fun j =>
        (primaryCompositions k (d - (j + 1))).map fun rs => ((j + 1 : ℕ) : ℤ) :: rs

private theorem mem_primaryCompositions_iff (k d : ℕ) (rs : List ℤ) :
    rs ∈ primaryCompositions k d ↔
      rs.length ≤ k ∧ (∀ r ∈ rs, 0 < r) ∧ rs.sum = (d : ℤ) := by
  induction k generalizing d rs with
  | zero =>
    cases rs <;> by_cases hd : d = 0 <;> simp [primaryCompositions, hd, eq_comm (a := (0 : ℤ))]
  | succ k ih =>
    cases rs with
    | nil => by_cases hd : d = 0 <;> simp [primaryCompositions, hd, eq_comm (a := (0 : ℤ))]
    | cons r rs =>
      have len : (r :: rs).length ≤ k + 1 ↔ rs.length ≤ k := by simp
      have pos : (∀ z ∈ r :: rs, 0 < z) ↔ 0 < r ∧ (∀ z ∈ rs, 0 < z) := by
        simp only [List.mem_cons, forall_eq_or_imp]
      rw [len, pos, List.sum_cons, primaryCompositions]
      split
      · rename_i hd
        subst d
        simp only [List.mem_singleton, List.cons_ne_nil, false_iff]
        rintro ⟨_, ⟨hr, hpos⟩, hsum⟩
        have nonneg := List.sum_nonneg fun t ht => (hpos t ht).le
        omega
      · rename_i hd
        constructor
        · intro mem
          obtain ⟨j, hj, hjmem⟩ := List.mem_flatMap.mp mem
          obtain ⟨ts, ht, heq⟩ := List.mem_map.mp hjmem
          simp only [List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have lt := List.mem_range.mp hj
          obtain ⟨hlen, hpos, hsum⟩ := (ih _ _).mp ht
          exact ⟨hlen, ⟨by omega, hpos⟩, by omega⟩
        · rintro ⟨hlen, ⟨hr, hpos⟩, hsum⟩
          have nonneg := List.sum_nonneg fun t ht => (hpos t ht).le
          let j := r.toNat - 1
          have hj : j < d := by dsimp [j]; omega
          have hcast : ((j + 1 : ℕ) : ℤ) = r := by dsimp [j]; omega
          refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          exact List.mem_map.mpr ⟨rs, (ih _ _).mpr ⟨hlen, hpos, by omega⟩, by rw [hcast]⟩

/-- The descending positive words of level `d`, i.e. the partitions of `d`. -/
def primaryWords (d : ℕ) : List (List ℤ) :=
  (primaryCompositions d d).filter fun rs => decide (rs.Pairwise (· ≥ ·))

theorem mem_primaryWords_iff (d : ℕ) (rs : List ℤ) :
    rs ∈ primaryWords d ↔ (∀ r ∈ rs, 0 < r) ∧ rs.sum = (d : ℤ) ∧ rs.Pairwise (· ≥ ·) := by
  simp only [primaryWords, List.mem_filter, decide_eq_true_eq, mem_primaryCompositions_iff]
  constructor
  · rintro ⟨⟨_, hp, hs⟩, ho⟩
    exact ⟨hp, hs, ho⟩
  · rintro ⟨hp, hs, ho⟩
    have length_le_sum : (rs.length : ℤ) ≤ rs.sum := by
      clear hs ho
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hr := hp r (by simp)
        have ht := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        omega
    exact ⟨⟨by omega, hp, hs⟩, ho⟩

/-- The enumerated partitions span every actual primary descendant level. -/
theorem descendantLevel_eq_primaryWords_span {ω x : V} (vir : VirasoroRelations F ω) (d : ℕ) :
    descendantLevel F ω x d = Submodule.span ℂ
      (Set.range fun i : Fin (primaryWords d).length =>
        descendant F ω x ((primaryWords d).get i)) := by
  rw [descendantLevel_eq_span_ordered_words vir]
  congr 1
  ext v
  constructor
  · rintro ⟨rs, hp, ho, hs, rfl⟩
    obtain ⟨i, hi⟩ := List.get_of_mem ((mem_primaryWords_iff d rs).mpr ⟨hp, hs, ho⟩)
    exact ⟨i, congrArg (descendant F ω x) hi⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨hp, hs, ho⟩ := (mem_primaryWords_iff d _).mp (List.get_mem ..)
    exact ⟨_, hp, ho, hs, rfl⟩

/-- Words of a given weight with parts at least two and bounded length. -/
def vacuumCompositions : ℕ → ℕ → List (List ℤ)
  | 0, d => if d = 0 then [[]] else []
  | k + 1, d => if d = 0 then [[]] else
      (List.range (d - 1)).flatMap fun j =>
        (vacuumCompositions k (d - (j + 2))).map fun rs => ((j + 2 : ℕ) : ℤ) :: rs

private theorem mem_vacuumCompositions (k : ℕ) (rs : List ℤ) (hlen : rs.length ≤ k)
    (hp : ∀ r ∈ rs, 1 < r) : rs ∈ vacuumCompositions k rs.sum.toNat := by
  induction k generalizing rs with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [hnil, vacuumCompositions]
  | succ k ih =>
    cases rs with
    | nil => simp [vacuumCompositions]
    | cons r rs =>
      have hr := hp r (by simp)
      have htail (t : ℤ) (ht : t ∈ rs) := hp t (List.mem_cons_of_mem _ ht)
      have hsum : 0 ≤ rs.sum := List.sum_nonneg fun t ht => le_trans (by decide) (htail t ht).le
      have hk : rs.length ≤ k := Nat.le_of_succ_le_succ hlen
      let j := r.toNat - 2
      have hcast : ((j + 2 : ℕ) : ℤ) = r := by dsimp [j]; omega
      have hsub : (r + rs.sum).toNat - (j + 2) = rs.sum.toNat := by dsimp [j]; omega
      have hlt : j < (r + rs.sum).toNat - 1 := by dsimp [j]; omega
      rw [List.sum_cons, vacuumCompositions, ite_eq_right (by omega)]
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hlt,
        List.mem_map.mpr ⟨rs, hsub ▸ ih rs hk htail, by rw [hcast]⟩⟩

/-- A weight strictly below twice the next length bound guarantees that the
composition enumeration contains the word. -/
theorem mem_vacuumCompositions_of_sum (k : ℕ) (rs : List ℤ) (hp : ∀ r ∈ rs, 1 < r)
    (bound : rs.sum < 2 * ((k : ℤ) + 1)) : rs ∈ vacuumCompositions k rs.sum.toNat := by
  have hlen : (2 : ℤ) * rs.length ≤ rs.sum := by
    clear bound
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have hr := hp r (by simp)
      have ht := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  exact mem_vacuumCompositions k rs (by omega) hp

private theorem ordered_word_mem (block : Fin 7) (rs : List ℤ) (hp : ∀ r ∈ rs, 1 < r)
    (ho : rs.Pairwise (· ≥ ·)) (hs : rs.sum = weight block) : rs ∈ words block := by
  have bound : weight block ≤ 10 := by
    have := block.isLt
    unfold weight
    omega
  have mem := mem_vacuumCompositions_of_sum 5 rs hp (by omega)
  rw [hs] at mem
  have cert : ∀ j : Fin 7, (vacuumCompositions 5 (weight j).toNat).all
      (fun ts => !decide (ts.Pairwise (· ≥ ·)) || (words j).contains ts) = true := by
    decide +kernel
  have covered := List.all_eq_true.mp (cert block) rs mem
  simpa only [ho, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem] using covered

/-- The displayed rows are the full Virasoro vacuum spans at their weights. -/
theorem descendantLevel_eq_word_span {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (block : Fin 7) :
    descendantLevel F ω F.vacuum (weight block) = Submodule.span ℂ
      (Set.range fun j => vacuumWord F ω (word block j)) := by
  apply descendantLevel_eq_span_word_family vir (word block)
    (fun j r hr => of_decide_eq_true (List.all_eq_true.mp (word_valid block j) r hr))
    (word_weight block)
  intro rs hp ho hs
  exact List.get_of_mem (ordered_word_mem block rs hp ho hs)

/-- The ordinary grade-three zero-mode trace of each certificate word,
with the vacuum diagonal from skew symmetry and the primary diagonal from
Borcherds. -/
theorem certificate_wordTrace {G : Grading F} {ω : V}
    {P : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (dim : Module.finrank ℂ P = 42987519)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ (p : P) (m : ℤ), 0 < m → μ (m + 1) ω (iP p) = 0)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (homega : ω ∈ G.grade 2)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (γ : V →ₗ[ℂ] ℂ) (norm : γ F.vacuum = 1)
    (block : Fin 7) (q : Fin (words block).length)
    (hu : vacuumWord F ω (word block q) ∈ G.grade (word block q).sum) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hu 3 3) =
      ((vacuumDual (weight block)).map (fun (d, rs) =>
        (d : ℂ) * γ (positiveWord F ω rs (vacuumWord F ω (word block q))))).sum +
        42987519 * (primaryEigenvalue (word block q) : ℂ) := by
  have valid : ∀ r ∈ word block q, 1 < r := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using word_valid block q
  have hsum : (word block q).sum = weight block := word_weight block q
  have hw : 4 ≤ (word block q).sum := by rw [hsum, weight]; omega
  rw [vacuumWord_trace_grade_three iP e coords vir translate highest weightThree _ valid hu, dim,
    zero_mode_vacuum_coordinate iP e coords (fun p => highest p 3 (by decide))
      homega hu hw gradeOne gradeZero translate vir γ norm,
    ← vacuumDual_eq_readout homega hu hw gradeOne vir γ, hsum]
  rfl

private theorem row_weights (block : Fin 7) :
    (traceDual block).all (fun row =>
      decide (row.2.sum = weight block) && row.2.all (fun r => decide (0 < r))) = true := by
  revert block
  decide +kernel

/-- The rational certificate on each column, cast from the computed Gram
pairings to the actual complex vacuum words. -/
theorem traceDual_on_vacuumWord {ω : V} {form : BilinForm ℂ V}
    (norm : form F.vacuum F.vacuum = 1)
    (adj : ∀ (r : ℤ) (x : V),
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x)
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (block : Fin 7) (q : Fin (words block).length) :
    let read := fun rs => form F.vacuum (positiveWord F ω rs (vacuumWord F ω (word block q)))
    ((traceDual block).map (fun (d, rs) => (d : ℂ) * read rs)).sum =
      ((vacuumDual (weight block)).map (fun (d, rs) => (d : ℂ) * read rs)).sum +
        42987519 * (primaryEigenvalue (word block q) : ℂ) := by
  have valid : ∀ r ∈ word block q, 1 < r := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using word_valid block q
  have dual := congrArg (fun x : ℚ => (x : ℂ)) (primary_dual_certificate block q)
  push_cast at dual
  simp only [traceDual, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Rat.cast_mul, Rat.cast_ofNat, vacuumGram_eq_pairing norm adj vir _ _ valid,
    Function.comp_apply]
  simp only [mul_assoc, ← Finset.mul_sum, dual]

/-- The trace on a projected primary iterate with arbitrary top vacuum pairing.
The existing rational coefficient includes the odd sign, so the coefficient of
the signed top pairing is its negative. Each vacuum word is still evaluated
by its primary and vacuum-line actions. -/
theorem projected_iterate_trace_of_top {G : Grading F} {ω a b : V} {form : BilinForm ℂ V}
    {h k : ℤ} (grades : LowerGrades G ω form)
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    {top : ℂ} (topPair : form (μ (h + k - 1) a b) F.vacuum = top)
    (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
    (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (adj : ∀ (r : ℤ) (x : V),
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x)
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (block : Fin 7) (j : ℤ) (hw : weight block + j = h + k - 1)
    (trace : V →ₗ[ℂ] ℂ) (design : trace (μ j a b) = trace (π (μ j a b)))
    (project : ∃ α : Fin (words block).length → ℂ,
      π (μ j a b) = ∑ q, α q • vacuumWord F ω (word block q))
    (wordTrace : ∀ q : Fin (words block).length,
      let v := vacuumWord F ω (word block q)
      trace v =
        ((vacuumDual (weight block)).map (fun (d, rs) =>
          (d : ℂ) * form F.vacuum (positiveWord F ω rs v))).sum +
          42987519 * (primaryEigenvalue (word block q) : ℂ)) :
    trace (μ j a b) =
      -(wardCoefficient block h j : ℂ) * top := by
  let read : V →ₗ[ℂ] ℂ :=
    ((traceDual block).map fun (d, rs) =>
      (d : ℂ) • (form F.vacuum).comp (positiveWord F ω rs)).sum
  have read_apply (v : V) :
      read v = ((traceDual block).map (fun (d, rs) =>
        (d : ℂ) * form F.vacuum (positiveWord F ω rs v))).sum := by
    let ev : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ v
    change ev read = _
    rw [show ev read = _ from map_list_sum ev _]
    simp only [List.map_map]
    rfl
  obtain ⟨α, hα⟩ := project
  calc
    trace (μ j a b) = read (π (μ j a b)) := by
      rw [design, hα, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul, read_apply, wordTrace,
        traceDual_on_vacuumWord grades.vacuum_norm adj vir block q]
    _ = -(wardCoefficient block h j : ℂ) * top := by
      rw [neg_mul, ← mul_neg, read_apply, wardCoefficient, Rat.cast_list_sum,
        ← List.sum_map_mul_right]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨d, rs⟩ hrow
      have row := (List.all_eq_true.mp (row_weights block)) _ hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
      change (d : ℂ) * form F.vacuum (positiveWord F ω rs (π (μ j a b))) =
        ((d * -(wardFactor h j rs : ℚ) : ℚ) : ℂ) * -top
      rw [projected_vacuum_pairing_of_top grades ha hb topPair comm primary π fix intertwine
        rs row.2 j (by rw [row.1]; exact hw)]
      push_cast
      ring

/-- The odd-primary trace coefficient obtained from the signed top vacuum pairing. -/
theorem projected_iterate_trace {G : Grading F} {ω a b : V} {form : BilinForm ℂ V}
    {h k : ℤ} (grades : LowerGrades G ω form)
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (aModes : OddPrimaryModes F ω form h a)
    (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
    (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (adj : ∀ (r : ℤ) (x : V),
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x)
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (block : Fin 7) (j : ℤ) (hw : weight block + j = h + k - 1)
    (trace : V →ₗ[ℂ] ℂ) (design : trace (μ j a b) = trace (π (μ j a b)))
    (project : ∃ α : Fin (words block).length → ℂ,
      π (μ j a b) = ∑ q, α q • vacuumWord F ω (word block q))
    (wordTrace : ∀ q : Fin (words block).length,
      let v := vacuumWord F ω (word block q)
      trace v =
        ((vacuumDual (weight block)).map (fun (d, rs) =>
          (d : ℂ) * form F.vacuum (positiveWord F ω rs v))).sum +
          42987519 * (primaryEigenvalue (word block q) : ℂ)) :
    trace (μ j a b) =
      (wardCoefficient block h j : ℂ) * form b (μ (h - k - 1) a F.vacuum) := by
  have topPair := aModes.adjoint (h + k - 1) b F.vacuum
  rw [show 2 * h - 2 - (h + k - 1) = h - k - 1 by omega] at topPair
  simpa only [neg_mul_neg] using
    projected_iterate_trace_of_top grades ha hb topPair comm primary adj vir π fix
      intertwine block j hw trace design project wordTrace

end Certificate

#print axioms descendantLevel_eq_span_ordered
#print axioms descendantLevel_eq_word_span
#print axioms virasoro_mode_mem_descendantLevel
#print axioms vacuumWord_mode_mem_descendantLevel
#print axioms vacuumWord_zero_mode_on_primary
#print axioms vacuumWord_trace_grade_three
#print axioms primary_dual_certificate
#print axioms one_point_scalar_table
#print axioms projected_iterate_trace_of_top
#print axioms projected_iterate_trace

run_cmd do
  for name in [``finiteDimensional_descendantLevel, ``virasoro_mode_mem_descendantLevel,
      ``vacuumWord_mode_mem_descendantLevel, ``vacuumWord_zero_mode_on_primary,
      ``vacuumWord_trace_grade_three, ``zero_mode_on_vacuum_descendant,
      ``zero_mode_vacuum_coordinate, ``certificate_wordTrace] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun axiomName => [``propext, ``Classical.choice, ``Quot.sound].contains axiomName) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end D5.S3.VertexAlgebra.StateField.C48VacuumWard
