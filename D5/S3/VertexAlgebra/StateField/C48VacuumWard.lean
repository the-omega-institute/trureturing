/- GID: D5/S3/VertexAlgebra/StateField/C48VacuumWard
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Virasoro vacuum Ward calculation for grade-three one-point traces at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48LowerPairTrace
import Mathlib.Tactic.FinCases

/-! Positive-mode Ward pairings and the finite Virasoro vacuum trace calculation.
The rational dual columns come from the exact c=48 vacuum certificate
(sshx 6b0b3309c88bcf6d64ea5413); the equations are verified against the
Virasoro recurrence in Lean. -/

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

/-- The Ward pairing of a projected primary iterate is obtained by evaluating
the last mode in the normalized invariant vacuum product. The two primary
weights can differ. The signed top pairing then contains the creation mode
of index h-k-1. -/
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
  rw [fixTop, grades.symmetric.eq F.vacuum, aModes.adjoint,
    show 2 * h - 2 - (h + k - 1) = h - k - 1 by omega]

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

/-- The integer recurrence computes the normalized invariant-form Gram
pairing of two actual vacuum words. -/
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
private def primaryDual (block : Fin 7) (p : Fin (words block).length) : ℚ :=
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

/-- The exact Ward coefficient for a projected primary iterate. The trace
on each vacuum word is evaluated using its vacuum-line and primary actions.
The projection only needs a spanning expression at this weight. -/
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
    _ = (wardCoefficient block h j : ℂ) * form b (μ (h - k - 1) a F.vacuum) := by
      rw [read_apply, wardCoefficient, Rat.cast_list_sum, ← List.sum_map_mul_right]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨d, rs⟩ hrow
      have row := (List.all_eq_true.mp (row_weights block)) _ hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
      change (d : ℂ) * form F.vacuum (positiveWord F ω rs (π (μ j a b))) =
        (((d * -(wardFactor h j rs : ℚ) : ℚ)) : ℂ) * form b (μ (h - k - 1) a F.vacuum)
      rw [projected_vacuum_pairing grades ha hb aModes comm primary π fix intertwine
        rs row.2 j (by rw [row.1]; exact hw)]
      push_cast
      ring

end Certificate

#print axioms positiveWord_on_primary_iterate
#print axioms projected_vacuum_pairing
#print axioms vacuumGram_eq_pairing
#print axioms primary_dual_certificate
#print axioms one_point_scalar_table
#print axioms projected_iterate_trace

end D5.S3.VertexAlgebra.StateField.C48VacuumWard
