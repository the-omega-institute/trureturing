/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summing over all words in a finite alphabet gives rational length series. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.PeriodicTransfer

/-! Aggregate transfer matrices for a finite alphabet of capacity thresholds. -/

set_option autoImplicit false

open Matrix PowerSeries D5.S1.Recurrence.FiniteTransferSeries
open scoped BigOperators

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {ι : Type*} [Fintype ι]

/-- The sum of the transfer matrices of all letters, counting different letters separately. -/
def alphabetMatrix (a H : ℕ) (c : ι → ℕ) : Matrix (Fin (H + 1)) (Fin (H + 1)) ℕ :=
  ∑ l, heightTransfer a H (c l)

/-- Summing the ordered transfer over independently chosen letters gives a power of the
aggregate matrix. The path and cycle observations are linear in this product. -/
theorem sum_wordProduct (a H : ℕ) (c : ι → ℕ) (n : ℕ) :
    ∑ w : Fin n → ι, wordProduct a H (List.ofFn (c ∘ w)) = alphabetMatrix a H c ^ n := by
  classical
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    calc
      _ = ∑ l : ι, ∑ w : Fin n → ι,
          wordProduct a H (List.ofFn (c ∘ Fin.cons l w)) := by
        calc
          _ = ∑ p : ι × (Fin n → ι), wordProduct a H (List.ofFn (c ∘ Fin.cons p.1 p.2)) :=
            (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => ι)) _ _
              (fun _ => rfl)).symm
          _ = _ := Fintype.sum_prod_type _
      _ = ∑ l : ι, heightTransfer a H (c l) * alphabetMatrix a H c ^ n := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← ih, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [List.ofFn_succ]
        simp [wordProduct, Function.comp_def, Fin.cons_succ]
      _ = _ := by rw [← Finset.sum_mul, ← alphabetMatrix, pow_succ']

/-- The determinant denominator for a finite alphabet in the edge-length variable. -/
noncomputable def alphabetDenominator (a H : ℕ) (c : ι → ℕ) : Polynomial ℚ :=
  let M := (Nat.castRingHom ℚ).mapMatrix (alphabetMatrix a H c)
  (pencil M).det

/-- A series obtained by observing the aggregate matrix with a finite sum of row-column
pairs, discarding lengths below the requested minimum. -/
noncomputable def alphabetSeries (a H : ℕ) (c : ι → ℕ) (minLength : ℕ)
    {J : Type*} [Fintype J] (u v : J → Fin (H + 1) → ℚ) : PowerSeries ℚ :=
  let M := (Nat.castRingHom ℚ).mapMatrix (alphabetMatrix a H c)
  let S := ∑ j, scalarSeries M (u j) (v j)
  clip minLength S

/-- For paths use one observation pairing the initial weights with the all-ones column.
For cycles use the sum of observations with matching coordinate rows and columns. -/
theorem alphabet_series_rational (a H : ℕ) (c : ι → ℕ) (minLength : ℕ)
    {J : Type*} [Fintype J] (u v : J → Fin (H + 1) → ℚ) :
    let D := alphabetDenominator a H c
    D.coeff 0 = 1 ∧ ∃ N : Polynomial ℚ,
      (D : PowerSeries ℚ) * alphabetSeries a H c minLength u v = (N : PowerSeries ℚ) := by
  classical
  intro D
  let M := (Nat.castRingHom ℚ).mapMatrix (alphabetMatrix a H c)
  let S := ∑ j, scalarSeries M (u j) (v j)
  have h (x y) := scalarSeries_numerator M x y
  refine ⟨(h 0 0).1, clip_numerator D minLength S ?_⟩
  let N (j : J) := dotProduct (Polynomial.C ∘ u j)
    ((pencil M).adjugate.mulVec (Polynomial.C ∘ v j))
  refine ⟨∑ j, N j, ?_⟩
  simp only [S, Finset.mul_sum]
  rw [show ((∑ j, N j : Polynomial ℚ) : PowerSeries ℚ) =
    ∑ j, (N j : PowerSeries ℚ) from map_sum Polynomial.coeToPowerSeries.ringHom _ _]
  exact Finset.sum_congr rfl fun j _ => (h (u j) (v j)).2

/-- The coefficient observes the sum of actual ordered products at that length. -/
theorem coeff_alphabetSeries (a H : ℕ) (c : ι → ℕ) (minLength n : ℕ)
    {J : Type*} [Fintype J] (u v : J → Fin (H + 1) → ℚ) :
    coeff n (alphabetSeries a H c minLength u v) = if n < minLength then 0 else
      ∑ j, dotProduct (u j) (((Nat.castRingHom ℚ).mapMatrix
        (∑ w : Fin n → ι, wordProduct a H (List.ofFn (c ∘ w)))).mulVec (v j)) := by
  rw [sum_wordProduct]
  rw [alphabetSeries, coeff_clip]
  simp [scalarSeries, map_pow]

/-- The aggregate path series, with lengths counted by edges. -/
noncomputable def alphabetPathSeries (a H : ℕ) (c : ι → ℕ) : PowerSeries ℚ :=
  alphabetSeries a H c 1 (fun (_ : Unit) i => initialWeight a H i) (fun _ _ => 1)

/-- The aggregate labeled cycle series, with lengths counted by edges. -/
noncomputable def alphabetCycleSeries (a H : ℕ) (c : ι → ℕ) : PowerSeries ℚ :=
  alphabetSeries a H c 3 (fun i : Fin (H + 1) => Pi.single i 1) (fun i => Pi.single i 1)

/-- At admissible edge counts, the path coefficient sums the ordered path observations. -/
theorem coeff_alphabetPathSeries (a H : ℕ) (c : ι → ℕ) (n : ℕ) :
    coeff n (alphabetPathSeries a H c) = if n < 1 then 0 else
      (∑ w : Fin n → ι, (initialWeight a H ᵥ* wordProduct a H (List.ofFn (c ∘ w)))
        ⬝ᵥ (fun _ => 1) : ℕ) := by
  classical
  rw [alphabetPathSeries, coeff_alphabetSeries]
  split_ifs
  · rfl
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum, Nat.cast_sum]
  let f (i j : Fin (H + 1)) (w : Fin n → ι) : ℚ :=
    (initialWeight a H i : ℚ) * (wordProduct a H (List.ofFn (c ∘ w)) i j : ℚ)
  change (∑ i, ∑ j, ∑ w, f i j w) = ∑ w, ∑ j, ∑ i, f i j w
  calc
    _ = ∑ j, ∑ i, ∑ w, f i j w := Finset.sum_comm
    _ = ∑ j, ∑ w, ∑ i, f i j w := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- At admissible edge counts, the cyclic coefficient sums the ordered traces. -/
theorem coeff_alphabetCycleSeries (a H : ℕ) (c : ι → ℕ) (n : ℕ) :
    coeff n (alphabetCycleSeries a H c) = if n < 3 then 0 else
      (∑ w : Fin n → ι, trace (wordProduct a H (List.ofFn (c ∘ w))) : ℕ) := by
  classical
  rw [alphabetCycleSeries, coeff_alphabetSeries]
  split_ifs
  · rfl
  simp [Matrix.mulVec_single, trace, Matrix.sum_apply, Nat.cast_sum]
  exact Finset.sum_comm

/-- The series of actual finite-word sums admits the aggregate determinant as a
common denominator, for every finite family of row-column observations. -/
theorem alphabet_wordSeries_rational (a H : ℕ) (c : ι → ℕ) (minLength : ℕ)
    {J : Type*} [Fintype J] (u v : J → Fin (H + 1) → ℚ) :
    let D := alphabetDenominator a H c
    D.coeff 0 = 1 ∧ ∃ N : Polynomial ℚ, (D : PowerSeries ℚ) * PowerSeries.mk
      (fun n => if n < minLength then 0 else
        ∑ j, dotProduct (u j) (((Nat.castRingHom ℚ).mapMatrix
          (∑ w : Fin n → ι, wordProduct a H (List.ofFn (c ∘ w)))).mulVec (v j))) = N := by
  have h : alphabetSeries a H c minLength u v = PowerSeries.mk
      (fun n => if n < minLength then 0 else
        ∑ j, dotProduct (u j) (((Nat.castRingHom ℚ).mapMatrix
          (∑ w : Fin n → ι, wordProduct a H (List.ofFn (c ∘ w)))).mulVec (v j))) := by
    ext n
    rw [coeff_mk, coeff_alphabetSeries]
  simpa only [← h] using alphabet_series_rational a H c minLength u v

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
