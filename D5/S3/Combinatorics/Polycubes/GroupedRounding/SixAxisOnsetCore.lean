/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetCore
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral translations and stationary bounds certify the odd-radius gap on a residue. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import Batteries.Tactic.OpenPrivate

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryGap

open Finset GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FourAxisOddRadiusOnset RealAxisScores FiniteOddRadiusOnset OddRadiusOneExceptionEventual
open MembershipParityFill ParityScoreRounding
open private compressed_feasible_scores label from D5.S3.Combinatorics.Polycubes.MembershipParityFill

abbrev Row := Finset (Fin 6)

def normalizedRow {R : Type*} [Ring R] (S : Row) (x : Fin 6 → R) : R :=
  (S.card : R) + signedAxisScore S x

private theorem affine_score {R : Type*} [CommRing R] (S : Row) (x y : Fin 6 → R) (t : R) :
    normalizedRow S (fun i => x i + t * y i) =
      normalizedRow S x + t * signedAxisScore S y := by
  unfold normalizedRow signedAxisScore
  rw [mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

private theorem signed_cast (S : Row) (x : Fin 6 → ℤ) :
    ((signedAxisScore S x : ℤ) : ℝ) = signedAxisScore S (fun i => (x i : ℝ)) := by
  unfold signedAxisScore
  push_cast
  rfl

private theorem raw_score {R : Type*} [CommRing R] (S : Row) (x : Fin 6 → R) :
    signedAxisScore S (fun i => 1 + 2 * x i) = 2 * normalizedRow S x - 6 := by
  unfold normalizedRow signedAxisScore
  have const : (∑ i : Fin 6, (if i ∈ S then (1 : R) else -1)) =
      2 * (S.card : R) - 6 := by
    have changeTerm (i : Fin 6) : (if i ∈ S then (1 : R) else -1) =
        2 * (if i ∈ S then 1 else 0) - 1 := by
      by_cases h : i ∈ S <;> norm_num [h]
    simp_rw [changeTerm, sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp
  calc
    _ = (∑ i : Fin 6, (if i ∈ S then (1 : R) else -1)) +
        2 * ∑ i : Fin 6, (if i ∈ S then (1 : R) else -1) * x i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [const]; ring

def AtIndex {R : Type*} [Ring R] [LE R] (M : Finset Row) (n : ℕ)
    (z : R) (x : Fin 6 → R) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ (n : R)) ∧
  ∀ S ∈ M, z ≤ normalizedRow S x

def Stationary {R : Type*} [Ring R] [LE R] (M : Finset Row) (n q : ℕ)
    (d : Fin 6 → ℤ) (a : ℤ) (z : R) (x : Fin 6 → R) : Prop :=
  (∀ i, d i = 0 → 0 ≤ x i) ∧
  (∀ i, d i = (q : ℤ) → x i ≤ (n : R)) ∧
  ∀ S ∈ M, signedAxisScore S d = a → z ≤ normalizedRow S x

private theorem real_characterization {m : ℕ} (M : Finset Row)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n : ℕ) (z : ℝ) :
    2 * z - 6 ∈ realScores M (2*n+1) rows ↔ ∃ x, AtIndex M n z x := by
  rw [real_score_iff_axis_labels M _ rows complete]
  have odd : (2*n+1) % 2 = 1 := by omega
  constructor
  · rintro ⟨v, box, bounded⟩
    let x (i : Fin 6) := (v i - 1) / 2
    have expression : v = fun i => 1 + 2 * x i := by funext i; dsimp [x]; ring
    refine ⟨x, ⟨?_, ?_⟩⟩
    · intro i
      obtain ⟨left, right⟩ := box i
      simp only [odd, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at left right
      dsimp [x]
      constructor <;> linarith
    · intro S mem
      have bound := bounded S mem
      rw [expression, raw_score] at bound
      linarith
  · rintro ⟨x, box, bounded⟩
    refine ⟨fun i => 1 + 2*x i, ?_, ?_⟩
    · intro i
      obtain ⟨left, right⟩ := box i
      simp only [odd, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> linarith
    · intro S mem
      rw [raw_score]
      have bound := bounded S mem
      linarith

private theorem grid_characterization {m : ℕ} (M : Finset Row)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n : ℕ) (z : ℤ) :
    achieves (groupedBest M (2*n+1) rows) z ↔
      ∃ x : Fin 6 → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ)) ∧
        ∀ S ∈ M, z ≤ 2 * normalizedRow S x - 6 := by
  have odd : (2*n+1) % 2 = 1 := by omega
  constructor
  · rw [groupedBest_correct M (2*n+1) rows complete, ← compressed_feasible_scores M M Subset.rfl
      (fun S hS => ⟨S, hS, Subset.rfl⟩)]
    rintro ⟨t, bounds⟩
    let x (i : Fin 6) := (t i).val
    have labelEq (i : Fin 6) : label (t i) = 1 + 2 * (x i : ℤ) := by
      dsimp [label, x]
      omega
    refine ⟨fun i => (x i : ℤ), ⟨?_, ?_⟩⟩
    · intro i
      have valid := (t i).isLt
      dsimp [x]
      constructor <;> omega
    · intro S mem
      have bound := bounds S mem
      simp_rw [labelEq] at bound
      change z ≤ signedAxisScore S (fun i => 1 + 2 * (x i : ℤ)) at bound
      rwa [raw_score] at bound
  · rintro ⟨x, box, scores⟩
    refine grouped_grid_score_of_axis_labels M (2*n+1) rows complete z (fun i => 1 + 2*x i)
      ?_ ?_
    · intro i
      have bounds := box i
      unfold parityOK
      rw [odd]
      omega
    · intro S mem
      rw [raw_score]
      exact scores S mem

private theorem translated_feasible {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : Finset Row) (n q : ℕ) (d : Fin 6 → ℤ) (a : ℤ)
    (dBox : ∀ i, 0 ≤ d i ∧ d i ≤ q)
    (slope : ∀ S ∈ M, a ≤ signedAxisScore S d)
    (castInt : ∀ S : Row, ((signedAxisScore S d : ℤ) : R) =
      signedAxisScore S (fun i => (d i : R)))
    (qCast : ∀ v : ℤ, (v : R) ≤ (q : R) ↔ v ≤ (q : ℤ))
    (castMono : Monotone (fun v : ℤ => (v : R)))
    (t : ℕ) (base : R) (x : Fin 6 → R) (fit : AtIndex M n base x) :
    AtIndex M (n+q*t) (base + (t : R) * (a : R)) (fun i => x i + (t : R) * (d i : R)) := by
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨xmin, xmax⟩ := fit.1 i
    obtain ⟨dmin, dmax⟩ := dBox i
    have minimum : (0 : R) ≤ (d i : R) := by simpa using castMono dmin
    have maximum : (d i : R) ≤ (q : R) := (qCast _).mpr dmax
    refine ⟨add_nonneg xmin (mul_nonneg (by positivity) minimum), ?_⟩
    push_cast
    rw [mul_comm (q : R) t]
    exact add_le_add xmax (mul_le_mul_of_nonneg_left maximum (by positivity))
  · intro S mem
    rw [affine_score, ← castInt]
    exact add_le_add (fit.2 S mem)
      (mul_le_mul_of_nonneg_left (castMono (slope S mem)) (by positivity))

private theorem translated_stationary {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : Finset Row) (n q : ℕ) (d : Fin 6 → ℤ) (a : ℤ)
    (castInt : ∀ S : Row, ((signedAxisScore S d : ℤ) : R) =
      signedAxisScore S (fun i => (d i : R)))
    (t : ℕ) (z : R) (x : Fin 6 → R) (fit : AtIndex M (n+q*t) z x) :
    Stationary M n q d a (z - (t : R) * (a : R)) (fun i => x i - (t : R) * (d i : R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hd
    simpa [hd] using (fit.1 i).1
  · intro i hd
    have upper := (fit.1 i).2
    change x i - (t : R) * (d i : R) ≤ (n : R)
    rw [hd]
    push_cast at upper ⊢
    rw [mul_comm (t : R) q]
    exact sub_le_iff_le_add.mpr upper
  · intro S mem hS
    have trans : (fun i => x i - (t : R) * (d i : R)) =
        fun i => x i + (-(t : R)) * (d i : R) := by funext i; ring
    rw [trans, affine_score, ← castInt, hS, neg_mul, ← sub_eq_add_neg]
    exact sub_le_sub_right (fit.2 S mem) _

theorem gap_on_short_residue {m : ℕ} (M : Finset Row)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (n q : ℕ) (d : Fin 6 → ℤ) (a g : ℤ) (e : ℕ) (small : e ≤ 1)
    (dBox : ∀ i, 0 ≤ d i ∧ d i ≤ q)
    (slope : ∀ S ∈ M, a ≤ signedAxisScore S d)
    (startGrid : ∃ x : Fin 6 → ℤ, AtIndex M n g x)
    (realCap : ∀ (z : ℝ) (x : Fin 6 → ℝ), Stationary M n q d a z x →
      z < (g : ℝ) + e + 1)
    (gridCap : e = 1 → ∀ (z : ℤ) (x : Fin 6 → ℤ), Stationary M n q d a z x → z ≤ g)
    (startReal : e = 1 → ∃ x : Fin 6 → ℝ, AtIndex M n ((g : ℝ) + 1) x) :
    ∀ t : ℕ, floorGap M rows (2*(n+q*t)+1) = (e : ℤ) := by
  intro t
  let index := n+q*t
  let rawGrid : ℤ := 2 * (g + (t : ℤ)*a) - 6
  let realUpper : ℝ := 2 * ((g : ℝ) + (t : ℝ) * a + e + 1) - 6
  obtain ⟨x, initial⟩ := startGrid
  have gridMoved : AtIndex M index (g + (t : ℤ)*a) (fun i => x i+(t : ℤ)*d i) :=
    translated_feasible M n q d a dBox slope (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ h => h) t g x initial
  have gridFit : achieves (groupedBest M (2*index+1) rows) rawGrid := by
    apply (grid_characterization M rows complete index rawGrid).mpr
    refine ⟨_, gridMoved.1, fun S mem => ?_⟩
    have lower := gridMoved.2 S mem
    dsimp [rawGrid]
    omega
  obtain ⟨G, read, gridLower⟩ := gridFit
  have maxUpper (z : ℝ) (fit : z ∈ realScores M (2*index+1) rows) : z < realUpper := by
    let normalized := (z+6)/2
    have equivalent : 2 * normalized - 6 = z := by dsimp [normalized]; ring
    obtain ⟨v, field⟩ :=
      (real_characterization M rows complete index normalized).mp (equivalent.symm ▸ fit)
    have stationary := translated_stationary M n q d a (fun S => signed_cast S d)
      t normalized v field
    have upper := realCap _ _ stationary
    dsimp [normalized, realUpper] at *
    linarith only [upper]
  have realGrid : (G : ℝ) ∈ realScores M (2*index+1) rows :=
    grid_threshold_real M rows _ complete G ⟨G, read, le_rfl⟩
  have optimum : ∃ z, IsGreatest (realScores M (2*index+1) rows) z := by
    let r := 2*index+1
    have odd : r % 2 = 1 := by dsimp [r]; omega
    let C : Set (Fin 6 → ℝ) := Set.Icc (fun _ => 1) (fun _ => (r : ℝ))
    have compact : IsCompact C := isCompact_Icc
    have inside : C.Nonempty := by
      refine ⟨fun _ => 1, le_rfl, fun _ => ?_⟩
      change (1 : ℝ) ≤ (r : ℝ)
      exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
    let f (v : Fin 6 → ℝ) : ℝ :=
      univ.inf' (show (univ : Finset ↥M).Nonempty from ⟨rows 0, mem_univ _⟩)
        (fun S : ↥M => signedAxisScore S.val v)
    have continuous : Continuous f := by
      unfold f
      fun_prop [signedAxisScore]
    obtain ⟨v, hv, maximal⟩ := compact.exists_isMaxOn inside continuous.continuousOn
    refine ⟨f v, ⟨?_, ?_⟩⟩
    · apply (real_score_iff_axis_labels M r rows complete _).mpr
      refine ⟨v, fun i => ?_, fun S mem => ?_⟩
      · simpa [odd] using And.intro (hv.1 i) (hv.2 i)
      · exact inf'_le (fun U : ↥M => signedAxisScore U.val v) (mem_univ ⟨S, mem⟩)
    · intro z fit
      obtain ⟨w, hw, limit⟩ := (real_score_iff_axis_labels M r rows complete z).mp fit
      have wIn : w ∈ C :=
        ⟨fun i => by simpa [odd] using (hw i).1, fun i => (hw i).2⟩
      have below : z ≤ f w := by
        unfold f
        exact le_inf' _ (fun (S : ↥M) => signedAxisScore S.val w)
          (fun S _ => limit S.val S.property)
      exact below.trans (maximal wIn)
  obtain ⟨R, hR⟩ := optimum
  have upperR : R < realUpper := maxUpper R hR.1
  have realLower : (G : ℝ) ≤ R := hR.2 realGrid
  have gridLowerR : (rawGrid : ℝ) ≤ G := by exact_mod_cast gridLower
  have high : (R - (G : ℝ)) / 2 < (e : ℝ) + 1 := by
    dsimp [realUpper] at upperR
    push_cast [rawGrid] at gridLowerR
    linarith only [upperR, gridLowerR]
  have low : (e : ℝ) ≤ (R - (G : ℝ))/2 := by
    by_cases zero : e = 0
    · simp only [zero, Nat.cast_zero]
      linarith only [realLower]
    · have one : e = 1 := by omega
      obtain ⟨yes, realInitial⟩ := startReal one
      have realMoved :=
        translated_feasible M n q d a dBox slope (fun S => signed_cast S d)
          (fun v => by constructor <;> intro h <;> exact_mod_cast h)
          (fun u v h => by
            change (u : ℝ) ≤ (v : ℝ)
            exact_mod_cast h) t ((g : ℝ)+1) yes realInitial
      have available :=
        (real_characterization M rows complete index ((g : ℝ)+1+(t : ℝ)*a)).mpr ⟨_, realMoved⟩
      have lowerR := hR.2 available
      obtain ⟨labels, fitBox, rawBound⟩ :=
        (grid_characterization M rows complete index G).mp ⟨G, read, le_rfl⟩
      have gridLimit : G ≤ rawGrid := by
        by_contra! higher
        have normalized :
            AtIndex M index (g + (t : ℤ)*a + 1) labels := by
          refine ⟨fitBox, fun S mem => ?_⟩
          have bound := rawBound S mem
          dsimp [rawGrid] at higher
          omega
        have stayed := translated_stationary M n q d a (fun _ => rfl)
          t (g + (t : ℤ)*a + 1) labels normalized
        have cap := gridCap one _ _ stayed
        change g + (t : ℤ) * a + 1 - (t : ℤ) * a ≤ g at cap
        omega
      have gridLimitR : (G : ℝ) ≤ (rawGrid : ℝ) := by exact_mod_cast gridLimit
      push_cast [rawGrid] at gridLimitR
      simp only [one, Nat.cast_one]
      linarith only [gridLimitR, lowerR]
  change floorGap M rows (2*index+1) = _
  rw [floorGap, hR.csSup_eq, read]
  simp only [Option.getD]
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨low, high⟩


def maskRow (mask : ℕ) : Row := univ.filter fun i => mask.testBit i.val

def maskCover (masks : List ℕ) : Finset Row := masks.toFinset.image maskRow

theorem real_witness_of_scaled (M : Finset Row) (n : ℕ) (g : ℤ) (x : Fin 6 → ℤ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 4 * (n : ℤ))
    (rows : ∀ S ∈ M, 4 * (g+1) ≤ 4 * (S.card : ℤ) + signedAxisScore S x) :
    ∃ v : Fin 6 → ℝ, AtIndex M n ((g : ℝ)+1) v := by
  refine ⟨fun i => (x i : ℝ)/4, ⟨?_, ?_⟩⟩
  · intro i
    obtain ⟨lo, hi⟩ := box i
    have lower : (0 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast lo
    have upper : (x i : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hi
    constructor <;> linarith only [lower, upper]
  · intro S mem
    have signedScale :
        signedAxisScore S (fun i => (x i : ℝ)/4) =
          signedAxisScore S (fun i => (x i : ℝ))/4 := by
      unfold signedAxisScore
      rw [sum_div]
      exact sum_congr rfl (fun _ _ => by ring)
    have bound : 4 * ((g : ℝ)+1) ≤ 4 * (S.card : ℝ) + (signedAxisScore S x : ℤ) := by
      exact_mod_cast rows S mem
    unfold normalizedRow
    rw [signedScale, ← signed_cast]
    linarith only [bound]

theorem period_from_residue_starts (f : ℕ → ℤ) (q : ℕ) (pos : 0 < q)
    (divides : q ∣ 60)
    (cert : ∀ a : Fin q, ∃ e : ℤ, ∀ t, f (3+a.val+q*t) = e) :
    ∀ n ≥ 3, f (n+60) = f n := by
  intro n hn
  let a : Fin q := ⟨(n-3)%q, Nat.mod_lt _ pos⟩
  let t := (n-3)/q
  have decompose : n = 3 + a.val + q*t := by
    have recover := Nat.mod_add_div (n-3) q
    dsimp [a, t]
    omega
  obtain ⟨u, hs⟩ := divides
  obtain ⟨e, equal⟩ := cert a
  have next : n+60 = 3+a.val+q*(t+u) := by
    rw [Nat.mul_add, ← hs, ← add_assoc, ← decompose]
  exact (congrArg f next).trans ((equal (t+u)).trans
    ((equal t).symm.trans (congrArg f decompose).symm))

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryGap

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryRowEncoding

open Finset SixAxisStationaryGap FourAxisOddRadiusOnset

def rowStep {R : Type*} [Ring R] (mask : ℕ) (x : Fin 6 → R) (i : Fin 6) (acc : R) : R :=
  if mask.testBit i.val then acc + x i else acc - x i

def expandedRow {R : Type*} [Ring R] (mask : ℕ) (x : Fin 6 → R) : R :=
  rowStep mask x 5 (rowStep mask x 4 (rowStep mask x 3 (rowStep mask x 2 (rowStep mask x 1
    (rowStep mask x 0 ((maskRow mask).card : R))))))

private theorem rowStep_eq {R : Type*} [Ring R] (mask : ℕ) (x : Fin 6 → R) (i : Fin 6) (acc : R) :
    rowStep mask x i acc = acc + (if i ∈ maskRow mask then x i else -x i) := by
  by_cases bit : mask.testBit i.val <;> simp [rowStep, maskRow, bit, sub_eq_add_neg]

private theorem sign_mul {R : Type*} [Ring R] (mask : ℕ) (x : Fin 6 → R) (i : Fin 6) :
    (if i ∈ maskRow mask then 1 else -1) * x i = (if i ∈ maskRow mask then x i else -x i) := by
  split <;> simp_all

theorem normalizedRow_eq_expandedRow {R : Type*} [Ring R] (mask : ℕ) (x : Fin 6 → R) :
    normalizedRow (maskRow mask) x = expandedRow mask x := by
  simp only [expandedRow, rowStep_eq, normalizedRow, signedAxisScore, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, sign_mul]
  change _ + (_ + (_ + (_ + (_ + (_ + _))))) = _
  simp only [add_assoc]
  rfl

theorem stationary_expanded_row {R : Type*} [Ring R] [LE R] (M : Finset Row) (n q : ℕ)
    (d : Fin 6 → ℤ) (a : ℤ) (z : R) (x : Fin 6 → R) (fit : Stationary M n q d a z x)
    (mask : ℕ) (member : maskRow mask ∈ M)
    (tight : signedAxisScore (maskRow mask) d = a) : z ≤ expandedRow mask x := by
  rw [← normalizedRow_eq_expandedRow]
  exact fit.2.2 _ member tight

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryRowEncoding

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryDualBound

open Finset SixAxisStationaryGap FourAxisOddRadiusOnset

def axisCoefficient (M : Finset Row) (w : ↥M → ℕ) (i : Fin 6) : ℤ :=
  ∑ S : ↥M, (w S : ℤ) * (if i ∈ S.val then 1 else -1)

def endpoint (n q : ℕ) (d : Fin 6 → ℤ) (i : Fin 6) : ℤ :=
  if d i = 0 then 0 else if d i = q then n else 0

theorem stationary_upper_bound (M : Finset Row) (n q : ℕ) (d : Fin 6 → ℤ)
    (a bound : ℤ) (qpos : 0 < q) (w : ↥M → ℕ) (positive : 0 < ∑ S, w S)
    (supported : ∀ S : ↥M, w S ≠ 0 → signedAxisScore S.val d = a)
    (signs : ∀ i, if d i = 0 then axisCoefficient M w i ≤ 0
      else if d i = (q : ℤ) then 0 ≤ axisCoefficient M w i else axisCoefficient M w i = 0)
    (strict : ∑ S : ↥M, (w S : ℤ) * normalizedRow S.val (endpoint n q d) <
      (∑ S, w S : ℕ) * bound) :
    ∀ (z : ℝ) (v : Fin 6 → ℝ), Stationary M n q d a z v → z < bound := by
  intro z v fit
  let W : ℕ := ∑ S, w S
  let v₀ : Fin 6 → ℝ := fun i => endpoint n q d i
  let weighted (x : Fin 6 → ℝ) : ℝ := ∑ S : ↥M, (w S : ℝ) * normalizedRow S.val x
  have byAxes (x : Fin 6 → ℝ) : weighted x =
      (∑ S : ↥M, (w S : ℝ) * (S.val.card : ℝ)) +
        ∑ i, (axisCoefficient M w i : ℝ) * x i := by
    unfold weighted normalizedRow signedAxisScore axisCoefficient
    push_cast
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro S _
    split <;> ring
  have weighted_le : weighted v ≤ weighted v₀ := by
    rw [byAxes, byAxes]
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    have sign := signs i
    by_cases atLower : d i = 0
    · simp [atLower] at sign
      have nonpos : (axisCoefficient M w i : ℝ) ≤ 0 := by exact_mod_cast sign
      have nonneg := fit.1 i atLower
      simpa [v₀, endpoint, atLower] using
        mul_nonpos_of_nonpos_of_nonneg nonpos nonneg
    have notZero : q ≠ 0 := Nat.ne_of_gt qpos
    · by_cases atUpper : d i = q
      · simp [atLower, atUpper, notZero] at sign
        have nonneg : 0 ≤ (axisCoefficient M w i : ℝ) := by exact_mod_cast sign
        have cap := fit.2.1 i atUpper
        simpa [v₀, endpoint, atLower, atUpper, notZero] using mul_le_mul_of_nonneg_left cap nonneg
      · simp [atLower, atUpper, notZero] at sign
        simp [sign]
  have score_le : (W : ℝ) * z ≤ weighted v := by
    unfold W weighted
    push_cast
    rw [sum_mul]
    apply sum_le_sum
    intro S _
    by_cases zero : w S = 0
    · simp [zero]
    · exact mul_le_mul_of_nonneg_left (fit.2.2 S S.property (supported S zero)) (by positivity)
  have cast_weighted : weighted v₀ =
      ((∑ S : ↥M, (w S : ℤ) * normalizedRow S.val (endpoint n q d) : ℤ) : ℝ) := by
    unfold weighted v₀ normalizedRow signedAxisScore
    push_cast
    rfl
  have strictly_below : weighted v₀ < (W : ℝ) * (bound : ℝ) := by
    rw [cast_weighted]
    exact_mod_cast strict
  have total_pos : 0 < (W : ℝ) := by exact_mod_cast positive
  exact lt_of_mul_lt_mul_left ((score_le.trans weighted_le).trans_lt strictly_below) total_pos.le

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStationaryDualBound

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate

open Finset SixAxisStationaryGap SixAxisStationaryDualBound FiniteOddRadiusOnset FourAxisOddRadiusOnset

structure Certificate where
  id : ℕ
  start : ℕ
  masks : List ℕ
  step : ℕ
  direction : Fin 6 → ℤ
  slope : ℤ
  gridScore : ℤ
  gap : ℕ
  grid : Fin 6 → ℤ
  quarterReal : Fin 6 → ℤ
  bounds : List (ℕ × ℕ)

def Certificate.cover (c : Certificate) : Finset Row := maskCover c.masks

def Certificate.weight (c : Certificate) (S : ↥c.cover) : ℕ :=
  (c.bounds.filter fun item => maskRow item.1 == S.val).foldl (fun acc item => acc + item.2) 0

def Certificate.Valid (c : Certificate) : Prop :=
  0 < c.step ∧ c.gap ≤ 1 ∧
  (∀ i, 0 ≤ c.direction i ∧ c.direction i ≤ c.step) ∧
  (∀ S ∈ c.cover, c.slope ≤ signedAxisScore S c.direction) ∧
  AtIndex c.cover c.start c.gridScore c.grid ∧
  (0 < ∑ S, c.weight S) ∧
  (∀ S : ↥c.cover, c.weight S ≠ 0 → signedAxisScore S.val c.direction = c.slope) ∧
  (∀ i, if c.direction i = 0 then axisCoefficient c.cover c.weight i ≤ 0
    else if c.direction i = (c.step : ℤ) then 0 ≤ axisCoefficient c.cover c.weight i
    else axisCoefficient c.cover c.weight i = 0) ∧
  (∑ S : ↥c.cover, (c.weight S : ℤ) * normalizedRow S.val (endpoint c.start c.step c.direction) <
    (∑ S, c.weight S : ℕ) * (c.gridScore + c.gap + 1)) ∧
  (c.gap = 1 → (∀ i, 0 ≤ c.quarterReal i ∧ c.quarterReal i ≤ 4 * (c.start : ℤ)) ∧
    ∀ S ∈ c.cover, 4 * (c.gridScore + 1) ≤ 4 * (S.card : ℤ) + signedAxisScore S c.quarterReal)

instance (c : Certificate) : Decidable c.Valid := by
  unfold Certificate.Valid AtIndex
  infer_instance

def Certificate.IntegerCap (c : Certificate) : Prop :=
  c.gap = 1 → ∀ (z : ℤ) (x : Fin 6 → ℤ),
    Stationary c.cover c.start c.step c.direction c.slope z x → z ≤ c.gridScore

theorem gap_on_certificate (c : Certificate) (valid : c.Valid) (integerCap : c.IntegerCap)
    {m : ℕ} (rows : Fin (m+1) → ↥c.cover) (complete : Function.Surjective rows) :
    ∀ t, floorGap c.cover rows (2*(c.start+c.step*t)+1) = (c.gap : ℤ) := by
  obtain ⟨step, small, direction, slope, startGrid, weight, tight, signs, bound, startReal⟩ := valid
  refine gap_on_short_residue c.cover rows complete c.start c.step c.direction c.slope c.gridScore c.gap
    small direction slope ⟨c.grid, startGrid⟩ ?_ integerCap ?_
  · intro z x fit
    have cap := stationary_upper_bound c.cover c.start c.step c.direction c.slope
      (c.gridScore+c.gap+1) step c.weight weight tight signs bound z x fit
    exact_mod_cast cap
  · intro gap
    have feasible := startReal gap
    exact real_witness_of_scaled c.cover c.start c.gridScore c.quarterReal feasible.1 feasible.2

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset

open FiniteOddRadiusOnset SixAxisStationaryGap

def HasStep120 (M : Finset (Finset (Fin 6))) : Prop :=
  ∀ (m : ℕ) (rows : Fin (m+1) → ↥M), Function.Surjective rows →
    ∀ n ≥ 3, floorGap M rows (2*(n+60)+1) = floorGap M rows (2*n+1)

def CertifiedMasks (xs : List (List ℕ)) : Prop :=
  ∀ masks ∈ xs, HasStep120 (maskCover masks)

theorem certifiedMasks_append {xs ys : List (List ℕ)}
    (hx : CertifiedMasks xs) (hy : CertifiedMasks ys) : CertifiedMasks (xs ++ ys) := by
  intro masks mem
  exact (List.mem_append.mp mem).elim (hx masks) (hy masks)

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset
