/- GID: D5/S3/Analytic/Polynomial/DencilEndpointPackedLag
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Check signed integer encodings of Dencil lag convolutions against the dense coefficient recurrence. -/
import D5.S3.Analytic.Polynomial.DencilEndpointReplay
import Batteries.Tactic.OpenPrivate

open Finset

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private readCoeff read_tabulate subCoeffs sumCoeffs constant lagCoeffs
  scaleCoeffs dotCoeffs_reversed from D5.S3.Analytic.Polynomial.DencilEndpointCoefficients

private def zipRows (f : ℤ → ℤ → ℤ) (p q : List ℤ) : List ℤ :=
  p.zipWithAll (fun a b ↦ f (a.getD 0) (b.getD 0)) q

private theorem getD_zipRows {f : ℤ → ℤ → ℤ} (hf : f 0 0 = 0) (p q : List ℤ) (i : ℕ) :
    (zipRows f p q).getD i 0 = f (p.getD i 0) (q.getD i 0) := by
  simp only [zipRows, List.getD_eq_getElem?_getD, List.getElem?_zipWithAll]
  cases p[i]? <;> cases q[i]? <;> simp_all

private theorem getD_scaleRow (c : ℤ) (p : List ℤ) (i : ℕ) :
    (p.map (c * ·)).getD i 0 = c * p.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? <;> simp

private def mulRows (q : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => zipRows (· + ·) (q.map (c * ·)) (0 :: mulRows q p)

private theorem getD_mulRows (p q : List ℤ) (i : ℕ) :
    (mulRows q p).getD i 0 = ∑ j ∈ range (i + 1), p.getD j 0 * q.getD (i - j) 0 := by
  induction p generalizing i with
  | nil => simp [mulRows]
  | cons c p ih =>
    rw [mulRows, getD_zipRows (add_zero 0), getD_scaleRow]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, ih, sum_range_succ'
        (fun j ↦ (c :: p).getD j 0 * q.getD (i + 1 - j) 0)]
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        List.getD_cons_zero, add_comm]

private theorem read_mulRows {width i : ℕ} (p q : Array ℤ) (hi : i < width) :
    readCoeff (mulCoeffs width p q) i = (mulRows q.toList p.toList).getD i 0 := by
  rw [mulCoeffs, read_tabulate _ hi, dotCoeffs_reversed, getD_mulRows, Nat.add_sub_cancel]

private def packRow (base : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + (base : ℤ) * packRow base xs

private def rowMass (xs : List ℤ) : ℕ := (xs.map Int.natAbs).sum

private theorem packRow_add (base : ℕ) (p q : List ℤ) :
    packRow base (zipRows (· + ·) p q) = packRow base p + packRow base q := by
  induction p generalizing q with
  | nil => simp [zipRows, packRow]
  | cons x p ih =>
    cases q with
    | nil => simp [zipRows, packRow]
    | cons y q =>
      change x + y + (base : ℤ) * packRow base (zipRows (· + ·) p q) = _
      rw [ih, packRow, packRow]
      ring

private theorem packRow_scale (base : ℕ) (a : ℤ) (p : List ℤ) :
    packRow base (p.map (a * ·)) = a * packRow base p := by
  induction p with
  | nil => simp [packRow]
  | cons x p ih =>
    simp only [List.map_cons, packRow, ih]
    ring

private theorem packRow_mul (base : ℕ) (p q : List ℤ) :
    packRow base (mulRows q p) = packRow base p * packRow base q := by
  induction p with
  | nil => simp [mulRows, packRow]
  | cons x p ih =>
    simp only [mulRows, packRow_add, packRow_scale, packRow, zero_add, ih]
    ring

private theorem rowMass_bound (p : List ℤ) (i : ℕ) :
    (p.getD i 0).natAbs ≤ rowMass p := by
  induction p generalizing i with
  | nil => simp [rowMass]
  | cons x p ih =>
    cases i with
    | zero => simp [rowMass]
    | succ i => simpa [rowMass] using Nat.le_add_left_of_le (ih i)

private theorem mulRows_mass_bound (p q : List ℤ) (i : ℕ) :
    ((mulRows q p).getD i 0).natAbs ≤ rowMass p * rowMass q := by
  induction p generalizing i with
  | nil => simp [mulRows]
  | cons x p ih =>
    rw [mulRows, getD_zipRows (add_zero 0), getD_scaleRow]
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul]
    have htail : ((0 :: mulRows q p).getD i 0).natAbs ≤ rowMass p * rowMass q := by
      cases i with
      | zero => simp
      | succ i => exact ih i
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (rowMass_bound q i)) htail).trans_eq
      (by simp [rowMass, Nat.add_mul])

private theorem packRow_inj {base : ℕ} {p q : List ℤ} (hlen : p.length = q.length)
    (hp : ∀ x ∈ p, 2 * x.natAbs < base) (hq : ∀ x ∈ q, 2 * x.natAbs < base)
    (heq : packRow base p = packRow base q) : p = q := by
  induction p generalizing q with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x p ih =>
    cases q with
    | nil => simp at hlen
    | cons y q =>
      have hx := hp x (by simp)
      have hy := hq y (by simp)
      have hbase : 0 < base := by omega
      have hdvd : (base : ℤ) ∣ x - y := by
        refine ⟨packRow base q - packRow base p, ?_⟩
        simp only [packRow] at heq
        rw [mul_sub]
        omega
      have habs : (x - y).natAbs < base := by
        have := Int.natAbs_sub_le x y
        omega
      have hxy := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using habs))
      subst y
      have htail : packRow base p = packRow base q := by
        exact mul_left_cancel₀ (by exact_mod_cast hbase.ne')
          (add_left_cancel (show x + (base : ℤ) * packRow base p =
            x + (base : ℤ) * packRow base q from heq))
      exact congrArg (x :: ·) (ih (by simpa using hlen)
        (fun z hz ↦ hp z (by simp [hz])) (fun z hz ↦ hq z (by simp [hz])) htail)

private def productLength (p q : List ℤ) : ℕ :=
  if p.isEmpty then 0 else p.length + max q.length 1 - 1

private theorem zipRows_length (f : ℤ → ℤ → ℤ) (p q : List ℤ) :
    (zipRows f p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [zipRows]
  | cons x p ih =>
    cases q with
    | nil => simp [zipRows]
    | cons y q =>
      change (f x y :: zipRows f p q).length = max (p.length + 1) (q.length + 1)
      rw [List.length_cons, ih]
      omega

private theorem mulRows_length (p q : List ℤ) :
    (mulRows q p).length = productLength p q := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mulRows, zipRows_length, List.length_map, List.length_cons, ih]
    cases p <;> simp [productLength]
    omega

private def packedProductCheck (base : ℕ) (p q r : List ℤ) : Bool :=
  (r.length == productLength p q) &&
    (decide (2 * (rowMass p * rowMass q) < base) &&
      r.all (fun x ↦ decide (2 * x.natAbs < base))) &&
    (packRow base p * packRow base q == packRow base r)

private theorem mulRows_of_packed {base : ℕ} {p q r : List ℤ}
    (h : packedProductCheck base p q r = true) : mulRows q p = r := by
  simp only [packedProductCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hlen, hmass, hr⟩, hpack⟩ := h
  refine packRow_inj ((mulRows_length p q).trans hlen.symm) ?_ hr ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hb := mulRows_mass_bound p q i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hb
    omega
  · rwa [packRow_mul]


private theorem mulCoeffs_of_packed {width base : ℕ} {p q : Array ℤ} {r : List ℤ}
    (h : packedProductCheck base p.toList q.toList r = true) :
    mulCoeffs width p q = tabulate width (fun i ↦ r.getD i 0) := by
  unfold mulCoeffs tabulate
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i _
  rw [dotCoeffs_reversed, ← mulRows_of_packed h, getD_mulRows, Nat.add_sub_cancel]

private theorem packRow_sub (base : ℕ) (p q : List ℤ) :
    packRow base (zipRows (· - ·) p q) = packRow base p - packRow base q := by
  have hzip : zipRows (· - ·) p q = zipRows (· + ·) p (q.map ((-1 : ℤ) * ·)) := by
    apply List.ext_getElem?
    intro i
    simp only [zipRows, List.getElem?_zipWithAll, List.getElem?_map]
    cases p[i]? <;> cases q[i]? <;> simp [sub_eq_add_neg]
  rw [hzip, packRow_add, packRow_scale]
  ring

private def rawSum (p q : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => [0]
  | i + 1 => zipRows (· + ·) (rawSum p q i) (mulRows (q i) (p i))

private structure PackedRow where
  length : ℕ
  bound : ℕ
  value : ℤ

private def packedRow (base : ℕ) (row : List ℤ) : PackedRow :=
  ⟨row.length, rowMass row, packRow base row⟩

private def packedProduct (p q : PackedRow) : PackedRow :=
  ⟨if p.length = 0 then 0 else p.length + max q.length 1 - 1,
    p.bound * q.bound, p.value * q.value⟩

private theorem packedProduct_length (base : ℕ) (p q : List ℤ) :
    (packedProduct (packedRow base p) (packedRow base q)).length = productLength p q := by
  cases p <;> simp [packedProduct, packedRow, productLength]

private def packedSum (p q : ℕ → PackedRow) : ℕ → PackedRow
  | 0 => ⟨1, 0, 0⟩
  | i + 1 =>
    let prev := packedSum p q i
    let next := packedProduct (p i) (q i)
    ⟨max prev.length next.length, prev.bound + next.bound, prev.value + next.value⟩

private theorem packedSum_spec (base : ℕ) (p q : ℕ → List ℤ) (count : ℕ) :
    let packed := packedSum (fun i ↦ packedRow base (p i)) (fun i ↦ packedRow base (q i)) count
    (rawSum p q count).length = packed.length ∧
      (∀ i, ((rawSum p q count).getD i 0).natAbs ≤ packed.bound) ∧
      packRow base (rawSum p q count) = packed.value := by
  induction count with
  | zero =>
    refine ⟨rfl, fun i ↦ ?_, by simp [rawSum, packedSum, packRow]⟩
    cases i <;> simp [rawSum, packedSum]
  | succ count ih =>
    obtain ⟨hlen, hbound, hval⟩ := ih
    simp only [rawSum, packedSum, zipRows_length, mulRows_length, packedProduct_length, hlen,
      packRow_add, packRow_mul, hval, true_and]
    refine ⟨fun i ↦ ?_, rfl⟩
    rw [getD_zipRows (add_zero 0)]
    exact (Int.natAbs_add_le ..).trans
      (Nat.add_le_add (hbound i) (mulRows_mass_bound (p count) (q count) i))

private theorem read_rawSum {width i : ℕ} (p q : ℕ → Array ℤ) (count : ℕ)
    (hi : i < width) :
    readCoeff (sumCoeffs width (fun j ↦ mulCoeffs width (p j) (q j)) count) i =
      (rawSum (fun j ↦ (p j).toList) (fun j ↦ (q j).toList) count).getD i 0 := by
  induction count with
  | zero =>
    rw [sumCoeffs, constant, read_tabulate _ hi]
    cases i <;> simp [rawSum]
  | succ count ih =>
    rw [sumCoeffs, read_tabulate _ hi, ih, read_mulRows _ _ hi, rawSum,
      getD_zipRows (add_zero 0)]

private def lagLeft (ratios : Array (Array ℤ)) (i : ℕ) : Array ℤ :=
  ratios.toList.getD (i + 2) #[]

private def lagRight (normalized : Array (Array ℤ)) (k i : ℕ) : Array ℤ :=
  normalized.toList.getD (i + 2 + k) #[]

private def lagFirst (normalized : Array (Array ℤ)) (k : ℕ) : List ℤ :=
  (normalized.toList.getD (k + 1) #[]).toList

private def packInputs (base : ℕ) (rows : Array (Array ℤ)) : List PackedRow :=
  rows.toList.map fun p ↦ packedRow base p.toList

private def packedAt (rows : List PackedRow) (i : ℕ) : PackedRow :=
  rows.getD i ⟨0, 0, 0⟩

private theorem packedAt_packInputs (base : ℕ) (rows : Array (Array ℤ)) (i : ℕ) :
    packedAt (packInputs base rows) i = packedRow base (rows.toList.getD i #[]).toList := by
  simp only [packedAt, packInputs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rows.toList[i]? <;> rfl

private def packedLagCheck (base n k : ℕ) (denominator : PackedRow)
    (ratios normalized : List PackedRow) (row : List ℤ) : Bool :=
  let initial := packedProduct denominator (packedAt normalized (k + 1))
  let sum := packedSum (fun i ↦ packedAt ratios (i + 2))
    (fun i ↦ packedAt normalized (i + 2 + k)) (n - (k + 1))
  (row.length == max initial.length sum.length) &&
    decide (2 * (initial.bound + sum.bound) < base) &&
    row.all (fun x ↦ decide (2 * x.natAbs < base)) &&
    (initial.value - sum.value == packRow base row)

private theorem lagCoeffs_of_packed {width base n k : ℕ} {denominator : Array ℤ}
    {ratios normalized : Array (Array ℤ)} {row : List ℤ}
    {packedDen : PackedRow} {packedRatios packedNormalized : List PackedRow}
    (hd : packedRow base denominator.toList = packedDen)
    (hr : packInputs base ratios = packedRatios)
    (hn : packInputs base normalized = packedNormalized)
    (h : packedLagCheck base n k packedDen packedRatios packedNormalized row = true) :
    lagCoeffs width n k denominator ratios normalized =
      tabulate width (fun i ↦ row.getD i 0) := by
  subst packedDen packedRatios packedNormalized
  let initial := lagFirst normalized k
  let p := fun i ↦ (lagLeft ratios i).toList
  let q := fun i ↦ (lagRight normalized k i).toList
  let count := n - (k + 1)
  obtain ⟨hlen, hbound, hval⟩ := packedSum_spec base p q count
  simp only [packedLagCheck, packedAt_packInputs, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hsize, hmass⟩, hrow⟩, heq⟩ := h
  change row.length = max (packedProduct (packedRow base denominator.toList)
    (packedRow base initial)).length
    (packedSum (fun i ↦ packedRow base (p i)) (fun i ↦ packedRow base (q i)) count).length at hsize
  rw [packedProduct_length] at hsize
  have hraw : zipRows (· - ·) (mulRows initial denominator.toList) (rawSum p q count) = row := by
    apply packRow_inj (base := base)
    · rw [zipRows_length, mulRows_length, hlen]
      exact hsize.symm
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hcoeff := (Int.natAbs_sub_le
        ((mulRows initial denominator.toList).getD i 0) ((rawSum p q count).getD i 0)).trans
        (Nat.add_le_add (mulRows_mass_bound denominator.toList initial i) (hbound i))
      rw [← getD_zipRows (sub_zero 0), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at hcoeff
      change 2 * (rowMass denominator.toList * rowMass initial +
        (packedSum (fun i ↦ packedRow base (p i)) (fun i ↦ packedRow base (q i)) count).bound) <
        base at hmass
      omega
    · exact hrow
    · rw [packRow_sub, packRow_mul, hval]
      exact heq
  unfold lagCoeffs subCoeffs
  unfold tabulate
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  rw [read_mulRows _ _ hi, read_rawSum _ _ _ hi, ← getD_zipRows (sub_zero 0)]
  exact congrArg (fun xs : List ℤ ↦ xs.getD i 0) hraw

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
