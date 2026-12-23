/- GID: D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.composition_identity; instance=D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.checked_weights
   digest: Cyclic Dyck representatives and q-Pascal ranks for thirteen slots. -/

import D5.S3.Combinatorics.Compositions.PrellbergFourPart
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases

/-! Cyclic Dyck representatives for proper nonempty subsets of thirteen slots. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck

open PrellbergFourPart (series)
open CylindricPartition.LiUncuDefs (gauss)
open Polynomial
open scoped BigOperators

/-- The east-step slots of a length-thirteen word with occupancy `k`. -/
def Local (k : ℕ) (u : List ℕ) : Prop :=
  u.length = k ∧ u.Pairwise (· < ·) ∧ ∀ i ∈ u, i < 13

private def subsets (k : ℕ) : List (List ℕ) := (List.range 13).sublistsLen k

private theorem mem_subsets {k : ℕ} {u : List ℕ} : u ∈ subsets k ↔ Local k u := by
  rw [subsets, List.mem_sublistsLen]
  constructor
  · rintro ⟨hs, hl⟩
    exact ⟨hl, List.pairwise_lt_range.sublist hs, fun i hi => List.mem_range.mp (hs.subset hi)⟩
  · rintro ⟨hl, hp, hb⟩
    have hs := List.subperm_of_subset (hp.imp (fun h => Nat.ne_of_lt h))
      (fun i hi => List.mem_range.mpr (hb i hi))
    exact ⟨List.sublist_of_subperm_of_pairwise hs
      (hp.imp (fun h => Nat.le_of_lt h)) (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)), hl⟩

/-- Moving the first `j` steps to the end, expressed on the sorted east-step slots. -/
def rotate (u : List ℕ) (j : ℕ) : List ℕ :=
  let earlier := u.takeWhile (fun x => decide (x < j))
  let later := u.dropWhile (fun x => decide (x < j))
  later.map (· - j) ++ earlier.map (fun x => x + 13 - j)

private def eastHeights (u : List ℕ) : List (ℕ × ℤ) :=
  u.zipIdx |>.map fun (x, i) => (x + 1, (u.length : ℤ) * (x + 1) - 13 * (i + 1))

/-- A Dyck word has nonnegative height after every east step. Heights increase on north steps. -/
def dyck (u : List ℕ) : Bool := (eastHeights u).all (fun p => decide (0 ≤ p.2))

private def shift (u : List ℕ) : ℕ :=
  ((eastHeights u).foldl (fun best p =>
    if p.1 < 13 ∧ p.2 < best.2 then p else best) (0, 0)).1

/-- Rotate at the minimum starting height. -/
def representative (u : List ℕ) : List ℕ := rotate u (shift u)

/-- The inverse rotation from the Dyck representative to the input. -/
def phase (u : List ℕ) : Fin 13 :=
  ⟨(13 - shift u) % 13, Nat.mod_lt _ (by decide)⟩

private def columns (u : List ℕ) : List ℕ :=
  u.zipIdx |>.map fun (x, i) => 13 - u.length - (x - i)

/-- Coarea plus dinv of the English Ferrers diagram above the path. -/
def weight (u : List ℕ) : ℕ :=
  let heights := columns u
  heights.sum + (heights.zipIdx.map fun (height, col) =>
    ((List.range height).filter fun row =>
      let arm := ((heights.drop (col + 1)).filter (fun right => decide (row < right))).length
      let leg := height - row - 1
      decide ((13 - u.length) * arm ≤ u.length * (leg + 1) ∧
        u.length * leg < (13 - u.length) * (arm + 1))).length).sum

private def reps (k : ℕ) : List (List ℕ) := (subsets k).filter dyck

/-- The ordinary rank of the local subset. -/
def rawRank (u : List ℕ) : ℕ := u.sum - (List.range u.length).sum

private instance {k : ℕ} {u : List ℕ} : Decidable (Local k u) := by
  unfold Local
  infer_instance

private def encodeOK (k : ℕ) (u : List ℕ) : Bool :=
  let d := representative u
  decide (Local k d ∧ dyck d = true ∧ rotate d (phase u).val = u)

private def decodeOK (k : ℕ) (d : List ℕ) (j : ℕ) : Bool :=
  let u := rotate d j
  decide (Local k u ∧ representative u = d ∧ (phase u).val = j)

private def orbitOK (k : ℕ) (u : List ℕ) : Bool :=
  encodeOK k u && (!dyck u || (List.range 13).all (decodeOK k u))

private def batchCount (k : ℕ) : ℕ :=
  match k with
  | 1 | 12 => 1
  | 2 | 11 => 3
  | 3 | 10 => 9
  | 4 | 9 => 23
  | 5 | 8 => 41
  | _ => 54

private def batch {α : Type} (l : List α) (i : ℕ) : List α := (l.drop (32 * i)).take 32

private theorem all_of_batches {α : Type} {l : List α} {p : α → Bool} {m : ℕ}
    (hl : l.length ≤ 32 * m) (h : ∀ i < m, (batch l i).all p = true) :
    l.all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  let j := i / 32
  let r := i % 32
  have hj : j < m := by dsimp [j]; omega
  have hr : r < (batch l j).length := by simp [batch, j, r]; omega
  have he : (batch l j)[r] = l[i] := by
    simp only [batch, List.getElem_take, List.getElem_drop]
    congr 1
    dsimp [j, r]
    omega
  exact List.all_eq_true.mp (h j hj) _ (List.mem_of_getElem he)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_orbit_batches (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12)
    (i : ℕ) (hi : i < batchCount k) : (batch (subsets k) i).all (orbitOK k) = true := by
  interval_cases k <;> simp only [batchCount] at hi <;> interval_cases i <;> decide +kernel

private theorem checked_orbits (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12) :
    (subsets k).all (orbitOK k) = true := by
  apply all_of_batches (m := batchCount k) ?_ (checked_orbit_batches k hk hk')
  interval_cases k <;> decide +kernel

/-- The Dyck representatives of occupancy `k`. -/
def Representative (k : ℕ) := {d : List ℕ // Local k d ∧ dyck d = true}

private theorem mem_reps {k : ℕ} {u : List ℕ} :
    u ∈ reps k ↔ Local k u ∧ dyck u = true :=
  List.mem_filter.trans (and_congr_left' mem_subsets)

/-- The local coordinates are bijective, with inverse rotation by the phase. -/
def orbitEquiv {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 12) :
    {u : List ℕ // Local k u} ≃ Representative k × Fin 13 := by
  have encode (u : List ℕ) (hu : Local k u) :
      Local k (representative u) ∧ dyck (representative u) = true ∧
        rotate (representative u) (phase u).val = u :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (checked_orbits k hk hk') u (mem_subsets.mpr hu))).1
  have decode (d : Representative k) (j : Fin 13) :
      Local k (rotate d.val j.val) ∧
        representative (rotate d.val j.val) = d.val ∧ (phase (rotate d.val j.val)).val = j.val :=
    by
      have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked_orbits k hk hk')
        d.val (mem_subsets.mpr d.property.1))).2
      simp only [d.property.2, Bool.not_true, Bool.false_or] at h
      exact of_decide_eq_true (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
  exact {
    toFun := fun u => (⟨representative u.val, (encode _ u.property).1, (encode _ u.property).2.1⟩,
      phase u.val)
    invFun := fun (d, j) => ⟨rotate d.val j.val, (decode d j).1⟩
    left_inv := fun u => Subtype.ext (encode _ u.property).2.2
    right_inv := fun (d, j) => Prod.ext (Subtype.ext (decode d j).2.1) (Fin.ext (decode d j).2.2)
  }

private def gaussDegrees : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _ + 1 => []
  | a + 1, b + 1 => gaussDegrees a (b + 1) ++ (gaussDegrees a b).map ((a - b) + ·)

private def repDegrees (k : ℕ) : List ℕ :=
  (reps k).flatMap fun d => (List.range 13).map (weight d + ·)

-- A radix larger than every row length prevents carries between coefficients.
private def packed (base : ℕ) (degrees : List ℕ) : ℕ :=
  (degrees.map fun d => base ^ d).sum

private def lowerDegrees (degrees : List ℕ) : List ℕ :=
  degrees.filterMap fun d => match d with
    | 0 => none
    | i + 1 => some i

private theorem lower_length (degrees : List ℕ) : (lowerDegrees degrees).length ≤ degrees.length :=
  List.length_filterMap_le _ degrees

private theorem count_lower (i : ℕ) (degrees : List ℕ) :
    (lowerDegrees degrees).count i = degrees.count (i + 1) := by
  induction degrees with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | zero => simpa [lowerDegrees, List.count_cons] using ih
    | succ d =>
      simpa [lowerDegrees, List.count_cons, Nat.succ_eq_add_one, ih]

private theorem packed_split (base : ℕ) (degrees : List ℕ) :
    packed base degrees = degrees.count 0 + base * packed base (lowerDegrees degrees) := by
  induction degrees with
  | nil => simp [packed, lowerDegrees]
  | cons d ds ih =>
    cases d with
    | zero =>
      simp only [packed, lowerDegrees, List.filterMap_cons, List.map_cons, List.sum_cons,
        List.count_cons, BEq.rfl, ite_true, pow_zero] at ih ⊢
      omega
    | succ d =>
      have hb : (d.succ == 0) = false := by simp
      simp only [packed, lowerDegrees, List.filterMap_cons, List.map_cons, List.sum_cons,
        List.count_cons, hb, Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih, pow_succ', Nat.mul_add]
      ac_rfl

private theorem degree_perm {base : ℕ} {l r : List ℕ} (hl : l.length < base)
    (hr : r.length < base) (h : packed base l = packed base r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro d
  induction d generalizing l r with
  | zero =>
    have hc₁ : l.count 0 < base := (List.count_le_length ..).trans_lt hl
    have hc₂ : r.count 0 < base := (List.count_le_length ..).trans_lt hr
    rw [packed_split base l, packed_split base r] at h
    have he := congrArg (· % base) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₁,
      Nat.mod_eq_of_lt hc₂] using he
  | succ d ih =>
    have hc₁ : l.count 0 < base := (List.count_le_length ..).trans_lt hl
    have hc₂ : r.count 0 < base := (List.count_le_length ..).trans_lt hr
    have hpos : 0 < base := by omega
    rw [packed_split base l, packed_split base r] at h
    have he := congrArg (· / base) h
    simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc₁,
      Nat.div_eq_of_lt hc₂, Nat.zero_add] at he
    simpa only [count_lower] using ih ((lower_length _).trans_lt hl)
      ((lower_length _).trans_lt hr) he

private def CheckedWeights (k : ℕ) : Prop :=
  ((subsets k).map rawRank).length < 2048 ∧ (repDegrees k).length < 2048 ∧
    (gaussDegrees 13 k).length < 2048 ∧
    packed 2048 ((subsets k).map rawRank) = packed 2048 (gaussDegrees 13 k) ∧
    packed 2048 (repDegrees k) = packed 2048 (gaussDegrees 13 k)

private instance (k : ℕ) : Decidable (CheckedWeights k) := by
  unfold CheckedWeights
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_weights (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12) : CheckedWeights k := by
  interval_cases k <;> decide +kernel

private noncomputable def weightSum (l : List ℕ) : ℤ[X] :=
  (l.map fun j => (X : ℤ[X]) ^ j).sum

private theorem weightSum_shift (a : ℕ) (l : List ℕ) :
    weightSum (l.map (a + ·)) = X ^ a * weightSum l := by
  induction l with
  | nil => simp [weightSum]
  | cons i l ih =>
    simp only [weightSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [pow_add, mul_add, ih]

private theorem weightSum_gauss (a b : ℕ) : weightSum (gaussDegrees a b) = gauss a b := by
  induction a generalizing b with
  | zero => cases b <;> simp [gaussDegrees, gauss, weightSum]
  | succ a ih =>
    cases b with
    | zero => simp [gaussDegrees, gauss, weightSum]
    | succ b =>
      rw [gaussDegrees, gauss]
      have happ (xs ys : List ℕ) : weightSum (xs ++ ys) = weightSum xs + weightSum ys := by
        simp [weightSum]
      rw [happ]
      rw [weightSum_shift, ih, ih]

private theorem sum_subtype_list {α β : Type} [AddCommMonoid β] {P : α → Prop}
    {l : List α} (hn : l.Nodup)
    (hp : ∀ x : α, x ∈ l ↔ P x) (f : α → β) :
    letI : Fintype {x // P x} := Fintype.subtype (⟨l, hn⟩ : Finset α) hp
    (∑ x : {x // P x}, f x.val) = (l.map f).sum := by
  let s : Finset α := ⟨l, hn⟩
  let : Fintype {x // P x} := Fintype.subtype s hp
  change (∑ x : {x // P x}, f x.val) = _
  rw [← Finset.sum_subtype s hp f]
  rfl

/-- Enumerate the local subsets. -/
@[instance_reducible] def localFintype (k : ℕ) : Fintype {u : List ℕ // Local k u} :=
  Fintype.subtype (⟨subsets k, List.nodup_sublistsLen k List.nodup_range⟩ : Finset (List ℕ))
    (fun _ => mem_subsets)

/-- Enumerate the ordinary local ranks by their monomials. -/
noncomputable def rawPolynomial (k : ℕ) : ℤ[X] :=
  letI := localFintype k
  ∑ u : {u : List ℕ // Local k u}, X ^ rawRank u.val

/-- The ordinary local rank census is the q-Pascal Gaussian at each proper occupancy. -/
theorem raw_weight_sum (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12) :
    rawPolynomial k = gauss 13 k := by
  unfold rawPolynomial
  refine (sum_subtype_list (l := subsets k) (P := Local k)
    (List.nodup_sublistsLen k List.nodup_range) (fun _ => mem_subsets)
    (fun u => (X : ℤ[X]) ^ rawRank u)).trans ?_
  obtain ⟨hl, _, hr, he, _⟩ := checked_weights k hk hk'
  have h := degree_perm hl hr he
  simpa only [List.map_map, Function.comp_def] using
    ((h.map fun j => (X : ℤ[X]) ^ j).sum_eq).trans (weightSum_gauss 13 k)

/-- Enumerate the Dyck representatives by filtering the local subsets. -/
@[instance_reducible] def representativeFintype (k : ℕ) : Fintype (Representative k) :=
  Fintype.subtype (⟨reps k, (List.nodup_sublistsLen k List.nodup_range).filter _⟩ :
    Finset (List ℕ)) (fun _ => mem_reps)

private theorem weightSum_range (r : ℕ) : weightSum (List.range r) = series r 1 := by
  rw [series, Fin.sum_univ_eq_sum_range (fun j => (X : ℤ[X]) ^ (j * 1))]
  simp only [Nat.mul_one, weightSum, Finset.sum, Finset.range_val]
  rfl

private theorem weightSum_repDegrees (k : ℕ) :
    letI := representativeFintype k
    weightSum (repDegrees k) = ∑ d : Representative k, X ^ weight d.val * series 13 1 := by
  let := representativeFintype k
  refine Eq.trans ?_ (sum_subtype_list (l := reps k) (P := fun u => Local k u ∧ dyck u = true)
    ((List.nodup_sublistsLen k List.nodup_range).filter _) (fun _ => mem_reps)
    (fun u => (X : ℤ[X]) ^ weight u * series 13 1)).symm
  unfold repDegrees
  generalize reps k = l
  induction l with
  | nil => simp [weightSum]
  | cons d l ih =>
    have head : weightSum ((List.range 13).map (weight d + ·)) =
        X ^ weight d * series 13 1 := by rw [weightSum_shift, weightSum_range]
    simp only [List.flatMap_cons, weightSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih head ⊢
    rw [head, ih]

/-- Enumerate the coarea-plus-dinv weights of the Dyck representatives. -/
noncomputable def dyckPolynomial (k : ℕ) : ℤ[X] :=
  letI := representativeFintype k
  ∑ d : Representative k, X ^ weight d.val

/-- The checked local quotient is the coarea-plus-dinv enumerator of the representatives. -/
theorem dyck_weight_sum (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12) :
    dyckPolynomial k * series 13 1 = gauss 13 k := by
  unfold dyckPolynomial
  rw [Finset.sum_mul, ← weightSum_repDegrees]
  obtain ⟨_, hl, hr, _, he⟩ := checked_weights k hk hk'
  have h := degree_perm hl hr he
  exact ((h.map fun j => (X : ℤ[X]) ^ j).sum_eq).trans (weightSum_gauss 13 k)

end D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
