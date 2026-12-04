/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/Certificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/IntegralCirculant/SoFortyFive.spectrumInjective_45_mul_prime; instance=D5/S3/Combinatorics/Graph/IntegralCirculant/SoFortyFive.witness315
   digest: A checked order of moment vectors certifies injectivity of the full weighted spectrum. -/

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Int.DivMod

namespace SoSpectral

abbrev Index := Nat × Nat × Nat

def indices : List Index :=
  [0, 1, 2].flatMap fun i => [0, 1].flatMap fun j => [0, 1].map fun k => (i, j, k)

def localEntry (p i e : Nat) : Int :=
  if e = 0 then 1
  else if e ≤ i then (p - 1 : Int) * (p : Int) ^ (e - 1)
  else if e = i + 1 then -((p : Int) ^ i)
  else 0

def entry (p q r : Nat) (row col : Index) : Int :=
  localEntry p row.1 col.1 * localEntry q row.2.1 col.2.1 * localEntry r row.2.2 col.2.2

def rows (p q r mask : Nat) : List (Int × Nat) :=
  indices.map fun row =>
    let weight := entry p q r (2, 1, 1) (2 - row.1, 1 - row.2.1, 1 - row.2.2)
    let eigenvalue := ((indices.drop 1).zipIdx.map fun (column, bit) =>
      if mask.testBit bit then entry p q r row column else 0).sum
    (eigenvalue, weight.toNat)

def expand (values : List (Int × Nat)) : List Int :=
  values.flatMap fun (z, count) => List.replicate count z

def weightedMoment (values : List (Int × Nat)) (exponent : Nat) : Int :=
  (values.map fun (z, count) => (count : Int) * z ^ exponent).sum

def key (p q r mask : Nat) : List Int :=
  [2, 3, 4, 5].map (weightedMoment (rows p q r mask))

private theorem weightedMoment_eq_sum (values : List (Int × Nat)) (exponent : Nat) :
    weightedMoment values exponent = ((expand values).map (· ^ exponent)).sum := by
  induction values with
  | nil => rfl
  | cons pair values ih =>
    rcases pair with ⟨z, count⟩
    simpa [weightedMoment, expand, List.sum_append_int, List.sum_replicate_int] using
      congrArg ((count : Int) * z ^ exponent + ·) ih

theorem key_of_multiset_eq {p q r a b : Nat}
    (h : (↑(expand (rows p q r a)) : Multiset Int) = ↑(expand (rows p q r b))) :
    key p q r a = key p q r b := by
  unfold key
  apply List.map_congr_left
  intro exponent _
  simp only [weightedMoment_eq_sum]
  exact ((Multiset.coe_eq_coe.mp h).map (· ^ exponent)).sum_eq

end SoSpectral

namespace SoSpectral

def packedMask (packed i : ℕ) : ℕ :=
  (packed >>> (11 * i)) &&& 2047

private theorem packedMask_lt (packed i : ℕ) : packedMask packed i < 2048 :=
  Nat.and_lt_two_pow _ (n := 11) (by decide)

def orderedPair (p q r packed i : ℕ) : Bool :=
  List.lex (key p q r (packedMask packed i)) (key p q r (packedMask packed (i + 1)))

def checkBlock (p q r packed start count : ℕ) : Bool :=
  (List.range' start count).all (orderedPair p q r packed)

private theorem orderedPair_of_checkBlock {p q r packed start count : ℕ}
    (h : checkBlock p q r packed start count = true) {i : ℕ}
    (h₀ : start ≤ i) (h₁ : i < start + count) :
    orderedPair p q r packed i = true :=
  List.all_eq_true.mp h _ (List.mem_range'.2 ⟨i - start, by omega, by simp; omega⟩)

private theorem packedMask_key_injOn {p q r packed : ℕ}
    (adjacent : ∀ i < 2047, orderedPair p q r packed i = true)
    {a b : ℕ} (ha : a < 2048) (hb : b < 2048) (h : key p q r a = key p q r b) :
    a = b := by
  let masks := List.ofFn (fun i : Fin 2048 => packedMask packed i.val)
  have hchain : (masks.map (key p q r)).IsChain (· < ·) := by
    dsimp only [masks]
    rw [List.map_ofFn, List.isChain_ofFn]
    intro i hi
    exact List.lex_eq_true_iff_lt.mp (adjacent i (by omega))
  have hn : (masks.map (key p q r)).Nodup :=
    hchain.pairwise.imp (fun hlt => ne_of_lt hlt)
  have hnm := List.Nodup.of_map _ hn
  have hset : masks.toFinset = Finset.range 2048 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
      exact Finset.mem_range.mpr (packedMask_lt packed i)
    · rw [List.toFinset_card_of_nodup hnm, Finset.card_range]
      simp only [masks, List.length_ofFn, le_refl]
  have hmem {x : ℕ} (hx : x < 2048) : x ∈ masks := by
    apply List.mem_toFinset.mp
    rw [hset]
    exact Finset.mem_range.mpr hx
  exact List.inj_on_of_nodup_map hn (hmem ha) (hmem hb) h

private theorem packedMask_spectrum_injOn {p q r packed : ℕ}
    (adjacent : ∀ i < 2047, orderedPair p q r packed i = true)
    {a b : ℕ} (ha : a < 2048) (hb : b < 2048)
    (heq : (↑(expand (rows p q r a)) : Multiset Int) = ↑(expand (rows p q r b))) :
    a = b :=
  packedMask_key_injOn adjacent ha hb (key_of_multiset_eq heq)

end SoSpectral

namespace SoSpectral

/-- A row partialValue sum with bit zero corresponding to the first entry. -/
def partialValue : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: xs, i => (if i.testBit 0 then x else 0) + partialValue xs (i / 2)

private theorem partial_eq (xs : List ℤ) (i : ℕ) :
    partialValue xs i = (xs.zipIdx.map (fun (x, j) => if i.testBit j then x else 0)).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [partialValue, ih]
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    congr 1
    rw [List.zipIdx_succ, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨y, j⟩ _
    simp [Nat.testBit_div_two]

private theorem partial_append (xs ys : List ℤ) (i : ℕ) :
    partialValue (xs ++ ys) i = partialValue xs i + partialValue ys (i / 2 ^ xs.length) := by
  induction xs generalizing i with
  | nil => simp [partialValue]
  | cons x xs ih =>
    simp only [List.cons_append, partialValue, List.length_cons]
    rw [ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ', add_assoc]

private theorem partial_mod {xs : List ℤ} {n : ℕ} (h : xs.length ≤ n) (i : ℕ) :
    partialValue xs (i % 2 ^ n) = partialValue xs i := by
  simp only [partial_eq]
  congr 1
  apply List.map_congr_left
  rintro ⟨x, j⟩ hj
  have hj' : j < n := (by simpa using List.snd_lt_of_mem_zipIdx hj : j < xs.length).trans_le h
  simp [Nat.testBit_mod_two_pow, hj']

/-- The coefficient data used by the original tensor checker. -/
def rowData (p q r : ℕ) : List (ℕ × List ℤ) :=
  indices.map fun row =>
    ((entry p q r (2, 1, 1) (2 - row.1, 1 - row.2.1, 1 - row.2.2)).toNat,
      (indices.drop 1).map (entry p q r row))

private theorem rows_eq_partial (p q r mask : ℕ) :
    rows p q r mask =
      (rowData p q r).map (fun (w, xs) => (partialValue xs mask, w)) := by
  unfold rows rowData
  rw [List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_def, partial_eq, ← List.map_zipIdx, List.map_map]
  rfl

/-- Each digit represents a signed partialValue sum after adding 8192. -/
def packDigits : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 16384 * packDigits ds

def digit (packed i : ℕ) : ℕ :=
  (packed >>> (14 * i)) &&& 16383

private theorem digit_eq_div_mod (packed i : ℕ) : digit packed i =
    packed / 16384 ^ i % 16384 := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 14

private theorem digit_packDigits (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hb : ∀ j, j ∈ xs → j < 16384) :
    digit (packDigits xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := hb x (by simp)
    cases i with
    | zero =>
      simp only [digit_eq_div_mod, Nat.pow_zero, Nat.div_one, packDigits, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      simp only [digit_eq_div_mod, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        packDigits, List.getElem_cons_succ]
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, zero_add]
      simpa only [digit_eq_div_mod] using
        ih i (by simpa using hi) (fun j hj => hb j (List.mem_cons_of_mem _ hj))

def partials (xs : List ℤ) (len : ℕ) : List ℕ :=
  (List.range len).map (fun i => (partialValue xs i + 8192).toNat)

def packRows (rs : List (ℕ × List ℤ)) : List (ℕ × ℕ × ℕ) :=
  rs.map fun (w, xs) => (w, packDigits (partials (xs.take 5) 32), packDigits (partials (xs.drop 5) 64))

def partialFits (xs : List ℤ) (len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let z := partialValue xs i + 8192
    decide (0 ≤ z) && decide (z < 16384)

def rowsFit (rs : List (ℕ × List ℤ)) : Bool :=
  rs.all fun (_, xs) => partialFits (xs.take 5) 32 && partialFits (xs.drop 5) 64

private theorem digit_partials {xs : List ℤ} {len : ℕ} (h : partialFits xs len = true)
    {i : ℕ} (hi : i < len) :
    (digit (packDigits (partials xs len)) i : ℤ) - 8192 = partialValue xs i := by
  have hb (j : ℕ) (hj : j < len) : 0 ≤ partialValue xs j + 8192 ∧ partialValue xs j + 8192 < 16384 := by
    have ht := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using ht
  rw [digit_packDigits]
  · simp only [partials, List.getElem_map, List.getElem_range,
      Int.toNat_of_nonneg (hb i hi).1, add_sub_cancel_right]
  · simpa [partials] using hi
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    have ht := hb k (List.mem_range.mp hk)
    omega

def fastRows (data : List (ℕ × ℕ × ℕ)) (mask : ℕ) : List (ℤ × ℕ) :=
  data.map fun (w, low, high) =>
    ((digit low (mask % 32) : ℤ) + (digit high (mask / 32) : ℤ) - 16384, w)

def fastKey (data : List (ℕ × ℕ × ℕ)) (mask : ℕ) : List ℤ :=
  [2, 3, 4, 5].map (weightedMoment (fastRows data mask))

private theorem fastKey_eq {p q r mask : ℕ} (hm : mask < 2048)
    (hfit : rowsFit (rowData p q r) = true)
    (hsize : ∀ x ∈ rowData p q r, 5 ≤ x.2.length) :
    fastKey (packRows (rowData p q r)) mask = key p q r mask := by
  unfold fastKey key
  congr 1
  rw [rows_eq_partial]
  unfold fastRows packRows
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨w, xs⟩ hx
  have hf := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hfit _ hx)
  have hlo := digit_partials hf.1 (i := mask % 32) (Nat.mod_lt _ (by decide))
  have hhi := digit_partials hf.2 (i := mask / 32) (by omega)
  have hlen : (xs.take 5).length = 5 :=
    (List.length_take).trans (min_eq_left (hsize _ hx))
  have hsplit := partial_append (xs.take 5) (xs.drop 5) mask
  rw [List.take_append_drop, hlen] at hsplit
  have hmod : partialValue (xs.take 5) (mask % 32) = partialValue (xs.take 5) mask :=
    partial_mod (n := 5) hlen.le _
  simp only [Function.comp_def]
  congr 1
  symm
  rw [hsplit, ← hmod]
  have h₂ : 2 ^ 5 = 32 := rfl
  rw [h₂]
  rw [← hlo, ← hhi]
  dsimp only [Prod.snd]
  omega

private theorem rowData_len (p q r : ℕ) : ∀ x ∈ rowData p q r, 5 ≤ x.2.length := by
  intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  simp only [List.length_map]
  decide

def checkFastBlock (data : List (ℕ × ℕ × ℕ)) (packed start count : ℕ) : Bool :=
  (List.range' start count).all fun i => List.lex
    (fastKey data (packedMask packed i)) (fastKey data (packedMask packed (i + 1)))

private theorem checkBlock_of_fast {p q r packed start count : ℕ} {data : List (ℕ × ℕ × ℕ)}
    (hd : packRows (rowData p q r) = data)
    (hfit : rowsFit (rowData p q r) = true)
    (h : checkFastBlock data packed start count = true) :
    checkBlock p q r packed start count = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h₀ := List.all_eq_true.mp h i hi
  subst data
  simpa only [fastKey_eq (packedMask_lt ..) hfit (rowData_len p q r), orderedPair] using h₀

end SoSpectral

namespace SoSpectral

/-- Packed row data and the kernel-checked premises for a single ordering. -/
structure BlockCertificate (p q r packed : ℕ) where
  data : List (ℕ × ℕ × ℕ)
  rows_eq : packRows (rowData p q r) = data
  rows_fit : rowsFit (rowData p q r) = true
  blocks : ∀ k : Fin 16,
    checkFastBlock data packed (k.val * 128) (if k.val = 15 then 127 else 128) = true

/-- The sixteen consecutive certificate blocks account for all adjacent masks. -/
theorem spectrum_injective_of_blocks {p q r packed : ℕ}
    {data : List (ℕ × ℕ × ℕ)}
    (hdata : packRows (rowData p q r) = data)
    (hfit : rowsFit (rowData p q r) = true)
    (blocks : ∀ k : Fin 16,
      checkFastBlock data packed (k.val * 128) (if k.val = 15 then 127 else 128) = true)
    {a b : ℕ} (ha : a < 2048) (hb : b < 2048)
    (hs : (↑(expand (rows p q r a)) : Multiset ℤ) = ↑(expand (rows p q r b))) :
    a = b := by
  refine packedMask_spectrum_injOn (packed := packed) ?_ ha hb hs
  intro i hi
  let k : Fin 16 := ⟨i / 128, by omega⟩
  exact orderedPair_of_checkBlock (checkBlock_of_fast hdata hfit (blocks k))
    (by dsimp [k]; omega) (by dsimp [k]; split <;> omega)

end SoSpectral
