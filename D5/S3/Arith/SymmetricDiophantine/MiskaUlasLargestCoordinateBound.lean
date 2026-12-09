/- GID: D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound
   generality: G
   mirror-B: D5/B/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le; instance=D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.certificate_order_four
   digest: The Miska–Ulas quartic bounds the largest coordinate of every positive, nondecreasing integer tuple of length n ≥ 4 that satisfies σ₃ = σₙ. -/

import D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder
import D5.S3.Combinatorics.Graph.MultipartiteCHS.Extremal
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Linarith

/-! # The Miska–Ulas largest-coordinate bound

The prefix estimates cover orders at least 34. Finite certificates cover orders 4 through 33.
-/

set_option autoImplicit false

namespace D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound

open D5.S3.Combinatorics.Graph.MultipartiteCHS.Extremal (esymm_cons)

/-- The exact factorization obtained after isolating the last two coordinates. -/
private theorem final_two_factorization
    (A B C c d : ℚ)
    (hEq : A * c * d = B * (c + d) + C) :
    (A * c - B) * (A * d - B) = B ^ 2 + A * C := by
  calc
    _ = B ^ 2 + A * (A * c * d - B * (c + d)) := by ring
    _ = _ := by rw [hEq]; ring

private theorem esymm_one (Z : Multiset ℕ) : Z.esymm 1 = Z.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

private theorem esymm_two_pos (Z : Multiset ℕ) (hN : 2 ≤ Z.card)
    (hpos : ∀ x ∈ Z, 0 < x) : 0 < Z.esymm 2 := by
  induction Z using Multiset.induction_on with
  | empty => simp at hN
  | cons x Z _ =>
    have hx := hpos x (by simp)
    induction Z using Multiset.induction_on with
    | empty => simp at hN
    | cons y Y _ =>
      have hy := hpos y (by simp)
      rw [esymm_cons x _ 1, esymm_one, Multiset.sum_cons]
      positivity

private def prefixValues {N : ℕ} (X : Fin (N + 2) → ℕ) : Multiset ℕ :=
  Finset.univ.val.map fun i : Fin N => X i.castSucc.castSucc

private theorem split_last_two {N : ℕ} (X : Fin (N + 2) → ℕ) :
    Finset.univ.val.map X = X (Fin.last _) ::ₘ X (Fin.last N).castSucc ::ₘ prefixValues X := by
  rw [Fin.univ_val_map, List.ofFn_succ', List.ofFn_succ']
  simp only [List.concat_eq_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    Multiset.coe_nil, Multiset.add_cons, Multiset.add_zero, Fin.univ_val_map, prefixValues]

private theorem sigma_multiset {n : ℕ} (X : Fin n → ℕ) (j : ℕ) :
    MvPolynomial.eval X (MvPolynomial.esymm (Fin n) ℕ j) = (Finset.univ.val.map X).esymm j := by
  simpa [MvPolynomial.aeval_def] using
    (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℕ j X)

/-- The original equation yields the integer gap and rational prefix equation on the same tuple. -/
private theorem prefix_equation {N : ℕ} (hN : 2 ≤ N) (X : Fin (N + 2) → ℕ)
    (hpos : ∀ i, 0 < X i)
    (hEq : MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ 3) =
      MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ (N + 2))) :
    let Z := prefixValues X
    let A : ℚ := (Z.prod : ℚ) - Z.sum
    let B : ℚ := Z.esymm 2
    let C : ℚ := Z.esymm 3
    let c : ℚ := X (Fin.last N).castSucc
    let d : ℚ := X (Fin.last (N + 1))
    A * c * d = B * (c + d) + C ∧ 0 < A ∧ 1 ≤ A * c - B := by
  dsimp only
  let Z := prefixValues X
  let c := X (Fin.last N).castSucc
  let d := X (Fin.last (N + 1))
  have hcard : Z.card = N := by simp [Z, prefixValues]
  have hZ : ∀ x ∈ Z, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hpos _
  have hB : 0 < Z.esymm 2 := esymm_two_pos Z (hcard ▸ hN) hZ
  have hc : 0 < c := hpos _
  have hd : 0 < d := hpos _
  rw [sigma_multiset, sigma_multiset, split_last_two] at hEq
  change (d ::ₘ c ::ₘ Z).esymm 3 = (d ::ₘ c ::ₘ Z).esymm (N + 2) at hEq
  rw [← show (d ::ₘ c ::ₘ Z).card = N + 2 by simp [hcard],
    show ∀ S : Multiset ℕ, S.esymm S.card = S.prod by
      intro S
      simp [Multiset.esymm]] at hEq
  simp only [Multiset.prod_cons] at hEq
  simp only [show (3 : ℕ) = 2 + 1 from rfl, esymm_cons, esymm_one] at hEq
  have hExpand : Z.esymm 3 + c * Z.esymm 2 + d * (Z.esymm 2 + c * Z.sum) =
      d * (c * Z.prod) := hEq
  have hInt := congrArg (fun n : ℕ => (n : ℤ)) hExpand
  push_cast only [Nat.cast_add, Nat.cast_mul] at hInt
  let A : ℤ := (Z.prod : ℤ) - Z.sum
  have hi : A * c * d = (Z.esymm 2 : ℤ) * (c + (d : ℤ)) + Z.esymm 3 := by
    dsimp [A]
    linear_combination -hInt
  have hBz : (0 : ℤ) < Z.esymm 2 := by exact_mod_cast hB
  have hcz : (0 : ℤ) < c := by exact_mod_cast hc
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hT : 0 < A * c - (Z.esymm 2 : ℤ) := by
    have hprod : 0 < (A * c - (Z.esymm 2 : ℤ)) * d := by
      calc
        _ = (Z.esymm 2 : ℤ) * c + Z.esymm 3 := by linear_combination hi
        _ > 0 := by positivity
    exact pos_of_mul_pos_left hprod hdz.le
  have hA : 0 < A := by
    exact pos_of_mul_pos_left (by linarith : 0 < A * (c : ℤ)) hcz.le
  have hT1 : 1 ≤ A * c - (Z.esymm 2 : ℤ) := by omega
  dsimp only [A] at hi hA hT1
  constructor
  · exact_mod_cast hi
  constructor
  · exact_mod_cast hA
  · exact_mod_cast hT1

/-- The cutoff for the smaller final coordinate, using the natural-number square root. -/
private theorem divisor_cutoff (A B C c d : ℕ) (hA : 0 < A) (hcd : c ≤ d)
    (hT : B < A * c)
    (hEq : A * c * d = B * (c + d) + C) :
    B / A + 1 ≤ c ∧ c ≤ (B + Nat.sqrt (B ^ 2 + A * C)) / A ∧
      (A * c - B) ∣ (B ^ 2 + A * C) := by
  have hT' : B ≤ A * d := hT.le.trans (Nat.mul_le_mul_left A hcd)
  have heq : (A * c - B) * (A * d - B) = B ^ 2 + A * C := by
    have hf := final_two_factorization A B C c d (by exact_mod_cast hEq)
    exact_mod_cast
      (show (((A * c - B : ℕ) : ℚ) * ((A * d - B : ℕ) : ℚ)) =
          ((B ^ 2 + A * C : ℕ) : ℚ) by
        simp only [Nat.cast_sub hT.le, Nat.cast_sub hT', Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
        exact hf)
  have hs : A * c - B ≤ Nat.sqrt (B ^ 2 + A * C) := by
    apply Nat.le_sqrt.mpr
    rw [← heq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left A hcd) B)
  constructor
  · have h := (Nat.div_lt_iff_lt_mul hA).2 (mul_comm A c ▸ hT : B < c * A)
    omega
  constructor
  · apply (Nat.le_div_iff_mul_le hA).2
    rw [mul_comm]
    omega
  · exact ⟨A * d - B, heq.symm⟩

/-- The printed coordinate polynomial, expressed at the original order. -/
private def bound (n : ℚ) : ℚ :=
  1 / 12 * (27 * n ^ 4 - 190 * n ^ 3 + 471 * n ^ 2 - 500 * n + 216)


/-- Reconstruction of the final coordinate by the exact factor quotient. -/
private theorem divisor_reconstruct (A B C c d : ℕ) (hA : 0 < A) (hcd : c ≤ d)
    (hT : B < A * c) (hEq : A * c * d = B * (c + d) + C) :
    let t := A * c - B
    let K := B ^ 2 + A * C
    0 < t ∧ K % t = 0 ∧ (K / t + B) % A = 0 ∧ d = (K / t + B) / A := by
  dsimp only
  have hTd : B ≤ A * d := hT.le.trans (Nat.mul_le_mul_left A hcd)
  have hF := final_two_factorization A B C c d (by exact_mod_cast hEq)
  have hK : A * c - B > 0 := Nat.sub_pos_of_lt hT
  have hf : (A * c - B) * (A * d - B) = B ^ 2 + A * C := by
    exact_mod_cast
      (show (((A * c - B : ℕ) : ℚ) * ((A * d - B : ℕ) : ℚ)) =
          ((B ^ 2 + A * C : ℕ) : ℚ) by
        simp only [Nat.cast_sub hT.le, Nat.cast_sub hTd, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
        exact hF)
  have hq : (B ^ 2 + A * C) / (A * c - B) = A * d - B := by
    rw [← hf, Nat.mul_comm (A * c - B), Nat.mul_div_cancel _ hK]
  refine ⟨hK, ?_, ?_, ?_⟩
  · rw [← hf, Nat.mul_mod_right]
  · rw [hq, Nat.sub_add_cancel hTd, Nat.mul_mod_right]
  · rw [hq, Nat.sub_add_cancel hTd, Nat.mul_comm, Nat.mul_div_cancel _ hA]

/-- Check all candidate penultimate coordinates for one fixed prefix. -/
private def checkPrefix (A B C lo cap : ℕ) : Bool :=
  let K := B ^ 2 + A * C
  (List.range ((B + Nat.sqrt K) / A + 1)).all fun c =>
    let t := A * c - B
    decide (lo ≤ c ∧ B / A + 1 ≤ c ∧ K % t = 0 ∧ (K / t + B) % A = 0 →
      (K / t + B) / A ≤ cap)

/-- Every sorted positive-gap completion of a passing fixed prefix respects its cap. -/
private theorem checkPrefix_sound (A B C lo cap c d : ℕ) (hA : 0 < A)
    (hlo : lo ≤ c) (hcd : c ≤ d) (hT : B < A * c)
    (hEq : A * c * d = B * (c + d) + C)
    (hcheck : checkPrefix A B C lo cap = true) : d ≤ cap := by
  have ⟨hmin, hmax, _⟩ := divisor_cutoff A B C c d hA hcd hT hEq
  have ⟨_, hmod, hdiv, hd⟩ := divisor_reconstruct A B C c d hA hcd hT hEq
  unfold checkPrefix at hcheck
  have hmem : c ∈ List.range ((B + Nat.sqrt (B ^ 2 + A * C)) / A + 1) :=
    List.mem_range.mpr (by omega)
  have hf := of_decide_eq_true (List.all_eq_true.mp hcheck c hmem)
  exact hd.trans_le (hf ⟨hlo, hmin, hmod, hdiv⟩)

private theorem large_order_coordinate_bound {N : ℕ} (hN : 32 ≤ N)
    (X : Fin (N + 2) → ℕ) (hpos : ∀ i, 0 < X i) (hmono : Monotone X)
    (hEq : MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ 3) =
      MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ (N + 2))) :
    (X (Fin.last (N + 1)) : ℚ) ≤ bound ((N : ℚ) + 2) := by
  let Z := prefixValues X
  let c := X (Fin.last N).castSucc
  let d := X (Fin.last (N + 1))
  obtain ⟨he, ha, ht⟩ := prefix_equation (by omega : 2 ≤ N) X hpos hEq
  have hCard : Z.card = N := by simp [Z, prefixValues]
  let j : Fin N := ⟨N - 1, by omega⟩
  let b := X j.castSucc.castSucc
  have hbmax : ∀ x ∈ Z, 0 < x ∧ x ≤ b := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨hpos _, hmono (show i.castSucc.castSucc ≤ j.castSucc.castSucc by
      change i.val ≤ N - 1
      omega)⟩
  have hbc : b ≤ c := hmono (show j.castSucc.castSucc ≤ (Fin.last N).castSucc by
    change N - 1 ≤ N
    omega)
  have h := MiskaUlasLargeOrder.last_coordinate_le Z b c d (hCard ▸ hN)
    hbmax (hpos _) hbc ha he ht
  simpa only [hCard, bound] using h

private structure Prefix where
  prod : ℕ
  sum : ℕ
  two : ℕ
  three : ℕ

private def Prefix.ofValues (Z : Multiset ℕ) : Prefix :=
  ⟨Z.prod, Z.sum, Z.esymm 2, Z.esymm 3⟩

private def Prefix.push (p : Prefix) (x : ℕ) : Prefix :=
  ⟨x * p.prod, x + p.sum, p.two + x * p.sum, p.three + x * p.two⟩

private theorem push_values (Z : Multiset ℕ) (x : ℕ) :
    (Prefix.ofValues Z).push x = Prefix.ofValues (x ::ₘ Z) := by
  simp only [Prefix.push, Prefix.ofValues, Multiset.prod_cons, Multiset.sum_cons,
    show (2 : ℕ) = 1 + 1 from rfl, esymm_cons, esymm_one]

private def fill (p : Prefix) (x : ℕ) : ℕ → Prefix
  | 0 => p
  | k + 1 => fill (p.push x) x k

private theorem fill_values (Z : Multiset ℕ) (x k : ℕ) :
    fill (Prefix.ofValues Z) x k = Prefix.ofValues (Z + (List.replicate k x : Multiset ℕ)) := by
  induction k generalizing Z with
  | zero => simp [fill]
  | succ k ih =>
    rw [fill, push_values, ih, List.replicate_succ, ← Multiset.cons_coe, Multiset.add_cons,
      Multiset.cons_add]

/-- The symmetric-sum ratio decreases when a positive coordinate increases. -/
private theorem ratio_cons_antitone (Z : Multiset ℕ) {x y : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) :
    ((y ::ₘ Z).esymm 3 : ℚ) / ((y ::ₘ Z).prod : ℚ) ≤
      ((x ::ₘ Z).esymm 3 : ℚ) / ((x ::ₘ Z).prod : ℚ) := by
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  have hxyQ : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hyQ := hxQ.trans_le hxyQ
  simp only [show (3 : ℕ) = 2 + 1 from rfl, esymm_cons, Multiset.prod_cons,
    Nat.cast_add, Nat.cast_mul, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h (u : ℚ) (hu : 0 < u) :
      ((Z.esymm 3 : ℚ) + u * Z.esymm 2) / u =
        (Z.esymm 3 : ℚ) / u + Z.esymm 2 := by
    rw [add_div, mul_comm u, mul_div_cancel_right₀ _ hu.ne']
  rw [h _ hyQ, h _ hxQ]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity : 0 ≤ (Z.esymm 3 : ℚ)) hxQ hxyQ) le_rfl

private theorem ratio_fill (Z : Multiset ℕ) (ys : List ℕ) {x : ℕ}
    (hx : 0 < x) (hlo : ∀ y ∈ ys, x ≤ y) :
    ((Z + (ys : Multiset ℕ)).esymm 3 : ℚ) / ((Z + (ys : Multiset ℕ)).prod : ℚ) ≤
      ((Z + (List.replicate ys.length x : Multiset ℕ)).esymm 3 : ℚ) /
        ((Z + (List.replicate ys.length x : Multiset ℕ)).prod : ℚ) := by
  induction ys generalizing Z with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, ← Multiset.cons_coe, Multiset.add_cons]
    apply (ratio_cons_antitone (Z + (ys : Multiset ℕ)) hx (hlo y (by simp))).trans
    simpa only [Multiset.cons_add] using
      ih (x ::ₘ Z) (fun z hz => hlo z (List.mem_cons_of_mem _ hz))

private def viable (p : Prefix) (k x : ℕ) : Bool :=
  let completion := fill p x k
  decide (completion.prod ≤ completion.three)

/-- An actual solution forces the smallest sorted continuation to pass the pruning test. -/
private theorem viable_of_solution (Z : Multiset ℕ) (ys : List ℕ) {x : ℕ}
    (hx : 0 < x) (hZ : 0 < Z.prod) (hlo : ∀ y ∈ ys, x ≤ y)
    (heq : (Z + (ys : Multiset ℕ)).esymm 3 = (Z + (ys : Multiset ℕ)).prod) :
    viable (Prefix.ofValues Z) ys.length x = true := by
  have hprod : 0 < (Z + (ys : Multiset ℕ)).prod := by
    rw [Multiset.prod_add]
    exact Nat.mul_pos hZ (Multiset.prod_pos (fun y hy => hx.trans_le (hlo y hy)))
  have hcprod : 0 < (Z + (List.replicate ys.length x : Multiset ℕ)).prod := by
    rw [Multiset.prod_add]
    exact Nat.mul_pos hZ (Multiset.prod_pos (fun y hy => by
      have he := List.eq_of_mem_replicate hy
      simpa [he] using hx))
  have hr := ratio_fill Z ys hx hlo
  rw [heq, div_self (by exact_mod_cast hprod.ne')] at hr
  have h := (le_div_iff₀ (by exact_mod_cast hcprod : (0 : ℚ) <
    ((Z + (List.replicate ys.length x : Multiset ℕ)).prod : ℚ))).mp hr
  simp only [one_mul] at h
  unfold viable
  rw [fill_values]
  exact decide_eq_true (by exact_mod_cast h)

/-- A successful scan either checks the candidate or stops at a failed pruning test.
Exhausting the search budget rejects the certificate. -/
private def scan (test child : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, start =>
    if test start then child start && scan test child fuel (start + 1) else true

private theorem scan_sound {test child : ℕ → Bool} {fuel start target : ℕ}
    (hle : start ≤ target)
    (htest : ∀ y, start ≤ y → y ≤ target → test y = true)
    (h : scan test child fuel start = true) : child target = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [scan, ite_eq_left (htest start le_rfl hle), Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · exact ih hlt (fun y hy => htest y (Nat.le_of_succ_le hy)) h.2

/-- Use the least admissible penultimate coordinate to bound the complementary factor.
If it does not suffice, run the fixed-prefix divisibility certificate. -/
private def checkLeaf (p : Prefix) (lo cap : ℕ) : Bool :=
  let A := p.prod - p.sum
  let B := p.two
  let C := p.three
  let K := B ^ 2 + A * C
  let t := A * max lo (B / A + 1) - B
  decide ((K / t + B) / A ≤ cap) || checkPrefix A B C lo cap

private theorem checkLeaf_sound (p : Prefix) {lo cap c d : ℕ}
    (hA : 0 < p.prod - p.sum) (hlo : lo ≤ c) (hcd : c ≤ d)
    (hT : p.two < (p.prod - p.sum) * c)
    (heq : (p.prod - p.sum) * c * d = p.two * (c + d) + p.three)
    (h : checkLeaf p lo cap = true) : d ≤ cap := by
  let A := p.prod - p.sum
  let B := p.two
  let C := p.three
  let K := B ^ 2 + A * C
  let t := A * max lo (B / A + 1) - B
  change (decide ((K / t + B) / A ≤ cap) || checkPrefix A B C lo cap) = true at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hmin := (divisor_cutoff A B C c d hA hcd hT heq).1
    have ht : t ≤ A * c - B := Nat.sub_le_sub_right
      (Nat.mul_le_mul_left A (max_le hlo hmin)) B
    have htpos : 0 < t := by
      apply Nat.sub_pos_of_lt
      have hb := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self (B / A))
      rw [mul_comm] at hb
      exact hb.trans_le (Nat.mul_le_mul_left A (le_max_right _ _))
    have hd := (divisor_reconstruct A B C c d hA hcd hT heq).2.2.2
    change d = (K / (A * c - B) + B) / A at hd
    rw [hd]
    exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_left ht htpos) B)).trans
      (of_decide_eq_true h)
  · exact checkPrefix_sound A B C lo cap c d hA hlo hcd hT heq h

/-- Search nondecreasing prefixes. With one prefix slot left, a product at most one
forces a nonpositive gap after the last prefix entry is appended. -/
private def search (fuel cap : ℕ) : ℕ → Prefix → ℕ → Bool
  | 0, p, lo => checkLeaf p lo cap
  | r + 1, p, lo =>
    if r = 0 ∧ p.prod ≤ 1 then true
    else scan (viable p (r + 3)) (fun x => search fuel cap r (p.push x) x) fuel lo

/-- Every sorted solution extending the prefix follows a branch of a successful search. -/
private theorem search_sound (fuel cap : ℕ) (xs : List ℕ) (Z : Multiset ℕ) (lo c d : ℕ)
    (hlo : 0 < lo) (hZ : 0 < Z.prod)
    (hmin : ∀ x ∈ xs ++ [c, d], lo ≤ x)
    (hsort : (xs ++ [c, d]).Pairwise (· ≤ ·))
    (hsol : (Z + (↑(xs ++ [c, d]) : Multiset ℕ)).esymm 3 =
      (Z + (↑(xs ++ [c, d]) : Multiset ℕ)).prod)
    (hfinal : let p := Prefix.ofValues (Z + (xs : Multiset ℕ))
      let A := p.prod - p.sum
      0 < A ∧ p.two < A * c ∧ A * c * d = p.two * (c + d) + p.three)
    (hcheck : search fuel cap xs.length (Prefix.ofValues Z) lo = true) :
    d ≤ cap := by
  induction xs generalizing Z lo with
  | nil =>
    simp only [List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq] at hmin hsort
    simp only [List.length_nil, search] at hcheck
    simp only [Multiset.coe_nil, add_zero] at hfinal
    exact checkLeaf_sound _ hfinal.1 (hmin c (by simp)) hsort.1 hfinal.2.1 hfinal.2.2 hcheck
  | cons a xs ih =>
    have hla : lo ≤ a := hmin a (by simp)
    have ha : 0 < a := hlo.trans_le hla
    rw [List.cons_append, List.pairwise_cons] at hsort
    have hvalues : Z + (↑(a :: xs) : Multiset ℕ) = (a ::ₘ Z) + (xs : Multiset ℕ) := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    rw [hvalues] at hfinal
    have hbranch : ¬ (xs.length = 0 ∧ (Prefix.ofValues Z).prod ≤ 1) := by
      rintro ⟨hempty, hprod⟩
      have he : xs = [] := List.length_eq_zero_iff.mp hempty
      subst xs
      have hgap : 0 < a * Z.prod - (a + Z.sum) := by
        simpa only [Multiset.coe_nil, add_zero, Prefix.ofValues, Multiset.prod_cons,
          Multiset.sum_cons] using hfinal.1
      have hmul := Nat.mul_le_mul_left a hprod
      change a * Z.prod ≤ a * 1 at hmul
      omega
    rw [List.length_cons, search, ite_eq_right hbranch] at hcheck
    have hchild := scan_sound hla (fun y hy hya => by
      have hlen : ((a :: xs) ++ [c,d]).length = xs.length + 3 := by simp
      rw [← hlen]
      exact viable_of_solution Z ((a :: xs) ++ [c,d]) (hlo.trans_le hy) hZ
        (fun z hz => by
          rw [List.cons_append, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hya
          · exact hya.trans (hsort.1 _ hz)) hsol) hcheck
    rw [push_values] at hchild
    apply ih (a ::ₘ Z) a ha (by simpa only [Multiset.prod_cons] using Nat.mul_pos ha hZ)
      hsort.1 hsort.2 _ hfinal hchild
    simpa only [List.cons_append, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
      using hsol

private def initial : Prefix := ⟨1, 0, 0, 0⟩

private theorem initial_values : initial = Prefix.ofValues 0 := by
  have h₂ : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
  have h₃ : (0 : Multiset ℕ).esymm 3 = 0 := Multiset.esymm_of_card_lt (by simp)
  simp [initial, Prefix.ofValues, h₂, h₃]

private theorem list_split {N : ℕ} (X : Fin (N + 2) → ℕ) :
    List.ofFn X = (List.ofFn fun i : Fin N => X i.castSucc.castSucc) ++
      [X (Fin.last N).castSucc, X (Fin.last (N + 1))] := by
  rw [List.ofFn_succ', List.ofFn_succ']
  simp [List.concat_eq_append, List.append_assoc]

/-- A passing certificate for this order bounds the last coordinate of every solution. -/
private theorem tuple_le_of_search {N fuel cap : ℕ} (hN : 2 ≤ N) (X : Fin (N + 2) → ℕ)
    (hpos : ∀ i, 0 < X i) (hmono : Monotone X)
    (heq : MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ 3) =
      MvPolynomial.eval X (MvPolynomial.esymm (Fin (N + 2)) ℕ (N + 2)))
    (hcheck : search fuel cap N initial 1 = true) :
    X (Fin.last (N + 1)) ≤ cap := by
  let xs := List.ofFn fun i : Fin N => X i.castSucc.castSucc
  let c := X (Fin.last N).castSucc
  let d := X (Fin.last (N + 1))
  let Z := prefixValues X
  have hxs : (xs : Multiset ℕ) = Z := by simp [xs, Z, prefixValues, Fin.univ_val_map]
  have hlist : List.ofFn X = xs ++ [c,d] := list_split X
  obtain ⟨he, ha, ht⟩ := prefix_equation hN X hpos heq
  rw [sigma_multiset, sigma_multiset] at heq
  have htop : (Finset.univ.val.map X).esymm (N + 2) = (Finset.univ.val.map X).prod := by
    let Y := Finset.univ.val.map X
    have hcard : Y.card = N + 2 := by simp [Y]
    change Y.esymm (N + 2) = Y.prod
    rw [← hcard]
    simp [Multiset.esymm]
  rw [htop, Fin.univ_val_map, hlist] at heq
  change (0 : ℚ) < (Z.prod : ℚ) - Z.sum at ha
  change 1 ≤ ((Z.prod : ℚ) - Z.sum) * (c : ℚ) - Z.esymm 2 at ht
  change ((Z.prod : ℚ) - Z.sum) * (c : ℚ) * (d : ℚ) =
    (Z.esymm 2 : ℚ) * ((c : ℚ) + (d : ℚ)) + Z.esymm 3 at he
  have hgap : Z.sum < Z.prod := by exact_mod_cast sub_pos.mp ha
  have hcast : ((Z.prod - Z.sum : ℕ) : ℚ) = (Z.prod : ℚ) - Z.sum := Nat.cast_sub hgap.le
  have hf : 0 < Z.prod - Z.sum ∧ Z.esymm 2 < (Z.prod - Z.sum) * c ∧
      (Z.prod - Z.sum) * c * d = Z.esymm 2 * (c + d) + Z.esymm 3 := by
    refine ⟨Nat.sub_pos_of_lt hgap, ?_, ?_⟩
    · exact_mod_cast (show (Z.esymm 2 : ℚ) < ((Z.prod - Z.sum : ℕ) : ℚ) * (c : ℚ) by
        rw [hcast]
        linarith)
    · exact_mod_cast (show ((Z.prod - Z.sum : ℕ) : ℚ) * (c : ℚ) * (d : ℚ) =
          (Z.esymm 2 : ℚ) * ((c : ℚ) + (d : ℚ)) + Z.esymm 3 by rwa [hcast])
  apply search_sound fuel cap xs 0 1 c d (by decide) (by simp)
  · rw [← hlist]
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hpos i
  · rw [← hlist]
    exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
  · simpa only [zero_add] using heq
  · simpa only [zero_add, hxs, Prefix.ofValues] using hf
  · simpa only [xs, List.length_ofFn, ← initial_values] using hcheck

/-- The integer cap at prefix length `N`. -/
private def capFor (N : ℕ) : ℕ :=
  let n := N + 2
  (27 * n ^ 4 + 471 * n ^ 2 + 216 - (190 * n ^ 3 + 500 * n)) / 12

private theorem capFor_le {N : ℕ} (hN : 2 ≤ N) (hmax : N < 32) :
    (capFor N : ℚ) ≤ bound ((N : ℚ) + 2) := by
  interval_cases N <;> norm_num [capFor, bound]

/- Check each order with 128 candidate tests available per scan. The certificate
requires each scan to stop by pruning before it exhausts that budget. -/
/-- The search passes for order four, with prefix length two. -/
private theorem certificate_order_four : search 128 (capFor 2) 2 initial 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction of the search at all 30 orders exceeds the default heartbeat limit.
private theorem certificate (N : ℕ) (hN : 2 ≤ N) (hmax : N < 32) :
    search 128 (capFor N) N initial 1 = true := by
  interval_cases N
  · exact certificate_order_four
  all_goals decide

/-- The largest-coordinate inequality of Miska–Ulas Conjecture 4.8
(arXiv:2203.03942v1, p. 16). -/
theorem largest_coordinate_le (n : ℕ) (hn : 4 ≤ n) (X : Fin n → ℕ)
    (hpos : ∀ i, 0 < X i) (hmono : Monotone X) (m : ℕ)
    (h₃ : m = MvPolynomial.eval X (MvPolynomial.esymm (Fin n) ℕ 3))
    (hnth : m = MvPolynomial.eval X (MvPolynomial.esymm (Fin n) ℕ n)) :
    (X ⟨n - 1, by omega⟩ : ℚ) ≤
      1 / 12 * (27 * (n : ℚ) ^ 4 - 190 * (n : ℚ) ^ 3 + 471 * (n : ℚ) ^ 2
        - 500 * (n : ℚ) + 216) := by
  change (X ⟨n - 1, by omega⟩ : ℚ) ≤ bound n
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  change (X (Fin.last (N + 1)) : ℚ) ≤ bound ((N + 2 : ℕ) : ℚ)
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have hEq := h₃.symm.trans hnth
  by_cases hsmall : N < 32
  · have hN : 2 ≤ N := by omega
    have hcap := tuple_le_of_search hN X hpos hmono hEq (certificate N hN hsmall)
    exact (show (X (Fin.last (N + 1)) : ℚ) ≤ capFor N by exact_mod_cast hcap).trans
      (capFor_le hN hsmall)
  · exact large_order_coordinate_bound (by omega) X hpos hmono hEq

end D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound
