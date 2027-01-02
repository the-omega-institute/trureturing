/- GID: D5/S0/Computability/CNFEncodings/ParityClauseCount
   generality: G
   mirror-B: D5/B/S0/Computability/CNFEncodings/ParityClauseCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A CNF that encodes the parity of n bits or its negation, with any number of auxiliary variables, has m clauses with m * max(n, 2^(n-2)) >= n * 2^(n-1); for n >= 1 the count 2^(n-1) is forced exactly when n <= 4, and for n >= 3 a chain of three-variable constraints uses 4(n-2) clauses of width 3. -/
import D5.S0.Computability.BinaryMachine.SAT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace D5.S0.Computability.CNFEncodings.ParityClauseCount

open Complexity.SAT

/-- `F` encodes `f` when, for every input word `x`, the value `f x` is true exactly when some
assignment that gives the variables `0, …, n - 1` the bits of `x` satisfies `F`. The variables
with index at least `n` are auxiliary. -/
def Encodes {n : ℕ} (F : CNF) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, f x = true ↔ ∃ a : Assignment, (∀ i : Fin n, a i = x i) ∧ evalCNF a F = true

/-- The parity function on `n` bits: true exactly when the number of true bits is even. -/
def parity (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Even (Finset.univ.filter fun i => x i = true).card)

/-- Let `F` encode `f`, let `f x = false`, and let `f` be true after bit `i` of `x` is flipped.
Then some clause of `F` contains a literal on variable `i`, and every literal of that clause on an
input variable is false under `x`. -/
theorem exists_clause_of_flip {n : ℕ} {f : (Fin n → Bool) → Bool} {F : CNF} (hF : Encodes F f)
    {x : Fin n → Bool} {i : Fin n} (h₀ : f x = false)
    (h₁ : f (Function.update x i (!x i)) = true) :
    ∃ C ∈ F, (∃ l ∈ C, l.var = i) ∧
      ∀ l ∈ C, ∀ h : l.var < n, x ⟨l.var, h⟩ = !l.positive := by
  obtain ⟨a, ha, hsat⟩ := (hF _).1 h₁
  let b : Assignment := fun v => if h : v < n then x ⟨v, h⟩ else a v
  have hb (v : ℕ) (hv : v ≠ i) : b v = a v := by
    by_cases h : v < n
    · have := ha ⟨v, h⟩
      rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hv)] at this
      simp [b, h, ← this]
    · simp [b, h]
  have hnot : evalCNF b F ≠ true := fun hb' => by
    have := (hF x).2 ⟨b, fun j => by simp [b], hb'⟩
    simp [h₀] at this
  rw [evalCNF, List.all_eq_true] at hsat
  rw [Ne, evalCNF, List.all_eq_true] at hnot
  push Not at hnot
  obtain ⟨C, hC, hCb⟩ := hnot
  have hfalse : ∀ l ∈ C, evalLiteral b l = false := by
    simpa [evalClause] using hCb
  refine ⟨C, hC, ?_, fun l hl h => ?_⟩
  · obtain ⟨l, hl, hla⟩ := List.any_eq_true.1 (hsat C hC)
    refine ⟨l, hl, by_contra fun hne => ?_⟩
    have := hfalse l hl
    simp only [evalLiteral, hb _ hne] at this hla
    simp [this] at hla
  · have := hfalse l hl
    simp only [evalLiteral, b, h, dite_eq_left] at this
    cases hp : l.positive <;> simpa [hp] using this

/-- The input variables of a clause. -/
private def inputs (n : ℕ) (C : Clause) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ l ∈ C, l.var = i

/-- The words under which every literal of `C` on an input variable is false. -/
private def falsified (n : ℕ) (C : Clause) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ l ∈ C, ∀ h : l.var < n, x ⟨l.var, h⟩ = !l.positive

private theorem card_falsified_le (n : ℕ) (C : Clause) :
    (falsified n C).card ≤ 2 ^ (n - (inputs n C).card) := by
  have h := Finset.card_le_card_of_injOn (s := falsified n C)
    (t := (Finset.univ : Finset ({i // i ∉ inputs n C} → Bool))) (fun x i => x i)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun x hx y hy hxy => by
      simp only [falsified, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      funext i
      by_cases hi : i ∈ inputs n C
      · obtain ⟨l, hl, hli⟩ := (Finset.mem_filter.1 hi).2
        have hlt : l.var < n := hli ▸ i.2
        have e : (⟨l.var, hlt⟩ : Fin n) = i := Fin.ext hli
        rw [← e, hx l hl hlt, hy l hl hlt]
      · exact congrFun hxy ⟨i, hi⟩)
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
  simp

/-- Flipping a bit that `s` does not constrain pairs the two values of `f` on `s`. -/
private theorem two_mul_card_zeros {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : ∀ x i, f (Function.update x i (!x i)) = !f x) (s : Finset (Fin n → Bool)) (j : Fin n)
    (hs : ∀ x ∈ s, Function.update x j (!x j) ∈ s) :
    2 * (s.filter fun x => f x = false).card = s.card := by
  have hflip (x : Fin n → Bool) :
      Function.update (Function.update x j (!x j)) j (!(Function.update x j (!x j)) j) = x := by
    simp
  have h : (s.filter fun x => f x = false).card = (s.filter fun x => ¬f x = false).card := by
    refine Finset.card_bij' (fun x _ => Function.update x j (!x j))
      (fun x _ => Function.update x j (!x j)) ?_ ?_ (fun x _ => hflip x) (fun x _ => hflip x)
    · intro x hx
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hs x h₁, by simp [hf, h₂]⟩
    · intro x hx
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hs x h₁, by simpa [hf] using h₂⟩
  have := Finset.card_filter_add_card_filter_not (s := s) (fun x => f x = false)
  omega

/-- A clause serves at most `max n (2 ^ (n - 2))` pairs of a zero of `f` and a bit. -/
private theorem card_pairs_le {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : ∀ x i, f (Function.update x i (!x i)) = !f x) (C : Clause) :
    (((falsified n C).filter fun x => f x = false) ×ˢ inputs n C).card ≤ max n (2 ^ (n - 2)) := by
  rw [Finset.card_product]
  have hQ := card_falsified_le n C
  have ht : (inputs n C).card ≤ n := by simpa using Finset.card_le_univ (inputs n C)
  have hle := Finset.card_filter_le (falsified n C) fun x => f x = false
  by_cases hall : ∃ j, j ∉ inputs n C
  · obtain ⟨j, hj⟩ := hall
    have htwo := two_mul_card_zeros hf (falsified n C) j fun x hx => by
      simp only [falsified, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro l hl h
      rw [Function.update_of_ne, hx l hl h]
      rintro rfl
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩)
    have hlt : (inputs n C).card < n := by
      simpa using Finset.card_lt_univ_of_notMem hj
    generalize (inputs n C).card = t at *
    generalize ((falsified n C).filter fun x => f x = false).card = z at *
    refine le_max_of_le_right ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = t + k + 1 := ⟨n - t - 1, by omega⟩
    have hz : z ≤ 2 ^ k := by
      rw [← htwo, show t + k + 1 - t = k + 1 by omega, pow_succ] at hQ
      omega
    rcases t with _ | t
    · simp
    · calc z * (t + 1) ≤ 2 ^ k * 2 ^ t := Nat.mul_le_mul hz Nat.lt_two_pow_self
        _ = 2 ^ (t + 1 + k + 1 - 2) := by rw [← pow_add]; congr 1; omega
  · push Not at hall
    have : (inputs n C).card = n := by simp [Finset.eq_univ_iff_forall.2 hall]
    rw [this, Nat.sub_self, pow_zero] at hQ
    rw [this]
    exact le_max_of_le_left ((Nat.mul_le_mul_right n (hle.trans hQ)).trans (one_mul n).le)

private theorem parity_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity n (Function.update x i (!x i)) = !parity n x := by
  have key (y : Fin n → Bool) (hy : y i = false) :
      parity n (Function.update y i true) = !parity n y := by
    have e : (Finset.univ.filter fun j => Function.update y i true j = true)
        = insert i (Finset.univ.filter fun j => y j = true) := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    have hi : i ∉ Finset.univ.filter fun j => y j = true := by simp [hy]
    simp only [parity, e, Finset.card_insert_of_notMem hi, Nat.even_add_one, decide_not]
  cases hx : x i
  · exact key x hx
  · have h := key (Function.update x i false) (by simp)
    rw [Function.update_idem, ← hx, Function.update_eq_self] at h
    rw [h, Bool.not_not, Bool.not_true]

/-- Let `F` encode the parity of `n` bits or its negation. Then the number of clauses of `F` times
`max n (2 ^ (n - 2))` is at least `n * 2 ^ (n - 1)`. Exponents are truncated at zero. -/
theorem mul_two_pow_le_length_mul_max {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f = parity n ∨ f = fun x => !parity n x) {F : CNF} (hF : Encodes F f) :
    n * 2 ^ (n - 1) ≤ F.length * max n (2 ^ (n - 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hflip (x : Fin n → Bool) (i : Fin n) : f (Function.update x i (!x i)) = !f x := by
    rcases hf with rfl | rfl <;> simp [parity_flip]
  have hZ : (Finset.univ.filter fun x => f x = false).card = 2 ^ (n - 1) := by
    have h := two_mul_card_zeros hflip Finset.univ ⟨0, hn⟩ fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    have e : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    omega
  have hcover : (Finset.univ.filter fun x => f x = false) ×ˢ (Finset.univ : Finset (Fin n)) ⊆
      F.toFinset.biUnion fun C =>
        ((falsified n C).filter fun x => f x = false) ×ˢ inputs n C := by
    rintro ⟨x, i⟩ hx
    have h₀ : f x = false := by simpa using hx
    obtain ⟨C, hC, hi, hl⟩ := exists_clause_of_flip hF h₀ (i := i) (by rw [hflip, h₀]; rfl)
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_product, Finset.mem_filter,
      falsified, inputs, Finset.mem_univ, true_and]
    exact ⟨C, hC, ⟨hl, h₀⟩, hi⟩
  calc n * 2 ^ (n - 1)
      = ((Finset.univ.filter fun x => f x = false) ×ˢ (Finset.univ : Finset (Fin n))).card := by
        rw [Finset.card_product, hZ, Finset.card_univ, Fintype.card_fin, mul_comm]
    _ ≤ F.toFinset.card * max n (2 ^ (n - 2)) :=
        (Finset.card_le_card hcover).trans
          (Finset.card_biUnion_le_card_mul _ _ _ fun C _ => card_pairs_le hflip C)
    _ ≤ F.length * max n (2 ^ (n - 2)) := Nat.mul_le_mul_right _ F.toFinset_card_le

/-- Four clauses that say `a u ⊕ a v ⊕ a w = b`. -/
private def xorClauses (u v w : ℕ) (b : Bool) : CNF :=
  [[⟨u, true⟩, ⟨v, true⟩, ⟨w, b⟩], [⟨u, true⟩, ⟨v, false⟩, ⟨w, !b⟩],
    [⟨u, false⟩, ⟨v, true⟩, ⟨w, !b⟩], [⟨u, false⟩, ⟨v, false⟩, ⟨w, b⟩]]

private theorem evalCNF_xorClauses (a : Assignment) (u v w : ℕ) (b : Bool) :
    evalCNF a (xorClauses u v w b) = true ↔ ((a u ^^ a v) ^^ a w) = b := by
  simp only [xorClauses, evalCNF_cons, evalCNF_nil, evalClause_cons, evalClause_nil, evalLiteral]
  cases a u <;> cases a v <;> cases a w <;> cases b <;> decide

/-- The sum modulo two of the `k` bits from index `i` on. -/
private def xorFrom (a : Assignment) : ℕ → ℕ → Bool
  | _, 0 => false
  | i, k + 1 => a i ^^ xorFrom a (i + 1) k

private theorem xorFrom_congr {a b : Assignment} {y : ℕ} (h : ∀ v < y, a v = b v) (k : ℕ) :
    ∀ i, i + k ≤ y → xorFrom a i k = xorFrom b i k := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro i hi
    rw [xorFrom, xorFrom, h i (by omega), ih (i + 1) (by omega)]

private theorem xorFrom_eq_parity (a : Assignment) (k : ℕ) :
    ∀ i, xorFrom a i k = !parity k fun j => a (i + j) := by
  induction k with
  | zero => simp [xorFrom, parity]
  | succ k ih =>
    intro i
    have e : (fun j : Fin k => a (i + 1 + j)) = fun j : Fin k => a (i + (j.succ : Fin (k + 1))) := by
      funext j
      rw [Fin.val_succ]
      congr 1
      omega
    rw [xorFrom, ih, e]
    simp only [parity, Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero, add_zero]
    cases a i <;> simp [Nat.even_add_one, add_comm 1, -Nat.not_even_iff_odd]

/-- The chain of constraints for `a u ⊕ a i ⊕ ⋯ ⊕ a (i + m + 1) = b`. Each of the `m` auxiliary
variables from index `y` on carries the sum of the bits read so far. -/
private def chain : ℕ → ℕ → ℕ → Bool → ℕ → CNF
  | u, i, _, b, 0 => xorClauses u i (i + 1) b
  | u, i, y, b, m + 1 => xorClauses u i y false ++ chain y (i + 1) (y + 1) b m

private theorem length_chain (b : Bool) (m : ℕ) :
    ∀ u i y, (chain u i y b m).length = 4 * (m + 1) := by
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro u i y
    rw [chain, List.length_append, ih]
    simp only [xorClauses, List.length_cons, List.length_nil]
    omega

/-- Every clause of the chain has three literals, on variables below `N`. -/
private theorem mem_chain (b : Bool) (N m : ℕ) :
    ∀ u i y, u < N → i + (m + 2) ≤ N → y + m ≤ N →
      ∀ C ∈ chain u i y b m, C.length = 3 ∧ ∀ l ∈ C, l.var < N := by
  have hxor (u v w : ℕ) (c : Bool) (hu : u < N) (hv : v < N) (hw : w < N) :
      ∀ C ∈ xorClauses u v w c, C.length = 3 ∧ ∀ l ∈ C, l.var < N := by
    simp [xorClauses, hu, hv, hw]
  induction m with
  | zero => exact fun u i y hu hi _ => hxor _ _ _ _ hu (by omega) (by omega)
  | succ m ih =>
    intro u i y hu hi hy C hC
    rw [chain, List.mem_append] at hC
    rcases hC with hC | hC
    · exact hxor _ _ _ _ hu (by omega) (by omega) C hC
    · exact ih _ _ _ (by omega) (by omega) (by omega) C hC

private theorem xor_of_chain (a : Assignment) (b : Bool) (m : ℕ) :
    ∀ u i y, evalCNF a (chain u i y b m) = true → (a u ^^ xorFrom a i (m + 2)) = b := by
  induction m with
  | zero =>
    intro u i y h
    simpa [xorFrom] using (evalCNF_xorClauses a _ _ _ _).1 h
  | succ m ih =>
    intro u i y h
    rw [chain, evalCNF_append, Bool.and_eq_true, evalCNF_xorClauses] at h
    have h₂ := ih _ _ _ h.2
    have h₁ : a y = (a u ^^ a i) := by
      have := h.1
      revert this
      cases a u <;> cases a i <;> cases a y <;> decide
    rw [← h₂, h₁, xorFrom, Bool.xor_assoc]

private theorem exists_chain_assignment (b : Bool) (m : ℕ) :
    ∀ (a : Assignment) (u i y : ℕ), u < y → i + (m + 2) ≤ y →
      (a u ^^ xorFrom a i (m + 2)) = b →
      ∃ a' : Assignment, (∀ v < y, a' v = a v) ∧ evalCNF a' (chain u i y b m) = true := by
  induction m with
  | zero =>
    intro a u i y _ _ h
    exact ⟨a, fun _ _ => rfl, (evalCNF_xorClauses a _ _ _ _).2 (by simpa [xorFrom] using h)⟩
  | succ m ih =>
    intro a u i y hu hi h
    let a₁ : Assignment := Function.update a y (a u ^^ a i)
    have ha₁ (v : ℕ) (hv : v < y) : a₁ v = a v := Function.update_of_ne hv.ne _ _
    have hy : a₁ y = (a u ^^ a i) := Function.update_self _ _ _
    obtain ⟨a', ha', hsat⟩ := ih a₁ y (i + 1) (y + 1) (by omega) (by omega) (by
      rw [hy, xorFrom_congr ha₁ _ _ (by omega), Bool.xor_assoc]
      exact h)
    refine ⟨a', fun v hv => (ha' v (by omega)).trans (ha₁ v hv), ?_⟩
    rw [chain, evalCNF_append, hsat, Bool.and_true, evalCNF_xorClauses, ha' u (by omega),
      ha' i (by omega), ha' y (by omega), ha₁ u hu, ha₁ i (by omega), hy, Bool.xor_self]

/-- For `n ≥ 3` the parity of `n` bits and its negation have encodings with exactly `4 (n - 2)`
clauses, each with three literals, in which only the variables `0, …, 2 n - 4` occur: the `n` inputs
and at most `n - 3` auxiliary variables. -/
theorem exists_encodes_length_eq {n : ℕ} (hn : 3 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : f = parity n ∨ f = fun x => !parity n x) :
    ∃ F : CNF, Encodes F f ∧ F.length = 4 * (n - 2) ∧
      ∀ C ∈ F, C.length = 3 ∧ ∀ l ∈ C, l.var < 2 * n - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, f x = true ↔ (!parity (m + 3) x) = b := by
    rcases hf with rfl | rfl
    · exact ⟨false, fun x => by simp⟩
    · exact ⟨true, fun x => Iff.rfl⟩
  have hxor (a : Assignment) (x : Fin (m + 3) → Bool) (ha : ∀ i : Fin (m + 3), a i = x i) :
      (a 0 ^^ xorFrom a 1 (m + 2)) = !parity (m + 3) x := by
    have h := xorFrom_eq_parity a (m + 3) 0
    simp only [zero_add, ha] at h
    exact h
  have hlen := length_chain b m 0 1 (m + 3)
  refine ⟨chain 0 1 (m + 3) b m, fun x => ?_, by omega,
    mem_chain b _ m _ _ _ (by omega) (by omega) (by omega)⟩
  rw [hb]
  constructor
  · intro h
    let a : Assignment := fun v => if h : v < m + 3 then x ⟨v, h⟩ else false
    have ha (i : Fin (m + 3)) : a i = x i := by simp [a]
    obtain ⟨a', ha', hsat⟩ := exists_chain_assignment b m a 0 1 (m + 3) (by omega) (by omega)
      ((hxor a x ha).trans h)
    exact ⟨a', fun i => (ha' i i.2).trans (ha i), hsat⟩
  · rintro ⟨a, ha, hsat⟩
    exact (hxor a x ha).symm.trans (xor_of_chain a b m _ _ _ hsat)

/-- Let `n ≥ 1`. Every encoding of the parity of `n` bits has at least `2 ^ (n - 1)` clauses if and
only if `n ≤ 4`. The same holds for the negation. -/
theorem two_pow_le_length_iff {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : f = parity n ∨ f = fun x => !parity n x) :
    (∀ F : CNF, Encodes F f → 2 ^ (n - 1) ≤ F.length) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨F, hF, hlen, -⟩ := exists_encodes_length_eq (by omega) hf
    have hle := h F hF
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [hlen, show k + 5 - 1 = k + 4 by rfl, pow_add] at hle
    omega
  · intro h F hF
    have hb := mul_two_pow_le_length_mul_max hf hF
    interval_cases n <;> norm_num at hb ⊢ <;> omega

end D5.S0.Computability.CNFEncodings.ParityClauseCount
