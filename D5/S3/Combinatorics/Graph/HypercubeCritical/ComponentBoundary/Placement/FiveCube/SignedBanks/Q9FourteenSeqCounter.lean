import Mathlib.Tactic.Sat.FromLRAT

set_option autoImplicit false

namespace FourteenSeqCounter
open Sat

def index : Literal → Nat
  | .pos i | .neg i => i

@[simp] theorem index_negate (l : Literal) : index l.negate = index l := by
  cases l <;> rfl

open Classical in
noncomputable def count (v : Valuation) (xs : List Literal) : Nat :=
  xs.countP (fun l => decide (¬v.neg l))

/-- Zero-based offset of the cell for threshold `j+1` after `j+d+1` inputs.
PySAT interleaves the first two diagonals, then lists each remaining diagonal. -/
def offset (k d j : Nat) : Nat :=
  if d < 2 then 2 * j + d else d * k + j

def auxSize (n k : Nat) : Nat :=
  if k = 0 ∨ n ≤ k + 1 then 0 else (n - k) * k

def input (xs : List Literal) (i : Nat) : Literal :=
  xs[i]?.getD (.pos 0)

/-- The rectangular Sinz encoding in PySAT seqcounter clause and literal order.
`base` is the first free zero-based index, numerically equal to PySAT's DIMACS top ID. -/
def upper (base : Nat) (xs : List Literal) (k : Nat) : Fmla :=
  if xs.length ≤ k then []
  else if k = 0 then xs.map (fun l => [l.negate])
  else if xs.length = k + 1 then [xs.map Literal.negate]
  else
    let cell d j := base + offset k d j
    (List.range (xs.length - k)).flatMap fun d =>
      [ (input xs d).negate, .pos (cell d 0) ] ::
        (List.range k).flatMap fun j =>
          (if d + 1 < xs.length - k then
            [[.neg (cell d j), .pos (cell (d + 1) j)]] else []) ++
          [if j + 1 < k then
            [(input xs (j + d + 1)).negate, .neg (cell d j), .pos (cell d (j + 1))]
          else [(input xs (j + d + 1)).negate, .neg (cell d j)]]

private theorem negate_neg {v : Valuation} (l : Literal) :
    v.neg l.negate ↔ ¬v.neg l := by
  classical
  cases l <;> simp [Literal.negate, Valuation.neg]

private theorem count_negate (v : Valuation) (xs : List Literal) :
    count v (xs.map Literal.negate) + count v xs = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons l xs ih =>
    by_cases h : v.neg l
    · have hn : ¬v.neg l.negate := fun hh => (negate_neg l).mp hh h
      simp [count, h, hn] at ih ⊢
      omega
    · have hn : v.neg l.negate := (negate_neg l).mpr h
      simp [count, h, hn] at ih ⊢
      omega

private theorem count_le (v : Valuation) (xs : List Literal) :
    count v xs ≤ xs.length :=
  List.countP_le_length

private theorem prefix_le (v : Valuation) (xs : List Literal) (i : Nat) :
    count v (xs.take i) ≤ count v xs :=
  (List.take_prefix i xs).countP_le

open Classical in
private theorem prefix_step {v : Valuation} {xs : List Literal} {i : Nat}
    (hi : i < xs.length) :
    count v (xs.take (i + 1)) =
      count v (xs.take i) + if v.neg (input xs i) then 0 else 1 := by
  classical
  rw [List.take_succ_eq_append_getElem hi]
  have he : input xs i = xs[i] := by simp [input, List.getElem?_eq_getElem hi]
  rw [he]
  simp only [count, List.countP_append]
  congr 1
  by_cases h : v.neg xs[i] <;> simp [h]

private theorem count_all {v : Valuation} {xs : List Literal}
    (h : ∀ l ∈ xs, v.neg l.negate) : count v xs = xs.length := by
  classical
  apply List.countP_eq_length.mpr
  intro l hl
  exact decide_eq_true ((negate_neg l).mp (h l hl))

private theorem satisfies_guard {v : Valuation} {guards : List Literal} {c : Clause}
    (h : (∀ l ∈ guards, v.neg l) → v.satisfies c) :
    v.satisfies (List.append guards c) := by
  induction guards with
  | nil => exact h (by simp)
  | cons l ls ih =>
    intro hl
    apply ih
    intro hs
    exact h (by simpa [hl] using hs)

private theorem upper_satisfies {v : Valuation} {base : Nat} {xs : List Literal} {k : Nat}
    (bound : count v xs ≤ k)
    (cells : 0 < k → k + 1 < xs.length → ∀ d < xs.length - k, ∀ j < k,
      v (base + offset k d j) ↔ j + 1 ≤ count v (xs.take (j + d + 1))) :
    v.satisfies_fmla (upper base xs k) := by
  classical
  unfold upper
  split
  · exact ⟨by simp⟩
  rename_i hk
  split
  · rename_i hz
    constructor
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    intro hn
    change False
    have zero : count v xs = 0 := by omega
    exact List.countP_eq_zero.mp zero l hl (decide_eq_true ((negate_neg l).mp hn))
  rename_i hz
  split
  · rename_i hn
    constructor
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    rw [← List.append_nil (xs.map Literal.negate)]
    apply satisfies_guard
    intro h
    have := count_all (v := v) (xs := xs) (by simpa using h)
    change False
    omega
  have cell := cells (by omega) (by omega)
  constructor
  intro c hc
  obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp hc
  have hd := List.mem_range.mp hd
  rcases List.mem_cons.mp hc with rfl | hc
  · intro hx hs
    have hd' : d < xs.length := by omega
    have hstep := prefix_step (v := v) (xs := xs) hd'
    rw [ite_eq_right ((negate_neg _).mp hx)] at hstep
    exact hs ((cell d hd 0 (by omega)).mpr (by simp only [Nat.zero_add]; omega))
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  have hj := List.mem_range.mp hj
  have hi : j + d + 1 < xs.length := by omega
  have hs := prefix_step (v := v) (xs := xs) hi
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · rename_i hnext
      obtain rfl := List.mem_singleton.mp hc
      intro hcur hnot
      have hc := (cell d hd j hj).mp hcur
      apply hnot ((cell (d + 1) hnext j hj).mpr ?_)
      rw [show j + (d + 1) + 1 = (j + d + 1) + 1 by omega, hs]
      omega
    · exact False.elim (List.not_mem_nil hc)
  · replace hc := List.mem_singleton.mp hc
    split at hc
    · rename_i hnext
      subst c
      intro hx hcur hnot
      rw [ite_eq_right ((negate_neg _).mp hx)] at hs
      have hc := (cell d hd j hj).mp hcur
      apply hnot ((cell d hd (j + 1) hnext).mpr ?_)
      rw [show j + 1 + d + 1 = (j + d + 1) + 1 by omega, hs]
      omega
    · rename_i hnext
      subst c
      intro hx hcur
      change False
      rw [ite_eq_right ((negate_neg _).mp hx)] at hs
      have hc := (cell d hd j hj).mp hcur
      have := prefix_le v xs (j + d + 1 + 1)
      omega

private def decode (k id : Nat) : Nat × Nat :=
  if id < 2 * k then (id % 2, id / 2) else (id / k, id % k)

private theorem decode_offset {k d j : Nat} (hj : j < k) :
    decode k (offset k d j) = (d, j) := by
  unfold decode offset
  split
  · rename_i hd
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  · rename_i hd
    have hdk : 2 * k ≤ d * k := Nat.mul_le_mul_right k (by omega)
    rw [ite_eq_right (by omega)]
    simp [Nat.mul_comm d k, Nat.mul_add_div (by omega : 0 < k),
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

private theorem offset_lt {w k d j : Nat} (hw : 2 ≤ w) (hd : d < w) (hj : j < k) :
    offset k d j < w * k := by
  unfold offset
  split
  · have h := Nat.mul_le_mul_right k hw
    omega
  · have h := Nat.mul_le_mul_right k (show d + 1 ≤ w by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

private def assign (v original : Valuation) (base : Nat) (xs : List Literal) (k : Nat) :
    Valuation :=
  fun i =>
    if base ≤ i ∧ i < base + auxSize xs.length k then
      let (d, j) := decode k (i - base)
      j + 1 ≤ count original (xs.take (j + d + 1))
    else v i

private theorem assign_outside {v original : Valuation} {base : Nat} {xs : List Literal}
    {k i : Nat} (h : i < base ∨ base + auxSize xs.length k ≤ i) :
    assign v original base xs k i = v i := by
  unfold assign
  rw [ite_eq_right (by omega)]

private theorem assign_cell {v original : Valuation} {base : Nat} {xs : List Literal}
    {k d j : Nat} (hk : 0 < k) (hn : k + 1 < xs.length)
    (hd : d < xs.length - k) (hj : j < k) :
    assign v original base xs k (base + offset k d j) ↔
      j + 1 ≤ count original (xs.take (j + d + 1)) := by
  have hb := offset_lt (show 2 ≤ xs.length - k by omega) hd hj
  have size : auxSize xs.length k = (xs.length - k) * k := by
    simp [auxSize, show k ≠ 0 by omega, show ¬xs.length ≤ k + 1 by omega]
  unfold assign
  rw [ite_eq_left (by rw [size]; omega), Nat.add_sub_cancel_left, decode_offset hj]

private theorem neg_congr {v w : Valuation} {l : Literal} (h : v (index l) = w (index l)) :
    v.neg l = w.neg l := by
  cases l <;> simp_all [Valuation.neg, index]

private theorem count_congr {v w : Valuation} {xs : List Literal}
    (h : ∀ l ∈ xs, v (index l) = w (index l)) : count v xs = count w xs := by
  apply List.countP_congr
  intro l hl
  rw [neg_congr (h l hl)]

/-- A row with both bounds. Use `lo = 0` for AtMost, `hi = xs.length` for AtLeast,
and `lo = hi` for Equals. Guards are prepended as DIMACS literals. -/
def row (base : Nat) (xs : List Literal) (lo hi : Nat) (guards : List Literal := []) :
    Fmla :=
  let k := xs.length - lo
  let mid := base + auxSize xs.length k
  let lower : Fmla := if xs.length < lo then [[]] else upper base (xs.map Literal.negate) k
  (lower ++ upper mid xs hi).map (List.append guards)

/-- First free index after the row. Feed this into the next row in the replay. -/
def next (base n lo hi : Nat) : Nat :=
  base + auxSize n (n - lo) + auxSize n hi

/-- Set each of the row's counter cells to its indicated prefix threshold predicate. -/
def extend (v : Valuation) (base : Nat) (xs : List Literal) (lo hi : Nat) : Valuation :=
  let k := xs.length - lo
  let mid := base + auxSize xs.length k
  let lower := assign v v base (xs.map Literal.negate) k
  assign lower v mid xs hi

theorem extend_outside {v : Valuation} {base i : Nat} {xs : List Literal} {lo hi : Nat}
    (h : i < base ∨ next base xs.length lo hi ≤ i) :
    extend v base xs lo hi i = v i := by
  unfold extend
  unfold next at h
  rw [assign_outside (by omega), assign_outside (by rw [List.length_map]; omega)]

/-- A single extension satisfies the guarded CNF and preserves the entire existing
variable allocation. For guarded cubicity, the count bound is needed only when
the vertex is occupied. -/
theorem satisfyingExtension (v : Valuation) (base : Nat) (xs : List Literal) (lo hi : Nat)
    (guards : List Literal)
    (inputs : ∀ l ∈ xs, index l < base)
    (guardInputs : ∀ l ∈ guards, index l < base)
    (bound : (∀ l ∈ guards, v.neg l) → lo ≤ count v xs ∧ count v xs ≤ hi) :
    (extend v base xs lo hi).satisfies_fmla (row base xs lo hi guards) := by
  let w := extend v base xs lo hi
  let ys := xs.map Literal.negate
  let k := xs.length - lo
  let mid := base + auxSize xs.length k
  have agree : ∀ i < base, w i = v i := fun _ h => extend_outside (Or.inl h)
  have hc : ∀ zs, (∀ l ∈ zs, index l < base) → count w zs = count v zs :=
    fun zs h => count_congr (fun l hl => agree _ (h l hl))
  have yin : ∀ l ∈ ys, index l < base := by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (show l ∈ xs.map Literal.negate from hl)
    simpa using inputs a ha
  have hy : ys.length = xs.length := List.length_map _
  constructor
  intro c hmem
  change c ∈ ((if xs.length < lo then ([[]] : Fmla) else upper base ys k) ++
    upper mid xs hi).map (List.append guards) at hmem
  obtain ⟨body, hbody, heq⟩ := List.mem_map.mp hmem
  rw [← heq]
  apply satisfies_guard
  intro hg
  obtain ⟨hlo, hhi⟩ := bound fun l hl => by
    rw [← neg_congr (agree _ (guardInputs l hl))]
    exact hg l hl
  have hn : ¬xs.length < lo := by
    have := count_le v xs
    omega
  rw [ite_eq_right hn] at hbody
  rcases List.mem_append.mp hbody with hbody | hbody
  · refine (upper_satisfies (v := w) ?_ ?_).1 body hbody
    · rw [hc ys yin]
      have hsum : count v ys + count v xs = xs.length := count_negate v xs
      dsimp [k]
      omega
    · intro hk hlen d hd j hj
      have hoff := offset_lt (show 2 ≤ ys.length - k by omega) hd hj
      have hs : auxSize xs.length k = (xs.length - k) * k := by
        simp [auxSize, show k ≠ 0 by omega, show ¬xs.length ≤ k + 1 by omega]
      have hmid : base + offset k d j < mid := by
        dsimp [mid]
        rw [hs, ← hy]
        omega
      change assign (assign v v base ys k) v mid xs hi (base + offset k d j) ↔ _
      rw [assign_outside (Or.inl hmid), assign_cell hk hlen hd hj,
        hc (ys.take _) (fun l hl => yin l (List.mem_of_mem_take hl))]
  · refine (upper_satisfies (v := w) ?_ ?_).1 body hbody
    · rwa [hc xs inputs]
    · intro hk hlen d hd j hj
      change assign (assign v v base ys k) v mid xs hi (mid + offset hi d j) ↔ _
      rw [assign_cell hk hlen hd hj,
        hc (xs.take _) (fun l hl => inputs l (List.mem_of_mem_take hl))]

#print axioms satisfyingExtension
#print axioms extend_outside

end FourteenSeqCounter
