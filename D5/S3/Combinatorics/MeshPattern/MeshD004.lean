/- GID: D5/S3/Combinatorics/MeshPattern/MeshD004
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/MeshD004
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A size-preserving involution exchanges two mesh statistics on 132-avoiding permutations. -/

import Init

namespace D5.Combinatorics.MeshPattern.MeshD004

private inductive Tree where
  | empty
  | node (left right : Tree)
  deriving DecidableEq

open Tree

private def size : Tree → Nat
  | .empty => 0
  | .node l r => size l + size r + 1

private def nonemptyWeight : Tree → Nat
  | .empty => 0
  | .node _ _ => 1

private def emptyWeight : Tree → Nat
  | .empty => 1
  | .node _ _ => 0

private def mirror : Tree → Tree
  | .empty => .empty
  | .node l r => .node (mirror r) (mirror l)

/-- Reflect each left subtree along the right spine. -/
private def flip : Tree → Tree
  | .empty => .empty
  | .node l r => .node (mirror l) (flip r)

private theorem mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | empty => rfl
  | node l r il ir => simp [mirror, il, ir]

private theorem flip_flip (t : Tree) : flip (flip t) = t := by
  induction t with
  | empty => rfl
  | node l r _ ir => simp [flip, mirror_mirror, ir]

private theorem size_mirror (t : Tree) : size (mirror t) = size t := by
  induction t with
  | empty => rfl
  | node l r il ir => simp [mirror, size, il, ir, Nat.add_comm]

private theorem size_flip (t : Tree) : size (flip t) = size t := by
  induction t with
  | empty => rfl
  | node l r _ ir => simp [flip, size, size_mirror, ir]

private def parseA3 : Tree → Nat
  | .empty => 0
  | .node l r => parseA3 l + parseA3 r + nonemptyWeight l

private def parseS : Tree → Nat
  | .empty => 0
  | .node l r => parseS r + emptyWeight l

private def parseA17 : Tree → Nat
  | .empty => 0
  | .node l r => parseA17 l + parseA17 r + parseS l

private theorem mirror_auxiliary (t : Tree) :
    parseA17 (mirror t) + parseS (mirror t) = parseA3 t + nonemptyWeight t := by
  induction t with
  | empty => rfl
  | node l r il ir =>
    simp only [mirror, parseA17, parseS, parseA3, nonemptyWeight] at *
    have h : nonemptyWeight r + emptyWeight (mirror r) = 1 := by
      cases r <;> rfl
    change nonemptyWeight r + emptyWeight (mirror r) = 1 at h
    simp only [nonemptyWeight] at h
    omega

private theorem flip_count (t : Tree) : parseA17 (flip t) = parseA3 t := by
  induction t with
  | empty => rfl
  | node l r _ ir =>
    simp only [flip, parseA17, parseA3, ir]
    have h := mirror_auxiliary l
    omega

/-- Rank the inorder nodes using the maximum at each root. Labels start above the offset. -/
private def encode : Tree → Nat → List Nat
  | .empty, _ => []
  | .node l r, offset =>
    encode l (offset + size r) ++ (offset + size (.node l r)) :: encode r offset

private theorem mem_encode_bounds (t : Tree) (offset x : Nat) (hx : x ∈ encode t offset) :
    offset < x ∧ x ≤ offset + size t := by
  induction t generalizing offset with
  | empty => simp [encode] at hx
  | node l r il ir =>
    simp only [encode, List.mem_append, List.mem_cons] at hx
    rcases hx with hl | he | hr
    · have h := il (offset + size r) hl
      simp only [size]
      omega
    · simp only [size] at he ⊢
      omega
    · have h := ir offset hr
      simp only [size]
      omega

private def clearBelow (x : Nat) (xs : List Nat) : Bool :=
  xs.all (fun y => y ≤ x)

private def clearBefore (x : Nat) (xs : List Nat) : Bool :=
  xs.all (fun y => x ≤ y)

private def visible (x : Nat) (middle : List Nat) : List Nat → Nat
  | [] => 0
  | y :: ys =>
    (if (x < y) && middle.all (fun z => (z ≤ x) || (y ≤ z)) then 1 else 0) +
      visible x (y :: middle) ys

private def row3 (before : List Nat) (x : Nat) (after : List Nat) : Nat :=
  after.countP (fun y => x < y && clearBefore y before)

private def row17 (before : List Nat) (x : Nat) (after : List Nat) : Nat :=
  if clearBefore x before then visible x [] after else 0

private def rowS (before : List Nat) (x : Nat) (after : List Nat) : Nat :=
  if clearBefore x before && clearBelow x after then 1 else 0

private def rows (row : List Nat → Nat → List Nat → Nat) (before : List Nat) :
    List Nat → Nat
  | [] => 0
  | x :: xs => row before x xs + rows row (x :: before) xs

/-- Count increasing pairs with cells (0,0) and (0,1) shaded. -/
def a3 (word : List Nat) : Nat := rows row3 [] word

/-- Count increasing pairs with cells (0,0) and (1,1) shaded. -/
def a17 (word : List Nat) : Nat := rows row17 [] word

private def separators (word : List Nat) : Nat := rows rowS [] word

private def Above (left right : List Nat) : Prop :=
  ∀ x ∈ left, ∀ y ∈ right, y < x

private theorem above_cons {x : Nat} {xs ys : List Nat} (h : Above (x :: xs) ys) :
    (∀ y ∈ ys, y < x) ∧ Above xs ys := by
  exact ⟨h x (by simp), fun z hz => h z (by simp [hz])⟩

private theorem above_prepend {x : Nat} {xs ys : List Nat} (hx : ∀ y ∈ ys, y < x)
    (h : Above xs ys) : Above (x :: xs) ys := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hx
  · exact h z hz

private theorem clearBefore_high {x : Nat} {xs : List Nat}
    (h : ∀ y ∈ xs, x ≤ y) : clearBefore x xs = true := by
  simpa [clearBefore, List.all_eq_true] using h

private theorem clearBefore_append (x : Nat) (left right : List Nat) :
    clearBefore x (left ++ right) = (clearBefore x left && clearBefore x right) :=
  List.all_append

private theorem clearBelow_low {x : Nat} {xs : List Nat}
    (h : ∀ y ∈ xs, y ≤ x) : clearBelow x xs = true := by
  simpa [clearBelow, List.all_eq_true] using h

private theorem rows_ignore_prefix (row : List Nat → Nat → List Nat → Nat)
    (earlier tail : List Nat)
    (hrow : ∀ pre x xs, x ∈ tail → (∀ y ∈ xs, y ∈ tail) →
      row (pre ++ earlier) x xs = row pre x xs) :
    rows row earlier tail = rows row [] tail := by
  suffices ∀ xs : List Nat, (∀ x ∈ xs, x ∈ tail) → ∀ pre,
      rows row (pre ++ earlier) xs = rows row pre xs by
    simpa using this tail (fun _ hx => hx) []
  intro xs hxs
  induction xs with
  | nil => intro pre; rfl
  | cons x xs ih =>
    intro pre
    have hx := hxs x (by simp)
    have hy : ∀ y ∈ xs, y ∈ tail := fun y hy => hxs y (by simp [hy])
    simpa only [rows, List.cons_append, hrow pre x xs hx hy] using
      congrArg (row pre x xs + ·) (ih hy (x :: pre))

private theorem a3_ignore (earlier right : List Nat) (h : Above earlier right) :
    rows row3 earlier right = a3 right := by
  apply rows_ignore_prefix row3 earlier right
  intro pre x xs _ hs
  unfold row3
  apply List.countP_congr
  intro y hy
  have hp := clearBefore_high (x := y) (fun z hz => Nat.le_of_lt (h z hz y (hs y hy)))
  rw [clearBefore_append, hp, Bool.and_true]

private theorem a17_ignore (earlier right : List Nat) (h : Above earlier right) :
    rows row17 earlier right = a17 right := by
  apply rows_ignore_prefix row17 earlier right
  intro pre x xs hx _
  have hp := clearBefore_high (x := x) (fun z hz => Nat.le_of_lt (h z hz x hx))
  simp only [row17, clearBefore_append, hp, Bool.and_true]

private theorem separators_ignore (earlier right : List Nat) (h : Above earlier right) :
    rows rowS earlier right = separators right := by
  apply rows_ignore_prefix rowS earlier right
  intro pre x xs hx _
  have hp := clearBefore_high (x := x) (fun z hz => Nat.le_of_lt (h z hz x hx))
  simp only [rowS, clearBefore_append, hp, Bool.and_true]

private theorem visible_zero (x : Nat) (middle right : List Nat)
    (h : ∀ y ∈ right, y ≤ x) : visible x middle right = 0 := by
  induction right generalizing middle with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    simp [visible, Nat.not_lt.mpr hy, ih (y :: middle) (fun z hz => h z (by simp [hz]))]

private theorem visible_split (x m : Nat) (middle left right : List Nat)
    (hxm : x < m) (hmid : ∀ y ∈ middle, y < m) (hl : ∀ y ∈ left, y < m)
    (hr : ∀ y ∈ right, y ≤ x) :
    visible x middle (left ++ m :: right) =
      visible x middle left + (if clearBelow x middle && clearBelow x left then 1 else 0) := by
  induction left generalizing middle with
  | nil =>
    have heq : middle.all (fun z => (z ≤ x) || (m ≤ z)) = clearBelow x middle := by
      induction middle with
      | nil => rfl
      | cons z zs ih =>
        have hz := hmid z (by simp)
        have hzs : ∀ v ∈ zs, v < m := fun v hv => hmid v (by simp [hv])
        have htail := ih hzs
        unfold clearBelow at htail ⊢
        simp only [List.all_cons, Nat.not_le.mpr hz, decide_false, Bool.or_false, htail]
    simp [visible, hxm, heq, clearBelow, visible_zero x (m :: middle) right hr]
  | cons y ys ih =>
    have hy := hl y (by simp)
    rw [List.cons_append, visible, visible, ih (y :: middle)]
    · simp only [clearBelow, List.all_cons]
      simp only [Bool.and_assoc, Bool.and_left_comm, Nat.add_assoc]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hmid z hz
    · exact fun z hz => hl z (by simp [hz])

private theorem row3_split (pre : List Nat) (x m : Nat) (left right : List Nat)
    (hxm : x < m) (hp : ∀ z ∈ pre, z < m) (hr : ∀ z ∈ right, z ≤ x) :
    row3 pre x (left ++ m :: right) =
      row3 pre x left + (if pre.isEmpty then 1 else 0) := by
  have hz : right.countP (fun y => x < y && clearBefore y pre) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy
    simp [Nat.not_lt.mpr (hr y hy)]
  have hpre : clearBefore m pre = pre.isEmpty := by
    cases pre with
    | nil => rfl
    | cons z zs => simp [clearBefore, Nat.not_le.mpr (hp z (by simp))]
  simp [row3, List.countP_append, List.countP_cons, hxm, hz, hpre]

private def firstRow (pre : List Nat) (_ : Nat) (_ : List Nat) : Nat :=
  if pre.isEmpty then 1 else 0

private theorem firstRow_nonempty_prefix (x : Nat) (pre left : List Nat) :
    rows firstRow (x :: pre) left = 0 := by
  induction left generalizing x pre with
  | nil => rfl
  | cons y ys ih => simp [rows, firstRow, ih]

private theorem firstRow_empty_prefix (left : List Nat) :
    rows firstRow [] left = (if left.isEmpty then 0 else 1) := by
  cases left with
  | nil => rfl
  | cons x xs => simp [rows, firstRow, firstRow_nonempty_prefix]

private theorem rows3_split (pre left right : List Nat) (m : Nat)
    (hp : ∀ x ∈ pre, x < m) (hl : ∀ x ∈ left, x < m)
    (hpr : Above pre right) (hlr : Above left right)
    (hr : ∀ x ∈ right, x < m) :
    rows row3 pre (left ++ m :: right) =
      rows row3 pre left + rows firstRow pre left + a3 right := by
  induction left generalizing pre with
  | nil =>
    have hz : row3 pre m right = 0 := by
      unfold row3
      rw [List.countP_eq_zero]
      intro x hx
      simp [Nat.not_lt.mpr (Nat.le_of_lt (hr x hx))]
    simp only [List.nil_append, rows, hz, Nat.zero_add]
    exact a3_ignore (m :: pre) right (above_prepend hr hpr)
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := above_cons hlr
    have hxm := hl x (by simp)
    have hpre : ∀ z ∈ x :: pre, z < m := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxm
      · exact hp z hz
    have hleft : ∀ z ∈ xs, z < m := fun z hz => hl z (by simp [hz])
    simp only [List.cons_append, rows, row3_split pre x m xs right hxm hp
      (fun z hz => Nat.le_of_lt (hx z hz)), firstRow,
      ih (x :: pre) hpre hleft (above_prepend hx hpr) hxs]
    omega

private theorem rows17_split (pre left right : List Nat) (m : Nat)
    (hl : ∀ x ∈ left, x < m) (hpr : Above pre right) (hlr : Above left right)
    (hr : ∀ x ∈ right, x < m) :
    rows row17 pre (left ++ m :: right) =
      rows row17 pre left + rows rowS pre left + a17 right := by
  induction left generalizing pre with
  | nil =>
    simp only [List.nil_append, rows]
    have hz : row17 pre m right = 0 := by
      simp [row17, visible_zero m [] right (fun z hz => Nat.le_of_lt (hr z hz))]
    rw [hz, Nat.zero_add, Nat.zero_add]
    exact a17_ignore (m :: pre) right (above_prepend hr hpr)
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := above_cons hlr
    have hxm := hl x (by simp)
    have hleft : ∀ z ∈ xs, z < m := fun z hz => hl z (by simp [hz])
    have hrow : row17 pre x (xs ++ m :: right) = row17 pre x xs + rowS pre x xs := by
      unfold row17 rowS
      rw [visible_split x m [] xs right hxm (by simp) hleft
        (fun z hz => Nat.le_of_lt (hx z hz))]
      cases h : clearBefore x pre <;> simp [clearBelow]
    simp only [List.cons_append, rows, hrow,
      ih (x :: pre) hleft (above_prepend hx hpr) hxs]
    omega

private theorem rowsS_split (pre left right : List Nat) (m : Nat)
    (hp : ∀ x ∈ pre, x < m) (hl : ∀ x ∈ left, x < m)
    (hpr : Above pre right) (hlr : Above left right)
    (hr : ∀ x ∈ right, x < m) :
    rows rowS pre (left ++ m :: right) =
      separators right + (if (left ++ pre).isEmpty then 1 else 0) := by
  induction left generalizing pre with
  | nil =>
    have hroot : rowS pre m right = (if pre.isEmpty then 1 else 0) := by
      unfold rowS
      rw [clearBelow_low (fun z hz => Nat.le_of_lt (hr z hz))]
      cases pre with
      | nil => rfl
      | cons z zs => simp [clearBefore, Nat.not_le.mpr (hp z (by simp))]
    simp only [List.nil_append, rows, hroot,
      separators_ignore (m :: pre) right (above_prepend hr hpr)]
    exact Nat.add_comm _ _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := above_cons hlr
    have hxm := hl x (by simp)
    have hpre : ∀ z ∈ x :: pre, z < m := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxm
      · exact hp z hz
    have hz : rowS pre x (xs ++ m :: right) = 0 := by
      simp [rowS, clearBelow, List.all_append, Nat.not_le.mpr hxm]
    simp only [List.cons_append, rows, hz, Nat.zero_add]
    rw [ih (x :: pre) hpre (fun z hz => hl z (by simp [hz])) (above_prepend hx hpr) hxs]
    cases xs <;> simp

private theorem encode_ne_empty (t : Tree) (offset : Nat) :
    (encode t offset).isEmpty = (match t with | .empty => true | .node _ _ => false) := by
  cases t with
  | empty => rfl
  | node l r => rw [encode]; cases encode l (offset + size r) <;> rfl

private theorem encode_split_bounds (l r : Tree) (offset : Nat) :
    let left := encode l (offset + size r)
    let right := encode r offset
    let m := offset + size (.node l r)
    (∀ x ∈ left, x < m) ∧ (∀ x ∈ right, x < m) ∧ Above left right := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h := (mem_encode_bounds l (offset + size r) x hx).2
    simp only [size]
    omega
  · intro x hx
    have h := (mem_encode_bounds r offset x hx).2
    simp only [size]
    omega
  · intro x hx y hy
    exact Nat.lt_of_le_of_lt (mem_encode_bounds r offset y hy).2
      (mem_encode_bounds l (offset + size r) x hx).1

private theorem encode_s (t : Tree) (offset : Nat) :
    separators (encode t offset) = parseS t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r _ ir =>
    obtain ⟨hl, hr, hlr⟩ := encode_split_bounds l r offset
    unfold separators
    rw [encode, rowsS_split [] _ _ _ (by simp) hl (by simp [Above]) hlr hr]
    simp only [List.append_nil, ir, parseS, encode_ne_empty]
    cases l <;> rfl

private theorem encode_a3 (t : Tree) (offset : Nat) :
    a3 (encode t offset) = parseA3 t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r il ir =>
    obtain ⟨hl, hr, hlr⟩ := encode_split_bounds l r offset
    unfold a3
    rw [encode, rows3_split [] _ _ _ (by simp) hl (by simp [Above]) hlr hr]
    change a3 _ + rows firstRow [] _ + a3 _ = _
    simp only [il, ir, parseA3, firstRow_empty_prefix, encode_ne_empty]
    cases l <;> simp [nonemptyWeight] <;> omega

private theorem encode_a17 (t : Tree) (offset : Nat) :
    a17 (encode t offset) = parseA17 t := by
  induction t generalizing offset with
  | empty => rfl
  | node l r il ir =>
    obtain ⟨hl, hr, hlr⟩ := encode_split_bounds l r offset
    unfold a17
    rw [encode, rows17_split [] _ _ _ hl (by simp [Above]) hlr hr]
    change a17 _ + separators _ + a17 _ = _
    simp only [il, ir, encode_s, parseA17]
    omega

/-- Above each entry, the larger entries to its right occur in increasing order. -/
private def Avoids132 : List Nat → Prop
  | [] => True
  | x :: xs => (xs.filter (fun y => x < y)).Pairwise (· ≤ ·) ∧ Avoids132 xs

private theorem avoids_append_left {left right : List Nat}
    (h : Avoids132 (left ++ right)) : Avoids132 left := by
  induction left with
  | nil => trivial
  | cons x xs ih =>
    change (List.filter (fun y => x < y) (xs ++ right)).Pairwise (· ≤ ·) ∧ _ at h
    rw [List.filter_append, List.pairwise_append] at h
    exact ⟨h.1.1, ih h.2⟩

private theorem avoids_append_right {left right : List Nat}
    (h : Avoids132 (left ++ right)) : Avoids132 right := by
  induction left with
  | nil => exact h
  | cons x xs ih => exact ih h.2

private theorem avoids_split_above {left right : List Nat} {m : Nat}
    (h : Avoids132 (left ++ m :: right))
    (hl : ∀ x ∈ left, x < m) (hr : ∀ x ∈ right, x < m)
    (hd : ∀ x ∈ left, x ∉ right) : Above left right := by
  induction left with
  | nil => simp [Above]
  | cons x xs ih =>
    have hxm := hl x (by simp)
    have hpair : (List.filter (fun y => x < y) (xs ++ m :: right)).Pairwise (· ≤ ·) := h.1
    rw [List.filter_append, List.pairwise_append] at hpair
    have hsorted := hpair.2.1
    simp only [List.filter_cons, hxm, decide_true, ite_true, List.pairwise_cons] at hsorted
    refine above_prepend ?_ (ih h.2 (fun z hz => hl z (by simp [hz]))
      (fun z hz => hd z (by simp [hz])))
    intro y hy
    by_cases hxy : y < x
    · exact hxy
    have hne : y ≠ x := by
      intro he
      subst y
      exact hd x (by simp) hy
    have hxy' : x < y := by omega
    have hy' : y ∈ List.filter (fun z => x < z) right := by simp [hy, hxy']
    exact False.elim (Nat.not_le_of_lt (hr y hy) (hsorted.1 y hy'))

private theorem filter_above_empty (x : Nat) (xs : List Nat)
    (h : ∀ y ∈ xs, y ≤ x) : List.filter (fun y => x < y) xs = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.filter_cons, Nat.not_lt.mpr (h y (by simp)), decide_false]
    exact ih (fun z hz => h z (by simp [hz]))

private theorem avoids_split {left right : List Nat} {m : Nat}
    (hla : Avoids132 left) (hra : Avoids132 right)
    (hl : ∀ x ∈ left, x < m) (hr : ∀ x ∈ right, x < m)
    (habove : Above left right) : Avoids132 (left ++ m :: right) := by
  induction left with
  | nil =>
    change (List.filter (fun y => m < y) right).Pairwise (· ≤ ·) ∧ Avoids132 right
    rw [filter_above_empty m right (fun x hx => Nat.le_of_lt (hr x hx))]
    exact ⟨List.Pairwise.nil, hra⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := above_cons habove
    change (List.filter (fun y => x < y) (xs ++ m :: right)).Pairwise (· ≤ ·) ∧ _
    refine ⟨?_, ih hla.2 (fun y hy => hl y (by simp [hy])) hxs⟩
    rw [List.filter_append, List.filter_cons, filter_above_empty x right
      (fun y hy => Nat.le_of_lt (hx y hy))]
    simp only [hl x (by simp), decide_true, ite_true, List.pairwise_append,
      List.pairwise_singleton, List.mem_cons, List.not_mem_nil, or_false, true_and, List.mem_filter]
    refine ⟨hla.1, ?_⟩
    intro y hy z hz
    subst z
    exact Nat.le_of_lt (hl y (by simp [hy.1]))

private theorem encode_avoids (t : Tree) (offset : Nat) : Avoids132 (encode t offset) := by
  induction t generalizing offset with
  | empty => trivial
  | node l r il ir =>
    obtain ⟨hl, hr, hlr⟩ := encode_split_bounds l r offset
    rw [encode]
    exact avoids_split (il _) (ir _) hl hr hlr

private theorem encode_nodup (t : Tree) (offset : Nat) : (encode t offset).Nodup := by
  induction t generalizing offset with
  | empty => exact List.nodup_nil
  | node l r il ir =>
    obtain ⟨hl, hr, hlr⟩ := encode_split_bounds l r offset
    rw [encode, List.nodup_append, List.nodup_cons]
    refine ⟨il _, ⟨?_, ir _⟩, ?_⟩
    · intro hm
      have := hr _ hm
      omega
    · intro x hx y hy he
      subst y
      rcases List.mem_cons.mp hy with he | hy
      · have := hl _ hx
        omega
      · have := hlr x hx x hy
        omega

private theorem encode_mem_iff (t : Tree) (offset x : Nat) :
    x ∈ encode t offset ↔ offset < x ∧ x ≤ offset + size t := by
  refine ⟨mem_encode_bounds t offset x, ?_⟩
  induction t generalizing offset with
  | empty => simp only [size, Nat.add_zero]; omega
  | node l r il ir =>
    intro hx
    rw [encode, List.mem_append, List.mem_cons]
    by_cases hright : x ≤ offset + size r
    · exact Or.inr (Or.inr (ir offset ⟨hx.1, hright⟩))
    · by_cases hm : x = offset + size (.node l r)
      · exact Or.inr (Or.inl hm)
      · refine Or.inl (il _ ⟨by omega, ?_⟩)
        simp only [size] at hx hm
        omega

private def HasRanks (offset n : Nat) (word : List Nat) : Prop :=
  word.Nodup ∧ (∀ x, x ∈ word ↔ offset < x ∧ x ≤ offset + n)

private theorem HasRanks.length {offset n : Nat} {word : List Nat}
    (h : HasRanks offset n word) : word.length = n := by
  have hp : word.Perm (List.range' (offset + 1) n) := by
    rw [List.perm_ext_iff_of_nodup h.1 List.nodup_range']
    intro x
    rw [h.2 x, List.mem_range'_1]
    omega
  simpa using hp.length_eq

private theorem encode_ranks (t : Tree) (offset : Nat) :
    HasRanks offset (size t) (encode t offset) :=
  ⟨encode_nodup t offset, encode_mem_iff t offset⟩

private theorem ranks_split {offset n : Nat} {left right : List Nat}
    (h : HasRanks offset (n + 1) (left ++ (offset + (n + 1)) :: right))
    (habove : Above left right) :
    ∃ b ≤ n, HasRanks offset b right ∧ HasRanks (offset + b) (n - b) left := by
  let m := offset + (n + 1)
  have hnd := h.1
  rw [List.nodup_append, List.nodup_cons] at hnd
  have hleft (x : Nat) (hx : x ∈ left) : offset < x ∧ x < m := by
    have hb := (h.2 x).1 (by simp [hx])
    have hne := hnd.2.2 x hx m (by simp [m])
    dsimp [m] at *
    omega
  have hright (x : Nat) (hx : x ∈ right) : offset < x ∧ x < m := by
    have hb := (h.2 x).1 (by simp [hx])
    have hne : x ≠ m := fun he => hnd.2.1.1 (by rwa [← show x = offset + (n + 1) from he])
    dsimp [m] at *
    omega
  let cut := right.max?.getD offset
  have hcut : offset ≤ cut ∧ cut < m := by
    cases hr : right.max? with
    | none => simp [cut, hr, m]
    | some c =>
      have hc := hright c (List.max?_eq_some_iff.mp hr).1
      simpa [cut, hr] using And.intro (Nat.le_of_lt hc.1) hc.2
  have hrle (x : Nat) (hx : x ∈ right) : x ≤ cut := List.le_max?_getD_of_mem hx
  have hcl (x : Nat) (hx : x ∈ left) : cut < x := by
    cases hr : right.max? with
    | none => simpa [cut, hr] using (hleft x hx).1
    | some c => simpa [cut, hr] using habove x hx c (List.max?_eq_some_iff.mp hr).1
  let b := cut - offset
  have hcb : offset + b = cut := Nat.add_sub_of_le hcut.1
  have hbn : b ≤ n := by dsimp [m] at hcut; omega
  have htop : offset + b + (n - b) + 1 = m := by dsimp [m]; omega
  refine ⟨b, hbn, ⟨hnd.2.1.2, ?_⟩, ⟨hnd.1, ?_⟩⟩
  · intro x
    rw [hcb]
    refine ⟨fun hx => ⟨(hright x hx).1, hrle x hx⟩, ?_⟩
    intro hx
    have hm : x < m := by omega
    have hmem := (h.2 x).2 ⟨hx.1, Nat.le_of_lt hm⟩
    rcases List.mem_append.mp hmem with hl | hx'
    · have := hcl x hl
      omega
    · rcases List.mem_cons.mp hx' with he | hr
      · omega
      · exact hr
  · intro x
    refine ⟨?_, ?_⟩
    · intro hx
      have := hcl x hx
      have := (hleft x hx).2
      omega
    · intro hx
      have hm : x < m := by omega
      have hmem := (h.2 x).2 ⟨by omega, Nat.le_of_lt hm⟩
      rcases List.mem_append.mp hmem with hl | hx'
      · exact hl
      · rcases List.mem_cons.mp hx' with he | hr
        · omega
        · have := hrle x hr
          omega

private theorem exists_encode (n offset : Nat) (word : List Nat)
    (hrank : HasRanks offset n word) (havoid : Avoids132 word) :
    ∃ t, size t = n ∧ encode t offset = word := by
  induction n using Nat.strongRecOn generalizing offset word with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨.empty, rfl, ?_⟩
      have := hrank.length
      cases word <;> simp_all [encode]
    | succ n =>
      have hm : offset + (n + 1) ∈ word :=
        (hrank.2 _).2 ⟨by omega, Nat.le_refl _⟩
      obtain ⟨left, right, rfl, _⟩ := List.eq_append_cons_of_mem hm
      have hnd := hrank.1
      rw [List.nodup_append, List.nodup_cons] at hnd
      have hl : ∀ x ∈ left, x < offset + (n + 1) := by
        intro x hx
        have hbound := ((hrank.2 x).1 (by simp [hx])).2
        have hne := hnd.2.2 x hx (offset + (n + 1)) (by simp)
        omega
      have hr : ∀ x ∈ right, x < offset + (n + 1) := by
        intro x hx
        have hbound := ((hrank.2 x).1 (by simp [hx])).2
        have hne : x ≠ offset + (n + 1) := fun he => hnd.2.1.1 (he ▸ hx)
        omega
      have hd : ∀ x ∈ left, x ∉ right := by
        intro x hx hy
        exact hnd.2.2 x hx x (by simp [hy]) rfl
      have habove := avoids_split_above havoid hl hr hd
      obtain ⟨b, hb, hright, hleft⟩ := ranks_split hrank habove
      have havoidl := avoids_append_left havoid
      have havoidr := (avoids_append_right havoid).2
      obtain ⟨l, hls, hle⟩ := ih (n - b) (by omega) (offset + b) left hleft havoidl
      obtain ⟨r, hrs, hre⟩ := ih b (by omega) offset right hright havoidr
      have hs : size (.node l r) = n + 1 := by simp only [size, hls, hrs]; omega
      exact ⟨.node l r, hs, by rw [encode, hs, hrs, hle, hre]⟩


private def parse : Nat → List Nat → Tree
  | 0, _ => .empty
  | fuel + 1, word =>
    match word.max? with
    | none => .empty
    | some m =>
      .node (parse fuel (word.takeWhile (fun x => x < m)))
        (parse fuel (word.dropWhile (fun x => x < m)).tail)

private theorem parse_encode (t : Tree) (offset fuel : Nat) (h : size t ≤ fuel) :
    parse fuel (encode t offset) = t := by
  induction t generalizing offset fuel with
  | empty => cases fuel <;> rfl
  | node l r il ir =>
    cases fuel with
    | zero => simp [size] at h
    | succ fuel =>
      obtain ⟨hl, hr, _⟩ := encode_split_bounds l r offset
      let left := encode l (offset + size r)
      let right := encode r offset
      let m := offset + size (.node l r)
      have hm : (left ++ m :: right).max? = some m := by
        refine List.max?_eq_some_iff.mpr ⟨by simp, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Nat.le_of_lt (hl x hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hr x hx)
      have hleft : ∀ x ∈ left, (decide (x < m) : Bool) = true := by
        intro x hx
        exact decide_eq_true (hl x hx)
      change parse (fuel + 1) (left ++ m :: right) = _
      rw [parse, hm]
      change (parse fuel ((left ++ m :: right).takeWhile (fun x => x < m))).node
        (parse fuel ((left ++ m :: right).dropWhile (fun x => x < m)).tail) = _
      rw [List.takeWhile_append_of_pos hleft, List.dropWhile_append_of_pos hleft]
      simp only [List.takeWhile_cons, List.dropWhile_cons, Nat.lt_irrefl, decide_false,
        Bool.false_eq_true, ite_false, List.append_nil, List.tail_cons]
      simp only [size] at h
      rw [il _ _ (by omega), ir _ _ (by omega)]

/-- The permutations of 1 through n avoiding 132, in one-line notation. -/
def Av132 (n : Nat) :=
  {word : List Nat // word.Perm (List.range' 1 n) ∧ Avoids132 word}

private theorem ranks_of_perm {n : Nat} {word : List Nat}
    (h : word.Perm (List.range' 1 n)) : HasRanks 0 n word := by
  refine ⟨h.symm.nodup List.nodup_range', ?_⟩
  intro x
  rw [h.mem_iff, List.mem_range'_1]
  omega

private def toAv (t : Tree) (n : Nat) (h : size t = n) : Av132 n := by
  refine ⟨encode t 0, ?_, encode_avoids t 0⟩
  rw [List.perm_ext_iff_of_nodup (encode_nodup t 0) List.nodup_range']
  intro x
  rw [encode_mem_iff, List.mem_range'_1, h]
  omega

private theorem parse_av (n : Nat) (p : Av132 n) :
    size (parse n p.val) = n ∧ encode (parse n p.val) 0 = p.val := by
  obtain ⟨t, ht, hp⟩ := exists_encode n 0 p.val (ranks_of_perm p.property.1) p.property.2
  rw [← hp, parse_encode t 0 n (by omega)]
  exact ⟨ht, rfl⟩

/-- Parse at each maximum, reflect the left subtrees along the right spine, and restore ranks. -/
def permutationMap (n : Nat) (p : Av132 n) : Av132 n :=
  toAv (flip (parse n p.val)) n ((size_flip _).trans (parse_av n p).1)

/-- The D004 map is its own inverse and sends the a3 count to the a17 count. -/
theorem result (n : Nat) (p : Av132 n) :
    permutationMap n (permutationMap n p) = p ∧
      a17 (permutationMap n p).val = a3 p.val := by
  have hs := (parse_av n p).1
  have he := (parse_av n p).2
  constructor
  · apply Subtype.ext
    change encode (flip (parse n (encode (flip (parse n p.val)) 0))) 0 = p.val
    rw [parse_encode _ _ n (by rw [size_flip, hs]; exact Nat.le_refl _), flip_flip, he]
  · change a17 (encode (flip (parse n p.val)) 0) = a3 p.val
    rw [encode_a17, flip_count, ← encode_a3 _ 0, he]

end D5.Combinatorics.MeshPattern.MeshD004
