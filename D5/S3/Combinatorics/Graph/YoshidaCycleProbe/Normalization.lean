/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Normalization
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Basic]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Replay.covers_of_replay; instance=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order2.step2_checked
   digest: Check one-vertex extensions and lift catalog coverage to the next host order. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Readout
import Mathlib.Logic.Equiv.Fin.Basic

/-! A certificate for completeness of a catalog of edge colorings. -/

namespace YoshidaCycleProbe

/-- Graph6 column-major index. Diagonals are ignored by the cycle propositions. -/
def edgeIndex {n : ℕ} : Sym2 (Fin n) → Nat := Sym2.lift ⟨fun a b =>
  let hi := max a.val b.val
  hi * (hi - 1) / 2 + min a.val b.val, fun a b => by
    dsimp only
    rw [max_comm a.val b.val, min_comm a.val b.val]⟩

/-- Equality on actual edges, allowing a vertex permutation and a global color swap. -/
def Relabels {n : ℕ} (c d : Coloring n) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (swap : Bool),
    ∀ a b, a ≠ b → c s(a, b) = (d s(p a, p b) ^^ swap)

private theorem Relabels.trans {n : ℕ} {c d e : Coloring n}
    (h₁ : Relabels c d) (h₂ : Relabels d e) : Relabels c e := by
  obtain ⟨p, u, hp⟩ := h₁
  obtain ⟨q, v, hq⟩ := h₂
  refine ⟨p.trans q, v ^^ u, fun a b hab => ?_⟩
  rw [hp a b hab, hq _ _ (p.injective.ne hab), Bool.xor_assoc]
  rfl

/-- Interpret graph6 edge bits in least-significant-bit order. -/
def packedColoring (n mask : ℕ) : Coloring n := mask.testBit ∘ edgeIndex

/-- A catalog indexed by a finite interval covers all colorings up to relabeling. -/
def Covers (n size : ℕ) (catalog : Nat → Nat) : Prop :=
  ∀ c : Coloring n, ∃ i < size, Relabels c (packedColoring n (catalog i))

/-- Add one vertex with a specified color to each old vertex. -/
def extendColoring {n : ℕ} (c : Coloring n) (link : Fin n → Bool) : Coloring (n + 1) :=
  Sym2.lift ⟨fun a b => Fin.lastCases
    (Fin.lastCases false link b)
    (fun i => Fin.lastCases (link i) (fun j => c s(i, j)) b) a,
    fun a b => by
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [Sym2.eq_swap]⟩

private theorem extend_relabels {n : ℕ} {c : Coloring (n + 1)} {d : Coloring n}
    (h : Relabels (c ∘ Sym2.map Fin.castSucc) d) :
    ∃ link : Fin n → Bool, Relabels c (extendColoring d link) := by
  obtain ⟨p, swap, hp⟩ := h
  let q := (finSuccEquivLast (n := n)).trans ((Equiv.optionCongr p).trans (finSuccEquivLast (n := n)).symm)
  have qLast : q (Fin.last n) = Fin.last n := by simp [q]
  have qOld (i : Fin n) : q i.castSucc = (p i).castSucc := by simp [q]
  refine ⟨fun i => c s((p.symm i).castSucc, Fin.last n) ^^ swap, q, swap, ?_⟩
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (hab rfl).elim
    | cast i =>
      rw [qLast, qOld]
      rw [Sym2.eq_swap (a := Fin.last n) (b := i.castSucc)]
      simp [extendColoring, Bool.xor_assoc]
  | cast i =>
    rw [qOld]
    induction b using Fin.lastCases with
    | last =>
      rw [qLast]
      simp [extendColoring, Bool.xor_assoc]
    | cast j =>
      rw [qOld]
      simpa [extendColoring] using hp i j (fun he => hab (congrArg Fin.castSucc he))

private theorem link_bits {n : ℕ} (link : Fin n → Bool) :
    ∃ mask < 2 ^ n, ∀ i : Fin n, mask.testBit i.val = link i := by
  let bits := BitVec.ofBoolListLE (List.ofFn link)
  refine ⟨bits.toNat, ?_, ?_⟩
  · simpa [bits] using bits.isLt
  · intro i
    rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD_eq_getElem?_getD, i.isLt]

/-- The two checks for an ordered pair are injectivity and preservation of its color. -/
def checkRelabel {n : ℕ} (c d : Coloring n) (p : Fin n → Fin n) (swap : Bool) : Bool :=
  (List.finRange n).all fun b => (List.finRange b.val).all fun a =>
    let a' : Fin n := a.castLE (Nat.le_of_lt b.isLt)
    (p a' != p b) && (c s(a', b) == (d s(p a', p b) ^^ swap))

private theorem checkRelabel_sound {n : ℕ} {c d : Coloring n} {p : Fin n → Fin n}
    {swap : Bool} (h : checkRelabel c d p swap = true) : Relabels c d := by
  have pair (a b : Fin n) (hab : a < b) :
      p a ≠ p b ∧ c s(a, b) = (d s(p a, p b) ^^ swap) := by
    let i : Fin b.val := ⟨a.val, hab⟩
    have hb := List.all_eq_true.mp h b (List.mem_finRange b)
    have ha := List.all_eq_true.mp hb i (List.mem_finRange i)
    simpa [i] using ha
  have injective : Function.Injective p := by
    intro a b he
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact ((pair a b hab).1 he).elim
    · rfl
    · exact ((pair b a hba).1 he.symm).elim
  refine ⟨Equiv.ofBijective p ⟨injective, Finite.surjective_of_injective injective⟩,
    swap, fun a b hab => ?_⟩
  change c s(a, b) = (d s(p a, p b) ^^ swap)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact (pair a b hlt).2
  · rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := p a)]
    exact (pair b a hgt).2

/-- The permutation digits are in base equal to the order of the host. -/
def vertexMap (n code : ℕ) (a : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (code / (n + 1) ^ a.val)

/-- The explicit witness for a one-vertex extension. -/
structure Extension where
  index : Nat
  permutation : Nat
  swap : Bool

/-- Check the catalog index, vertex map and every distinct edge. -/
def checkExtension (n root link size : ℕ) (catalog : Nat → Nat) (row : Extension) : Bool :=
  (row.index < size) &&
    checkRelabel (extendColoring (packedColoring n root) (fun i => link.testBit i.val))
      (packedColoring (n + 1) (catalog row.index)) (vertexMap n row.permutation) row.swap

theorem covers_one {size : ℕ} (catalog : Nat → Nat) (h : 0 < size) :
    Covers 1 size catalog := by
  intro c
  exact ⟨0, h, Equiv.refl _, false, fun a b hab => (hab (Subsingleton.elim a b)).elim⟩

/-- A checked row for each link mask extends a complete catalog by one vertex. -/
theorem covers_succ {n size nextSize : ℕ} {catalog next : Nat → Nat}
    (covered : Covers n size catalog) (rows : Nat → Nat → Extension)
    (h : ∀ i < size, ∀ link < 2 ^ n,
      checkExtension n (catalog i) link nextSize next (rows i link) = true) :
    Covers (n + 1) nextSize next := by
  intro c
  obtain ⟨i, hi, hr⟩ := covered (c ∘ Sym2.map Fin.castSucc)
  obtain ⟨link, hlink⟩ := extend_relabels hr
  obtain ⟨mask, hm, hmask⟩ := link_bits link
  have hel : (fun i : Fin n => mask.testBit i.val) = link := funext hmask
  have hcheck := h i hi mask hm
  unfold checkExtension at hcheck
  rw [hel] at hcheck
  obtain ⟨hindex, hcolor⟩ := Bool.and_eq_true_iff.mp hcheck
  exact ⟨(rows i mask).index, of_decide_eq_true hindex,
    hlink.trans (checkRelabel_sound hcolor)⟩

end YoshidaCycleProbe
