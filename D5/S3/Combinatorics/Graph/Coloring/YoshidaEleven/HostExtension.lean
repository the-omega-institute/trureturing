/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/HostExtension
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/HigherForcing.forces_eleven_of_trees; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.forces_eleven
   digest: Normalize the eleventh vertex and lift checked chains to extensions. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Projection

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

open YoshidaCycleProbe YoshidaTen
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness

/-- The number of edge bits for a host of order `n`. -/
def edgeWidth (n : Nat) : Nat := n * (n - 1) / 2

@[simp] theorem edgeWidth_succ (n : Nat) : edgeWidth (n + 1) = edgeWidth n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [edgeWidth, Nat.succ_sub_one]
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by decide)]

private theorem edgeWidth_mono : Monotone edgeWidth :=
  monotone_nat_of_le_succ fun n => by simp

theorem edgePartition (n : Nat) : EdgePartition n (edgeWidth n) := by
  constructor
  · intro a b hab
    change edgeWidth (max a.val b.val) + min a.val b.val < edgeWidth n
    have hlt : min a.val b.val < max a.val b.val := by
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le]
      · simpa [min_eq_right h.le, max_eq_left h.le]
    have hn : max a.val b.val < n := max_lt a.isLt b.isLt
    calc
      _ < edgeWidth (max a.val b.val + 1) := by simp [hlt]
      _ ≤ edgeWidth n := edgeWidth_mono hn
  · intro a
    change edgeWidth (max a.val n) + min a.val n = edgeWidth n + a.val
    rw [max_eq_right a.isLt.le, min_eq_left a.isLt.le]

/-- An extension sequence specifies its incident masks in increasing vertex order. -/
def AllExtensions (P : Nat → Nat → Prop) (n host : Nat) : Nat → Prop
  | 0 => P n host
  | depth + 1 => ∀ s < 2 ^ n,
      AllExtensions P (n + 1) (appendMask (edgeWidth n) host s) depth

def HasWitness {t : Nat} (E : Edges t) (n host : Nat) : Prop :=
  ∃ row : ChainRow t n, checkWitness E host row = true

theorem witness_extensions {t : Nat} {E : Edges t} (hne : ∀ i, (E i).1 ≠ (E i).2)
    {n host : Nat} (h : HasWitness E n host) (depth : Nat) :
    AllExtensions (HasWitness E) n host depth := by
  induction depth generalizing n host with
  | zero => exact h
  | succ depth ih =>
    intro s _
    obtain ⟨row, hrow⟩ := h
    exact ih ⟨liftRow row, checkWitness_lift (edgePartition n) hne hrow⟩

/-- An incident mask fits after the old edge bits. -/
theorem append_width_bound {n host s : Nat} (hhost : host < 2 ^ edgeWidth n)
    (hs : s < 2 ^ n) :
    appendMask (edgeWidth n) host s < 2 ^ (edgeWidth n + n) := by
  apply Nat.or_lt_two_pow
  · rw [Nat.pow_add]
    exact hhost.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm s]
    exact Nat.mul_lt_mul_of_pos_left hs (Nat.two_pow_pos _)

private theorem packed_read_bound (table : PackedTable) (i : Nat) :
    table.read 28 i < 2 ^ 28 := by
  induction table generalizing i with
  | page words => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | branch offset left right ihl ihr =>
    unfold PackedTable.read
    split
    · exact ihl _
    · exact ihr _

theorem catalog8_bound (i : Nat) : catalog8 i < 2 ^ 28 := packed_read_bound _ i

private theorem extension_relabels {n root : Nat} {c : Coloring (n + 1)}
    (hroot : root < 2 ^ edgeWidth n)
    (h : Relabels (c ∘ Sym2.map Fin.castSucc) (packedColoring n root)) :
    ∃ s < 2 ^ n, Relabels c (packedColoring (n + 1) (appendMask (edgeWidth n) root s)) := by
  obtain ⟨colors, p, swap, hp⟩ := extend_relabels h
  obtain ⟨s, hs, bits⟩ := link_bits colors
  let partition := edgePartition n
  have old (a b : Fin n) (hab : a ≠ b) :
      extendColoring (packedColoring n root) colors s(a.castSucc, b.castSucc) =
        packedColoring (n + 1) (appendMask (edgeWidth n) root s) s(a.castSucc, b.castSucc) := by
    simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc]
    change root.testBit (edgeIndex s(a, b)) = (appendMask _ root s).testBit (edgeIndex s(a, b))
    simp [appendMask, Nat.testBit_or, Nat.not_le_of_lt (partition.old a b hab)]
  have last (a : Fin n) :
      extendColoring (packedColoring n root) colors s(a.castSucc, Fin.last n) =
        packedColoring (n + 1) (appendMask (edgeWidth n) root s) s(a.castSucc, Fin.last n) := by
    simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
    change colors a = (appendMask _ root s).testBit (edgeIndex s(a.castSucc, Fin.last n))
    rw [partition.last]
    have hr : root.testBit (edgeWidth n + a.val) = false :=
      Nat.testBit_lt_two_pow (hroot.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [appendMask, Nat.testBit_or, hr, bits]
  have fits (a b : Fin (n + 1)) (hab : a ≠ b) :
      extendColoring (packedColoring n root) colors s(a, b) =
        packedColoring (n + 1) (appendMask (edgeWidth n) root s) s(a, b) := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact (hab rfl).elim
      | cast j => simpa only [Sym2.eq_swap (a := Fin.last n)] using last j
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact last i
      | cast j => exact old i j (hab ∘ congrArg Fin.castSucc)
  exact ⟨s, hs, p, swap, fun a b hab => (hp a b hab).trans
    (congrArg (· ^^ swap) (fits _ _ (p.injective.ne hab)))⟩

/-- The checked order-ten normalization and one more suffix cover every order-eleven coloring. -/
theorem normalize_eleven (c : Coloring 11) :
    ∃ i < 6178, ∃ s9 < 256, ∃ s10 < 512, ∃ s11 < 1024,
      Relabels c (packedColoring 11
        (appendMask 45 (appendMask 36 (appendMask 28 (catalog8 i) s9) s10) s11)) := by
  obtain ⟨i, hi, s9, hs9, s10, hs10, h10⟩ :=
    normalize_ten (c ∘ Sym2.map Fin.castSucc)
  have h9bound : appendMask 28 (catalog8 i) s9 < 2 ^ 36 :=
    append_width_bound (n := 8) (catalog8_bound i) hs9
  have h10bound : appendMask 36 (appendMask 28 (catalog8 i) s9) s10 < 2 ^ 45 :=
    append_width_bound (n := 9) h9bound hs10
  obtain ⟨s11, hs11, h11⟩ := extension_relabels h10bound h10
  exact ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, h11⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
