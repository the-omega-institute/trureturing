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

/-- The checked order-ten normalization and one more suffix cover every order-eleven coloring. -/
theorem normalize_eleven (c : Coloring 11) :
    ∃ i < 6178, ∃ s9 < 256, ∃ s10 < 512, ∃ s11 < 1024,
      Relabels c (packedColoring 11
        (appendMask 45 (appendMask 36 (appendMask 28 (catalog8 i) s9) s10) s11)) := by
  obtain ⟨i, hi, s9, hs9, s10, hs10, h10⟩ :=
    normalize_ten (c ∘ Sym2.map Fin.castSucc)
  have h9bound : appendMask 28 (catalog8 i) s9 < 2 ^ 36 :=
    appendMask_bound (n := 8) (catalog_bound i) hs9
  have h10bound : appendMask 36 (appendMask 28 (catalog8 i) s9) s10 < 2 ^ 45 :=
    appendMask_bound (n := 9) h9bound hs10
  obtain ⟨s11, hs11, h11⟩ := normalize_extension (edgePartition 10) h10bound h10
  exact ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, h11⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
