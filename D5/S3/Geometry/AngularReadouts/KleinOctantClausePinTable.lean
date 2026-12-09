/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClausePinTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClausePinTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bitwise lookup table on the original physical coordinates represents every local signed monotone clause and the initial root window. Correctness uses the original vertex sum to justify the single threshold bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseLayout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClausePinTable
set_option autoImplicit false

open KleinOctantClauseBits KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClauseFiber
open KleinOctantPhysicalCube KleinOctantBinaryTests KleinOctantThirdsLink TernarySupportTransfer
variable {m n : ℕ}
def permits (s : Clauses m n) (pos : Fin (m+1) → Bool) (i : Fin (m+1)) (j : Fin 107) (h : ℕ) (val : Bool) :=
  (i=0 → j=coord 4 0 → atBit 0 (rootTop m) (fun _ : Fin n => true) h val) ∧
  (∀ v : Vertex, v=8 ∨ v=7 ∨ v=10 → ∀ c, j=coord v c → val=(scale m n).testBit h) ∧
  (j=coord 3 2 → val=(scale m n-threshold (4^i.val) (s i) (pos i)).testBit h) ∧
  (j=coord 3 1 → atBit (shift i) (greenTop i) (s i) h val) ∧
  (j=slack 34 → atBit (shift i) 1 (fun k => !(s i k)) h val) ∧
  (j=coord 3 0 → h=height m n → val= !(pos i))

def restrictions (s : Clauses m n) (pos : Fin (m+1) → Bool) (z : Fin (m+1) → Fin 107 → ℕ) :=
  (∃ x : Bits n, z 0 (coord 4 0)=scale m n+2^n+readWord x) ∧
  ∀ i, (∀ v : Vertex, v=8 ∨ v=7 ∨ v=10 → ∀ c, z i (coord v c)=scale m n) ∧
    z i (coord 3 2)=scale m n-threshold (4^i.val) (s i) (pos i) ∧
    (∃ x : Bits n, allows (s i) x ∧ z i (coord 3 1)=scale m n+4^i.val*readWord x) ∧
    (∃ x : Bits n, allows (fun k => !(s i k)) x ∧ z i (slack 34)=4^i.val*(2^n+readWord x)) ∧
    (if pos i then z i (coord 3 0)<scale m n else scale m n≤z i (coord 3 0))

private theorem red {p : Bool} {r g bl Q u : ℕ} (hg : g=scale m n+u) (hb : bl=scale m n-Q)
    (hq : Q<scale m n) (row : r+g+bl=3*scale m n) :
    r.testBit (height m n)= !p ↔ (if p then r<scale m n else scale m n≤r) := by
  have cap : r<2^(height m n+1) := by rw [pow_succ,power]; omega
  rw [threshold_bit _ _ cap,power]
  cases p <;> simp

theorem table_iff (s : Clauses m n) (pos : Fin (m+1) → Bool) (z : Fin (m+1) → Fin 107 → ℕ)
    (cap : ∀ i j, z i j<2^width m n)
    (row : ∀ i, z i (coord 3 0)+z i (coord 3 1)+z i (coord 3 2)=3*scale m n) :
    (∀ i j (h : Fin (width m n)), permits s pos i j h.val ((z i j).testBit h.val)) ↔ restrictions s pos z := by
  have fit : scale m n<2^width m n := by have := @capacity m n; omega
  have top : height m n<width m n := by unfold height width; omega
  constructor
  · intro ok
    refine ⟨(root_range (cap _ _)).1 (fun h => (ok _ _ h).1 rfl rfl),fun i => ?_⟩
    have blue := (exact_word (cap i (coord 3 2)) ((Nat.sub_le _ _).trans_lt fit)).1
      (fun h => (ok i _ h).2.2.1 rfl)
    have green := (green_range i (s i) (cap i _)).1 (fun h => (ok i _ h).2.2.2.1 rfl)
    have hu := green.choose_spec.2
    refine ⟨fun v hv c => (exact_word (cap i _) fit).1 (fun h => (ok i _ h).2.1 v hv c rfl),
      blue,green,(slack_range i _ (cap i _)).1 (fun h => (ok i _ h).2.2.2.2.1 rfl),?_⟩
    exact (red hu blue (blue_lt ..) (row i)).1 ((ok i _ ⟨_,top⟩).2.2.2.2.2 rfl rfl)
  · rintro ⟨root,blocks⟩ i j h
    obtain ⟨anchors,blue,green,edge,comp⟩ := blocks i
    have hu := green.choose_spec.2
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rintro rfl rfl; exact (root_range (cap _ _)).2 root h
    · intro v hv c eq; subst j; rw [anchors v hv c]
    · rintro rfl; rw [blue]
    · rintro rfl; exact (green_range i _ (cap i _)).2 green h
    · rintro rfl; exact (slack_range i _ (cap i _)).2 edge h
    · rintro rfl ht
      rw [ht]
      exact (red hu blue (blue_lt ..) (row i)).2 comp


end D5.S3.Geometry.AngularReadouts.KleinOctantClausePinTable
