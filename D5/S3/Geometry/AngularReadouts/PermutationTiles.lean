/- GID: D5/S3/Geometry/AngularReadouts/PermutationTiles
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PermutationTiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The local five-state square grid is in weight-preserving bijection with permutations; its partition sum equals the matrix permanent. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Geometry.AngularReadouts.PermutationTiles
set_option autoImplicit false
open Finset
variable {n : ℕ}

/-- Shared edge bits are the incoming and outgoing counts at neighboring cells. -/
structure Line (counts : Fin (n+1) → Bool) (mark : Fin n → Bool) : Prop where
  start : counts 0 = false
  finish : counts (Fin.last n) = true
  step : ∀ j, (counts j.succ).toNat = (counts j.castSucc).toNat + (mark j).toNat

private def cut (p : Fin n) (k : Fin (n+1)) : Bool := decide (p.val < k.val)
private def hit (p j : Fin n) : Bool := decide (j = p)

private theorem standard (p : Fin n) : Line (cut p) (hit p) := by
  constructor
  · simp [cut]
  · simp [cut,p.isLt]
  · intro j
    simp only [cut,hit,Fin.val_succ,Fin.val_castSucc]
    by_cases h : j = p
    · subst j
      simp
    · by_cases lt : p.val < j.val
      · simp [h,lt,show p.val < j.val+1 by omega]
      · have ne : j.val ≠ p.val := fun e => h (Fin.ext e)
        simp [h,lt,show ¬p.val < j.val+1 by omega]

/-- The two bit equations at a cell admit precisely four unmarked pass-through
states and one marked state. -/
theorem five_states (l t r b d : Bool) :
    (r.toNat = l.toNat + d.toNat ∧ b.toNat = t.toNat + d.toNat) ↔
      ((d = false ∧ r = l ∧ b = t) ∨
       (d = true ∧ l = false ∧ t = false ∧ r = true ∧ b = true)) := by
  cases l <;> cases t <;> cases r <;> cases b <;> cases d <;> decide

private theorem line_one {pre : Fin (n+1) → Bool} {bit : Fin n → Bool}
    (L : Line pre bit) : ∃! j, bit j = true := by
  have a := Fin.sum_univ_succ (fun k => (pre k).toNat)
  have b := Fin.sum_univ_castSucc (fun k => (pre k).toNat)
  have s : (∑ j : Fin n, (pre j.succ).toNat) = (∑ j : Fin n, (pre j.castSucc).toNat) + ∑ j, (bit j).toNat := by
    simp_rw [L.step, Finset.sum_add_distrib]
  rw [L.start] at a
  rw [L.finish] at b
  have total : (∑ j, (bit j).toNat) = 1 := by simp only [Bool.toNat_false,Bool.toNat_true] at a b; omega
  have card : (univ.filter (fun j => bit j = true)).card = 1 := by
    rw [Finset.card_filter]
    convert total using 1
    apply Finset.sum_congr rfl
    intro j _
    cases bit j <;> simp
  simpa using Finset.card_eq_one_iff_existsUnique.mp card

private theorem line_unique {a b : Fin (n+1) → Bool} {mark : Fin n → Bool}
    (ha : Line a mark) (hb : Line b mark) : a = b := by
  funext k
  induction k using Fin.induction with
  | zero => exact ha.start.trans hb.start.symm
  | succ j ih =>
    have h := (ha.step j).trans ((congrArg (fun x : Bool => x.toNat+(mark j).toNat) ih).trans (hb.step j).symm)
    cases h₁ : a j.succ <;> cases h₂ : b j.succ <;> simp_all

/-- Mark bits and both families of shared edge bits are independent data. -/
@[ext] structure Grid (n : ℕ) where
  mark : Fin n → Fin n → Bool
  hor : Fin n → Fin (n+1) → Bool
  ver : Fin n → Fin (n+1) → Bool


def Valid (g : Grid n) : Prop :=
  (∀ i, Line (g.hor i) (g.mark i)) ∧ ∀ j, Line (g.ver j) (fun i => g.mark i j)

abbrev Tiling (n : ℕ) := {g : Grid n // Valid g}

/-- Columns name their unique selected row, as in Mathlib's permanent. -/
def ofPerm (p : Equiv.Perm (Fin n)) : Tiling n := by
  refine ⟨⟨fun i j => hit (p j) i,fun i => cut (p.symm i),fun j => cut (p j)⟩,?_,?_⟩
  · intro i
    have he : (fun j => hit (p j) i) = hit (p.symm i) := by
      funext j
      simp only [hit,decide_eq_decide]
      constructor
      · intro h
        simpa using (congrArg p.symm h).symm
      · intro h
        simpa using (congrArg p h).symm
    change Line (cut (p.symm i)) (fun j => hit (p j) i)
    rw [he]
    exact standard _
  · intro j
    exact standard _

private noncomputable def selected {ι : Type*} {P : ι → Prop} (h : ∃! i, P i) : ι :=
  Classical.choose h.exists

private theorem selected_iff {ι : Type*} {P : ι → Prop} (h : ∃! i, P i) (i : ι) :
    P i ↔ i = selected h := by
  have hs := Classical.choose_spec h.exists
  exact ⟨fun hi => h.unique hi hs, fun eq => eq ▸ hs⟩

noncomputable def toPerm (g : Tiling n) : Equiv.Perm (Fin n) where
  toFun j := selected (line_one (g.2.2 j))
  invFun i := selected (line_one (g.2.1 i))
  left_inv j :=
    (selected_iff (line_one (g.2.1 _)) j).mp ((selected_iff (line_one (g.2.2 j)) _).mpr rfl) |>.symm
  right_inv i :=
    (selected_iff (line_one (g.2.2 _)) i).mp ((selected_iff (line_one (g.2.1 i)) _).mpr rfl) |>.symm

theorem mark_iff (g : Tiling n) (i j : Fin n) : g.1.mark i j = true ↔ i = toPerm g j :=
  selected_iff (line_one (g.2.2 j)) i

private theorem grid_ext {g h : Tiling n} (eq : g.1.mark = h.1.mark) : g = h := by
  have eh : g.1.hor = h.1.hor := funext fun i =>
    line_unique (g.2.1 i) (eq ▸ h.2.1 i)
  have ev : g.1.ver = h.1.ver := funext fun j =>
    line_unique (g.2.2 j) (eq ▸ h.2.2 j)
  exact Subtype.ext (Grid.ext eq eh ev)

noncomputable def tileEquiv (n : ℕ) : Tiling n ≃ Equiv.Perm (Fin n) where
  toFun := toPerm
  invFun := ofPerm
  left_inv g := by
    apply grid_ext
    funext i j
    apply Bool.eq_iff_iff.mpr
    simpa [ofPerm,hit] using (mark_iff g i j).symm
  right_inv p := by
    apply Equiv.ext
    intro j
    exact ((mark_iff (ofPerm p) (p j) j).mp (by simp [ofPerm,hit])).symm

noncomputable instance : Fintype (Tiling n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (tileEquiv n).symm

variable {R : Type*} [CommSemiring R]

/-- A selected tile contributes the corresponding matrix entry. -/
def weight (X : Matrix (Fin n) (Fin n) R) (g : Tiling n) : R :=
  ∏ j, ∏ i, if g.1.mark i j then X i j else 1

theorem weight_eq (X : Matrix (Fin n) (Fin n) R) (g : Tiling n) :
    weight X g = ∏ j, X (toPerm g j) j := by
  unfold weight
  apply Finset.prod_congr rfl
  intro j _
  simp [mark_iff]

noncomputable def partition (X : Matrix (Fin n) (Fin n) R) : R := by
  classical
  exact ∑ g : Tiling n, weight X g

/-- An identity of polynomials when the matrix entries are indeterminates,
including the empty square. -/
theorem partition_eq_permanent (X : Matrix (Fin n) (Fin n) R) :
    partition X = X.permanent := by
  classical
  unfold partition Matrix.permanent
  exact Fintype.sum_equiv (tileEquiv n) _ _ (fun g => weight_eq X g)

end D5.S3.Geometry.AngularReadouts.PermutationTiles
