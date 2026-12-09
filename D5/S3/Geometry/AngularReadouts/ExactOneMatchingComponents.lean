/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingComponents
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strongly connected components of the columns relative to one supported matching factor the original weighted coordinate sum into independent permanents over every commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingEdges
import D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingComponents
open ExactOneMatchingSupport ExactOneMatchingWeights ExactOneMatchingEdges SignedMatchingIsolation
open Relation Finset
set_option autoImplicit false

abbrev Walk {n : ℕ} (E : Edges n) (p : Perm n) :=
  ReflTransGen (fun x y => E (p y) x=true)

private def members {n : ℕ} (E : Edges n) (p : Perm n) (x : Fin n) : Finset (Fin n) :=
  let rows := Vector.ofFn fun a : Fin n => FiniteReachabilityScan.rounds (fun u v => E (p v) u) a n
  univ.filter fun y => y∈rows[x.val] ∧ x∈rows[y.val]

private theorem mem_members {n : ℕ} (E : Edges n) (p : Perm n) (x y : Fin n) :
    y∈members E p x ↔ Walk E p x y ∧ Walk E p y x := by
  simp only [members,mem_filter,mem_univ,true_and,Vector.getElem_ofFn]
  have path (u v : Fin n) : v∈FiniteReachabilityScan.rounds (fun i j => E (p j) i) u n ↔ Walk E p u v := by
    simpa [FiniteReachabilityScan.check] using FiniteReachabilityScan.check_iff (fun i j => E (p j) i) u v
  exact and_congr (path _ _) (path _ _)

private theorem present {n : ℕ} (E : Edges n) (p : Perm n) (x : Fin n) :
    (members E p x).Nonempty := ⟨x,(mem_members ..).mpr ⟨.refl,.refl⟩⟩

/-- Use the least column in a component as its tag, including for a singleton. -/
def tag {n : ℕ} (E : Edges n) (p : Perm n) (x : Fin n) := (members E p x).min' (present E p x)

theorem tag_eq {n : ℕ} (E : Edges n) (p : Perm n) (x y : Fin n) :
    tag E p x=tag E p y ↔ Walk E p x y ∧ Walk E p y x := by
  constructor
  · intro eq
    have anchor (z) : Walk E p z (tag E p z) ∧ Walk E p (tag E p z) z :=
      (mem_members ..).mp ((members E p z).min'_mem _)
    have hx := anchor x
    rw [eq] at hx
    exact ⟨hx.1.trans (anchor y).2,(anchor y).1.trans hx.2⟩
  · rintro ⟨xy,yx⟩
    have equal : members E p x=members E p y := by
      ext z
      rw [mem_members,mem_members]
      exact ⟨fun ⟨xz,zx⟩ => ⟨yx.trans xz,zx.trans xy⟩,fun ⟨yz,zy⟩ => ⟨xy.trans yz,zy.trans yx⟩⟩
    simp [tag,equal]

/-- Changing the supported reference matching preserves even one-way reachability. -/
theorem walk_independent {n : ℕ} (E : Edges n) (p q : Perm n) (hp : Supported E p) (hq : Supported E q)
    (x y : Fin n) : Walk E p x y ↔ Walk E q x y := by
  have transfer (a b : Perm n) (ha : Supported E a) (hb : Supported E b) (path : Walk E a x y) :
      Walk E b x y := by
    induction path with
    | refl => exact .refl
    | @tail u v _ edge ih =>
      let k := b.symm (a v)
      have bk : b k=a v := b.apply_symm_apply _
      have back := ((used_iff E b hb v k).mp ⟨a,ha,bk.symm⟩).2
      exact (ih.tail (show E (b k) u=true by rwa [bk])).trans back
  exact ⟨transfer p q hp hq,transfer q p hq hp⟩

theorem tag_independent {n : ℕ} (E : Edges n) (p q : Perm n) (hp : Supported E p) (hq : Supported E q)
    (x : Fin n) : tag E p x=tag E q x := by
  have same : members E p x=members E q x := by
    ext y
    simp only [mem_members,walk_independent E p q hp hq]
  simp [tag,same]

abbrev Block {n : ℕ} (E : Edges n) (p : Perm n) (b : Fin n) := {x : Fin n // tag E p x=b}

/-- Rows are indexed by the column of the reference matching which owns them. -/
def blockMatrix {n : ℕ} {W : Type*} [Zero W] (E : Edges n) (p : Perm n) (b : Fin n)
    (A : Matrix (Fin n) (Fin n) W) : Matrix (Block E p b) (Block E p b) W :=
  fun i j => masked E A (p i.val) j.val

theorem factor {n : ℕ} {W : Type*} [CommSemiring W] (E : Edges n) (p : Perm n)
    (base : Supported E p) (A : Matrix (Fin n) (Fin n) W) :
    total E A=∏ b : Fin n, (blockMatrix E p b A).permanent := by
  classical
  let M := (masked (prune E p) A).submatrix p id
  have off (i j : Fin n) (diff : tag E p i≠tag E p j) : M i j=0 := by
    have no : prune E p (p i) j=false := by
      by_contra h
      obtain ⟨forward,back⟩ := (used_iff E p base j i).mp
        ((prune_iff E p base _ _).mp (Bool.eq_true_of_not_eq_false h))
      exact diff ((tag_eq E p i j).mpr ⟨back,.single forward⟩)
    simp [M,masked,no]
  have inside (b) (i j : Block E p b) : M i.val j.val=blockMatrix E p b A i j := by
    have back := ((tag_eq E p i.val j.val).mp (i.property.trans j.property.symm)).1
    have reachable := (FiniteReachabilityScan.check_iff (fun x y => E (p y) x) i.val j.val).mpr back
    simp [M,blockMatrix,masked,prune,reachable]
  rw [←total_prune E p base,masked_permanent,←Matrix.permanent_permute_cols p]
  change M.permanent=_
  calc
    _ = ∏ b : Fin n, ∑ e : Equiv.Perm (Block E p b), ∏ c, M (e c).val c.val :=
      ThreeLiteralResidualMatching.sum_factor (tag E p) (tag E p) M off
    _ = _ := by simp only [Matrix.permanent,inside]

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingComponents
