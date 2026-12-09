/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantProjectedTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantProjectedTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Intersection of the surviving initial residues across blocks reads each rational array once, even when several residues or infinitely many integer lifts realize it. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBitTransfer
import D5.S3.Geometry.AngularReadouts.KleinOctantFiniteRoots

namespace D5.S3.Geometry.AngularReadouts.KleinOctantProjectedTransfer
set_option autoImplicit false

open KleinOctantBitTransfer
variable {M : ℕ} {R : Type*} [CommSemiring R]
abbrev Residues (M : ℕ) := Finset (Fin M)

/-- Bucket weights sum over rational arrays having the indicated set of
admissible initial residues. -/
def scan : {n : ℕ} → (Fin n → Residues M → R) → Residues M → R
  | 0,_,A => if A.Nonempty then 1 else 0
  | _+1,F,A => ∑ B, F 0 B*scan (fun i => F i.succ) (A ∩ B)

variable {X : Type*} [Fintype X]
def bucket (signature : X → Residues M) (w : X → R) (B : Residues M) :=
  ∑ x, if signature x=B then w x else 0

private theorem reindex (tag : X → Residues M) (w : X → R) (f : Residues M → R) :
    ∑ B, bucket tag w B*f B = ∑ x, w x*f (tag x) := by
  classical
  simp only [bucket,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

open scoped Classical in
theorem exact {n : ℕ} (tag : Fin n → X → Residues M) (w : Fin n → X → R) (A : Residues M) :
    scan (fun i => bucket (tag i) (w i)) A = ∑ x : Fin n → X,
      if ∃ t ∈ A, ∀ i, t ∈ tag i (x i) then ∏ i, w i (x i) else 0 := by
  classical
  induction n generalizing A with
  | zero =>
    simp only [scan,Fin.forall_fin_zero,and_true,Finset.univ_eq_empty,Finset.prod_empty,
      Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    by_cases h : ∃ t, t ∈ A
    · rw [ite_eq_left (show A.Nonempty from h),ite_eq_left h]
    · rw [ite_eq_right (show ¬ A.Nonempty from h),ite_eq_right h]
  | succ n ih =>
    rw [scan,reindex,←(Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xs _
    have agree : (∃ t ∈ A ∩ tag 0 x, ∀ i, t ∈ tag i.succ (xs i)) ↔
        ∃ t ∈ A, ∀ i, t ∈ tag i (Fin.cons (α:=fun _ => X) x xs i) := by
      constructor
      · rintro ⟨t,ht,rest⟩
        exact ⟨t,(Finset.mem_inter.mp ht).1,Fin.forall_fin_succ.mpr ⟨(Finset.mem_inter.mp ht).2,rest⟩⟩
      · rintro ⟨t,ht,all⟩
        exact ⟨t,Finset.mem_inter.mpr ⟨ht,all 0⟩,fun i => all i.succ⟩
    change w 0 x*(if _ then _ else 0) =
      if ∃ t ∈ A, ∀ i, t ∈ tag i (Fin.cons (α:=fun _ => X) x xs i) then ∏ i, w i (Fin.cons (α:=fun _ => X) x xs i) else 0
    by_cases h : ∃ t ∈ A ∩ tag 0 x, ∀ i, t ∈ tag i.succ (xs i)
    · rw [ite_eq_left h,ite_eq_left (agree.mp h),Fin.prod_univ_succ]
      rfl
    · rw [ite_eq_right h,ite_eq_right (mt agree.mpr h),mul_zero]

open KleinOctantEndpointLifts KleinOctantFiniteRoots KleinOctantSupportPeriod KleinOctantFoldedChain

open scoped Classical in
noncomputable def signature (M i : ℕ) (S : KleinOctantSupportPeriod.Mask) : Residues M :=
  Finset.univ.filter fun t => fiber S (iter (t.val:ℤ) i)

open scoped Classical in
theorem accepts_iff {n : ℕ} (a : Fin (n+1) → Array107 ℚ) (M : ℕ) :
    (∃ t ∈ (Finset.univ : Residues M), ∀ i, t ∈ signature M i.val (zeros (a i))) ↔
    ∃ t : Fin M, ∀ i, fiber (zeros (a i)) (iter (t.val:ℤ) i.val) := by
  simp [signature]


end D5.S3.Geometry.AngularReadouts.KleinOctantProjectedTransfer
