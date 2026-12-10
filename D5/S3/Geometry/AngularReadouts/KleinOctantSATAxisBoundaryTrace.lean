/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisBoundaryTrace
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisBoundaryTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The equality pattern of public readings characterizes which pins extend on a feasible edge-connected triangle block. If r reference colours occur at its ports, each consistent pin has exactly (3-r)! local extensions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedVertices

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBoundaryTrace

open Finset Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSharedVertices
set_option autoImplicit false

abbrev Trace := Axis → Axis → Bool
def Consistent (r : Trace) := ∀ i j k l, r i j=true → r k l=true → (i=k ↔ j=l)
def Matches (r : Trace) (p : Perm Axis) := ∀ i j, r i j=true → p i=j
instance (r : Trace) : Decidable (Consistent r) := by unfold Consistent; infer_instance
instance (r : Trace) (p : Perm Axis) : Decidable (Matches r p) := by unfold Matches; infer_instance

def width (r : Trace) := (univ.filter (fun i => ∃ j, r i j=true)).card

theorem table : ∀ r : Trace, (univ.filter (Matches r)).card =
    if Consistent r then (3-width r).factorial else 0 := by decide +kernel

variable {S C : Type} {B P J : C → Type} (attach : (c : C) → B c → S)
variable (faces : (c : C) → Faces (B c ⊕ P c) (J c))
variable (c : C) (base : Solution (faces c)) (x : S → Axis)

open scoped Classical in
noncomputable def trace : Trace := fun i j => decide (∃ b, base.val (.inl b)=i ∧ x (attach c b)=j)

theorem consistency : Consistent (trace attach faces c base x) ↔
    ∀ b d, base.val (.inl b)=base.val (.inl d) ↔ x (attach c b)=x (attach c d) := by
  classical
  constructor
  · intro h b d
    apply h (base.val (.inl b)) (x (attach c b)) (base.val (.inl d)) (x (attach c d))
    · exact decide_eq_true ⟨b,rfl,rfl⟩
    · exact decide_eq_true ⟨d,rfl,rfl⟩
  · intro h i j k l first second
    obtain ⟨b,rfl,rfl⟩ := of_decide_eq_true first
    obtain ⟨d,rfl,rfl⟩ := of_decide_eq_true second
    exact h b d

theorem match_iff (p : Perm Axis) : Matches (trace attach faces c base x) p ↔
    ∀ b, p (base.val (.inl b)) = x (attach c b) := by
  classical
  constructor
  · intro h b
    exact h _ _ (decide_eq_true ⟨b,rfl,rfl⟩)
  · intro h i j pair
    obtain ⟨b,rfl,rfl⟩ := of_decide_eq_true pair
    exact h b

variable (seed : J c) (conn : ∀ j, Relation.ReflTransGen (Touch (faces c)) seed j)
variable (cover : ∀ v, ∃ j i, faces c j i=v)

noncomputable def extensions : {p : Perm Axis // Matches (trace attach faces c base x) p} ≃
    Extension attach faces x c :=
  (orbit (faces c) seed conn cover base).subtypeEquiv (fun p => match_iff attach faces c base x p)

include seed conn cover in
open scoped Classical in
theorem count [Fintype (B c)] [Fintype (P c)] [Fintype (J c)] :
    Fintype.card (Extension attach faces x c) =
      if Consistent (trace attach faces c base x) then (3-width (trace attach faces c base x)).factorial else 0 := by
  rw [←Fintype.card_congr (extensions attach faces c base x seed conn cover),Fintype.card_subtype]
  exact table _

theorem trace_width [Fintype (B c)] : width (trace attach faces c base x) =
    (univ.image (fun b => base.val (.inl b))).card := by
  classical
  unfold width
  congr 1
  ext i
  simp [trace]

variable [∀ c, Fintype (B c)] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)]
variable (roots : (c : C) → J c) (paths : ∀ c j, Relation.ReflTransGen (Touch (faces c)) (roots c) j)
variable (used : ∀ c v, ∃ j i, faces c j i=v) (refs : (c : C) → Solution (faces c))

def Compatible (x : S → Axis) := ∀ c b d,
  (refs c).val (.inl b)=(refs c).val (.inl d) ↔ x (attach c b)=x (attach c d)

include roots paths used in
theorem decision : Nonempty (Solution (joined attach faces)) ↔ ∃ x, Compatible attach faces refs x := by
  classical
  rw [KleinOctantSATAxisSharedVertices.feasible]
  apply exists_congr
  intro x
  apply forall_congr'
  intro c
  rw [←Fintype.card_pos_iff,count attach faces c (refs c) x (roots c) (paths c) (used c)]
  by_cases ok : Consistent (trace attach faces c (refs c) x)
  · rw [ite_eq_left ok]
    exact iff_of_true (Nat.factorial_pos _) ((consistency attach faces c (refs c) x).mp ok)
  · rw [ite_eq_right ok]
    exact iff_of_false (by decide) (fun h => ok ((consistency attach faces c (refs c) x).mpr h))

private instance [Fintype C] (x : S → Axis) : Decidable (Compatible attach faces refs x) := by
  unfold Compatible
  infer_instance

include roots paths used in
open scoped Classical in
theorem all_count [Fintype S] [Fintype C] :
    Fintype.card (Solution (joined attach faces)) =
      Fintype.card {x : S → Axis // Compatible attach faces refs x} *
      ∏ c : C, (3-(univ.image (fun b : B c => (refs c).val (.inl b))).card).factorial := by
  classical
  let mult (c : C) := (3-(univ.image (fun b : B c => (refs c).val (.inl b))).card).factorial
  have localCount (x : S → Axis) (c : C) : Fintype.card (Extension attach faces x c) =
      if ∀ b d, (refs c).val (.inl b)=(refs c).val (.inl d) ↔ x (attach c b)=x (attach c d)
      then mult c else 0 := by
    rw [count attach faces c (refs c) x (roots c) (paths c) (used c),trace_width]
    simp only [consistency,mult]
  rw [←Fintype.card_congr (assignments attach faces),Fintype.card_sigma]
  simp only [Fintype.card_pi,localCount,Fintype.prod_ite_zero]
  rw [←sum_filter,sum_const]
  simp only [nsmul_eq_mul,Fintype.card_subtype,mult]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBoundaryTrace
