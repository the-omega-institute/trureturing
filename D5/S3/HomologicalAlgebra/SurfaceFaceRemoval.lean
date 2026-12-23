/- GID: D5/S3/HomologicalAlgebra/SurfaceFaceRemoval
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceFaceRemoval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Curls sum to zero on linked faces, and removed faces classify the new closed cochains. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-!
A cellulated closed surface enters through its edges and faces. Every edge records the face
on its left and the face on its right. Nothing else is assumed, so the first section holds
for every finite directed multigraph with vertex set the faces. The curl of an edge cochain
at a face adds the values of the edges with that left face and subtracts the values of the
edges with that right face. Coefficients lie in any additive commutative group.

The last section treats the bipyramid over an `n`-cycle. It has two poles, `n` rim vertices,
`3 * n` edges and `2 * n` triangles. For `n = 4` it is the octahedron. For `n = 1` and
`n = 2` it is a cell structure on the sphere with repeated vertices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HomologicalAlgebra.SurfaceFaceRemoval

section Surface

variable {E F A : Type*} [Fintype E] [DecidableEq F] [AddCommGroup A]

/-- The signed sum of an edge cochain around each face. -/
def curl (left right : E → F) : (E → A) →+ (F → A) where
  toFun c f := ∑ e, ((if left e = f then c e else 0) - (if right e = f then c e else 0))
  map_zero' := by ext; simp
  map_add' c d := by
    ext f
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> abel

/-- Two faces are linked when a finite chain of shared edges joins them. -/
def linked (left right : E → F) : Setoid F :=
  Relation.EqvGen.setoid fun f g => ∃ e, left e = f ∧ right e = g

/-- Edge cochains whose curl vanishes on every face outside `S`. -/
def closedOff (left right : E → F) (S : Set F) : AddSubgroup (E → A) where
  carrier := {c | ∀ f, f ∉ S → curl left right c f = 0}
  zero_mem' := by intro f _; simp
  add_mem' := by
    intro c d hc hd f hf
    rw [map_add, Pi.add_apply, hc f hf, hd f hf, add_zero]
  neg_mem' := by
    intro c hc f hf
    rw [map_neg, Pi.neg_apply, hc f hf, neg_zero]

/-- A chain of faces carries a cochain whose curl moves one coefficient from end to end. -/
private theorem exists_transport (left right : E → F) (x : A) {f g : F}
    (h : linked left right f g) :
    ∃ c : E → A, curl left right c = Pi.single f x - Pi.single g x := by
  classical
  induction h with
  | rel f g h =>
    obtain ⟨e, rfl, rfl⟩ := h
    refine ⟨Pi.single e x, ?_⟩
    ext f
    change ∑ e', _ = _
    rw [Finset.sum_eq_single e]
    · simp [Pi.single_apply, eq_comm]
    · intro e' _ he
      simp [Pi.single_eq_of_ne he]
    · simp
  | refl f => exact ⟨0, by simp⟩
  | symm f g _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨-c, by rw [map_neg, hc, neg_sub]⟩
  | trans f g k _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c + d, by rw [map_add, hc, hd, sub_add_sub_cancel]⟩

open Classical in
/-- A face function is a curl exactly when it sums to zero over every linked class of faces. -/
theorem mem_range_curl_iff [Fintype F] (left right : E → F) (v : F → A) :
    v ∈ (curl left right : (E → A) →+ (F → A)).range ↔
      ∀ f, ∑ g with linked left right f g, v g = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ f
    change ∑ g with _, ∑ e, _ = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have he : linked left right f (left e) ↔ linked left right f (right e) := by
      have h : linked left right (left e) (right e) := Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩
      exact ⟨fun k => (linked left right).trans k h,
        fun k => (linked left right).trans k ((linked left right).symm h)⟩
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [he]
  · intro h
    let s := linked left right
    let r : F → F := fun f => (Quotient.mk s f).out
    have hr (f : F) : s f (r f) := s.symm (Quotient.mk_out (s := s) f)
    choose c hc using fun f => exists_transport left right (v f) (hr f)
    refine ⟨∑ f, c f, ?_⟩
    rw [map_sum]
    simp_rw [hc]
    rw [Finset.sum_sub_distrib, Finset.univ_sum_single]
    suffices hz : ∑ f, Pi.single (r f) (v f) = (0 : F → A) by rw [hz, sub_zero]
    ext g
    rw [Finset.sum_apply, Pi.zero_apply]
    simp_rw [Pi.single_apply]
    rw [← Finset.sum_filter]
    by_cases hg : r g = g
    · rw [← h g]
      refine Finset.sum_congr (Finset.filter_congr fun f _ => ?_) fun _ _ => rfl
      constructor
      · intro hf
        exact s.symm (hf ▸ hr f)
      · intro hf
        have : r g = r f := congrArg Quotient.out (Quotient.sound (s := s) hf)
        exact hg.symm.trans this
    · refine Finset.sum_eq_zero fun f hf => (hg ?_).elim
      have hf : g = r f := (Finset.mem_filter.mp hf).2
      have : r g = r f := by
        rw [hf]
        exact congrArg Quotient.out (Quotient.sound (s := s) (s.symm (hr f)))
      exact this.trans hf.symm

/-- The additive relations between the face equations are exactly the weights that agree on
linked faces. The weights are homomorphisms into any additive commutative group. On a connected
surface every relation is one homomorphism applied to the sum of all equations. -/
theorem curl_relation_iff {B : Type*} [AddCommGroup B] [Fintype F] (left right : E → F)
    (a : F → A →+ B) :
    (∀ c : E → A, ∑ f, a f (curl left right c f) = 0) ↔
      ∀ f g, linked left right f g → a f = a g := by
  have ai (f : F) (p : Prop) [Decidable p] (y : A) :
      a f (if p then y else 0) = if p then a f y else 0 := by split_ifs <;> simp
  constructor
  · intro h f g hfg
    ext x
    obtain ⟨c, hc⟩ := exists_transport left right x hfg
    have hs := h c
    simp only [hc, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, Pi.single_apply, ai,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
    exact sub_eq_zero.mp hs
  · intro h c
    change ∑ f, a f (∑ e, _) = 0
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have he : a (left e) = a (right e) := h _ _ (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)
    simp only [map_sub, ai, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [he, sub_self]

open Classical in
/-- Face functions supported on `S` with zero sum on every linked class. -/
def balanced [Fintype F] (left right : E → F) (S : Set F) : AddSubgroup (F → A) where
  carrier := {v | (∀ f, f ∉ S → v f = 0) ∧ ∀ f, ∑ g with linked left right f g, v g = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun f hf => by simp [h1 f hf, h3 f hf], fun f => by
      simp only [Pi.add_apply, Finset.sum_add_distrib, h2 f, h4 f, add_zero]⟩
  neg_mem' := by
    rintro v ⟨h1, h2⟩
    exact ⟨fun f hf => by simp [h1 f hf], fun f => by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, h2 f, neg_zero]⟩

/-- Remove any set `S` of faces. Modulo closed cochains, the cochains with zero curl off `S`
are classified by their curl, and the curls that occur are the functions supported on `S`
with zero sum on every linked class. No connectedness is assumed. -/
theorem removed_faces_classification [Fintype F] (left right : E → F) (S : Set F) :
    ∃ φ : (closedOff left right S : AddSubgroup (E → A)) ⧸
        (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf (closedOff left right S) ≃+
          (balanced left right S : AddSubgroup (F → A)),
      ∀ c : (closedOff left right S : AddSubgroup (E → A)),
        (φ (QuotientAddGroup.mk c) : F → A) = curl left right (c : E → A) := by
  let ρ : (closedOff left right S : AddSubgroup (E → A)) →+
      (balanced left right S : AddSubgroup (F → A)) :=
    ((curl left right).comp (closedOff left right S).subtype).codRestrict _ fun c =>
      ⟨c.property, (mem_range_curl_iff left right _).mp ⟨_, rfl⟩⟩
  have hker : (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf
      (closedOff left right S) = ρ.ker := by
    ext c
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    exact (Subtype.ext_iff (a1 := ρ c) (a2 := 0)).symm
  have hsurj : Function.Surjective ρ := by
    rintro ⟨v, hv⟩
    obtain ⟨c, hc⟩ := (mem_range_curl_iff left right v).mpr hv.2
    exact ⟨⟨c, fun f hf => by rw [hc]; exact hv.1 f hf⟩, Subtype.ext hc⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ρ hsurj), fun _ => rfl⟩

/-- On a connected surface the curls are the functions of total sum zero. -/
private theorem mem_range_curl_iff_sum [Fintype F] (left right : E → F)
    (conn : ∀ f g, linked left right f g) (v : F → A) :
    v ∈ (curl left right : (E → A) →+ (F → A)).range ↔ ∑ f, v f = 0 := by
  classical
  rw [mem_range_curl_iff]
  simp only [conn, Finset.filter_true]
  refine ⟨fun h => ?_, fun h _ => h⟩
  rcases isEmpty_or_nonempty F with _ | ⟨⟨f⟩⟩
  · simp
  · exact h f

/-- A connected surface with finitely many edges has finitely many faces. -/
private theorem finite_of_linked {E F : Type*} [Fintype E] (left right : E → F)
    (conn : ∀ f g, linked left right f g)
    (f₀ : F) : Finite F := by
  let T : Set F := Set.range left ∪ Set.range right ∪ {f₀}
  have key : ∀ f g, linked left right f g → (f ∈ T ↔ g ∈ T) := by
    intro f g h
    induction h with
    | rel f g h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact iff_of_true (.inl (.inl ⟨e, rfl⟩)) (.inl (.inr ⟨e, rfl⟩))
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g k _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hT : T.Finite :=
    ((Set.finite_range left).union (Set.finite_range right)).union (Set.finite_singleton f₀)
  exact Set.finite_univ_iff.mp (hT.subset fun f _ => (key f₀ f (conn _ _)).mp (.inr rfl))

/-- On a connected surface choose one removed face `f₀`. The curls at the other removed faces
can then be prescribed freely and determine the class. -/
theorem removed_faces_equiv (left right : E → F)
    (conn : ∀ f g, linked left right f g) (S : Set F) (f₀ : F) (hf₀ : f₀ ∈ S) :
    ∃ φ : (closedOff left right S : AddSubgroup (E → A)) ⧸
        (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf (closedOff left right S) ≃+
          ({f // f ∈ S ∧ f ≠ f₀} → A),
      ∀ (c : (closedOff left right S : AddSubgroup (E → A))) f,
        φ (QuotientAddGroup.mk c) f = curl left right (c : E → A) f := by
  classical
  have : Finite F := finite_of_linked left right conn f₀
  have : Fintype F := Fintype.ofFinite F
  let ρ : (closedOff left right S : AddSubgroup (E → A)) →+ ({f // f ∈ S ∧ f ≠ f₀} → A) :=
    { toFun := fun c f => curl left right (c : E → A) f
      map_zero' := by ext; simp
      map_add' := fun c d => by ext; simp }
  have hker : (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf
      (closedOff left right S) = ρ.ker := by
    ext c
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    constructor
    · intro h
      ext f
      exact congrFun h f
    · intro h
      have hne (f : F) (hf : f ≠ f₀) : curl left right (c : E → A) f = 0 := by
        by_cases hS : f ∈ S
        · exact congrFun h ⟨f, hS, hf⟩
        · exact c.property f hS
      have hsum := (mem_range_curl_iff_sum left right conn _).mp ⟨(c : E → A), rfl⟩
      rw [Finset.sum_eq_single f₀ (fun f _ hf => hne f hf) (by simp)] at hsum
      ext f
      by_cases hf : f = f₀
      · exact hf ▸ hsum
      · exact hne f hf
  have hsurj : Function.Surjective ρ := by
    intro v
    let w : F → A := fun f => if h : f ∈ S ∧ f ≠ f₀ then v ⟨f, h⟩ else 0
    have hw₀ : w f₀ = 0 := dite_eq_right fun h => h.2 rfl
    obtain ⟨c, hc⟩ := (mem_range_curl_iff_sum left right conn (w - Pi.single f₀ (∑ f, w f))).mpr
      (by simp)
    refine ⟨⟨c, fun f hf => ?_⟩, ?_⟩
    · have hne : f ≠ f₀ := fun h => hf (h ▸ hf₀)
      rw [hc, Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero]
      exact dite_eq_right fun h => hf h.1
    · ext f
      change curl left right c f = v f
      rw [hc, Pi.sub_apply, Pi.single_eq_of_ne f.property.2, sub_zero]
      exact dite_eq_left f.property
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ρ hsurj), fun _ _ => rfl⟩

end Surface

section Bipyramid

variable (n : ℕ)

/-- The two poles and the rim vertices. -/
abbrev Vertex := Bool ⊕ ZMod n

/-- Rim edges from `i` to `i + 1`, and edges from a pole to a rim vertex. -/
abbrev Edge := ZMod n ⊕ (Bool × ZMod n)

/-- The triangle spanned by a pole and the rim edge starting at `i`. -/
abbrev Face := Bool × ZMod n

/-- The face on the left of each oriented edge. -/
def leftFace : Edge n → Face n
  | .inl i => (false, i)
  | .inr (false, i) => (false, i)
  | .inr (true, i) => (true, i - 1)

/-- The face on the right of each oriented edge. -/
def rightFace : Edge n → Face n
  | .inl i => (true, i)
  | .inr (false, i) => (false, i - 1)
  | .inr (true, i) => (true, i)

/-- The difference of a vertex function along each oriented edge. -/
def gradient (A : Type*) [AddCommGroup A] : (Vertex n → A) →+ (Edge n → A) where
  toFun g
    | .inl i => g (.inr (i + 1)) - g (.inr i)
    | .inr (b, i) => g (.inr i) - g (.inl b)
  map_zero' := by ext (i | ⟨b, i⟩) <;> simp
  map_add' g h := by ext (i | ⟨b, i⟩) <;> simp <;> abel

variable [NeZero n] {A : Type*} [AddCommGroup A]

private theorem curl_false (c : Edge n → A) (i : ZMod n) :
    curl (leftFace n) (rightFace n) c (false, i) =
      c (.inl i) + c (.inr (false, i)) - c (.inr (false, i + 1)) := by
  change ∑ e, _ = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, leftFace, rightFace, sub_eq_iff_eq_add]

private theorem curl_true (c : Edge n → A) (i : ZMod n) :
    curl (leftFace n) (rightFace n) c (true, i) =
      c (.inr (true, i + 1)) - c (.inl i) - c (.inr (true, i)) := by
  change ∑ e, _ = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, leftFace, rightFace, sub_eq_iff_eq_add]

private theorem cycle_induction {P : ZMod n → Prop} (h0 : P 0) (hs : ∀ i, P i → P (i + 1)) :
    ∀ i, P i := by
  intro i
  rw [← ZMod.natCast_zmod_val i]
  induction i.val with
  | zero => simpa using h0
  | succ k ih => simpa using hs _ ih

private theorem bipyramid_linked (f g : Face n) : linked (leftFace n) (rightFace n) f g := by
  let s := linked (leftFace n) (rightFace n)
  have step (e : Edge n) : s (leftFace n e) (rightFace n e) :=
    Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩
  have rim (i : ZMod n) : s (false, i) (true, i) := step (.inl i)
  have base (i : ZMod n) : s (false, 0) (false, i) := by
    refine cycle_induction n (P := fun i => s (false, 0) (false, i)) (s.refl _) ?_ i
    intro i hi
    have h := step (.inr (false, i + 1))
    simp only [leftFace, rightFace, add_sub_cancel_right] at h
    exact s.trans hi (s.symm h)
  have all : ∀ f : Face n, s (false, 0) f := by
    rintro ⟨_ | _, i⟩
    · exact base i
    · exact s.trans (base i) (rim i)
  exact s.trans (s.symm (all f)) (all g)

/-- A closed cochain has a potential. The value at the second pole can be read along any rim
vertex, because the curls around the rim make all these readings equal. -/
private theorem bipyramid_ker_curl :
    (curl (leftFace n) (rightFace n) : (Edge n → A) →+ (Face n → A)).ker =
      (gradient n A).range := by
  ext c
  constructor
  · intro hc
    have hc : curl (leftFace n) (rightFace n) c = 0 := hc
    have hf (i : ZMod n) : c (.inl i) + c (.inr (false, i)) - c (.inr (false, i + 1)) = 0 := by
      rw [← curl_false, hc, Pi.zero_apply]
    have ht (i : ZMod n) : c (.inr (true, i + 1)) - c (.inl i) - c (.inr (true, i)) = 0 := by
      rw [← curl_true, hc, Pi.zero_apply]
    have hpole : ∀ i, c (.inr (false, i)) - c (.inr (true, i)) =
        c (.inr (false, 0)) - c (.inr (true, 0)) := by
      refine cycle_induction n rfl fun i hi => ?_
      rw [← hi, ← sub_eq_zero.mp (hf i), ← sub_eq_zero.mp (ht i)]
      abel
    refine ⟨Sum.elim (fun b => if b then c (.inr (false, 0)) - c (.inr (true, 0)) else 0)
      (fun i => c (.inr (false, i))), ?_⟩
    ext (i | ⟨_ | _, i⟩)
    · change c (.inr (false, i + 1)) - c (.inr (false, i)) = c (.inl i)
      rw [sub_eq_iff_eq_add]
      exact (sub_eq_zero.mp (hf i)).symm
    · change c (.inr (false, i)) - 0 = _
      exact sub_zero _
    · change c (.inr (false, i)) - (c (.inr (false, 0)) - c (.inr (true, 0))) = _
      rw [← hpole i, sub_sub_cancel]
  · rintro ⟨g, rfl⟩
    change curl _ _ _ = 0
    ext ⟨_ | _, i⟩
    · rw [curl_false]
      change g (.inr (i + 1)) - g (.inr i) + (g (.inr i) - g (.inl false)) -
        (g (.inr (i + 1)) - g (.inl false)) = 0
      abel
    · rw [curl_true]
      change g (.inr (i + 1)) - g (.inl true) - (g (.inr (i + 1)) - g (.inr i)) -
        (g (.inr i) - g (.inl true)) = 0
      abel

/-- The bipyramid over an `n`-cycle has the cochain cohomology of a sphere: gradients vanish
only for constants, closed edge cochains are gradients, and curls have total sum zero. -/
theorem bipyramid_exact :
    (∀ g : Vertex n → A, gradient n A g = 0 ↔ ∃ a, g = fun _ => a) ∧
    (curl (leftFace n) (rightFace n) : (Edge n → A) →+ (Face n → A)).ker =
      (gradient n A).range ∧
    ∀ v : Face n → A,
      v ∈ (curl (leftFace n) (rightFace n) : (Edge n → A) →+ (Face n → A)).range ↔
        ∑ f, v f = 0 := by
  refine ⟨fun g => ⟨fun h => ⟨g (.inr 0), ?_⟩, ?_⟩, bipyramid_ker_curl n,
    mem_range_curl_iff_sum _ _ (bipyramid_linked n)⟩
  · have hp (b : Bool) (i : ZMod n) : g (.inr i) = g (.inl b) :=
      sub_eq_zero.mp (congrFun h (.inr (b, i)))
    ext (b | i)
    · exact (hp b 0).symm
    · exact (hp true i).trans (hp true 0).symm
  · rintro ⟨a, rfl⟩
    ext (i | ⟨b, i⟩) <;> exact sub_self a

/-- Remove a set `S` of triangles from the bipyramid, and let `f₀` be one of them. First
cohomology is then one copy of the coefficients for each further removed triangle, read off
by the curl. In particular one removal creates no class. -/
theorem bipyramid_removed_faces (S : Set (Face n)) (f₀ : Face n) (hf₀ : f₀ ∈ S) :
    ∃ φ : (closedOff (leftFace n) (rightFace n) S : AddSubgroup (Edge n → A)) ⧸
        (gradient n A).range.addSubgroupOf (closedOff (leftFace n) (rightFace n) S) ≃+
          ({f // f ∈ S ∧ f ≠ f₀} → A),
      ∀ (c : (closedOff (leftFace n) (rightFace n) S : AddSubgroup (Edge n → A))) f,
        φ (QuotientAddGroup.mk c) f =
          curl (leftFace n) (rightFace n) (c : Edge n → A) f := by
  rw [← bipyramid_ker_curl]
  exact removed_faces_equiv _ _ (bipyramid_linked n) S f₀ hf₀

end Bipyramid

end D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
