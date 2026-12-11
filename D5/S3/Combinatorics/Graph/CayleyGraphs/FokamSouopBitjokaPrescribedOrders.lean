/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Finite quotient test for induced Cayley embeddings with prescribed orders. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel

/-!
For Problem 4 of Fokam Souop and Bitjoka (arXiv:2611.38617v1), the relations of a
rooted walk presentation can be imposed inside the product of the prescribed cyclic
groups. The resulting quotient tests exact orders, distinct inverse classes, vertex
separation and inducedness.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaPrescribedOrders

open scoped BigOperators

universe u v

variable {V : Type u} {I : Type v} {G : SimpleGraph V}

/-- An ordered adjacent pair. -/
abbrev Arc (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

/-- Reverse an ordered adjacent pair. -/
def Arc.reverse (a : Arc G) : Arc G := ⟨(a.1.2, a.1.1), a.2.symm⟩

/-- A partition of the undirected edges into nonempty classes indexed by `I`. -/
structure EdgeClasses (G : SimpleGraph V) (I : Type v) where
  classOf : Arc G → I
  reverse_class (a : Arc G) : classOf a.reverse = classOf a
  onto : Function.Surjective classOf

/-- The two arcs of every edge have opposite directions. -/
structure Orientation (G : SimpleGraph V) where
  forward : Arc G → Bool
  reverse_forward (a : Arc G) : forward a.reverse = !(forward a)

instance [Finite V] : Finite (Orientation G) :=
  Finite.of_injective Orientation.forward (by rintro ⟨a, ha⟩ ⟨b, hb⟩ rfl; rfl)

/-- Both signs of a generator, with a single value at order two. -/
def Signed {A : Type*} [Neg A] (x g : A) : Prop := x = g ∨ x = -g

/-- The positive or negative value selected by the direction bit. -/
def signedValue {A : Type*} [Neg A] (positive : Bool) (g : A) : A :=
  if positive then g else -g

private theorem signedValue_signed {A : Type*} [Neg A] (b : Bool) (g : A) :
    Signed (signedValue b g) g := by
  cases b <;> simp [Signed, signedValue]

/-- An induced Cayley embedding whose inverse generator classes give the given partition. -/
structure Realization (C : EdgeClasses G I) (m : I → ℕ) (A : Type*) [AddCommGroup A] where
  generator : I → A
  embedding : G ↪g SimpleGraph.addCayley (Set.range generator)
  order (i : I) : addOrderOf (generator i) = m i
  distinct {i j : I} : i ≠ j → ¬ Signed (generator i) (generator j)
  edge (a : Arc G) : Signed (embedding a.1.2 - embedding a.1.1) (generator (C.classOf a))

private theorem cayley_adj_iff_signed {A : Type*} [AddCommGroup A]
    (g : I → A) (x y : A) :
    (SimpleGraph.addCayley (Set.range g)).Adj x y ↔ x ≠ y ∧ ∃ i, Signed (y - x) (g i) := by
  rw [SimpleGraph.addCayley_adj]
  refine and_congr_right fun _ => ?_
  have hxy : -x + y = y - x := by abel
  have hyx : -y + x = -(y - x) := by abel
  simp only [Set.mem_range, hxy, hyx, Signed, exists_or]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, neg_eq_iff_eq_neg.mp hi.symm⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, (neg_eq_iff_eq_neg.mpr hi).symm⟩

variable (m : I → ℕ)

/-- Product of the given cyclic groups. -/
abbrev Product := (i : I) → ZMod (m i)

instance [Finite I] [∀ i, NeZero (m i)] : Finite (Product m) := inferInstance

/-- The unit vector in coordinate `i`. -/
def basis [DecidableEq I] (i : I) : Product m := Pi.single i 1

variable {m} [DecidableEq I] (C : EdgeClasses G I) (o : Orientation G)

/-- The signed coordinate increment assigned to one arc. -/
def arcStep (a : Arc G) : Product m :=
  signedValue (o.forward a) (basis m (C.classOf a))

/-- Sum of the signed coordinate vectors along a walk. -/
def walkSum {u w : V} (p : G.Walk u w) : Product m :=
  match p with
  | .nil => 0
  | .cons h q => arcStep (m := m) C o ⟨(_, _), h⟩ + walkSum q

variable {root : V} (paths : ∀ w, G.Walk root w)

/-- The discrepancy between the two walk labels and the increment on an arc. -/
def relationVector (a : Arc G) : Product m :=
  walkSum C o (paths a.1.2) - walkSum C o (paths a.1.1) - arcStep C o a

/-- Relations forcing the chosen walk labels to realize every arc. -/
def relations : AddSubgroup (Product m) :=
  AddSubgroup.closure (Set.range (relationVector C o paths))

private theorem mem_relations_iff [Fintype I] [Fintype (Arc G)] [∀ i, NeZero (m i)]
    (x : Product m) :
    x ∈ relations C o paths ↔
      ∃ c : Arc G → Fin (∏ i, m i), x = ∑ a, (c a).val • relationVector C o paths a := by
  rw [relations, AddSubgroup.mem_closure_range_iff_of_fintype]
  let n := ∏ i, m i
  have hn : 0 < n := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i))
  have kill (y : Product m) : (n : ℤ) • y = 0 := by
    rw [natCast_zsmul]
    funext i
    change n • y i = 0
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n (m i)).mpr
      (Finset.dvd_prod_of_mem m (Finset.mem_univ i)), zero_mul]
  constructor
  · rintro ⟨c, rfl⟩
    let b (a : Arc G) : Fin n :=
      ⟨(c a % (n : ℤ)).toNat, by
        have h := Int.emod_lt_of_pos (c a) (by exact_mod_cast hn : 0 < (n : ℤ))
        omega⟩
    refine ⟨b, Finset.sum_congr rfl fun a _ => ?_⟩
    let y := relationVector (m := m) C o paths a
    change c a • y = (b a).val • y
    have hb : ((b a).val : ℤ) = c a % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))
    rw [← natCast_zsmul, hb]
    calc
      c a • y = (c a % (n : ℤ) + (n : ℤ) * (c a / (n : ℤ))) • y := by
        rw [Int.emod_add_mul_ediv]
      _ = (c a % (n : ℤ)) • y := by rw [add_zsmul, mul_comm, mul_zsmul, kill, smul_zero, add_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨fun a => (c a).val, by simp only [natCast_zsmul]⟩

/-- Check membership in the relation subgroup by searching bounded coefficient vectors. -/
private def decideRelation [Fintype I] [Fintype (Arc G)] [DecidableEq (Arc G)] [∀ i, NeZero (m i)]
    (x : Product m) : Decidable (x ∈ relations C o paths) :=
  decidable_of_iff
    (∃ c : Arc G → Fin (∏ i, m i), x = ∑ a, (c a).val • relationVector C o paths a)
    (by exact (mem_relations_iff C o paths x).symm)

/-- The finite candidate host attached to one orientation. -/
abbrev Candidate := Product m ⧸ relations C o paths

/-- The class of the coordinate unit vector. -/
def candidateGenerator (i : I) : Candidate (m := m) C o paths :=
  QuotientAddGroup.mk' _ (basis m i)

/-- The class of the chosen walk sum. -/
def candidateLabel (w : V) : Candidate (m := m) C o paths :=
  QuotientAddGroup.mk' _ (walkSum C o (paths w))

private theorem candidate_edge (a : Arc G) :
    candidateLabel C o paths a.1.2 - candidateLabel C o paths a.1.1 =
      signedValue (o.forward a) (candidateGenerator (m := m) C o paths (C.classOf a)) := by
  let q := QuotientAddGroup.mk' (relations (m := m) C o paths)
  have h : q (walkSum C o (paths a.1.2) - walkSum C o (paths a.1.1) - arcStep C o a) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨a, rfl⟩)
  have h' := sub_eq_zero.mp (by simpa only [map_sub] using h)
  change q _ - q _ = _
  rw [h']
  cases hsign : o.forward a <;> simp [arcStep, candidateGenerator, signedValue, hsign, q]

/-- The exact order, inverse-class, vertex and nonedge tests in the candidate host. -/
structure Passes : Prop where
  order (i : I) : addOrderOf (candidateGenerator (m := m) C o paths i) = m i
  distinct {i j : I} : i ≠ j →
    ¬ Signed (candidateGenerator (m := m) C o paths i) (candidateGenerator C o paths j)
  injective : Function.Injective (candidateLabel (m := m) C o paths)
  nonedge {u w : V} : u ≠ w → ¬ G.Adj u w → ∀ i,
    ¬ Signed (candidateLabel (m := m) C o paths w - candidateLabel C o paths u)
      (candidateGenerator C o paths i)

private def realizationOfPasses (h : Passes (m := m) C o paths) :
    Realization C m (Candidate (m := m) C o paths) where
  generator := candidateGenerator C o paths
  embedding := {
    toEmbedding := ⟨candidateLabel C o paths, h.injective⟩
    map_rel_iff' := by
      intro u w
      change (SimpleGraph.addCayley _).Adj (candidateLabel C o paths u)
        (candidateLabel C o paths w) ↔ G.Adj u w
      rw [cayley_adj_iff_signed]
      constructor
      · rintro ⟨hne, i, hi⟩
        by_contra hnot
        exact h.nonedge (fun huw => hne (congrArg _ huw)) hnot i hi
      · intro ha
        refine ⟨fun heq => ha.ne (h.injective heq), C.classOf ⟨(u, w), ha⟩, ?_⟩
        rw [candidate_edge C o paths ⟨(u, w), ha⟩]
        exact signedValue_signed _ _ }
  order := h.order
  distinct := h.distinct
  edge a := by
    change Signed (candidateLabel C o paths a.1.2 - candidateLabel C o paths a.1.1) _
    rw [candidate_edge C o paths a]
    exact signedValue_signed _ _

variable {C o paths} {A : Type*} [AddCommGroup A]

private theorem map_signed {B : Type*} [AddCommGroup B] (f : A →+ B) {x g : A}
    (h : Signed x g) : Signed (f x) (f g) := by
  rcases h with h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (by rw [h, map_neg])

private theorem signedValue_map {B : Type*} [AddCommGroup B] (f : A →+ B)
    (b : Bool) (x : A) : f (signedValue b x) = signedValue b (f x) := by
  cases b <;> simp [signedValue]

variable (r : Realization C m A)

/-- Use a vertex ranking to orient a pair when either sign would give its increment. -/
private noncomputable def orientationOf [Fintype V] : Orientation G := by
  classical
  let rank := Fintype.equivFin V
  let positive (a : Arc G) :=
    decide (r.embedding a.1.2 - r.embedding a.1.1 = r.generator (C.classOf a))
  let dir (a : Arc G) :=
    if rank a.1.1 < rank a.1.2 then positive a else !(positive a.reverse)
  refine ⟨dir, fun a => ?_⟩
  change (if rank a.1.2 < rank a.1.1 then positive a.reverse else !positive a) =
    !(if rank a.1.1 < rank a.1.2 then positive a else !positive a.reverse)
  rcases lt_or_gt_of_ne (fun heq => a.2.ne (rank.injective heq)) with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

omit [DecidableEq I] in
private theorem orientationOf_edge [Fintype V] (a : Arc G) :
    signedValue ((orientationOf r).forward a) (r.generator (C.classOf a)) =
      r.embedding a.1.2 - r.embedding a.1.1 := by
  classical
  let rank := Fintype.equivFin V
  let d := r.embedding a.1.2 - r.embedding a.1.1
  let g := r.generator (C.classOf a)
  change signedValue (if rank a.1.1 < rank a.1.2 then decide (d = g) else
    !(decide (r.embedding a.1.1 - r.embedding a.1.2 = r.generator (C.classOf a.reverse)))) g = d
  have hr : r.embedding a.1.1 - r.embedding a.1.2 = r.generator (C.classOf a.reverse) ↔
      d = -g := by
    rw [C.reverse_class, ← neg_sub]
    exact neg_eq_iff_eq_neg
  rw [show decide (_ = r.generator (C.classOf a.reverse)) = decide (d = -g) from
    congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext hr)]
  have he : d = g ∨ d = -g := r.edge a
  split
  · by_cases hp : d = g
    · simp [signedValue, hp]
    · rw [show decide (d = g) = false by simp [hp]]
      exact (he.resolve_left hp).symm
  · by_cases hn : d = -g
    · simp [signedValue, hn]
    · rw [show decide (d = -g) = false by simp [hn]]
      exact (he.resolve_right hn).symm

variable [Fintype I]

private def coordinateHom (i : I) : ZMod (m i) →+ A :=
  ZMod.lift (m i) ⟨zmultiplesHom A (r.generator i), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← r.order i, addOrderOf_nsmul_eq_zero]⟩

omit [DecidableEq I] [Fintype I] in
private theorem coordinateHom_one (i : I) : coordinateHom r i 1 = r.generator i := by
  rw [coordinateHom, ← Int.cast_one, ZMod.lift_coe]
  simp

private def productHom : Product m →+ A where
  toFun x := ∑ i, coordinateHom r i (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

private theorem productHom_basis (i : I) : productHom r (basis m i) = r.generator i := by
  change (∑ j, coordinateHom r j (Pi.single (M := fun j => ZMod (m j)) i 1 j)) = _
  rw [Finset.sum_eq_single i, Pi.single_eq_same, coordinateHom_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

private theorem productHom_step [Fintype V] (a : Arc G) :
    productHom r (arcStep C (orientationOf r) a) = r.embedding a.1.2 - r.embedding a.1.1 := by
  rw [arcStep, signedValue_map, productHom_basis, orientationOf_edge]

private theorem productHom_walk [Fintype V] {u w : V} (p : G.Walk u w) :
    productHom r (walkSum C (orientationOf r) p) = r.embedding w - r.embedding u := by
  induction p with
  | nil => simp [walkSum]
  | @cons u v w h p ih =>
    rw [walkSum, map_add, productHom_step, ih]
    abel

private theorem relations_le_ker [Fintype V] :
    relations C (orientationOf r) paths ≤ (productHom r).ker := by
  rw [relations, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  change (productHom r) (relationVector C (orientationOf r) paths a) = 0
  rw [relationVector, map_sub, map_sub, productHom_walk, productHom_walk, productHom_step]
  abel

omit [Fintype I] in
private theorem candidateGenerator_order_dvd (i : I) :
    addOrderOf (candidateGenerator (m := m) C o paths i) ∣ m i := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [candidateGenerator, ← map_nsmul]
  suffices h : m i • basis m i = 0 by rw [h, map_zero]
  funext j
  change m i • Pi.single (M := fun j => ZMod (m j)) i 1 j = 0
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  · simp [Pi.single_eq_of_ne h]

omit [Fintype I] in
private theorem passesOfRealization [Fintype V] [Finite I] :
    Passes (m := m) C (orientationOf r) paths := by
  let : Fintype I := Fintype.ofFinite I
  let f := QuotientAddGroup.lift _ (productHom r) (relations_le_ker (paths := paths) r)
  have hg (i : I) : f (candidateGenerator C (orientationOf r) paths i) = r.generator i :=
    productHom_basis r i
  have hx (w : V) : f (candidateLabel C (orientationOf r) paths w) =
      r.embedding w - r.embedding root := productHom_walk r (paths w)
  constructor
  · intro i
    apply Nat.dvd_antisymm
      (candidateGenerator_order_dvd (C := C) (o := orientationOf r) (paths := paths) i)
    rw [← r.order i, ← hg i]
    exact addOrderOf_map_dvd f _
  · intro i j hij he
    apply r.distinct hij
    simpa only [hg] using map_signed f he
  · intro u w he
    apply r.embedding.injective
    exact sub_left_injective (by simpa only [hx] using congrArg f he)
  · intro u w huw hn i he
    apply hn
    apply r.embedding.map_rel_iff.mp
    apply (cayley_adj_iff_signed _ _ _).mpr
    refine ⟨fun h => huw (r.embedding.injective h), i, ?_⟩
    have h := map_signed f he
    rwa [map_sub, hx, hx, hg, sub_sub_sub_cancel_right] at h

/-- Choose walks from one root using connectedness. The criterion works for any such choice. -/
noncomputable def rootedWalks (hG : G.Connected) (root : V) (w : V) : G.Walk root w :=
  Classical.choice (hG root w)

omit [Fintype I] in
/-- A finite abelian Cayley host realizes the partition with the given orders exactly when
some orientation passes the tests in its explicit quotient. The criterion works for arbitrary
edge partitions, so includes the degree-restricted partitions of the source problem. -/
theorem result [Finite V] [Finite I] (C : EdgeClasses G I) (m : I → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hG : G.Connected) (root : V) (walks : ∀ w, G.Walk root w := rootedWalks hG root) :
    (∃ (A : Type v) (_ : AddCommGroup A), Finite A ∧ Nonempty (Realization C m A)) ↔
      ∃ o : Orientation G, Passes (m := m) C o walks := by
  let : Fintype V := Fintype.ofFinite V
  let (i : I) : NeZero (m i) := ⟨by have := hm i; omega⟩
  constructor
  · rintro ⟨A, _, _, ⟨r⟩⟩
    exact ⟨orientationOf r, passesOfRealization r⟩
  · rintro ⟨o, ho⟩
    exact ⟨Candidate (m := m) C o walks, inferInstance, inferInstance,
      ⟨realizationOfPasses C o walks ho⟩⟩

section Triangle

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

private def triangleClasses : EdgeClasses triangle Unit where
  classOf _ := ()
  reverse_class _ := rfl
  onto _ := ⟨⟨(0, 1), by decide⟩, rfl⟩

private def triangleWalks (w : Fin 3) : triangle.Walk 0 w :=
  if h : w = 0 then h.symm ▸ .nil else .cons (Ne.symm h) .nil

private def triangleOrientation : Orientation triangle where
  forward a := decide (a.1.2 - a.1.1 = 1)
  reverse_forward := by
    rintro ⟨⟨u, w⟩, h⟩
    change u ≠ w at h
    change decide (u - w = 1) = !(decide (w - u = 1))
    decide +revert

/-- A one-class triangle passes the quotient criterion at order three. -/
example : ∃ o : Orientation triangle, Passes (m := fun _ => 3) triangleClasses o triangleWalks := by
  have hmem : basis (fun _ : Unit => 3) () ∉
      relations triangleClasses triangleOrientation triangleWalks := by
    refine @of_decide_eq_false _
      (decideRelation triangleClasses triangleOrientation triangleWalks _) ?_
    decide +kernel
  let g := candidateGenerator (m := fun _ => 3) triangleClasses triangleOrientation triangleWalks ()
  have hg : g ≠ 0 := fun h => hmem ((QuotientAddGroup.eq_zero_iff _).mp h)
  refine ⟨triangleOrientation, ?_⟩
  constructor
  · intro i
    cases i
    exact ((Nat.dvd_prime Nat.prime_three).mp (candidateGenerator_order_dvd (i := ()))).resolve_left
      (fun h => hg (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact fun hij => (hij (Subsingleton.elim _ _)).elim
  · intro u w heq
    by_contra hne
    have h := candidate_edge (m := fun _ => 3)
      triangleClasses triangleOrientation triangleWalks ⟨(u, w), hne⟩
    change candidateLabel triangleClasses triangleOrientation triangleWalks w -
      candidateLabel triangleClasses triangleOrientation triangleWalks u =
        signedValue (triangleOrientation.forward ⟨(u, w), hne⟩) g at h
    rw [heq, sub_self] at h
    exact hg (by cases hsign : triangleOrientation.forward ⟨(u, w), hne⟩ <;>
      simpa [signedValue, hsign] using h.symm)
  · exact fun hne hn => (hn hne).elim

/-- At order four the signed differences around the triangle cannot sum to zero. -/
example : ¬ ∃ o : Orientation triangle,
    Passes (m := fun _ => 4) triangleClasses o triangleWalks := by
  rintro ⟨o, h⟩
  let g := candidateGenerator (m := fun _ => 4) triangleClasses o triangleWalks ()
  let d (u w : Fin 3) :=
    candidateLabel (m := fun _ => 4) triangleClasses o triangleWalks w -
      candidateLabel triangleClasses o triangleWalks u
  have hcycle : d 0 1 + d 1 2 + d 2 0 = 0 := by dsimp [d]; abel
  have hs {u w : Fin 3} (hne : u ≠ w) : Signed (d u w) g := by
    dsimp [d, g]
    rw [candidate_edge triangleClasses o triangleWalks ⟨(u, w), hne⟩]
    exact signedValue_signed _ _
  have hg4 : addOrderOf g = 4 := h.order ()
  have h4 : (4 : ℕ) • g = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hg4]
  have h22 : (2 : ℕ) • g + (2 : ℕ) • g = 0 := by rwa [← add_nsmul]
  have h2neg : -((2 : ℕ) • g) = (2 : ℕ) • g := (neg_eq_of_add_eq_zero_left h22).symm
  have twice {x} (hx : Signed x g) : 2 • x = 2 • g := by
    rcases hx with hx | hx
    · rw [hx]
    · rw [hx, smul_neg, h2neg]
  have h6 : 6 • g = 0 := calc
    _ = 2 • g + 2 • g + 2 • g := by simp only [← add_nsmul]
    _ = 2 • (d 0 1 + d 1 2 + d 2 0) := by
      rw [nsmul_add, nsmul_add, twice (hs (by decide : (0 : Fin 3) ≠ 1)),
        twice (hs (by decide : (1 : Fin 3) ≠ 2)), twice (hs (by decide : (2 : Fin 3) ≠ 0))]
    _ = 0 := by simp [hcycle]
  have hbad := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h6
  rw [hg4] at hbad
  exact (by decide : ¬ 4 ∣ 6) hbad

end Triangle

#print axioms result

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaPrescribedOrders
