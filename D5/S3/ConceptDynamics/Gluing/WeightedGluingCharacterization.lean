/- GID: D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection]
   utility: none
   digest: Transportation and the four-way weighted gluing characterization. -/

module

public import D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-! The four equivalent properties of Atserias and Kolaitis,
Consistency of Relations over Monoids, arXiv:2312.02023v1, Theorem 3. -/

@[expose] public section

namespace D5.S3.ConceptDynamics.Gluing.WeightedGluingCharacterization

open scoped BigOperators
open D5.S3.ConceptDynamics.Observation.HistoryPayloadFactorization
open D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection
open Omega.Refinement

universe u v k

variable {K : Type k} [AddCommMonoid K]

/-- Balanced vectors of positive dimensions have one exact transportation matrix. -/
def Transportation (K : Type k) [AddCommMonoid K] : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (b : Fin m → K) (c : Fin n → K),
    (∑ i, b i) = ∑ j, c j →
    ∃ d : Fin m → Fin n → K, (∀ i, ∑ j, d i j = b i) ∧ (∀ j, ∑ i, d i j = c j)

/-- The four distinct attributes of the three-edge path. -/
inductive Attribute where
  | a | b | c | d
  deriving DecidableEq

/-- The ordered AB, BC, CD path has three edges and four attributes. -/
def pathScopes (i : Fin 3) : Set Attribute :=
  match i.val with
  | 0 => {x | x = .a ∨ x = .b}
  | 1 => {x | x = .b ∨ x = .c}
  | _ => {x | x = .c ∨ x = .d}

/-- Joint gluing on the literal four-attribute, three-edge path. -/
def PathGluing (K : Type k) [AddCommMonoid K] : Prop :=
  ∀ (Value : Attribute → Type v)
    (R : (i : Fin 3) → Table Value (K := K) (pathScopes i)),
    PairwiseJoint Value R → GlobalJoint Value pathScopes R

private theorem path_running_intersection : ListRunningIntersection pathScopes := by
  intro i hi
  fin_cases i
  · simp at hi
  · refine ⟨0, by decide, ?_⟩
    rintro x hx ⟨j, hj, hxj⟩
    fin_cases j <;> cases x <;> simp_all [pathScopes]
  · refine ⟨1, by decide, ?_⟩
    rintro x hx ⟨j, hj, hxj⟩
    fin_cases j <;> cases x <;> simp_all [pathScopes]

private theorem running_to_path (h : RunningIntersectionGluing.{0, v, k} K) :
    PathGluing.{v, k} K :=
  fun Value R hp => h Attribute Value 3 pathScopes path_running_intersection R hp

private theorem transportation_refinement (h : Transportation K) : BinaryRefinement K := by
  intro a b c d he
  obtain ⟨m, hr, hc⟩ := h 2 2 (by decide) (by decide)
    (fun i => if i = 0 then a else b) (fun j => if j = 0 then c else d)
    (by simpa [Fin.sum_univ_two] using he)
  exact ⟨m 0 0, m 0 1, m 1 0, m 1 1,
    by simpa [Fin.sum_univ_two] using hr 0,
    by simpa [Fin.sum_univ_two] using hr 1,
    by simpa [Fin.sum_univ_two] using hc 0,
    by simpa [Fin.sum_univ_two] using hc 1⟩

section TupleBinding

variable {A B C D : Type v}

private def Domains (A B C D : Type v) : Attribute → Type v
  | .a => A
  | .b => B
  | .c => C
  | .d => D

private def encode (t : A × B × C × D) :
    Assignment (Domains A B C D) (scopeUnion pathScopes) := fun x =>
  match x.val with
  | .a => t.1
  | .b => t.2.1
  | .c => t.2.2.1
  | .d => t.2.2.2

private def decode (x : Assignment (Domains A B C D) (scopeUnion pathScopes)) :
    A × B × C × D :=
  (x ⟨.a, ⟨0, Or.inl rfl⟩⟩, x ⟨.b, ⟨0, Or.inr rfl⟩⟩,
    x ⟨.c, ⟨1, Or.inr rfl⟩⟩, x ⟨.d, ⟨2, Or.inr rfl⟩⟩)

private def readAB (x : Assignment (Domains A B C D) (pathScopes 0)) : A × B :=
  (x ⟨.a, Or.inl rfl⟩, x ⟨.b, Or.inr rfl⟩)

private def readBC (x : Assignment (Domains A B C D) (pathScopes 1)) : B × C :=
  (x ⟨.b, Or.inl rfl⟩, x ⟨.c, Or.inr rfl⟩)

private def readCD (x : Assignment (Domains A B C D) (pathScopes 2)) : C × D :=
  (x ⟨.c, Or.inl rfl⟩, x ⟨.d, Or.inr rfl⟩)

private theorem readAB_injective : Function.Injective (@readAB A B C D) := by
  intro x y h
  funext z
  rcases z with ⟨z, hz⟩
  cases z
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp [pathScopes] at hz
  · simp [pathScopes] at hz

private theorem readBC_injective : Function.Injective (@readBC A B C D) := by
  intro x y h
  funext z
  rcases z with ⟨z, hz⟩
  cases z
  · simp [pathScopes] at hz
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp [pathScopes] at hz

private theorem readCD_injective : Function.Injective (@readCD A B C D) := by
  intro x y h
  funext z
  rcases z with ⟨z, hz⟩
  cases z
  · simp [pathScopes] at hz
  · simp [pathScopes] at hz
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private def ab (t : A × B × C × D) : A × B := (t.1, t.2.1)
private def bc (t : A × B × C × D) : B × C := (t.2.1, t.2.2.1)
private def cd (t : A × B × C × D) : C × D := (t.2.2.1, t.2.2.2)

private noncomputable def edgeMarginal (Q : (A × B × C × D) →₀ K) (i : Fin 3) :
    Table (Domains A B C D) (K := K) (pathScopes i) :=
  marginal _ (X := pathScopes i) (Y := scopeUnion pathScopes)
    (fun _ hx => ⟨i, hx⟩) (Finsupp.mapDomain encode Q)

private theorem read_edge0 (Q : (A × B × C × D) →₀ K) :
    Finsupp.mapDomain readAB (edgeMarginal Q 0) = Finsupp.mapDomain ab Q := by
  exact (Finsupp.mapDomain_comp.trans Finsupp.mapDomain_comp).symm

private theorem read_edge1 (Q : (A × B × C × D) →₀ K) :
    Finsupp.mapDomain readBC (edgeMarginal Q 1) = Finsupp.mapDomain bc Q := by
  exact (Finsupp.mapDomain_comp.trans Finsupp.mapDomain_comp).symm

private theorem read_edge2 (Q : (A × B × C × D) →₀ K) :
    Finsupp.mapDomain readCD (edgeMarginal Q 2) = Finsupp.mapDomain cd Q := by
  exact (Finsupp.mapDomain_comp.trans Finsupp.mapDomain_comp).symm

private theorem edges_joint (Q : (A × B × C × D) →₀ K) (i j : Fin 3) :
    Joint (Domains A B C D) (edgeMarginal Q i) (edgeMarginal Q j) := by
  let W := Finsupp.mapDomain encode Q
  refine ⟨marginal _ (show pathScopes i ∪ pathScopes j ⊆ scopeUnion pathScopes from ?_) W,
    ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨i, hx⟩
    · exact ⟨j, hx⟩
  · exact marginal_comp _ _ _ W
  · exact marginal_comp _ _ _ W

/-- Encoding a full tuple does not require values outside any input table's domain. -/
private theorem path_tuple_gluing (hp : PathGluing.{v, k} K)
    (U V W : (A × B × C × D) →₀ K)
    (hBC : Finsupp.mapDomain bc U = Finsupp.mapDomain bc V)
    (hAB : Finsupp.mapDomain ab U = Finsupp.mapDomain ab W)
    (hCD : Finsupp.mapDomain cd V = Finsupp.mapDomain cd W) :
    ∃ Y : (A × B × C × D) →₀ K,
      Finsupp.mapDomain ab Y = Finsupp.mapDomain ab U ∧
      Finsupp.mapDomain bc Y = Finsupp.mapDomain bc U ∧
      Finsupp.mapDomain cd Y = Finsupp.mapDomain cd V := by
  let R : (i : Fin 3) → Table (Domains A B C D) (K := K) (pathScopes i) :=
    fun i => edgeMarginal (if i = 2 then V else U) i
  have eBC : edgeMarginal U 1 = edgeMarginal V 1 := by
    apply Finsupp.mapDomain_injective readBC_injective
    simpa only [read_edge1] using hBC
  have eAB : edgeMarginal U 0 = edgeMarginal W 0 := by
    apply Finsupp.mapDomain_injective readAB_injective
    simpa only [read_edge0] using hAB
  have eCD : edgeMarginal V 2 = edgeMarginal W 2 := by
    apply Finsupp.mapDomain_injective readCD_injective
    simpa only [read_edge2] using hCD
  have pair : PairwiseJoint (Domains A B C D) R := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [R]
    · exact edges_joint U 0 0
    · exact edges_joint U 0 1
    · rw [eAB, eCD]; exact edges_joint W 0 2
    · exact edges_joint U 1 0
    · exact edges_joint U 1 1
    · rw [eBC]; exact edges_joint V 1 2
    · rw [eCD, eAB]; exact edges_joint W 2 0
    · rw [eBC]; exact edges_joint V 2 1
    · exact edges_joint V 2 2
  obtain ⟨T, hT⟩ := hp (Domains A B C D) R pair
  refine ⟨Finsupp.mapDomain decode T, ?_, ?_, ?_⟩
  · have ht := congrArg (Finsupp.mapDomain readAB)
      (hT 0 (fun _ hx => ⟨0, hx⟩))
    simpa only [R, ite_false, show (0 : Fin 3) ≠ 2 from by decide, read_edge0,
      marginal, ← Finsupp.mapDomain_comp, Function.comp_def,
      readAB, readBC, readCD, ab, bc, cd, decode, restrictAssignment, Set.domRestrict₂] using ht
  · have ht := congrArg (Finsupp.mapDomain readBC)
      (hT 1 (fun _ hx => ⟨1, hx⟩))
    simpa only [R, ite_false, show (1 : Fin 3) ≠ 2 from by decide, read_edge1,
      marginal, ← Finsupp.mapDomain_comp, Function.comp_def,
      readAB, readBC, readCD, ab, bc, cd, decode, restrictAssignment, Set.domRestrict₂] using ht
  · have ht := congrArg (Finsupp.mapDomain readCD)
      (hT 2 (fun _ hx => ⟨2, hx⟩))
    simpa only [R, ite_true, read_edge2, marginal, ← Finsupp.mapDomain_comp, Function.comp_def,
      readAB, readBC, readCD, ab, bc, cd, decode, restrictAssignment, Set.domRestrict₂] using ht

end TupleBinding

section TaggedConverse

private theorem map_value {E F : Type} [Fintype E] (f : E → F) (Q : E →₀ K) (y : F) :
    letI := Classical.decEq F
    Finsupp.mapDomain f Q y = ∑ x, if f x = y then Q x else 0 := by
  classical
  simp [Finsupp.mapDomain_fintype, Finsupp.single_apply]

private theorem zero_of_map_zero (hc : Conical K) {E F : Type} [Finite E]
    (f : E → F) (Q : E →₀ K) (x : E) (h : Finsupp.mapDomain f Q (f x) = 0) : Q x = 0 := by
  classical
  let := Fintype.ofFinite E
  rw [map_value] at h
  have ht := term_eq_zero_of_sum_eq_zero hc Finset.univ
    (fun a => if f a = f x then Q a else 0) h x (Finset.mem_univ x)
  simpa using ht

private theorem ab_value {A B C D : Type} [Finite A] [Finite B] [Fintype C] [Fintype D]
    (Q : (A × B × C × D) →₀ K) (a : A) (b : B) :
    Finsupp.mapDomain ab Q (a, b) = ∑ c, ∑ d, Q (a, b, c, d) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [map_value]
  simp only [Fintype.sum_prod_type, ab, Prod.mk.injEq, ite_and]
  simp_rw [Finset.sum_ite_irrel]
  simp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp

private theorem cd_value {A B C D : Type} [Fintype A] [Fintype B] [Finite C] [Finite D]
    (Q : (A × B × C × D) →₀ K) (c : C) (d : D) :
    Finsupp.mapDomain cd Q (c, d) = ∑ a, ∑ b, Q (a, b, c, d) := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  rw [map_value]
  simp [Fintype.sum_prod_type, cd]

/-- The path forces transportation by the independent two-tag construction. -/
theorem path_transportation (hc : Conical K) (hp : PathGluing.{0, k} K) :
    Transportation K := by
  classical
  intro m n _ _ b c he
  let L := Fin m ⊕ Fin n
  let U : (L × Bool × Bool × L) →₀ K :=
    (∑ i, Finsupp.single (Sum.inl i, false, false, Sum.inl i) (b i)) +
    ∑ j, Finsupp.single (Sum.inr j, true, true, Sum.inr j) (c j)
  let V : (L × Bool × Bool × L) →₀ K :=
    (∑ i, Finsupp.single (Sum.inl i, true, true, Sum.inl i) (b i)) +
    ∑ j, Finsupp.single (Sum.inr j, false, false, Sum.inr j) (c j)
  let W : (L × Bool × Bool × L) →₀ K :=
    (∑ i, Finsupp.single (Sum.inl i, false, true, Sum.inl i) (b i)) +
    ∑ j, Finsupp.single (Sum.inr j, true, false, Sum.inr j) (c j)
  have hbcu : Finsupp.mapDomain bc U =
      Finsupp.single (false, false) (∑ i, b i) +
      Finsupp.single (true, true) (∑ j, c j) := by
    simp only [U, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, bc]
    exact congrArg₂ (· + ·)
      (map_sum (Finsupp.singleAddHom (false, false)) b Finset.univ).symm
      (map_sum (Finsupp.singleAddHom (true, true)) c Finset.univ).symm
  have hbcv : Finsupp.mapDomain bc V =
      Finsupp.single (true, true) (∑ i, b i) +
      Finsupp.single (false, false) (∑ j, c j) := by
    simp only [V, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, bc]
    exact congrArg₂ (· + ·)
      (map_sum (Finsupp.singleAddHom (true, true)) b Finset.univ).symm
      (map_sum (Finsupp.singleAddHom (false, false)) c Finset.univ).symm
  have hbc : Finsupp.mapDomain bc U = Finsupp.mapDomain bc V := by
    rw [hbcu, hbcv, he, add_comm]
  have hab : Finsupp.mapDomain ab U = Finsupp.mapDomain ab W := by
    simp only [U, W, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, ab]
  have hcd : Finsupp.mapDomain cd V = Finsupp.mapDomain cd W := by
    simp only [V, W, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single, cd]
  obtain ⟨Y, hYab, hYbc, hYcd⟩ := path_tuple_gluing hp U V W hbc hab hcd
  have badBC (a d : L) (p q : Bool) (h : p ≠ q) : Y (a, p, q, d) = 0 := by
    apply zero_of_map_zero hc bc Y
    rw [hYbc, hbcu]
    cases p <;> cases q <;> simp_all [bc]
  have badCD (a : L) (p : Bool) (i : Fin m) : Y (a, p, false, Sum.inl i) = 0 := by
    apply zero_of_map_zero hc cd Y
    rw [hYcd]
    simp [V, cd, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single]
  have badAB (j : Fin n) (q : Bool) (d : L) : Y (Sum.inr j, false, q, d) = 0 := by
    apply zero_of_map_zero hc ab Y
    rw [hYab]
    simp [L, U, ab, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single]
  refine ⟨fun i j => Y (Sum.inl i, false, false, Sum.inr j), ?_, ?_⟩
  · intro i
    have h := congrArg (fun Q => Q (Sum.inl i, false)) hYab
    rw [ab_value] at h
    have hr : Finsupp.mapDomain ab U (Sum.inl i, false) = b i := by
      simp [L, U, ab, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
        Finsupp.mapDomain_single, Finsupp.single_apply]
    rw [hr] at h
    simpa [L, Fintype.sum_bool, Fintype.sum_sum_type, badCD, badBC] using h
  · intro j
    have h := congrArg (fun Q => Q (false, Sum.inr j)) hYcd
    rw [cd_value] at h
    have hr : Finsupp.mapDomain cd V (false, Sum.inr j) = c j := by
      simp [L, V, cd, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
        Finsupp.mapDomain_single, Finsupp.single_apply]
    rw [hr] at h
    simpa [L, Fintype.sum_bool, Fintype.sum_sum_type, badAB, badBC] using h

end TaggedConverse

/-- Transportation, overlap gluing, finite running-intersection gluing, and the
literal three-edge path property are equivalent for every conical additive monoid. -/
theorem weighted_gluing_four_way (hc : Conical K) :
    (Transportation K ↔ OverlapGluing.{0, 0, k} K) ∧
    (OverlapGluing.{0, 0, k} K ↔ RunningIntersectionGluing.{0, 0, k} K) ∧
    (RunningIntersectionGluing.{0, 0, k} K ↔ PathGluing.{0, k} K) := by
  have h12 : Transportation K → OverlapGluing.{0, 0, k} K :=
    fun h => overlap_gluing hc (transportation_refinement h)
  have h23 : OverlapGluing.{0, 0, k} K → RunningIntersectionGluing.{0, 0, k} K :=
    running_intersection_gluing
  have h34 : RunningIntersectionGluing.{0, 0, k} K → PathGluing.{0, k} K := running_to_path
  have h41 : PathGluing.{0, k} K → Transportation K := path_transportation hc
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩


end D5.S3.ConceptDynamics.Gluing.WeightedGluingCharacterization
