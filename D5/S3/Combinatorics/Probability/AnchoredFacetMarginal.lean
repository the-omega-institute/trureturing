/- GID: D5/S3/Combinatorics/Probability/AnchoredFacetMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/AnchoredFacetMarginal
   mirror-E: none(waiver:finite-signed-facet-marginals)
   anchors: []
   utility: none
   digest: Integral anchored tensor decomposition, arbitrary face-menu visibility and signed consistency, and exact actual controlled face observations. -/
import D5.S3.Combinatorics.Probability.FacetMarginal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
noncomputable section
set_option autoImplicit false

section Local
variable {A : Type*} [Fintype A] [DecidableEq A]

def readFactor (o a y : A) : ℤ := if a = o then 1 else if y = a then 1 else 0

def basisFactor (o b x : A) : ℤ :=
  (if x = b then 1 else 0) - (if b ≠ o ∧ x = o then 1 else 0)

theorem read_basis_sum (o a b : A) :
    (∑ x : A, readFactor o a x * basisFactor o b x) = if a = b then 1 else 0 := by
  classical
  by_cases ha : a = o
  · subst a
    by_cases hb : b = o
    · subst b
      simp [readFactor, basisFactor]
    · simp [readFactor, basisFactor, hb, Ne.symm hb, Finset.sum_sub_distrib]
  · calc
      _ = ∑ x : A, if x = a then basisFactor o b x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = a <;> simp [readFactor, ha, hx]
      _ = basisFactor o b a := by simp
      _ = _ := by simp [basisFactor, ha]

theorem basis_read_sum (o x y : A) :
    (∑ a : A, basisFactor o a x * readFactor o a y) = if x = y then 1 else 0 := by
  classical
  by_cases hx : x = o
  · subst x
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ o)]
    have hsum : (∑ a ∈ Finset.univ.erase o, basisFactor o a o * readFactor o a y) =
        -(if y ≠ o then 1 else 0) := by
      by_cases hy : y = o
      · subst y
        simp only [ne_self_iff_false, ite_false, neg_zero]
        apply Finset.sum_eq_zero
        intro a ha
        have hao := (Finset.mem_erase.mp ha).1
        simp [basisFactor, readFactor, hao, Ne.symm hao]
      · calc
          _ = ∑ a ∈ Finset.univ.erase o, if y = a then (-1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl
            intro a ha
            have hao := (Finset.mem_erase.mp ha).1
            by_cases hya : y = a <;> simp [basisFactor, readFactor, hao, Ne.symm hao, hya]
          _ = _ := by simp [hy]
    rw [hsum]
    by_cases hy : y = o
    · subst y; simp [basisFactor, readFactor]
    · simp [basisFactor, readFactor, hy, Ne.symm hy]
  · calc
      _ = ∑ a : A, if x = a then readFactor o a y else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : x = a <;> simp [basisFactor, hx, ha]
      _ = readFactor o x y := by simp
      _ = _ := by
        by_cases hxy : x = y
        · subst y; simp [readFactor, hx]
        · simp [readFactor, hx, hxy, Ne.symm hxy]
end Local

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {R : Type*} [AddCommGroup R]

abbrev Cube (A : I → Type*) := ∀ i : I, A i

omit [DecidableEq I] [∀ i, Fintype (A i)] in
private theorem prod_delta (a b : Cube A) :
    (∏ i : I, if a i = b i then (1 : ℤ) else 0) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, a i = b i from fun he => h (funext he))
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Tensor product of integral local transforms acting on an additive-group table. -/
def tensorTransform (M : ∀ i, A i → A i → ℤ) (t : Cube A → R) (x : Cube A) : R :=
  ∑ y : Cube A, (∏ i : I, M i (x i) (y i)) • t y

theorem tensor_inverse (L M : ∀ i, A i → A i → ℤ)
    (h : ∀ i a b, (∑ x : A i, L i a x * M i x b) = if a = b then 1 else 0)
    (t : Cube A → R) :
    tensorTransform L (tensorTransform M t) = t := by
  classical
  funext a
  unfold tensorTransform
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.prod_mul_distrib]
  calc
    _ = ∑ b : Cube A, (if a = b then (1 : ℤ) else 0) • t b := by
      apply Finset.sum_congr rfl
      intro b _
      apply congrArg (fun z : ℤ => z • t b)
      rw [← Fintype.prod_sum (fun i y => L i (a i) y * M i y (b i))]
      simp_rw [h]
      exact prod_delta a b
    _ = t a := by simp [ite_smul]

/-- Coefficient indexed by an anchored assignment: the marginal that fixes just
its nonanchor coordinates. -/
def coefficients (o : Cube A) (t : Cube A → R) : Cube A → R :=
  tensorTransform (fun i a y => readFactor (o i) a y) t

/-- Reconstruct a table as a sum of integral product contrast arrays. -/
def reconstruct (o : Cube A) (c : Cube A → R) : Cube A → R :=
  tensorTransform (fun i x b => basisFactor (o i) b x) c

theorem coefficients_reconstruct (o : Cube A) (c : Cube A → R) :
    coefficients o (reconstruct o c) = c := by
  exact tensor_inverse _ _ (fun i a b => read_basis_sum (o i) a b) c

theorem reconstruct_coefficients (o : Cube A) (t : Cube A → R) :
    reconstruct o (coefficients o t) = t := by
  exact tensor_inverse _ _ (fun i a b => basis_read_sum (o i) a b) t

/-- Every additive-group table has a unique anchored-coordinate decomposition. -/
theorem existsUnique_reconstruct (o : Cube A) (t : Cube A → R) :
    ∃! c : Cube A → R, reconstruct o c = t := by
  refine ⟨coefficients o t, reconstruct_coefficients o t, ?_⟩
  intro c hc
  rw [← hc, coefficients_reconstruct]


omit [∀ i, DecidableEq (A i)] in
theorem tensorTransform_add (M : ∀ i, A i → A i → ℤ) (t u : Cube A → R) :
    tensorTransform M (t + u) = tensorTransform M t + tensorTransform M u := by
  funext a
  simp [tensorTransform, smul_add, Finset.sum_add_distrib]

/-- The anchored-coordinate transform is an additive equivalence, not only a
rank computation or a parametrization after extending scalars. -/
def anchoredCoordinateEquiv (o : Cube A) : (Cube A → R) ≃+ (Cube A → R) where
  toFun := coefficients o
  invFun := reconstruct o
  left_inv := reconstruct_coefficients o
  right_inv := coefficients_reconstruct o
  map_add' := tensorTransform_add _

end Tensor

section Faces
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {R : Type*} [AddCommGroup R]

/-- Coordinates whose assignment differs from the chosen anchor. -/
def support (o a : Cube A) : Finset I :=
  Finset.univ.filter fun i => a i ≠ o i

/-- Face readout, stored in the full product by anchoring all erased coordinates. -/
def faceRead (o : Cube A) (S : Finset I) (x : Cube A) : Cube A :=
  fun i => if i ∈ S then x i else o i

/-- Marginal lifted by zero outside the anchored face: this is literally the finite
pushforward under the face readout, valid over an arbitrary additive group. -/
def faceMarginal (o : Cube A) (S : Finset I) (t : Cube A → R) (y : Cube A) : R :=
  ∑ x : Cube A, if faceRead o S x = y then t x else 0

/-- An anchored coefficient is itself an actual support marginal value:
all nonanchor coordinates are held fixed, every anchor coordinate is summed. -/
theorem coefficient_eq_support_marginal (o : Cube A) (t : Cube A → R) (a : Cube A) :
    coefficients o t a = faceMarginal o (support o a) t a := by
  classical
  unfold coefficients tensorTransform faceMarginal
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : faceRead o (support o a) y = a
  · have hp : (∏ i : I, readFactor (o i) (a i) (y i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases ha : a i = o i
      · simp [readFactor, ha]
      · have hi : i ∈ support o a := by simp [support, ha]
        have hy := congrFun he i
        simp only [faceRead, ite_eq_left hi] at hy
        simp [readFactor, ha, hy]
    simp [hp, he]
  · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, faceRead o (support o a) y i = a i from
      fun h => he (funext h))
    have ha : a i ≠ o i := by
      intro ha
      apply hi
      simp [faceRead, support, ha]
    have his : i ∈ support o a := by simp [support, ha]
    have hy : y i ≠ a i := by
      intro eq
      apply hi
      simp [faceRead, his, eq]
    have hp : (∏ i : I, readFactor (o i) (a i) (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [readFactor, ha, hy])
    simp [hp, he]

omit [∀ i, Fintype (A i)] in
private theorem readWeight_anchor (o a x : Cube A) (S : Finset I) :
    (∏ i : I, readFactor (o i) (a i) (faceRead o S x i)) =
      if support o a ⊆ S then ∏ i : I, readFactor (o i) (a i) (x i) else 0 := by
  classical
  by_cases h : support o a ⊆ S
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [faceRead, hi]
    · have ha : a i = o i := by
        by_contra ne
        exact hi (h (by simp [support, ne]))
      simp [readFactor, ha]
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    have ha : a i ≠ o i := by simpa [support] using hi
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [faceRead, hn, readFactor, ha, Ne.symm ha])

/-- A face observation preserves precisely the contrast coordinates supported
within that face, annihilating all others. -/
theorem coefficients_faceMarginal (o : Cube A) (S : Finset I) (t : Cube A → R) (a : Cube A) :
    coefficients o (faceMarginal o S t) a =
      if support o a ⊆ S then coefficients o t a else 0 := by
  classical
  calc
    _ = ∑ x : Cube A, (∏ i : I, readFactor (o i) (a i) (faceRead o S x i)) • t x := by
      unfold coefficients tensorTransform faceMarginal
      simp_rw [Finset.smul_sum, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = _ := by
      simp_rw [readWeight_anchor]
      by_cases h : support o a ⊆ S <;> simp [h, coefficients, tensorTransform]

theorem faceMarginal_reconstruct (o : Cube A) (S : Finset I) (c : Cube A → R) :
    faceMarginal o S (reconstruct o c) =
      reconstruct o (fun a => if support o a ⊆ S then c a else 0) := by
  rw [← reconstruct_coefficients o (faceMarginal o S (reconstruct o c))]
  congr 1
  funext a
  rw [coefficients_faceMarginal, coefficients_reconstruct]

/-- Visibility is exactly membership of the support in the downward closure of
the face menu. -/
def Visible (o : Cube A) (menu : Finset (Finset I)) (a : Cube A) : Prop :=
  ∃ S ∈ menu, support o a ⊆ S

instance (o : Cube A) (menu : Finset (Finset I)) (a : Cube A) : Decidable (Visible o menu a) := by
  unfold Visible
  infer_instance

/-- Two arbitrary signed tables have identical face marginals if and only if
their visible anchored contrast coordinates agree. -/
theorem same_menu_iff_visible_coefficients (o : Cube A) (menu : Finset (Finset I))
    (t u : Cube A → R) :
    (∀ S ∈ menu, faceMarginal o S t = faceMarginal o S u) ↔
      ∀ a, Visible o menu a → coefficients o t a = coefficients o u a := by
  classical
  constructor
  · intro h a ⟨S, hS, hs⟩
    have he := congrFun (congrArg (coefficients o) (h S hS)) a
    simpa only [coefficients_faceMarginal, ite_eq_left hs] using he
  · intro h S hS
    rw [← reconstruct_coefficients o (faceMarginal o S t),
      ← reconstruct_coefficients o (faceMarginal o S u)]
    congr 1
    funext a
    rw [coefficients_faceMarginal, coefficients_faceMarginal]
    by_cases hs : support o a ⊆ S
    · simp [hs, h a ⟨S, hS, hs⟩]
    · simp [hs]

theorem coefficients_zero (o : Cube A) :
    coefficients o (0 : Cube A → R) = 0 := by
  funext a
  simp [coefficients, tensorTransform]

theorem faceMarginal_zero (o : Cube A) (S : Finset I) :
    faceMarginal o S (0 : Cube A → R) = 0 := by
  funext a
  simp [faceMarginal]

/-- The exact invisible signed kernel consists of free invisible coordinates and
zero visible coordinates, over any additive commutative group. -/
theorem existsUnique_invisible_coordinates (o : Cube A) (menu : Finset (Finset I))
    (f : {a : Cube A // ¬ Visible o menu a} → R) :
    ∃! t : Cube A → R,
      (∀ S ∈ menu, faceMarginal o S t = 0) ∧
      ∀ a : {a : Cube A // ¬ Visible o menu a}, coefficients o t a = f a := by
  classical
  let c : Cube A → R := fun a => if h : Visible o menu a then 0 else f ⟨a,h⟩
  let t := reconstruct o c
  have hzero (z : Cube A → R) :
      (∀ S ∈ menu, faceMarginal o S z = 0) ↔
      ∀ a, Visible o menu a → coefficients o z a = 0 := by
    simpa only [faceMarginal_zero, coefficients_zero, Pi.zero_apply] using
      same_menu_iff_visible_coefficients o menu z (0 : Cube A → R)
  have hc : coefficients o t = c := coefficients_reconstruct o c
  refine ⟨t, ⟨(hzero t).mpr ?_, ?_⟩, ?_⟩
  · intro a ha
    rw [hc]
    simp [c, ha]
  · intro a
    rw [hc]
    simp [c, a.property]
  · rintro u ⟨hu, hf⟩
    have he : coefficients o u = c := by
      funext a
      by_cases ha : Visible o menu a
      · simpa [c, ha] using (hzero u).mp hu a ha
      · simpa [c, ha] using hf ⟨a, ha⟩
    rw [← reconstruct_coefficients o u, he]


theorem coefficients_injective (o : Cube A) :
    Function.Injective (coefficients o : (Cube A → R) → Cube A → R) :=
  Function.LeftInverse.injective (reconstruct_coefficients o)

/-- Marginalization composes by face intersection. -/
theorem faceMarginal_compose (o : Cube A) (S T : Finset I) (t : Cube A → R) :
    faceMarginal o S (faceMarginal o T t) = faceMarginal o (S ∩ T) t := by
  apply coefficients_injective o
  funext a
  simp only [coefficients_faceMarginal, Finset.subset_inter_iff]
  by_cases hS : support o a ⊆ S <;> by_cases hT : support o a ⊆ T <;> simp [hS, hT]

/-- Over arbitrary additive groups, face marginals admit a simultaneous signed
extension precisely when each is anchored on its own face and all supplied
marginals agree on their pairwise intersections. No positivity hypothesis
or division by cardinalities is used. -/
theorem exists_joint_iff_menu_consistent (o : Cube A) (menu : Finset (Finset I))
    (g : Finset I → Cube A → R) :
    (∃ t : Cube A → R, ∀ S ∈ menu, faceMarginal o S t = g S) ↔
      (∀ S ∈ menu, faceMarginal o S (g S) = g S) ∧
      (∀ S ∈ menu, ∀ T ∈ menu,
        faceMarginal o (S ∩ T) (g S) = faceMarginal o (S ∩ T) (g T)) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [← ht S hS, faceMarginal_compose, Finset.inter_self]
    · intro S hS T hT
      rw [← ht S hS, ← ht T hT, faceMarginal_compose, faceMarginal_compose]
      rw [Finset.inter_eq_left.mpr Finset.inter_subset_left,
        Finset.inter_eq_left.mpr Finset.inter_subset_right]
  · rintro ⟨hsupp, hcons⟩
    let c : Cube A → R := fun a =>
      if h : Visible o menu a then coefficients o (g (Classical.choose h)) a else 0
    refine ⟨reconstruct o c, ?_⟩
    intro S hS
    apply coefficients_injective o
    funext a
    rw [coefficients_faceMarginal, coefficients_reconstruct]
    by_cases hs : support o a ⊆ S
    · have hv : Visible o menu a := ⟨S,hS,hs⟩
      let T := Classical.choose hv
      have ht : T ∈ menu ∧ support o a ⊆ T := Classical.choose_spec hv
      have he := congrFun (congrArg (coefficients o) (hcons S hS T ht.1)) a
      have hi : support o a ⊆ S ∩ T := Finset.subset_inter hs ht.2
      simp only [coefficients_faceMarginal, ite_eq_left hi] at he
      simpa [c, hs, hv, T] using he.symm
    · have he := congrFun (congrArg (coefficients o) (hsupp S hS)) a
      simpa only [coefficients_faceMarginal, ite_eq_right hs] using he

end Faces

section ActualObservation
open D5.S3.Combinatorics.Probability.ControlledMeetObservation

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- For arbitrary dependent coordinate products, the actual positive-horizon
singleton-labelled observation of a face identifies exactly its marginal. -/
theorem actual_face_observation_eq_iff_marginal (o : Cube A) (S : Finset I)
    (w v : Cube A → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (k : ℕ) (hk : 0 < k) :
    observation (fun x => ({faceRead o S x} : Finset (Cube A))) w k =
      observation (fun x => ({faceRead o S x} : Finset (Cube A))) v k ↔
      faceMarginal o S w = faceMarginal o S v := by
  classical
  rw [actual_observation_eq_iff_push _ w v hw hv k hk]
  constructor
  · intro h
    funext y
    have he := congrFun h ({y} : Finset (Cube A))
    simpa [push, faceMarginal] using he
  · intro h
    funext B
    by_cases hB : ∃ y : Cube A, ({y} : Finset (Cube A)) = B
    · obtain ⟨y,rfl⟩ := hB
      simpa [push, faceMarginal] using congrFun h y
    · have hn : ∀ x : Cube A, ({faceRead o S x} : Finset (Cube A)) ≠ B :=
        fun x hx => hB ⟨faceRead o S x, hx⟩
      simp [push, hn]

/-- The actual, separate positive-horizon face observations on an arbitrary
finite coordinate product and face menu identify precisely the coefficients
supported in its downward closure. -/
theorem actual_menu_observations_eq_iff_visible (o : Cube A) (menu : Finset (Finset I))
    (w v : Cube A → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (k : ℕ) (hk : 0 < k) :
    (∀ S ∈ menu,
      observation (fun x => ({faceRead o S x} : Finset (Cube A))) w k =
        observation (fun x => ({faceRead o S x} : Finset (Cube A))) v k) ↔
      ∀ a, Visible o menu a → coefficients o w a = coefficients o v a := by
  rw [← same_menu_iff_visible_coefficients]
  constructor
  · intro h S hS
    exact (actual_face_observation_eq_iff_marginal o S w v hw hv k hk).mp (h S hS)
  · intro h S hS
    exact (actual_face_observation_eq_iff_marginal o S w v hw hv k hk).mpr (h S hS)

end ActualObservation

end
end D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
