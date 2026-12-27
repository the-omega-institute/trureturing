/- GID: D5/S3/Combinatorics/Probability/FacetMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/FacetMarginal
   mirror-E: none(waiver:finite-signed-facet-marginals)
   anchors: []
   utility: none
   digest: Exact actual flat face identifiability, integral pair-marginal consistency lift and free off-anchor coordinates for the complete tripartite kernel. -/
import D5.S3.Combinatorics.Probability.ControlledMeetObservation
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.FacetMarginal
open D5.S3.Combinatorics.Probability.ControlledMeetObservation

noncomputable section
set_option autoImplicit false

section Observation
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

/-- Equality of the actual positive-horizon flat face observation on arbitrary
finite hidden support is exactly vanishing of signed label fibres. -/
private theorem actual_singleton_observation_eq_iff_signed
    (f : I → X) (w v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (k : ℕ) (hk : 0 < k) :
    observation (fun i => ({f i} : Finset X)) w k =
      observation (fun i => ({f i} : Finset X)) v k ↔
      ∀ x : X, (∑ i : I, if f i = x then w i - v i else 0) = 0 := by
  rw [actual_observation_eq_iff_push _ w v hw hv k hk]
  have diff (T : Finset X) :
      push (fun i => ({f i} : Finset X)) (fun i => w i - v i) T =
        push (fun i => ({f i} : Finset X)) w T -
          push (fun i => ({f i} : Finset X)) v T := by
    unfold push
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  constructor
  · intro h x
    have h' := diff ({x} : Finset X)
    rw [congrFun h {x}, sub_self] at h'
    simpa [push] using h'
  · intro h
    funext T
    apply sub_eq_zero.mp
    rw [← diff]
    by_cases hT : ∃ x : X, ({x} : Finset X) = T
    · obtain ⟨x, rfl⟩ := hT
      simpa [push] using h x
    · have hn : ∀ i : I, ({f i} : Finset X) ≠ T := fun i hi => hT ⟨f i, hi⟩
      simp [push, hn]
end Observation

section Exact
variable {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [AddCommGroup R]

/-- Signed integral (or arbitrary additive-group) inclusion-exclusion lift. -/
def jointLift (a₀ : A) (b₀ : B) (c₀ : C)
    (ab : A → B → R) (ac : A → C → R) (bc : B → C → R)
    (pa : A → R) (pb : B → R) (pc : C → R) (T : R)
    (a : A) (b : B) (c : C) : R :=
  (if c = c₀ then ab a b else 0) +
  (if b = b₀ then ac a c else 0) +
  (if a = a₀ then bc b c else 0) -
  (if b = b₀ ∧ c = c₀ then pa a else 0) -
  (if a = a₀ ∧ c = c₀ then pb b else 0) -
  (if a = a₀ ∧ b = b₀ then pc c else 0) +
  (if a = a₀ ∧ b = b₀ ∧ c = c₀ then T else 0)

omit [Fintype A] [Fintype B] in
private theorem jointLift_ab (a₀ : A) (b₀ : B) (c₀ : C)
    (ab : A → B → R) (ac : A → C → R) (bc : B → C → R)
    (pa : A → R) (pb : B → R) (pc : C → R) (T : R)
    (ha : ∀ a, (∑ c : C, ac a c) = pa a)
    (hb : ∀ b, (∑ c : C, bc b c) = pb b)
    (ht : (∑ c : C, pc c) = T) (a : A) (b : B) :
    (∑ c : C, jointLift a₀ b₀ c₀ ab ac bc pa pb pc T a b c) = ab a b := by
  by_cases haa : a = a₀ <;> by_cases hbb : b = b₀ <;>
    simp [jointLift, haa, hbb, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ha, hb, ht]; abel

omit [Fintype A] [Fintype C] in
private theorem jointLift_ac (a₀ : A) (b₀ : B) (c₀ : C)
    (ab : A → B → R) (ac : A → C → R) (bc : B → C → R)
    (pa : A → R) (pb : B → R) (pc : C → R) (T : R)
    (ha : ∀ a, (∑ b : B, ab a b) = pa a)
    (hc : ∀ c, (∑ b : B, bc b c) = pc c)
    (ht : (∑ b : B, pb b) = T) (a : A) (c : C) :
    (∑ b : B, jointLift a₀ b₀ c₀ ab ac bc pa pb pc T a b c) = ac a c := by
  by_cases haa : a = a₀ <;> by_cases hcc : c = c₀ <;>
    simp [jointLift, haa, hcc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ha, hc, ht]; abel

omit [Fintype B] [Fintype C] in
private theorem jointLift_bc (a₀ : A) (b₀ : B) (c₀ : C)
    (ab : A → B → R) (ac : A → C → R) (bc : B → C → R)
    (pa : A → R) (pb : B → R) (pc : C → R) (T : R)
    (hb : ∀ b, (∑ a : A, ab a b) = pb b)
    (hc : ∀ c, (∑ a : A, ac a c) = pc c)
    (ht : (∑ a : A, pa a) = T) (b : B) (c : C) :
    (∑ a : A, jointLift a₀ b₀ c₀ ab ac bc pa pb pc T a b c) = bc b c := by
  by_cases hbb : b = b₀ <;> by_cases hcc : c = c₀ <;>
    simp [jointLift, hbb, hcc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hb, hc, ht]; abel

/-- Complete-grid pair marginal consistency is sufficient over every additive
commutative group, and necessary by finite-sum commutation. No positivity holds. -/
theorem exists_joint_iff_pairwise_consistent (a₀ : A) (b₀ : B) (c₀ : C)
    (ab : A → B → R) (ac : A → C → R) (bc : B → C → R) :
    (∃ x : A → B → C → R,
      (∀ a b, (∑ c : C, x a b c) = ab a b) ∧
      (∀ a c, (∑ b : B, x a b c) = ac a c) ∧
      (∀ b c, (∑ a : A, x a b c) = bc b c)) ↔
    (∀ a, (∑ b : B, ab a b) = ∑ c : C, ac a c) ∧
    (∀ b, (∑ a : A, ab a b) = ∑ c : C, bc b c) ∧
    (∀ c, (∑ a : A, ac a c) = ∑ b : B, bc b c) := by
  constructor
  · rintro ⟨x, hab, hac, hbc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a
      simp only [← hab, ← hac]
      exact Finset.sum_comm
    · intro b
      simp only [← hab, ← hbc]
      exact Finset.sum_comm
    · intro c
      simp only [← hac, ← hbc]
      exact Finset.sum_comm
  · rintro ⟨ha, hb, hc⟩
    let pa : A → R := fun a => ∑ b : B, ab a b
    let pb : B → R := fun b => ∑ a : A, ab a b
    let pc : C → R := fun c => ∑ a : A, ac a c
    let T : R := ∑ a : A, pa a
    refine ⟨jointLift a₀ b₀ c₀ ab ac bc pa pb pc T, ?_, ?_, ?_⟩
    · apply jointLift_ab
      · exact fun a => (ha a).symm
      · exact fun b => (hb b).symm
      · unfold pc T pa
        rw [Finset.sum_comm]
        simp_rw [← ha]
    · apply jointLift_ac
      · intro a
        rfl
      · exact fun c => (hc c).symm
      · unfold pb T pa
        exact Finset.sum_comm
    · apply jointLift_bc <;> intros <;> rfl
end Exact

section Kernel
variable {X R : Type*} [Fintype X] [DecidableEq X] [AddCommGroup R]

/-- Extend an arbitrary off-anchor vector by the unique missing coordinate that
makes its total sum zero. This construction uses only group operations. -/
private def axisExtend (o : X) (f : {x : X // x ≠ o} → R) (x : X) : R :=
  if h : x = o then -(∑ y : {x : X // x ≠ o}, f y)
  else f ⟨x,h⟩

private theorem axisExtend_off (o : X) (f : {x : X // x ≠ o} → R) (x : {x : X // x ≠ o}) :
    axisExtend o f x = f x := by
  simp [axisExtend, x.property]

private theorem axisExtend_sum_zero (o : X) (f : {x : X // x ≠ o} → R) :
    (∑ x : X, axisExtend o f x) = 0 := by
  rw [← Finset.sum_erase_add Finset.univ (axisExtend o f) (Finset.mem_univ o)]
  rw [Finset.sum_subtype (p := fun x => x ≠ o) (F := inferInstance) _ (fun x => by simp)]
  rw [show axisExtend o f o = -(∑ y : {x : X // x ≠ o}, f y) by simp [axisExtend]]
  simp only [axisExtend_off, add_neg_cancel]

private theorem axisExtend_restrict (o : X) (f : X → R) (h : (∑ x : X, f x)=0) (x : X) :
    axisExtend o (fun y => f y) x = f x := by
  by_cases hx : x = o
  · subst x
    simp only [axisExtend]
    have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ o)
    rw [Finset.sum_subtype (p := fun x => x ≠ o) (F := inferInstance) _ (fun x => by simp), h] at hs
    rw [add_comm] at hs
    exact neg_eq_of_add_eq_zero_left hs
  · simp [axisExtend, hx]

private theorem axisExtend_sum_comm {Y : Type*} [Fintype Y]
    (o : X) (f : Y → {x : X // x ≠ o} → R) (x : X) :
    (∑ y : Y, axisExtend o (f y) x) =
      axisExtend o (fun u => ∑ y : Y, f y u) x := by
  by_cases hx : x = o
  · simp only [axisExtend, hx, dite_eq_left, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  · simp [axisExtend, hx]

private theorem axisExtend_zero (o : X) (x : X) :
    axisExtend o (fun _ => (0 : R)) x = 0 := by
  by_cases hx : x = o <;> simp [axisExtend, hx]
end Kernel

section TripleKernel
variable {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [AddCommGroup R]

/-- The product contrast extension from the off-anchor box. -/
def contrastExtend (a₀ : A) (b₀ : B) (c₀ : C)
    (f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → R)
    (a : A) (b : B) (c : C) : R :=
  axisExtend a₀ (fun u => axisExtend b₀
    (fun v => axisExtend c₀ (f u v) c) b) a


private theorem contrastExtend_spec (a₀ : A) (b₀ : B) (c₀ : C)
    (f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → R) :
    ((∀ a b, (∑ c : C, contrastExtend a₀ b₀ c₀ f a b c) = 0) ∧
     (∀ a c, (∑ b : B, contrastExtend a₀ b₀ c₀ f a b c) = 0) ∧
     (∀ b c, (∑ a : A, contrastExtend a₀ b₀ c₀ f a b c) = 0)) ∧
    (∀ (a : {a : A // a ≠ a₀}) (b : {b : B // b ≠ b₀}) (c : {c : C // c ≠ c₀}),
      contrastExtend a₀ b₀ c₀ f a b c = f a b c) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    simp only [contrastExtend, axisExtend_sum_comm, axisExtend_sum_zero, axisExtend_zero]
  · intro a c
    simp only [contrastExtend, axisExtend_sum_comm, axisExtend_sum_zero, axisExtend_zero]
  · intro b c
    exact axisExtend_sum_zero _ _
  · intro a b c
    simp only [contrastExtend, axisExtend_off]

/-- Every off-anchor array uniquely parametrizes a zero-pair-marginal array,
and every zero-pair-marginal array arises this way. For R=ℤ this is a free
integral coordinate parametrization, not merely real rank. -/
theorem existsUnique_zero_pair_marginals
    (a₀ : A) (b₀ : B) (c₀ : C)
    (f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → R) :
    ∃! x : A → B → C → R,
      ((∀ a b, (∑ c : C, x a b c) = 0) ∧
       (∀ a c, (∑ b : B, x a b c) = 0) ∧
       (∀ b c, (∑ a : A, x a b c) = 0)) ∧
      (∀ (a : {a : A // a ≠ a₀}) (b : {b : B // b ≠ b₀}) (c : {c : C // c ≠ c₀}),
        x a b c = f a b c) := by
  refine ⟨contrastExtend a₀ b₀ c₀ f, contrastExtend_spec a₀ b₀ c₀ f, ?_⟩
  · rintro x ⟨⟨hab, hac, hbc⟩, hoff⟩
    funext a b c
    unfold contrastExtend
    have hc (u : {a : A // a ≠ a₀}) (v : {b : B // b ≠ b₀}) :
        axisExtend c₀ (f u v) c = x u v c := by
      have he : f u v = fun t : {c : C // c ≠ c₀} => x u v t := by funext t; exact (hoff u v t).symm
      rw [he]
      exact axisExtend_restrict c₀ _ (hab u v) c
    have hb (u : {a : A // a ≠ a₀}) :
        axisExtend b₀ (fun v => axisExtend c₀ (f u v) c) b = x u b c := by
      simp_rw [hc]
      exact axisExtend_restrict b₀ _ (hac u c) b
    simp_rw [hb]
    exact (axisExtend_restrict a₀ _ (hbc b c) a).symm
end TripleKernel

section ActualTriple
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq C] in
private theorem signed_fibre_ab (z : A × B × C → ℝ) (a : A) (b : B) :
    (∑ i : A × B × C, if (i.1,i.2.1) = (a,b) then z i else 0) =
      ∑ c : C, z (a,b,c) := by
  simp [Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_ite_irrel, ite_and]
  calc
    (∑ x : B, ∑ y : C, if x = b then z (a,x,y) else 0) =
        ∑ x : B, if x = b then (∑ y : C, z (a,x,y)) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = b <;> simp [h]
    _ = ∑ y : C, z (a,b,y) := by simp

omit [DecidableEq B] in
private theorem signed_fibre_ac (z : A × B × C → ℝ) (a : A) (c : C) :
    (∑ i : A × B × C, if (i.1,i.2.2) = (a,c) then z i else 0) =
      ∑ b : B, z (a,b,c) := by
  simp [Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_ite_irrel, ite_and]

omit [DecidableEq A] in
private theorem signed_fibre_bc (z : A × B × C → ℝ) (b : B) (c : C) :
    (∑ i : A × B × C, if (i.2.1,i.2.2) = (b,c) then z i else 0) =
      ∑ a : A, z (a,b,c) := by
  simp [Fintype.sum_prod_type]

/-- Three actual separate flat pair observations at any positive horizon coincide
precisely when the signed hidden difference has unique complete-grid contrast
coordinates. This is about identical experiments, not merely a rank count. -/
theorem actual_tripartite_observations_eq_iff_contrast
    (a₀ : A) (b₀ : B) (c₀ : C)
    (w v : A × B × C → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (k : ℕ) (hk : 0 < k) :
    (observation (fun i => ({(i.1,i.2.1)} : Finset (A × B))) w k =
      observation (fun i => ({(i.1,i.2.1)} : Finset (A × B))) v k ∧
     observation (fun i => ({(i.1,i.2.2)} : Finset (A × C))) w k =
      observation (fun i => ({(i.1,i.2.2)} : Finset (A × C))) v k ∧
     observation (fun i => ({(i.2.1,i.2.2)} : Finset (B × C))) w k =
      observation (fun i => ({(i.2.1,i.2.2)} : Finset (B × C))) v k) ↔
    (∃! f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → ℝ,
      ∀ a b c, w (a,b,c) - v (a,b,c) = contrastExtend a₀ b₀ c₀ f a b c) := by
  rw [actual_singleton_observation_eq_iff_signed _ w v hw hv k hk,
      actual_singleton_observation_eq_iff_signed _ w v hw hv k hk,
      actual_singleton_observation_eq_iff_signed _ w v hw hv k hk]
  let z : A × B × C → ℝ := fun i => w i - v i
  change ((∀ x : A × B, (∑ i : A × B × C, if (i.1,i.2.1) = x then z i else 0) = 0) ∧
    (∀ x : A × C, (∑ i : A × B × C, if (i.1,i.2.2) = x then z i else 0) = 0) ∧
    (∀ x : B × C, (∑ i : A × B × C, if (i.2.1,i.2.2) = x then z i else 0) = 0)) ↔ _
  simp only [Prod.forall, signed_fibre_ab, signed_fibre_ac, signed_fibre_bc]
  let x : A → B → C → ℝ := fun a b c => z (a,b,c)
  change ((∀ a b, (∑ c : C, x a b c) = 0) ∧
    (∀ a c, (∑ b : B, x a b c) = 0) ∧
    (∀ b c, (∑ a : A, x a b c) = 0)) ↔
      (∃! f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → ℝ,
        ∀ a b c, x a b c = contrastExtend a₀ b₀ c₀ f a b c)
  constructor
  · intro hx
    let f : {a : A // a ≠ a₀} → {b : B // b ≠ b₀} → {c : C // c ≠ c₀} → ℝ :=
      fun a b c => x a b c
    have he : x = contrastExtend a₀ b₀ c₀ f :=
      (existsUnique_zero_pair_marginals a₀ b₀ c₀ f).unique
        ⟨hx, fun _ _ _ => rfl⟩ (contrastExtend_spec a₀ b₀ c₀ f)
    refine ⟨f, ?_, ?_⟩
    · intro a b c
      exact congrFun (congrFun (congrFun he a) b) c
    · intro g hg
      funext a b c
      have h := hg a b c
      simpa only [contrastExtend, axisExtend_off] using h.symm
  · rintro ⟨f, hf, _⟩
    have he : x = contrastExtend a₀ b₀ c₀ f := by funext a b c; exact hf a b c
    rw [he]
    exact (contrastExtend_spec a₀ b₀ c₀ f).1
end ActualTriple

end
end D5.S3.Combinatorics.Probability.FacetMarginal
