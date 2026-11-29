/- GID: D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation
   generality: G
   mirror-B: D5/B/S1/Dynamics/OrbitClosure/CountableCocycleRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.claim; result=D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result; claim=D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.claim
   digest: A faithful countable exponent-two action has vanishing continuous real cohomology. -/

module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import OmegaBuild.Commands

/-!
# Two-point orbits and continuous real cocycles

The cocycle identity is ordered as c(gh,x) = c(g,hx) + c(h,x).
The ambient topology is the product of the supremum-norm spaces C(X,R).
-/

@[expose] public section

compile_only_with_mathlib

namespace D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation

open Set Function TopologicalSpace
open scoped BigOperators

noncomputable section

universe u v

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- All continuous real cocycles, with no bound on the group coordinate. -/
def Z1 (α : G →* (X ≃ₜ X)) : Set (G → C(X, ℝ)) :=
  {c | ∀ g h x, c (g * h) x = c g (α h x) + c h x}

/-- The actual continuous coboundary operator. -/
def delta (α : G →* (X ≃ₜ X)) (u : C(X, ℝ)) : G → C(X, ℝ) :=
  fun g => ⟨fun x => u (α g x) - u x,
    (u.continuous.comp (α g).continuous).sub u.continuous⟩

/-- The image of that same operator in the product of function spaces. -/
def B (α : G →* (X ≃ₜ X)) : Set (G → C(X, ℝ)) := Set.range (delta α)

/-- Closedness inside Z1, with its subspace topology from the product of C(X,R). -/
def C0Stable [CompactSpace X] (α : G →* (X ≃ₜ X)) : Prop :=
  IsClosed {c : Z1 α | (c : G → C(X, ℝ)) ∈ B α}

private theorem delta_mem (α : G →* (X ≃ₜ X)) (u : C(X, ℝ)) : delta α u ∈ Z1 α := by
  intro g h x
  change u (α (g * h) x) - u x = (u (α g (α h x)) - u (α h x)) +
    (u (α h x) - u x)
  rw [map_mul, Homeomorph.mul_apply]
  abel

private theorem cocycle_one (α : G →* (X ≃ₜ X)) {c : G → C(X, ℝ)}
    (hc : c ∈ Z1 α) (x : X) : c 1 x = 0 := by
  have h := hc 1 1 x
  simp only [one_mul, map_one, Homeomorph.one_apply] at h
  linarith

private theorem cocycle_fixed (α : G →* (X ≃ₜ X))
    (hsq : ∀ g : G, g * g = 1) {c : G → C(X, ℝ)} (hc : c ∈ Z1 α)
    {g : G} {x : X} (hfix : α g x = x) : c g x = 0 := by
  have h := hc g g x
  rw [hsq g, cocycle_one α hc x, hfix] at h
  linarith

/-- One flip readout recovers every continuous cocycle simultaneously on the whole group. -/
theorem two_point_transfer (α : G →* (X ≃ₜ X))
    (hsq : ∀ g : G, g * g = 1) (h : G)
    (hcover : ∀ g x, α g x = x ∨ α g x = α h x)
    (c : G → C(X, ℝ)) (hc : c ∈ Z1 α) :
    ∀ g x, c g x = delta α ((-(1 / 2 : ℝ)) • c h) g x := by
  intro g x
  have hh := hc h h x
  rw [hsq h, cocycle_one α hc x] at hh
  have hact : α h (α h x) = x := by
    rw [← Homeomorph.mul_apply, ← map_mul, hsq h, map_one, Homeomorph.one_apply]
  rcases hcover g x with hg | hg
  · have hz := cocycle_fixed α hsq hc hg
    change c g x = -(1 / 2) * c h (α g x) - -(1 / 2) * c h x
    rw [hg]
    linarith
  · have hfix : α (h * g) x = x := by
      rw [map_mul, Homeomorph.mul_apply, hg, hact]
    have hz := cocycle_fixed α hsq hc hfix
    have hprod := hc h g x
    rw [hg] at hprod
    change c g x = -(1 / 2) * c h (α g x) - -(1 / 2) * c h x
    rw [hg]
    linarith

/-- The registered elementary abelian group, written multiplicatively. -/
abbrev ActingGroup := Multiplicative ((ℕ →₀ ZMod 2) × ZMod 2)

/-- The actual compact Cantor product with its two-point fiber. -/
abbrev PhaseSpace := (ℕ → ZMod 2) × ZMod 2

private def basisElement (n : ℕ) : ActingGroup :=
  Multiplicative.ofAdd (Finsupp.single n 1, 0)

private theorem basisElement_injective : Injective basisElement := by
  intro n m he
  by_contra hne
  have h := congrArg (fun g : ActingGroup => g.toAdd.1 n) he
  simpa [basisElement, Finsupp.single_apply, hne, Ne.symm hne] using h

instance : Infinite ActingGroup := Infinite.of_injective basisElement basisElement_injective

instance : Countable ActingGroup :=
  Countable.of_equiv ((ℕ →₀ ZMod 2) × ZMod 2) Multiplicative.ofAdd

private theorem square_one (g : ActingGroup) : g * g = 1 := by
  change g.toAdd + g.toAdd = 0
  exact ZModModule.add_self _

private theorem not_fg : ¬ Group.FG ActingGroup := by
  intro hfg
  letI : Group.FG ActingGroup := hfg
  have ht : IsMulTorsion ActingGroup := fun g =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by simpa [pow_two] using square_one g⟩
  letI : Finite ActingGroup := CommGroup.finite_of_fg_isMulTorsion ActingGroup ht
  exact not_finite ActingGroup

def pairing (v : ℕ →₀ ZMod 2) (y : ℕ → ZMod 2) : ZMod 2 :=
  v.sum (fun n a => a * y n)

private theorem pairing_add (v w : ℕ →₀ ZMod 2) (y : ℕ → ZMod 2) :
    pairing (v + w) y = pairing v y + pairing w y := by
  exact Finsupp.sum_add_index' (by simp) (by intros; exact add_mul _ _ _)

private theorem pairing_single (v : ℕ →₀ ZMod 2) (n : ℕ) :
    pairing v (Pi.single n 1) = v n := by
  classical
  simp [pairing, Finsupp.sum, Pi.single_apply, mul_ite]
  exact Eq.symm

private theorem continuous_pairing (v : ℕ →₀ ZMod 2) : Continuous (pairing v) := by
  letI : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  change Continuous (fun y : ℕ → ZMod 2 => ∑ n ∈ v.support, v n * y n)
  exact continuous_finsetSum _ fun n _ =>
    (continuous_of_discreteTopology : Continuous (fun a : ZMod 2 => v n * a)).comp
      (continuous_apply n)

def character (g : ActingGroup) (y : ℕ → ZMod 2) : ZMod 2 :=
  g.toAdd.2 + pairing g.toAdd.1 y

private theorem character_mul (g k : ActingGroup) (y : ℕ → ZMod 2) :
    character (g * k) y = character g y + character k y := by
  change g.toAdd.2 + k.toAdd.2 + pairing (g.toAdd.1 + k.toAdd.1) y = _
  rw [pairing_add]
  dsimp [character]
  abel

def shear (g : ActingGroup) (x : PhaseSpace) : PhaseSpace :=
  (x.1, x.2 + character g x.1)

private theorem shear_involutive (g : ActingGroup) : Involutive (shear g) := by
  intro x
  simp [shear, add_assoc, ZModModule.add_self]

private theorem continuous_shear (g : ActingGroup) : Continuous (shear g) := by
  have hc : Continuous (character g) :=
    (continuous_of_discreteTopology : Continuous
      (fun a : ZMod 2 => g.toAdd.2 + a)).comp (continuous_pairing g.toAdd.1)
  exact continuous_fst.prodMk
    ((continuous_of_discreteTopology : Continuous
      (fun p : ZMod 2 × ZMod 2 => p.1 + p.2)).comp
        (continuous_snd.prodMk (hc.comp continuous_fst)))

/-- Every shear is an actual homeomorphism of the same compact space. -/
def shearHomeomorph (g : ActingGroup) : PhaseSpace ≃ₜ PhaseSpace where
  toFun := shear g
  invFun := shear g
  left_inv := by exact shear_involutive g
  right_inv := by exact shear_involutive g
  continuous_toFun := by exact continuous_shear g
  continuous_invFun := by exact continuous_shear g

/-- The faithful shear action as a homomorphism into Homeo(X). -/
def action : ActingGroup →* (PhaseSpace ≃ₜ PhaseSpace) where
  toFun := shearHomeomorph
  map_one' := by
    apply Homeomorph.ext
    intro x
    change (x.1, x.2 + character 1 x.1) = x
    simp [character, pairing]
  map_mul' g k := by
    apply Homeomorph.ext
    intro x
    change (x.1, x.2 + character (g * k) x.1) =
      (x.1, (x.2 + character k x.1) + character g x.1)
    apply congrArg (fun b : ZMod 2 => (x.1, b))
    change x.2 + character (g * k) x.1 =
      (x.2 + character k x.1) + character g x.1
    rw [character_mul]
    abel

private theorem action_injective : Injective action := by
  apply (injective_iff_map_eq_one action).mpr
  intro g hg
  have hpoint (y : ℕ → ZMod 2) : character g y = 0 := by
    have he := congrArg (fun f : PhaseSpace ≃ₜ PhaseSpace => (f (y, 0)).2) hg
    simpa [action, shearHomeomorph, shear] using he
  have he : g.toAdd.2 = 0 := by simpa [character, pairing] using hpoint 0
  have hv : g.toAdd.1 = 0 := by
    ext n
    have hn := hpoint (Pi.single n 1)
    simpa [character, he, pairing_single] using hn
  change g.toAdd = 0
  exact Prod.ext hv he

/-- The element flipping every fiber. -/
def flipElement : ActingGroup := Multiplicative.ofAdd (0, 1)

private theorem flip_apply (x : PhaseSpace) : action flipElement x = (x.1, x.2 + 1) := by
  simp [action, shearHomeomorph, shear, character, pairing, flipElement]

private theorem orbit_cover (g : ActingGroup) (x : PhaseSpace) :
    action g x = x ∨ action g x = action flipElement x := by
  have h : character g x.1 = 0 ∨ character g x.1 = 1 := by
    have hn := (character g x.1).val_lt
    have he := (character g x.1).natCast_zmod_val
    have hv : (character g x.1).val = 0 ∨ (character g x.1).val = 1 := by omega
    rcases hv with hv | hv
    · left; rw [← he, hv]; rfl
    · right; rw [← he, hv]; rfl
  rcases h with h | h
  · left; simp [action, shearHomeomorph, shear, h]
  · right; rw [flip_apply]; simp [action, shearHomeomorph, shear, h]

/-- All stronger clauses for the same countable non-finitely-generated action. -/
theorem faithful_infinite_image_vanishing :
    Countable ActingGroup ∧ Infinite ActingGroup ∧ ¬ Group.FG ActingGroup ∧
    Nonempty PhaseSpace ∧ CompactSpace PhaseSpace ∧ MetrizableSpace PhaseSpace ∧
    Injective action ∧ (Set.range action).Infinite ∧
    (∀ g : ActingGroup, g * g = 1) ∧
    (∀ g x, action g x = x ∨ action g x = action flipElement x) ∧
    (∀ x : PhaseSpace, action flipElement x ≠ x) ∧
    (∀ c ∈ Z1 action, ∃ u : C(PhaseSpace, ℝ),
      (∀ g x, c g x = u (action g x) - u x) ∧
      ‖u‖ ≤ (1 / 2 : ℝ) * ‖c flipElement‖) ∧
    B action = Z1 action ∧ C0Stable action := by
  letI : MetrizableSpace (ZMod 2) := inferInstance
  letI : UniformSpace (ZMod 2) := pseudoMetrizableSpaceUniformity (ZMod 2)
  letI : Filter.IsCountablyGenerated (uniformity (ZMod 2)) :=
    pseudoMetrizableSpaceUniformity_countably_generated (ZMod 2)
  letI : Filter.IsCountablyGenerated (uniformity (ℕ → ZMod 2)) := inferInstance
  letI : PseudoMetrizableSpace (ℕ → ZMod 2) := UniformSpace.pseudoMetrizableSpace
  letI : MetrizableSpace (ℕ → ZMod 2) := inferInstance
  have htransfer (c : ActingGroup → C(PhaseSpace, ℝ)) (hc : c ∈ Z1 action) :
      delta action ((-(1 / 2 : ℝ)) • c flipElement) = c := by
    funext g
    apply ContinuousMap.ext
    intro x
    exact (two_point_transfer action square_one flipElement orbit_cover c hc g x).symm
  have heq : B action = Z1 action := by
    ext c
    constructor
    · rintro ⟨u, rfl⟩
      exact delta_mem action u
    · intro hc
      exact ⟨_, htransfer c hc⟩
  refine ⟨inferInstance, inferInstance, not_fg, inferInstance, inferInstance,
    inferInstance, action_injective, Set.infinite_range_of_injective action_injective, ?_,
    orbit_cover, ?_, ?_, heq, ?_⟩
  · exact square_one
  · intro x he
    have hb := congrArg Prod.snd he
    rw [flip_apply] at hb
    simpa using hb
  · intro c hc
    refine ⟨(-(1 / 2 : ℝ)) • c flipElement, ?_, ?_⟩
    · exact two_point_transfer action square_one flipElement orbit_cover c hc
    · rw [norm_smul, Real.norm_eq_abs]
      norm_num
  · unfold C0Stable
    have hs : {c : Z1 action | (c : ActingGroup → C(PhaseSpace, ℝ)) ∈ B action} =
        Set.univ := by
      ext c
      simp [heq, c.property]
    rw [hs]
    exact isClosed_univ

/-- The source's universal finite-image criterion on countable non-finitely-generated groups. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Countable G], ¬ Group.FG G →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (α : G →* (X ≃ₜ X)), C0Stable α ↔ (Set.range α).Finite

/-- The literal negation of the source criterion. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨_, _, hfg, _, _, _, _, hi, _, _, _, _, _, hs⟩ :=
    faithful_infinite_image_vanishing
  exact hi ((h ActingGroup hfg PhaseSpace action).mp hs)

#check claim
#check result
#print axioms two_point_transfer
#print axioms faithful_infinite_image_vanishing
#print axioms result

end

end D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation
