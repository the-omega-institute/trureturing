/- GID: D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.claim; result=D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.result; claim=D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.claim
   digest: Positive decomposition classes coexist with failure of semiperfectness. -/

import D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo.Obstruction
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

namespace D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo

open Matrix

private def multiplicationByRoot : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, -1]

private def multiplicationByRootSquared : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 1; -1, 0]

private def conjugation : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -1; 0, -1]

private def rotationMatrix (i : ZMod 6) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i.val % 3 = 0 then 1
  else if i.val % 3 = 1 then multiplicationByRootSquared
  else multiplicationByRoot

private def groupMatrix : Dic12 → Matrix (Fin 2) (Fin 2) ℤ
  | .a i => rotationMatrix i
  | .xa i => conjugation * rotationMatrix i

private theorem groupMatrix_mul (g h : Dic12) :
    groupMatrix (g * h) = groupMatrix g * groupMatrix h := by
  rcases g with i | i <;> rcases h with j | j <;>
    fin_cases i <;> fin_cases j <;> apply Matrix.ext <;>
    intro x y <;> fin_cases x <;> fin_cases y <;> decide

/-- The integral representation whose rotation is multiplication by ζ₃ and
whose reflection is conjugation, in the basis `(1, ζ₃)`. -/
private def eisensteinMatrices : Dic12 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := groupMatrix
  map_one' := rfl
  map_mul' := groupMatrix_mul

/-- The same representation over every coefficient ring, including the
localization at two, the rationals, and the residue field. -/
private noncomputable def eisensteinRepresentation (R : Type*) [CommRing R] :
    Representation R Dic12 (Fin 2 → R) :=
  (((LinearMap.toMatrixAlgEquiv' :
    Module.End R (Fin 2 → R) ≃ₐ[R] Matrix (Fin 2) (Fin 2) R).symm.toMonoidHom).comp
      (Int.castRingHom R).mapMatrix.toMonoidHom).comp eisensteinMatrices

private theorem eisensteinMatrices_a : eisensteinMatrices a = multiplicationByRoot := by decide
private theorem eisensteinMatrices_b : eisensteinMatrices b = conjugation := by decide
private theorem eisensteinMatrices_z : eisensteinMatrices z = 1 := by decide

private theorem eisensteinMatrices_reduce {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Dic12) :
    f.mapMatrix ((Int.castRingHom R).mapMatrix (eisensteinMatrices g)) =
      (Int.castRingHom S).mapMatrix (eisensteinMatrices g) := by
  apply Matrix.ext
  intro i j
  exact map_intCast f (eisensteinMatrices g i j)

private theorem eisensteinRepresentation_apply {R : Type*} [CommRing R] (g : Dic12) (x : Fin 2 → R) :
    eisensteinRepresentation R g x = (Int.castRingHom R).mapMatrix (eisensteinMatrices g) *ᵥ x :=
  rfl

private theorem eisensteinRepresentation_a (x : Fin 2 → Residue) :
    eisensteinRepresentation Residue a x = ![x 1, x 0 + x 1] := by
  rw [eisensteinRepresentation_apply, eisensteinMatrices_a]
  funext i
  fin_cases i <;>
    simp [multiplicationByRoot, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show (-1 : Residue) = 1 by decide]

private theorem eisensteinRepresentation_b (x : Fin 2 → Residue) :
    eisensteinRepresentation Residue b x = ![x 0 + x 1, x 1] := by
  rw [eisensteinRepresentation_apply, eisensteinMatrices_b]
  funext i
  fin_cases i <;>
    simp [conjugation, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show (-1 : Residue) = 1 by decide]

private theorem eisensteinRepresentation_z (x : Fin 2 → Residue) :
    eisensteinRepresentation Residue z x = x := by
  rw [eisensteinRepresentation_apply, eisensteinMatrices_z, map_one, Matrix.one_mulVec]

open Module Representation

private theorem group_normal_form (g : Dic12) :
    ∃ i : Fin 2, ∃ j : Fin 3, ∃ k : Fin 2, g = b ^ i.val * a ^ j.val * z ^ k.val := by
  rcases g with n | n <;> fin_cases n <;> decide

private theorem intertwining_of_generators {V W : Type*}
    [AddCommGroup V] [Module Residue V] [AddCommGroup W] [Module Residue W]
    (ρ : Representation Residue Dic12 V) (σ : Representation Residue Dic12 W)
    (f : V →ₗ[Residue] W)
    (ha : ∀ v, f (ρ a v) = σ a (f v)) (hb : ∀ v, f (ρ b v) = σ b (f v))
    (hz : ∀ v, f (ρ z v) = σ z (f v)) : ∀ g v, f (ρ g v) = σ g (f v) := by
  intro g v
  obtain ⟨i, j, k, rfl⟩ := group_normal_form g
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pow_succ, map_mul, Module.End.mul_apply, ha, hb, hz]

section Simple

variable {V : Type*} [AddCommGroup V] [Module Residue V]
variable (ρ : Representation Residue Dic12 V) [ρ.IsIrreducible]

private theorem add_self_eq_zero_residue (v : V) : v + v = 0 := by
  rw [← two_smul Residue, show (2 : Residue) = 0 by decide, zero_smul]

private theorem neg_eq_self_residue (v : V) : -v = v :=
  (eq_neg_of_add_eq_zero_left (add_self_eq_zero_residue v)).symm

private theorem central_involution_on_simple : ∀ v, ρ z v = v := by
  let φ := Representation.IntertwiningMap.centralMul ρ z
    (Submonoid.mem_center_iff.mpr fun g => (z_commutes g).symm.eq)
  let T : ρ.IntertwiningMap ρ := φ - 1
  have hT (v : V) : T v = ρ z v - v := rfl
  have hz2 : z * z = 1 := by simpa only [pow_two] using dic12_relations.2.2.2.1
  have hρ2 (v : V) : ρ z (ρ z v) = v := by
    change (ρ z * ρ z) v = v
    rw [← map_mul, hz2, map_one, Module.End.one_apply]
  have hnil (v : V) : T (T v) = 0 := by
    simp only [hT, map_sub, hρ2]
    simp only [sub_eq_add_neg, neg_eq_self_residue]
    calc
      _ = (v + v) + (ρ z v + ρ z v) := by abel
      _ = 0 := by rw [add_self_eq_zero_residue, add_self_eq_zero_residue, add_zero]
  intro v
  rcases Representation.IsIrreducible.injective_or_eq_zero T with hi | h
  · have hv : T v = 0 := hi (by rw [hnil, map_zero])
    exact sub_eq_zero.mp (by rwa [hT] at hv)
  · have hv : T v = 0 := by rw [h]; rfl
    exact sub_eq_zero.mp (by rwa [hT] at hv)

private theorem cubicNorm_on_simple :
    (∀ v, ρ.asAlgebraHom cubicSum v = v) ∨ (∀ v, ρ.asAlgebraHom cubicSum v = 0) := by
  let T := Representation.IntertwiningMap.centralAlgebraMul ρ
    (Submonoid.mem_center_iff.mpr fun g => (cubicNorm_central g).symm.eq)
  have hT (v : V) : T v = ρ.asAlgebraHom cubicSum v := rfl
  have hid : cubicSum * cubicSum = cubicSum := by
    rw [cubicNorm_mul_self, show (3 : Residue) = 1 by decide, one_smul]
  rcases Representation.IsIrreducible.injective_or_eq_zero T with hi | h
  · left
    intro v
    apply hi
    rw [hT, hT, ← Module.End.mul_apply, ← map_mul, hid]
  · right
    intro v
    rw [← hT, h]
    rfl

private theorem b_fixed_nonzero : ∃ v : V, v ≠ 0 ∧ ρ b v = v := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ResidueGroupRing ρ.asModule
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := exists_ne (0 : ρ.asModule)
  by_cases hb : ρ b v = v
  · exact ⟨v, hv, hb⟩
  have hB2 : ∀ x, ρ b (ρ b x) = x := by
    intro x
    change (ρ b * ρ b) x = x
    have hz : b * b = z := by simpa only [pow_two] using dic12_relations.2.2.1
    rw [← map_mul, hz, central_involution_on_simple ρ]
  refine ⟨ρ b v - v, sub_ne_zero.mpr hb, ?_⟩
  rw [map_sub, hB2, sub_eq_add_neg, sub_eq_add_neg, neg_eq_self_residue, neg_eq_self_residue,
    add_comm]

private theorem residue_zero_or_one (x : Residue) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [ρ.IsIrreducible] in
private theorem cubicNorm_apply (w : V) :
    ρ.asAlgebraHom cubicSum w = w + ρ a w + ρ a (ρ a w) := by
  simp [cubicNorm, Module.End.mul_apply]

private theorem a_mul_cubicNorm : groupBasis a * cubicSum = cubicSum := by
  have h : a * (a * a) = 1 := by decide
  simp only [groupBasis, cubicNorm, mul_add, mul_one, ← map_mul, h, map_one]
  abel

omit [ρ.IsIrreducible] in
private theorem a_action_eq_of_cubicNorm_eq_zero
    (h : ∀ w, ρ.asAlgebraHom cubicSum w = 0) (w : V) :
    ρ a (ρ a w) = w + ρ a w := by
  have hw := h w
  rw [cubicNorm_apply] at hw
  rw [eq_neg_of_add_eq_zero_right hw, neg_eq_self_residue]

/-- Every simple residue representation is trivial or is the reduction of
the rank-two Eisenstein lattice. -/
private theorem classify_simple :
    Nonempty ((Representation.trivial Residue Dic12 Residue).Equiv ρ) ∨
      Nonempty ((eisensteinRepresentation Residue).Equiv ρ) := by
  obtain ⟨v, hv, hb⟩ := b_fixed_nonzero ρ
  rcases cubicNorm_on_simple ρ with hC | hC
  · left
    have ha (w : V) : ρ a w = w := by
      calc
        ρ a w = ρ a (ρ.asAlgebraHom cubicSum w) := by rw [hC]
        _ = ρ.asAlgebraHom (groupBasis a * cubicSum) w := by
          simp [groupBasis, Module.End.mul_apply]
        _ = w := by rw [a_mul_cubicNorm, hC]
    let τ := Representation.trivial Residue Dic12 Residue
    let F : Residue →ₗ[Residue] V := (LinearMap.id : Residue →ₗ[Residue] Residue).smulRight v
    let f := F.intertwiningMap_of_isIntertwiningMap τ ρ (intertwining_of_generators τ ρ F
      (fun x => by simp [τ, ha])
      (fun x => by simp [τ, F, hb])
      (fun x => by simp [τ, central_involution_on_simple ρ]))
    have hf : f ≠ 0 := by
      intro h
      have hz := congrArg (fun g : τ.IntertwiningMap ρ => g (1 : Residue)) h
      apply hv
      simpa [f, F] using hz
    have hi : Function.Injective f := by
      change Function.Injective F
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro x hx
      change x • v = 0 at hx
      exact (smul_eq_zero.mp hx).resolve_right hv
    exact ⟨f.ofBijective ⟨hi, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩⟩
  · right
    have hvA : ρ a v ≠ 0 := by
      intro h
      have h' := a_action_eq_of_cubicNorm_eq_zero ρ hC v
      rw [h, map_zero, add_zero] at h'
      exact hv h'.symm
    have hn : ρ a v ≠ v := by
      intro h
      have h' := a_action_eq_of_cubicNorm_eq_zero ρ hC v
      rw [h, h, add_self_eq_zero_residue] at h'
      exact hv h'
    have hbA : ρ b (ρ a v) = v + ρ a v := by
      have h := congrArg (fun g => ρ g v) dic12_relations.2.2.2.2
      simpa only [map_mul, Module.End.mul_apply, hb,
        a_action_eq_of_cubicNorm_eq_zero ρ hC] using h
    let σ := eisensteinRepresentation Residue
    let F : (Fin 2 → Residue) →ₗ[Residue] V :=
      (LinearMap.proj (0 : Fin 2)).smulRight v +
        (LinearMap.proj (1 : Fin 2)).smulRight (ρ a v)
    have happ (x : Fin 2 → Residue) : F x = x 0 • v + x 1 • ρ a v := rfl
    let f := F.intertwiningMap_of_isIntertwiningMap σ ρ
      (intertwining_of_generators σ ρ F
        (fun x => by
          simp [σ, happ, eisensteinRepresentation_a, map_smul, map_add,
            a_action_eq_of_cubicNorm_eq_zero ρ hC]
          module)
        (fun x => by
          simp [σ, happ, eisensteinRepresentation_b, map_smul, map_add, hb, hbA]
          module)
        (fun x => by simp [σ, eisensteinRepresentation_z, central_involution_on_simple ρ]))
    have hf : f ≠ 0 := by
      intro h
      have hz := congrArg (fun g : σ.IntertwiningMap ρ => g ![1, 0]) h
      apply hv
      simpa [f, happ] using hz
    have hi : Function.Injective f := by
      change Function.Injective F
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro x hx
      change F x = 0 at hx
      rw [happ] at hx
      rcases residue_zero_or_one (x 0) with hx0 | hx0 <;>
        rcases residue_zero_or_one (x 1) with hx1 | hx1
      · funext j
        fin_cases j
        · exact hx0
        · exact hx1
      · exact (hvA (by simpa [hx0, hx1] using hx)).elim
      · exact (hv (by simpa [hx0, hx1] using hx)).elim
      · exfalso
        apply hn
        have h : v + ρ a v = 0 := by simpa [hx0, hx1] using hx
        simpa only [neg_eq_self_residue] using eq_neg_of_add_eq_zero_right h
    exact ⟨f.ofBijective ⟨hi, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩⟩

end Simple

/-- A generator for the Grothendieck group of finitely generated left modules. -/
structure FGModule (R : Type) [Ring R] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]

attribute [instance] FGModule.addCommGroup FGModule.module FGModule.finite

namespace FGModule

abbrev of (R M : Type) [Ring R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    FGModule R := ⟨M⟩

variable {R : Type} [Ring R]

/-- Relations identifying isomorphic modules and imposing short exact additivity. -/
inductive Relation : FreeAbelianGroup (FGModule R) → Prop
  | iso (X Y : FGModule R) (e : X.carrier ≃ₗ[R] Y.carrier) :
      Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | exact (X Y Z : FGModule R)
      (f : X.carrier →ₗ[R] Y.carrier) (g : Y.carrier →ₗ[R] Z.carrier)
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (h : LinearMap.range f = LinearMap.ker g) :
      Relation (FreeAbelianGroup.of Y - (FreeAbelianGroup.of X + FreeAbelianGroup.of Z))

def relations (R : Type) [Ring R] : AddSubgroup (FreeAbelianGroup (FGModule R)) :=
  AddSubgroup.closure {x | Relation x}

abbrev G0 (R : Type) [Ring R] := FreeAbelianGroup (FGModule R) ⧸ relations R

def cl (X : FGModule R) : G0 R :=
  (QuotientAddGroup.mk' (relations R)) (FreeAbelianGroup.of X)

private theorem cl_iso (X Y : FGModule R) (e : X.carrier ≃ₗ[R] Y.carrier) : cl X = cl Y := by
  rw [← sub_eq_zero, cl, cl, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Relation.iso X Y e))

private theorem cl_exact (X Y Z : FGModule R)
    (f : X.carrier →ₗ[R] Y.carrier) (g : Y.carrier →ₗ[R] Z.carrier)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : LinearMap.range f = LinearMap.ker g) : cl Y = cl X + cl Z := by
  rw [← sub_eq_zero, cl, cl, cl, ← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Relation.exact X Y Z f g hf hg h))

private theorem cl_subsingleton (X : FGModule R) [Subsingleton X.carrier] : cl X = 0 := by
  have h := cl_exact X X X (LinearMap.id : X.carrier →ₗ[R] X.carrier) LinearMap.id
    Function.injective_id Function.surjective_id (Subsingleton.elim _ _)
  exact add_left_cancel (h.symm.trans (add_zero (cl X)).symm)

private theorem cl_prod (X Y : FGModule R) :
    cl (of R (X.carrier × Y.carrier)) = cl X + cl Y := by
  apply cl_exact X _ Y (LinearMap.inl R X.carrier Y.carrier)
    (LinearMap.snd R X.carrier Y.carrier)
  · exact LinearMap.inl_injective
  · exact LinearMap.snd_surjective
  · exact LinearMap.range_inl _ _ _

end FGModule

private noncomputable abbrev trivialSimple : FGModule ResidueGroupRing := by
  let σ := Representation.trivial Residue Dic12 Residue
  letI : Module.Finite ResidueGroupRing σ.asModule :=
    Module.Finite.of_restrictScalars_finite Residue ResidueGroupRing σ.asModule
  exact FGModule.of _ σ.asModule

private noncomputable abbrev eisensteinSimple : FGModule ResidueGroupRing := by
  let σ := eisensteinRepresentation Residue
  letI : Module.Finite ResidueGroupRing σ.asModule :=
    Module.Finite.of_restrictScalars_finite Residue ResidueGroupRing σ.asModule
  exact FGModule.of _ σ.asModule

set_option backward.isDefEq.respectTransparency false in
private theorem simple_class (X : FGModule ResidueGroupRing)
    [IsSimpleModule ResidueGroupRing X.carrier] :
    X.cl = trivialSimple.cl ∨ X.cl = eisensteinSimple.cl := by
  let : Module (MonoidAlgebra Residue Dic12) X.carrier := X.module
  let : Module Residue (RestrictScalars Residue (MonoidAlgebra Residue Dic12) X.carrier) :=
    RestrictScalars.module Residue (MonoidAlgebra Residue Dic12) X.carrier
  let ρ := Representation.ofModule (k := Residue) (G := Dic12) X.carrier
  have : Representation.IsIrreducible ρ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule X.carrier).mp inferInstance
  let base : ρ.asModule ≃ₗ[ResidueGroupRing] X.carrier :=
    { toAddEquiv := (ρ.asModuleEquiv.toAddEquiv).trans (RestrictScalars.addEquiv _ _ _)
      map_smul' := Representation.smul_ofModule_asModule X.carrier }
  rcases classify_simple ρ with h | h
  · left
    obtain ⟨e⟩ := h
    let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
    exact FGModule.cl_iso X trivialSimple ((LinearEquiv.ofBijective f e.bijective).trans base).symm
  · right
    obtain ⟨e⟩ := h
    let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
    exact FGModule.cl_iso X eisensteinSimple ((LinearEquiv.ofBijective f e.bijective).trans base).symm

private theorem finiteLength_class {M : Type} [AddCommGroup M] [Module ResidueGroupRing M]
    (h : IsFiniteLength ResidueGroupRing M) :
    ∀ [Module.Finite ResidueGroupRing M], ∃ m n : ℕ,
      (FGModule.of ResidueGroupRing M).cl = m • trivialSimple.cl + n • eisensteinSimple.cl := by
  induction h with
  | @of_subsingleton M _ _ hs =>
    intro hf
    have : Subsingleton M := hs
    exact ⟨0, 0, by simp only [zero_nsmul, add_zero]; apply FGModule.cl_subsingleton⟩
  | @of_simple_quotient M _ _ N hs hN ih =>
    intro hf
    have : IsNoetherian ResidueGroupRing N :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).1
    have : Module.Finite ResidueGroupRing N := inferInstance
    obtain ⟨m, n, he⟩ := ih
    have hsum := FGModule.cl_exact (FGModule.of ResidueGroupRing N)
      (FGModule.of ResidueGroupRing M) (FGModule.of ResidueGroupRing (M ⧸ N))
      N.subtype N.mkQ N.injective_subtype N.mkQ_surjective (by simp)
    rw [hsum, he]
    rcases @simple_class (FGModule.of ResidueGroupRing (M ⧸ N)) hs with hh | hh
    · exact ⟨m + 1, n, by rw [hh, add_nsmul, one_nsmul]; ac_rfl⟩
    · exact ⟨m, n + 1, by rw [hh, add_nsmul, one_nsmul]; ac_rfl⟩

/-- Every finite residue representation has a class which is a sum of the two simple classes. -/
private theorem modular_class (X : FGModule ResidueGroupRing) :
    ∃ m n : ℕ, X.cl = m • trivialSimple.cl + n • eisensteinSimple.cl := by
  have : Finite ResidueGroupRing := by
    exact Finite.of_equiv (Dic12 →₀ Residue) MonoidAlgebra.coeffEquiv.symm
  have : Finite X.carrier := Module.finite_of_finite ResidueGroupRing
  have h : IsFiniteLength ResidueGroupRing X.carrier :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩
  cases X
  exact finiteLength_class h

open Matrix

/-- A finite free lattice with a group action, written in an integral basis. -/
structure BasedLattice (O G : Type) [CommRing O] [Group G] where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  action : G →* Matrix ι ι O

attribute [instance] BasedLattice.fintype BasedLattice.decEq

namespace BasedLattice

variable {O G S : Type} [CommRing O] [Group G] [CommRing S]

/-- Scalar extension in the lattice's basis. For a fraction field this is the
rationalization. For the residue field this is reduction. -/
noncomputable def extend (L : BasedLattice O G) (f : O →+* S) :
    Representation S G (L.ι → S) :=
  (LinearMap.toMatrixAlgEquiv' :
    Module.End S (L.ι → S) ≃ₐ[S] Matrix L.ι L.ι S).symm.toMonoidHom.comp
      (f.mapMatrix.toMonoidHom.comp L.action)

private theorem extend_apply (L : BasedLattice O G) (f : O →+* S) (g : G) (x : L.ι → S) :
    L.extend f g x = f.mapMatrix (L.action g) *ᵥ x :=
  rfl

/-- Entrywise scalar extension is the tensor-product base change of the
underlying free module. -/
private theorem isBaseChange (L : BasedLattice O G) [Algebra O S] :
    IsBaseChange S ((Algebra.linearMap O S).compLeft L.ι) :=
  (IsBaseChange.linearMap O S).finitePow L.ι

/-- The scalar extension map intertwines the original and extended actions. -/
private theorem extend_equivariant (L : BasedLattice O G) (f : O →+* S)
    (g : G) (x : L.ι → O) :
    f ∘ (L.extend (RingHom.id O) g x) = L.extend f g (f ∘ x) := by
  funext i
  simp only [Function.comp_apply, extend_apply, RingHom.mapMatrix_id, RingHom.id_apply]
  exact f.map_mulVec (L.action g) x i

noncomputable abbrev extendedModule (L : BasedLattice O G) (f : O →+* S) :
    FGModule (MonoidAlgebra S G) := by
  let σ := L.extend f
  letI : Module.Finite (MonoidAlgebra S G) σ.asModule :=
    Module.Finite.of_restrictScalars_finite S (MonoidAlgebra S G) σ.asModule
  exact FGModule.of _ σ.asModule

private abbrev trivial (O G ι : Type) [CommRing O] [Group G] [Fintype ι] [DecidableEq ι] :
    BasedLattice O G := ⟨ι, 1⟩

private noncomputable abbrev eisenstein : BasedLattice LocalTwo Dic12 :=
  ⟨Fin 2, (Int.castRingHom LocalTwo).mapMatrix.toMonoidHom.comp eisensteinMatrices⟩

private noncomputable abbrev sum (L M : BasedLattice O G) : BasedLattice O G where
  ι := L.ι ⊕ M.ι
  action :=
    { toFun := fun g => Matrix.fromBlocks (L.action g) 0 0 (M.action g)
      map_one' := by rw [map_one, map_one, Matrix.fromBlocks_one]
      map_mul' g h := by
        simp [Matrix.fromBlocks_multiply] }

/-- Linear extension of an intertwiner to the two group-ring module actions. -/
private theorem map_group_ring_smul
    {V W : Type} [AddCommGroup V] [Module (MonoidAlgebra S G) V]
    [AddCommGroup W] [Module (MonoidAlgebra S G) W]
    (F : V →+ W)
    (h : ∀ (g : G) (s : S) (x : V), F (MonoidAlgebra.single g s • x) =
      MonoidAlgebra.single g s • F x)
    (r : MonoidAlgebra S G) (x : V) : F (r • x) = r • F x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | single g s => exact h g s x
  | add u v hu hv => simp [add_smul, hu, hv]

private noncomputable def sumEquiv (L M : BasedLattice O G) (f : O →+* S) :
    ((L.sum M).extend f).asModule ≃ₗ[MonoidAlgebra S G]
      (L.extend f).asModule × (M.extend f).asModule := by
  let E := LinearEquiv.sumArrowLequivProdArrow L.ι M.ι S S
  let F : ((L.sum M).extend f).asModule ≃+
      (L.extend f).asModule × (M.extend f).asModule := E.toAddEquiv
  refine { toAddEquiv := F, map_smul' := map_group_ring_smul F.toAddMonoidHom ?_ }
  intro g s x
  have hh : f.mapMatrix ((L.sum M).action g) =
      Matrix.fromBlocks (f.mapMatrix (L.action g)) 0 0 (f.mapMatrix (M.action g)) := by
    change (Matrix.fromBlocks (L.action g) 0 0 (M.action g)).map f = _
    rw [Matrix.fromBlocks_map]
    simp
  let x' : L.ι ⊕ M.ι → S := ((L.sum M).extend f).asModuleEquiv x
  have hblock : (L.sum M).extend f g x' =
      Sum.elim (f.mapMatrix (L.action g) *ᵥ (x' ∘ Sum.inl))
        (f.mapMatrix (M.action g) *ᵥ (x' ∘ Sum.inr)) := by
    rw [extend_apply, hh, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add]
  apply Prod.ext
  · simp only [Prod.smul_fst, Representation.single_smul]
    funext i
    change s * ((L.sum M).extend f g x') (Sum.inl i) =
      s * (L.extend f g (x' ∘ Sum.inl)) i
    rw [hblock, extend_apply]
    rfl
  · simp only [Prod.smul_snd, Representation.single_smul]
    funext i
    change s * ((L.sum M).extend f g x') (Sum.inr i) =
      s * (M.extend f g (x' ∘ Sum.inr)) i
    rw [hblock, extend_apply]
    rfl

private theorem sum_class (L M : BasedLattice O G) (f : O →+* S) :
    ((L.sum M).extendedModule f).cl =
      (L.extendedModule f).cl + (M.extendedModule f).cl :=
  (FGModule.cl_iso _ _ (sumEquiv L M f)).trans (FGModule.cl_prod _ _)

private theorem zero_class (f : O →+* S) :
    ((trivial O G (Fin 0)).extendedModule f).cl = 0 := by
  have h : Subsingleton (Fin 0 → S) := inferInstance
  exact @FGModule.cl_subsingleton _ _ _ h

private noncomputable def trivialEquiv :
    (((trivial LocalTwo Dic12 (Fin 1)).extend localTwoResidue).asModule) ≃ₗ[ResidueGroupRing]
      (Representation.trivial Residue Dic12 Residue).asModule := by
  let E := LinearEquiv.funUnique (Fin 1) Residue Residue
  let F : ((trivial LocalTwo Dic12 (Fin 1)).extend localTwoResidue).asModule ≃+
      (Representation.trivial Residue Dic12 Residue).asModule := E.toAddEquiv
  refine { toAddEquiv := F, map_smul' := map_group_ring_smul F.toAddMonoidHom ?_ }
  intro g s x
  simp only [Representation.single_smul]
  let x' := ((trivial LocalTwo Dic12 (Fin 1)).extend localTwoResidue).asModuleEquiv x
  change E (s • ((trivial LocalTwo Dic12 (Fin 1)).extend localTwoResidue g x')) =
    s • E x'
  rw [extend_apply]
  simp [trivial]

private theorem trivial_class :
    ((trivial LocalTwo Dic12 (Fin 1)).extendedModule localTwoResidue).cl = trivialSimple.cl :=
  FGModule.cl_iso _ _ trivialEquiv

private theorem eisenstein_class :
    (eisenstein.extendedModule localTwoResidue).cl = eisensteinSimple.cl := by
  have h : eisenstein.extend localTwoResidue = eisensteinRepresentation Residue := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    rw [extend_apply, eisensteinRepresentation_apply]
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) Residue => A *ᵥ x)
      (eisensteinMatrices_reduce localTwoResidue g)
  apply FGModule.cl_iso
  change (eisenstein.extend localTwoResidue).asModule ≃ₗ[ResidueGroupRing]
    (eisensteinRepresentation Residue).asModule
  rw [h]

end BasedLattice

/-- The representation obtained by entrywise specialization is the equivariant
tensor product of the integral representation with the new scalar ring. -/
def BasedLattice.IsScalarExtension {O G S : Type} [CommRing O] [Group G] [CommRing S]
    (L : BasedLattice O G) (f : O →+* S) : Prop :=
  letI := f.toAlgebra
  IsBaseChange S ((Algebra.linearMap O S).compLeft L.ι) ∧
    ∀ g x, f ∘ (L.extend (RingHom.id O) g x) = L.extend f g (f ∘ x)

private theorem BasedLattice.isScalarExtension {O G S : Type} [CommRing O] [Group G] [CommRing S]
    (L : BasedLattice O G) (f : O →+* S) : L.IsScalarExtension f := by
  let _ := f.toAlgebra
  exact ⟨L.isBaseChange, L.extend_equivariant f⟩

/-- Class-level positive inclusion, using an actual lattice for each class in
the positive image of the Cartan map. -/
def PositiveInclusion (O G k : Type) [CommRing O] [Group G] [CommRing k]
    (fraction : O →+* ℚ) (residue : O →+* k) : Prop :=
  ∀ P : FGModule (MonoidAlgebra k G), Module.Projective (MonoidAlgebra k G) P.carrier →
    ∃ L : BasedLattice O G, L.IsScalarExtension fraction ∧ L.IsScalarExtension residue ∧
      (L.extendedModule residue).cl = P.cl

private theorem lattice_for_sum (m n : ℕ) :
    ∃ L : BasedLattice LocalTwo Dic12, (L.extendedModule localTwoResidue).cl =
      m • trivialSimple.cl + n • eisensteinSimple.cl := by
  induction m with
  | zero =>
    simp only [zero_nsmul, zero_add]
    induction n with
    | zero =>
      refine ⟨BasedLattice.trivial LocalTwo Dic12 (Fin 0), ?_⟩
      simpa using BasedLattice.zero_class (G := Dic12) localTwoResidue
    | succ n ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨L.sum BasedLattice.eisenstein, by
        rw [BasedLattice.sum_class, hL, BasedLattice.eisenstein_class, succ_nsmul]⟩
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L.sum (BasedLattice.trivial _ _ (Fin 1)), by
      rw [BasedLattice.sum_class, hL, BasedLattice.trivial_class, succ_nsmul]
      ac_rfl⟩

/-- Every finitely generated modular module has the Grothendieck class of the
reduction of a lattice, including every finitely generated projective. -/
private theorem dic12_positive_inclusion :
    PositiveInclusion LocalTwo Dic12 Residue localTwoToRat localTwoResidue := by
  intro P _
  obtain ⟨m, n, h⟩ := modular_class P
  obtain ⟨L, hL⟩ := lattice_for_sum m n
  exact ⟨L, L.isScalarExtension _, L.isScalarExtension _, hL.trans h.symm⟩

namespace Conjecture

def primeAt (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance (p : ℕ) [Fact p.Prime] : (primeAt p).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime
    (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime)))

abbrev LocalAt (p : ℕ) [Fact p.Prime] := Localization.AtPrime (primeAt p)

noncomputable def residueAt (p : ℕ) [Fact p.Prime] : LocalAt p →+* ZMod p :=
  IsLocalization.lift (g := Int.castRingHom (ZMod p)) fun (y : (primeAt p).primeCompl) => by
    rw [isUnit_iff_ne_zero]
    intro hy
    exact y.property (show (y : ℤ) ∈ primeAt p from
      Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy))

noncomputable def fractionAt (p : ℕ) [Fact p.Prime] : LocalAt p →+* ℚ :=
  IsLocalization.lift (g := Int.castRingHom ℚ) fun (y : (primeAt p).primeCompl) => by
    rw [isUnit_iff_ne_zero]
    intro hy
    apply y.property
    change (y : ℤ) ∈ primeAt p
    have hy0 : (y : ℤ) = 0 := Int.cast_eq_zero.mp hy
    simpa only [hy0] using (primeAt p).zero_mem

/-- Johnston–Rumynin Conjecture 9. The class-level condition uses representatives
of the two positive Grothendieck images, with decomposition evaluated on a lattice. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
    Semiperfect (MonoidAlgebra (LocalAt p) G) ↔
      PositiveInclusion (LocalAt p) G (ZMod p) (fractionAt p) (residueAt p)

/-- The dicyclic group of order twelve at the prime two refutes the proposed
implication from positive Grothendieck inclusion to semiperfectness. -/
theorem result : ¬ claim := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hTwo := h Dic12 2
  change Semiperfect (MonoidAlgebra LocalTwo Dic12) ↔
    PositiveInclusion LocalTwo Dic12 Residue (fractionAt 2) (residueAt 2) at hTwo
  have hr : residueAt 2 = localTwoResidue := rfl
  have hq : fractionAt 2 = localTwoToRat := rfl
  rw [hr, hq] at hTwo
  exact dic12_not_semiperfect (hTwo.mpr dic12_positive_inclusion)

end Conjecture

end D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo
