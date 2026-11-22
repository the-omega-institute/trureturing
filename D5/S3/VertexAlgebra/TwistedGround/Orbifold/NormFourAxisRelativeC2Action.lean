/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The negative norm-four axis modes descend to the relative C2 quotient. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2Cube
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsing

/-! Descent of the negative Virasoro modes of the actual norm-four Ising axis.
We use the fixed-source Borcherds law on the negative twisted sector. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open LatticeInvolution (FixedCarrier fixedMode fixedTranslation)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

open private fixedInclusion finsum_mem from D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
open private axis fixedInclusion_axis from D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2Cube
open private full_field_closed from D5.S3.VertexAlgebra.Lattice.NormFourVacuumVertexAlgebra

variable {D : LatticeData} {hu : IsUnit D.G.det} {a : Charge D} {s : ℂ}

-- Naming the instances prevents typeclass search from unfolding the twisted carrier.
scoped instance oddAddCommGroup (D : LatticeData) (hu : IsUnit D.G.det) :
    AddCommGroup (Odd D hu) := (paritySpace D hu (-1)).addCommGroup

scoped instance oddModule (D : LatticeData) (hu : IsUnit D.G.det) :
    Module ℂ (Odd D hu) := (paritySpace D hu (-1)).module

local notation "C" => relativeC2 D hu a s
local notation "π" => Submodule.mkQ (relativeC2 D hu a s)
local notation "L" => axisMode D hu a s

private def axisProduct (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (n : ℤ) : Axis D a s :=
  ⟨LatticeAllStateReconstruction.mu D u.val n v.val,
    full_field_closed D a ha s hs u.val u.property n v.val v.property⟩

private theorem fixedInclusion_product (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (n : ℤ) :
    fixedInclusion (axisProduct ha hs u v n) =
      fixedMode D (fixedInclusion u) n (fixedInclusion v) :=
  Subtype.ext rfl

private theorem product_mode_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (m : Odd D hu) (i n : ℤ) (hn : n ≤ -2) :
    ρ (fixedMode D (fixedInclusion u) i (fixedInclusion v)) n m ∈ C := by
  have mem := higher_mode_mem ha hs (axisProduct ha hs u v i) m n hn
  have eq := fixedInclusion_product ha hs u v i
  exact Eq.mp (congrArg (fun w : FixedCarrier D => ρ w n m ∈ C) eq) mem

private theorem commutator_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (m : Odd D hu) (p : ℤ) (hp : p ≤ 0) :
    ρ (fixedInclusion u) p (ρ (fixedInclusion v) (-2) m) -
      ρ (fixedInclusion v) (-2) (ρ (fixedInclusion u) p m) ∈ C := by
  let f (i : ℕ) : Odd D hu := integerBinomial p i •
    ρ (fixedMode D (fixedInclusion u) i (fixedInclusion v)) (p + -2 - i) m
  have hsum : (∑ᶠ i : ℕ, f i) ∈ C :=
    @finsum_mem (Odd D hu) (paritySpace D hu (-1)).addCommMonoid
      (paritySpace D hu (-1)).module C f
      (fun i => (C).smul_mem (integerBinomial p i)
        (product_mode_mem ha hs u v m i (p + -2 - i) (by omega)))
  have eq := FixedSourceIsing.odd_commutator (fixedInclusion u) (fixedInclusion v) m p (-2)
  exact Eq.mpr (congrArg (fun w : Odd D hu => w ∈ C) eq) hsum

private theorem mem_of_sub_mem_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) (x y : V) (hxy : x - y ∈ P) (hy : y ∈ P) : x ∈ P :=
  (P.sub_mem_iff_left hy).mp hxy

private theorem generator_preserved (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (m : Odd D hu) (p : ℤ) (hp : p ≤ 0) :
    ρ (fixedInclusion u) p (ρ (fixedInclusion v) (-2) m) ∈ C := by
  let x : Odd D hu := ρ (fixedInclusion u) p (ρ (fixedInclusion v) (-2) m)
  let y : Odd D hu := ρ (fixedInclusion v) (-2) (ρ (fixedInclusion u) p m)
  have hxy : x - y ∈ C := commutator_mem ha hs u v m p hp
  have hy : y ∈ C := higher_mode_mem ha hs v (ρ (fixedInclusion u) p m) (-2) le_rfl
  exact @mem_of_sub_mem_right (Odd D hu) (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module C x y hxy hy

private theorem span_le_comap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (f : Module.End ℂ V)
    (h : ∀ x ∈ S, f x ∈ Submodule.span ℂ S) :
    Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap f :=
  Submodule.span_le.mpr h

/-- Every nonpositive integer mode of an axis state preserves relative C₂. -/
theorem preserves_relativeC2 (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u : Axis D a s) (p : ℤ) (hp : p ≤ 0) :
    C ≤ (C).comap (ρ (fixedInclusion u) p) := by
  let S : Set (Odd D hu) :=
    {z | ∃ (v : Axis D a s) (m : Odd D hu), z = ρ (fixedInclusion v) (-2) m}
  have h : ∀ x ∈ S, ρ (fixedInclusion u) p x ∈ C := by
    intro x hx
    rcases hx with ⟨v, m, rfl⟩
    exact generator_preserved ha hs u v m p hp
  exact @span_le_comap (Odd D hu) (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module S (ρ (fixedInclusion u) p) h

theorem axisMode_preserves (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (n : ℤ) (hn : n ≤ -1) : C ≤ (C).comap (L n) := by
  have h := preserves_relativeC2 (hu := hu) ha hs (axis ha hs) (n + 1) (by omega)
  have eq := fixedInclusion_axis ha hs
  exact Eq.mp (congrArg (fun u : FixedCarrier D => C ≤ (C).comap (ρ u (n+1))) eq) h

/-- The action of the actual negative Virasoro mode on the literal relative quotient. -/
def quotientMode (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) (n : ℤ) (hn : n ≤ -1) :
    Module.End ℂ (Odd D hu ⧸ C) :=
  @Submodule.mapQ ℂ (Odd D hu) _ (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module C ℂ (Odd D hu) _ (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module (RingHom.id ℂ) C (L n) (axisMode_preserves ha hs n hn)

theorem quotientMode_mk (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (n : ℤ) (hn : n ≤ -1) (m : Odd D hu) :
    quotientMode ha hs n hn (π m) = π (L n m) := rfl

theorem axisMode_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (n : ℤ) (hn : n ≤ -3) (m : Odd D hu) : L n m ∈ C := by
  have h := higher_mode_mem ha hs (axis ha hs) m (n + 1) (by omega)
  have eq := fixedInclusion_axis ha hs
  exact Eq.mp (congrArg (fun u : FixedCarrier D => ρ u (n+1) m ∈ C) eq) h

theorem axisMode_zero_mod (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (n : ℤ) (hn : n ≤ -3) (m : Odd D hu) : π (L n m) = 0 :=
  (@Submodule.Quotient.mk_eq_zero ℂ (Odd D hu) _ _ (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module C).mpr (axisMode_mem ha hs n hn m)

private theorem source_commutator_zero (u v : FixedCarrier D) (m : Odd D hu) (q : ℤ) :
    ρ u 0 (ρ v q m) - ρ v q (ρ u 0 m) = ρ (fixedMode D u 0 v) q m := by
  have h := FixedSourceIsing.odd_commutator u v m 0 q
  rw [finsum_eq_single _ 0] at h
  · simpa only [integerBinomial, Ring.choose_zero_right, Int.cast_one, one_smul,
      zero_add, Nat.cast_zero, sub_zero, ρ] using h
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

private theorem axis_commutator (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (m : Odd D hu) : L (-1) (L (-2) m) - L (-2) (L (-1) m) = L (-3) m := by
  let e := normFourFixedSource D a s
  have hc := source_commutator_zero e e m (-1)
  change L (-1) (L (-2) m) - L (-2) (L (-1) m) = _ at hc
  have hp : fixedMode D e 0 e = fixedTranslation D e :=
    Subtype.ext (Lattice.NormFourVirasoroVector.self_products D a ha s hs).1
  have hρ := congrArg (fun u : FixedCarrier D => ρ u (-1) m) hp
  have hd := OriginalOrbifoldTranslation.vm_translation D hu (-1) e m
  change ρ (fixedTranslation D e) (-1) m = -((-1 : ℤ) : ℂ) • L (-3) m at hd
  have hd' : ρ (fixedTranslation D e) (-1) m = L (-3) m := by
    have hcoef : -((-1 : ℤ) : ℂ) = 1 := by norm_num
    simpa only [hcoef, one_smul] using hd
  exact hc.trans (hρ.trans hd')

private theorem quotient_eq_of_sub_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) (x y : V) (h : x - y ∈ P) : P.mkQ x = P.mkQ y :=
  sub_eq_zero.mp ((P.mkQ.map_sub x y).symm.trans ((Submodule.Quotient.mk_eq_zero P).mpr h))

theorem axis_commute_mod (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (m : Odd D hu) : π (L (-1) (L (-2) m)) = π (L (-2) (L (-1) m)) := by
  let x : Odd D hu := L (-1) (L (-2) m)
  let y : Odd D hu := L (-2) (L (-1) m)
  have eq : x - y = L (-3) m := axis_commutator ha hs m
  have h : x - y ∈ C :=
    Eq.mpr (congrArg (fun w : Odd D hu => w ∈ C) eq) (axisMode_mem ha hs (-3) le_rfl m)
  exact @quotient_eq_of_sub_mem (Odd D hu) (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module C x y h

theorem quotientMode_commute (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) :
    Commute (quotientMode (hu := hu) ha hs (-1) (by decide))
      (quotientMode (hu := hu) ha hs (-2) (by decide)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨m, rfl⟩ := (C).mkQ_surjective z
  simpa only [Module.End.mul_apply, quotientMode_mk] using axis_commute_mod ha hs m

theorem quotientMode_cube (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) :
    quotientMode (hu := hu) ha hs (-2) (by decide) ^ 3 = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨m, rfl⟩ := (C).mkQ_surjective z
  simpa only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, quotientMode_mk,
    LinearMap.zero_apply] using axis_cube_mod ha hs m

#print axioms axisMode_preserves
#print axioms quotientMode_mk
#print axioms axisMode_zero_mod
#print axioms quotientMode_commute
#print axioms quotientMode_cube

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
