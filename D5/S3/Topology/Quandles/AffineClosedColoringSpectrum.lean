/- GID: D5/S3/Topology/Quandles/AffineClosedColoringSpectrum
   generality: G
   mirror-B: D5/B/S3/Topology/Quandles/AffineClosedColoringSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Topology.QuandleMarkovColoring]
   utility: none
   digest: Affine two-strand closure counts are determined by geometric-sum kernels. -/
import D5.S3.Topology.QuandleMarkovColoring
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.OrderOfElement

/-! # Closed colorings of a two-strand affine braid -/

open scoped BigOperators Quandles

namespace D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

open D5.S3.Topology.QuandleMarkovColoring
open D5.S3.Quantum.Algebra.Knot.WeightedPathArtinRepresentation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The affine left quandle with invertible transport t. -/
@[instance_reducible] def affineQuandle (t : V ≃ₗ[K] V) : Quandle V where
  act x y := x + t (y - x)
  self_distrib := by
    intro x y z
    simp only [map_add, map_sub]
    abel
  invAct x y := x + t.symm (y - x)
  left_inv := by
    intro x y
    simp
  right_inv := by
    intro x y
    simp
  fix := by simp

noncomputable section

/-- The geometric sum of the signed linear transport. -/
def geometricSum (t : V ≃ₗ[K] V) (k : ℕ) : V →ₗ[K] V :=
  ∑ i ∈ Finset.range k, (-t.toLinearMap) ^ i

def generator : Artin 2 := lastGenerator 1 (by decide)

private theorem generator_coordinates (t : V ≃ₗ[K] V) (c : Fin 2 → V) :
    letI := affineQuandle t
    let b := braidAction V 2 generator c
    b 1 = c 0 ∧ b 0 - b 1 = (-t.toLinearMap) (c 0 - c 1) := by
  letI := affineQuandle t
  unfold generator braidAction lastGenerator
  rw [PresentedGroup.toGroup.of]
  change (Function.update (Function.update c (0 : Fin 2) (c 0 + t (c 1 - c 0))) 1 (c 0)) 1 = c 0 ∧
    (Function.update (Function.update c (0 : Fin 2) (c 0 + t (c 1 - c 0))) 1 (c 0)) 0 -
      (Function.update (Function.update c (0 : Fin 2) (c 0 + t (c 1 - c 0))) 1 (c 0)) 1 =
        (-t.toLinearMap) (c 0 - c 1)
  simp [map_sub]
  abel

private theorem power_coordinates (t : V ≃ₗ[K] V) (c : Fin 2 → V) (k : ℕ) :
    letI := affineQuandle t
    let b := braidAction V 2 (generator ^ k) c
    b 1 = c 1 + geometricSum t k (c 0 - c 1) ∧
      b 0 - b 1 = ((-t.toLinearMap) ^ k) (c 0 - c 1) := by
  letI := affineQuandle t
  induction k with
  | zero => simp [geometricSum]
  | succ k ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply]
    obtain ⟨hy, hd⟩ := ih
    obtain ⟨hy', hd'⟩ := generator_coordinates t (braidAction V 2 (generator ^ k) c)
    constructor
    · rw [hy', geometricSum, Finset.sum_range_succ, LinearMap.add_apply]
      rw [← sub_add_cancel (braidAction V 2 (generator ^ k) c 0)
        (braidAction V 2 (generator ^ k) c 1), hd, hy, geometricSum]
      abel
    · rw [hd', hd, pow_succ', Module.End.mul_apply]

private theorem fixed_iff (t : V ≃ₗ[K] V) (c : Fin 2 → V) (k : ℕ) :
    letI := affineQuandle t
    braidAction V 2 (generator ^ k) c = c ↔
      geometricSum t k (c 0 - c 1) = 0 := by
  letI := affineQuandle t
  obtain ⟨hy, hd⟩ := power_coordinates t c k
  constructor
  · intro h
    rw [h] at hy
    exact add_left_cancel (hy.symm.trans (add_zero (c 1)).symm)
  · intro h
    rw [h, add_zero] at hy
    have hs : ((-t.toLinearMap) ^ k) (c 0 - c 1) = c 0 - c 1 := by
      have ht := congrArg (fun f : V →ₗ[K] V => f (c 0 - c 1))
        (mul_geom_sum (-t.toLinearMap) k)
      change ((-t.toLinearMap - 1) * geometricSum t k) (c 0 - c 1) =
        ((-t.toLinearMap) ^ k - 1) (c 0 - c 1) at ht
      simp only [Module.End.mul_apply, h, map_zero, LinearMap.sub_apply, Module.End.one_apply] at ht
      exact (sub_eq_zero.mp ht.symm)
    rw [hs, hy] at hd
    funext i
    fin_cases i
    · exact sub_left_inj.mp hd
    · exact hy

/-- Actual closed colorings correspond to a free color and a kernel vector. -/
def closedColoringEquiv (t : V ≃ₗ[K] V) (k : ℕ) :
    letI := affineQuandle t
    ClosedColorings V (generator ^ k) ≃ V × LinearMap.ker (geometricSum t k) := by
  letI := affineQuandle t
  exact {
    toFun := fun c => (c.val 1, ⟨c.val 0 - c.val 1, (fixed_iff t c.val k).mp c.property⟩)
    invFun := fun yd => ⟨![yd.1 + yd.2.val, yd.1], (fixed_iff t _ k).mpr (by
      simp [LinearMap.mem_ker.mp yd.2.property])⟩
    left_inv := by
      intro c
      apply Subtype.ext
      funext i
      fin_cases i
      · simp
      · rfl
    right_inv := by
      intro yd
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp }

open Polynomial

/-- For nonzero `f`, the kernel of multiplication by the class of `g` in `K[X] ⧸ (f)`
has dimension over `K` equal to the natural degree of `gcd(f,g)`. -/
theorem quotient_mul_ker_finrank (f g : K[X]) (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {f}) g))) =
      (IsBezout.gcd f g).natDegree := by
  let I : Ideal K[X] := Ideal.span {f}
  let J : Ideal K[X] := Ideal.span {g}
  let A := K[X] ⧸ I
  letI : Module.Finite K A := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  let L : A →ₗ[K] A := LinearMap.mulLeft K (Ideal.Quotient.mk I g)
  let J' : Ideal A := J.map (Ideal.Quotient.mk I)
  have hr : LinearMap.range L = J'.restrictScalars K := by
    ext x
    change (∃ y, L y = x) ↔ x ∈ J'
    have hJ : J' = Ideal.span {Ideal.Quotient.mk I g} := by
      simp [J', J, Ideal.map_span]
      rfl
    rw [hJ, Ideal.mem_span_singleton, dvd_def]
    simp only [L, LinearMap.mulLeft_apply, eq_comm]
  have hq : Module.finrank K (A ⧸ LinearMap.range L) =
      (IsBezout.gcd f g).natDegree := by
    rw [hr]
    change Module.finrank K (A ⧸ J') = _
    have h := (DoubleQuot.quotQuotEquivQuotSupₐ K I J).toLinearEquiv.finrank_eq
    change Module.finrank K (A ⧸ J') = Module.finrank K (K[X] ⧸ (I ⊔ J)) at h
    rw [h, show I ⊔ J = Ideal.span {IsBezout.gcd f g} by
      rw [IsBezout.span_gcd, Ideal.span_insert], finrank_quotient_span_eq_natDegree]
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range L).finrank_quotient_add_finrank
  change Module.finrank K (LinearMap.ker L) = _
  omega

variable [Finite K] [Module.Finite K V]

/-- The actual closed-coloring count of the k-th two-strand generator power. -/
def closedCount (t : V ≃ₗ[K] V) (k : ℕ) : ℕ :=
  letI := affineQuandle t
  letI : Finite V := Module.finite_of_finite K
  coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩

/-- Exact count of actual closed two-strand colorings at every integer Artin power. -/
theorem coloring_count_zpow (t : V ≃ₗ[K] V) (k : ℤ) :
    letI := affineQuandle t
    letI : Finite V := Module.finite_of_finite K
    coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩ =
      Nat.card K ^ (Module.finrank K V + Module.finrank K (LinearMap.ker (geometricSum t k.natAbs))) := by
  letI := affineQuandle t
  letI : Finite V := Module.finite_of_finite K
  have equiv : ClosedColorings V (generator ^ k) ≃ V × LinearMap.ker (geometricSum t k.natAbs) := by
    refine ((Equiv.refl (Fin 2 → V)).subtypeEquiv ?_).trans (closedColoringEquiv t k.natAbs)
    intro c
    change braidAction V 2 (generator ^ k) c = c ↔
      braidAction V 2 (generator ^ k.natAbs) c = c
    cases k with
    | ofNat n => rfl
    | negSucc n =>
      rw [zpow_negSucc, map_inv]
      exact (braidAction V 2 (generator ^ (n + 1))).symm_apply_eq.trans eq_comm
  unfold coloringCount
  rw [Nat.card_congr equiv, Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (geometricSum t k.natAbs)), pow_add]

/-- Exact count at a natural power, used by the primary decomposition formula. -/
theorem coloring_count_eq (t : V ≃ₗ[K] V) (k : ℕ) :
    closedCount t k =
      Nat.card K ^ (Module.finrank K V + Module.finrank K (LinearMap.ker (geometricSum t k))) := by
  simpa only [closedCount, zpow_natCast, Int.natAbs_natCast] using coloring_count_zpow t (k : ℤ)

/-- An actual elementary-divisor representation of the signed transport, treated as a
polynomial module and decomposed into cyclic prime-power quotients. -/
structure PrimaryDecomposition (t : V ≃ₗ[K] V) where
  Index : Type
  finiteIndex : Fintype Index
  factor : Index → K[X]
  irreducible : ∀ i, Irreducible (factor i)
  size : Index → ℕ
  coordinates : Module.AEval' (-t.toLinearMap) ≃ₗ[K[X]]
    ((i : Index) → K[X] ⧸ Ideal.span {factor i ^ size i})

attribute [instance] PrimaryDecomposition.finiteIndex

private theorem torsion (t : V ≃ₗ[K] V) :
    Module.IsTorsion K[X] (Module.AEval' (-t.toLinearMap)) := by
  intro v
  let T := -t.toLinearMap
  refine ⟨⟨T.charpoly, mem_nonZeroDivisors_iff_ne_zero.mpr T.charpoly_monic.ne_zero⟩, ?_⟩
  apply (Module.AEval'.of T).symm.injective
  change (Module.AEval'.of T).symm (T.charpoly • v) = (Module.AEval'.of T).symm 0
  simp only [Module.AEval.of_symm_smul, T.aeval_self_charpoly, zero_smul, map_zero]

/-- Every finite-dimensional transport admits an actual elementary-divisor representation. -/
theorem exists_primary_decomposition (t : V ≃ₗ[K] V) :
    Nonempty (PrimaryDecomposition t) := by
  classical
  obtain ⟨ι, fi, f, hirr, e, ⟨L⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (torsion t)
  let P := fun i : ι => K[X] ⧸ Ideal.span {f i ^ e i}
  refine ⟨⟨Fin (Fintype.card ι), inferInstance,
    fun i => f ((Fintype.equivFin ι).symm i),
    fun i => hirr _, fun i => e ((Fintype.equivFin ι).symm i), ?_⟩⟩
  exact (L.trans (DirectSum.linearEquivFunOnFintype K[X] ι P)).trans
    (LinearEquiv.piCongrLeft' K[X] P (Fintype.equivFin ι))

private theorem block_pow_dvd_of_aeval_eq_zero (t : V ≃ₗ[K] V) (D : PrimaryDecomposition t)
    (g : K[X]) (hg : aeval (-t.toLinearMap) g = 0) (i : D.Index) :
    D.factor i ^ D.size i ∣ g := by
  let v := D.coordinates.symm (fun _ => 1)
  have hz : g • v = 0 := by
    apply (Module.AEval'.of (-t.toLinearMap)).symm.injective
    rw [Module.AEval.of_symm_smul, hg, zero_smul, map_zero]
  have hi := congrFun (D.coordinates.map_smul g v) i
  rw [hz, map_zero, show D.coordinates v = (fun _ => 1) from D.coordinates.apply_symm_apply _] at hi
  change 0 = Ideal.Quotient.mk _ g * 1 at hi
  rw [mul_one] at hi
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi.symm)

private theorem primary_kernel_finrank (t : V ≃ₗ[K] V) (D : PrimaryDecomposition t)
    (S : K[X]) :
    Module.finrank K (LinearMap.ker (aeval (-t.toLinearMap) S)) =
      ∑ i, (IsBezout.gcd (D.factor i ^ D.size i) S).natDegree := by
  classical
  let P := fun i : D.Index => K[X] ⧸ Ideal.span {D.factor i ^ D.size i}
  let E : V ≃ₗ[K] ((i : D.Index) → P i) :=
    (Module.AEval'.of (-t.toLinearMap)).trans (D.coordinates.restrictScalars K)
  let L (i : D.Index) : P i →ₗ[K] P i :=
    LinearMap.mulLeft K (Ideal.Quotient.mk _ S)
  have heq (v : V) : v ∈ LinearMap.ker (aeval (-t.toLinearMap) S) ↔
      ∀ i, E v i ∈ LinearMap.ker (L i) := by
    have hmap : E ((aeval (-t.toLinearMap) S) v) = S • E v := by
      change D.coordinates (Module.AEval'.of (-t.toLinearMap) ((aeval (-t.toLinearMap) S) v)) =
        S • D.coordinates (Module.AEval'.of (-t.toLinearMap) v)
      rw [← Module.End.smul_def, Module.AEval.of_aeval_smul, map_smul]
    rw [LinearMap.mem_ker]
    constructor
    · intro h i
      have hz : S • E v = 0 := by rw [← hmap, h, map_zero]
      exact congrFun hz i
    · intro h
      apply E.injective
      rw [hmap, map_zero]
      funext i
      exact h i
  let equiv := (E.toEquiv.subtypeEquiv heq).trans Equiv.subtypePiEquivPi
  have hcard : Nat.card (LinearMap.ker (aeval (-t.toLinearMap) S)) =
      ∏ i, Nat.card (LinearMap.ker (L i)) :=
    (Nat.card_congr equiv).trans Nat.card_pi
  haveI (i : D.Index) : Module.Finite K (P i) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (pow_ne_zero _ (D.irreducible i).ne_zero)).basis
  have hprod : (∏ i, Nat.card (LinearMap.ker (L i))) =
      ∏ i, Nat.card K ^ (IsBezout.gcd (D.factor i ^ D.size i) S).natDegree := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (L i))]
    congr 1
    exact quotient_mul_ker_finrank _ _ (pow_ne_zero _ (D.irreducible i).ne_zero)
  rw [hprod, Finset.prod_pow_eq_pow_sum, Module.natCard_eq_pow_finrank (K := K)] at hcard
  exact Nat.pow_right_injective (Nat.succ_le_iff.mpr (Finite.one_lt_card (α := K))) hcard

private theorem aeval_geometric_sum (t : V ≃ₗ[K] V) (k : ℕ) :
    aeval (-t.toLinearMap) (∑ j ∈ Finset.range k, X ^ j : K[X]) = geometricSum t k := by
  simp [geometricSum, map_sum, map_pow]

/-- The closure count expressed by degrees of polynomial gcds on the actual cyclic blocks. -/
theorem coloring_count_primary (t : V ≃ₗ[K] V)
    (D : PrimaryDecomposition t) (k : ℕ) :
    closedCount t k =
      Nat.card K ^ (Module.finrank K V +
        ∑ i, (IsBezout.gcd (D.factor i ^ D.size i) (∑ j ∈ Finset.range k, X ^ j)).natDegree) := by
  rw [coloring_count_eq]
  rw [← aeval_geometric_sum, primary_kernel_finrank t D]


private theorem gcd_degree_of_multiplicity (f g : K[X]) (hf : Irreducible f)
    (e b : ℕ) (hb : emultiplicity f g = b) :
    (IsBezout.gcd (f ^ e) g).natDegree = f.natDegree * min e b := by
  let z := IsBezout.gcd (f ^ e) g
  obtain ⟨j, hj, ha⟩ := (dvd_prime_pow hf.prime e).mp (IsBezout.gcd_dvd_left _ _)
  have hjb : j ≤ b := by
    have hd : f ^ j ∣ g := ha.symm.dvd.trans (IsBezout.gcd_dvd_right _ _)
    have := le_emultiplicity_of_pow_dvd hd
    rw [hb] at this
    exact_mod_cast this
  have hmin : min e b ≤ j := by
    have hd : f ^ min e b ∣ z := IsBezout.dvd_gcd (pow_dvd_pow _ (min_le_left _ _))
      (pow_dvd_of_le_emultiplicity (by rw [hb]; exact_mod_cast min_le_right e b))
    have h := le_emultiplicity_of_pow_dvd (hd.trans ha.dvd)
    rw [emultiplicity_pow_self_of_prime hf.prime] at h
    exact_mod_cast h
  have hje : j = min e b := le_antisymm (le_min hj hjb) hmin
  change z.natDegree = _
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha), natDegree_pow, hje, mul_comm]

/-- Multiplicative order of the root in the irreducible polynomial quotient. -/
def rootOrder (f : K[X]) : ℕ := orderOf (AdjoinRoot.root f)

private theorem dvd_X_pow_sub_one_iff (f : K[X]) (u : ℕ) :
    f ∣ X ^ u - 1 ↔ rootOrder f ∣ u := by
  rw [rootOrder, orderOf_dvd_iff_pow_eq_one, ← AdjoinRoot.mk_eq_zero,
    map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem order_prime_to_char {L : Type*} [Field L] [CharP L p] {x : L}
    (hx : 0 < orderOf x) : ¬ p ∣ orderOf x := by
  rintro ⟨m, hm⟩
  have hpow : x ^ m = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p) (by
    rw [sub_pow_char, one_pow, ← pow_mul, mul_comm m, ← hm, pow_orderOf_eq_one, sub_self]))
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hx)
  have hle := Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one hpow)
  have hp := (Fact.out : p.Prime).two_le
  nlinarith

/-- Each positive-size factor of an actual decomposition has a nonzero root
of positive multiplicative order prime to the characteristic. -/
theorem primary_root_order (t : V ≃ₗ[K] V) (D : PrimaryDecomposition t)
    (i : D.Index) (hi : 0 < D.size i) :
    AdjoinRoot.root (D.factor i) ≠ 0 ∧ 0 < rootOrder (D.factor i) ∧
      p.Coprime (rootOrder (D.factor i)) := by
  letI : Finite V := Module.finite_of_finite K
  letI : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun e => e.toEquiv)
    (fun _ _ h => LinearEquiv.ext fun v => congrFun (congrArg Equiv.toFun h) v)
  let signed := t.trans (LinearEquiv.neg K)
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite signed).exists_pow_eq_one
  have hann : aeval (-t.toLinearMap) (X ^ n - 1 : K[X]) = 0 := by
    have hs : signed.toLinearMap = -t.toLinearMap := by ext v; rfl
    have h := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := K) (M := V)) hpow
    rw [map_pow, map_one] at h
    change signed.toLinearMap ^ n = 1 at h
    simpa only [map_pow, map_sub, map_one, aeval_X, sub_eq_zero, hs] using h
  have hd := (dvd_pow_self _ hi.ne').trans (block_pow_dvd_of_aeval_eq_zero t D _ hann i)
  letI : Fact (Irreducible (D.factor i)) := ⟨D.irreducible i⟩
  letI : CharP (AdjoinRoot (D.factor i)) p := charP_of_injective_algebraMap' K p
  have hr : AdjoinRoot.root (D.factor i) ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((dvd_X_pow_sub_one_iff _ _).mp hd)
  have hpos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hr⟩)
  refine ⟨?_, hpos, (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (order_prime_to_char hpos)⟩
  intro hz
  rw [hz, zero_pow hn.ne'] at hr
  exact zero_ne_one hr

private theorem multiplicity_X_pow_sub_one (f : K[X]) (hf : Irreducible f)
    (u : ℕ) (hu : ¬ p ∣ u) :
    emultiplicity f (X ^ u - 1) = if rootOrder f ∣ u then 1 else 0 := by
  have hs : (X ^ u - 1 : K[X]).Separable := by
    simpa using (separable_X_pow_sub_C' p u (1 : K) hu one_ne_zero)
  by_cases h : rootOrder f ∣ u
  · rw [ite_eq_left h]
    apply le_antisymm (emultiplicity_le_one_of_separable hf.not_isUnit hs)
    exact le_emultiplicity_of_pow_dvd (by rw [pow_one]; exact (dvd_X_pow_sub_one_iff f u).mpr h)
  · rw [ite_eq_right h]
    exact emultiplicity_eq_zero.mpr (mt (dvd_X_pow_sub_one_iff f u).mp h)

private theorem multiplicity_geom (f : K[X]) (hf : Irreducible f)
    (a u : ℕ) (hu : ¬ p ∣ u) :
    emultiplicity f (∑ j ∈ Finset.range (p ^ a * u), X ^ j) =
      (if rootOrder f = 1 then p ^ a - 1
       else if rootOrder f ∣ u then p ^ a else 0 : ℕ) := by
  have hpow : (X ^ (p ^ a * u) - 1 : K[X]) = (X ^ u - 1) ^ (p ^ a) := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm u]
  have h := congrArg (emultiplicity f) (geom_sum_mul (X : K[X]) (p ^ a * u))
  have h1 : emultiplicity f (X - 1) = if rootOrder f = 1 then 1 else 0 := by
    simpa using multiplicity_X_pow_sub_one (p := p) f hf 1 (Fact.out : p.Prime).not_dvd_one
  rw [emultiplicity_mul hf.prime, h1, hpow, emultiplicity_pow hf.prime,
    multiplicity_X_pow_sub_one (p := p) f hf u hu] at h
  by_cases horder : rootOrder f = 1
  · simp [horder] at h ⊢
    apply ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
    change _ + 1 = _ + 1
    rw [h]
    exact (tsub_add_cancel_of_le (by exact_mod_cast Nat.one_le_pow a p (Fact.out : p.Prime).pos)).symm
  · simp only [horder, ite_false, add_zero] at h ⊢
    split_ifs at h ⊢ <;> simpa using h

/-- The order-grouped truncated primary block sizes. -/
def primarySize (t : V ≃ₗ[K] V) (D : PrimaryDecomposition t) (m b : ℕ) : ℕ :=
  ∑ i, if rootOrder (D.factor i) = m then (D.factor i).natDegree * min (D.size i) b else 0

/-- At characteristic depth a, order one has depth p^a-1, while all other
dividing root orders have depth p^a. -/
theorem coloring_count_sampled (t : V ≃ₗ[K] V) (D : PrimaryDecomposition t)
    (a u : ℕ) (hu : ¬ p ∣ u) :
    closedCount t (p ^ a * u) =
      Nat.card K ^ (Module.finrank K V + primarySize t D 1 (p ^ a - 1) +
        ∑ m ∈ u.divisors.erase 1, primarySize t D m (p ^ a)) := by
  classical
  rw [coloring_count_primary t D]
  congr 1
  rw [Nat.add_assoc]
  congr 1
  simp_rw [primarySize, Finset.sum_comm (s := u.divisors.erase 1)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gcd_degree_of_multiplicity _ _ (D.irreducible i) _ _
    (multiplicity_geom (p := p) _ (D.irreducible i) a u hu)]
  by_cases hm : rootOrder (D.factor i) = 1
  · simp [hm]
  · simp only [hm, ite_false, zero_add]
    by_cases hd : rootOrder (D.factor i) ∣ u
    · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem (rootOrder (D.factor i))]
      · simp
      · rw [Finset.mem_erase, Nat.mem_divisors]
        exact ⟨hm, hd, fun hz => hu (hz ▸ dvd_zero _)⟩
      · intro m _ hne
        simp [Ne.symm hne]
    · rw [ite_eq_right hd, Nat.min_zero, mul_zero, Finset.sum_eq_zero]
      intro m h
      have hne : rootOrder (D.factor i) ≠ m := fun h' =>
        hd (h' ▸ Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase h))
      simp [hne]


variable {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Equality of the complete positive-power counts is equivalent to equality of
dimension and the sampled primary-size entries at all characteristic depths. -/
theorem closed_count_eq_iff (t : V ≃ₗ[K] V) (s : W ≃ₗ[K] W)
    (D : PrimaryDecomposition t) (E : PrimaryDecomposition s) :
    (∀ k > 0, closedCount t k = closedCount s k) ↔
      Module.finrank K V = Module.finrank K W ∧
      (∀ a : ℕ, primarySize t D 1 (p ^ a - 1) = primarySize s E 1 (p ^ a - 1)) ∧
      (∀ a m : ℕ, 1 < m → ¬ p ∣ m →
        primarySize t D m (p ^ a) = primarySize s E m (p ^ a)) := by
  classical
  have hinj : Function.Injective (fun n : ℕ => Nat.card K ^ n) :=
    Nat.pow_right_injective (Nat.succ_le_iff.mpr (Finite.one_lt_card (α := K)))
  constructor
  · intro h
    have hdim : Module.finrank K V = Module.finrank K W := by
      have h1 := h 1 (by decide)
      rw [coloring_count_eq, coloring_count_eq] at h1
      have he := hinj h1
      have ht1 : geometricSum t 1 = LinearMap.id := by
        rw [geometricSum, Finset.sum_range_one, pow_zero, Module.End.one_eq_id]
      have hs1 : geometricSum s 1 = LinearMap.id := by
        rw [geometricSum, Finset.sum_range_one, pow_zero, Module.End.one_eq_id]
      rw [ht1, hs1, LinearMap.ker_id, LinearMap.ker_id, finrank_bot, finrank_bot, add_zero, add_zero] at he
      exact he
    have hone (a : ℕ) : primarySize t D 1 (p ^ a - 1) =
        primarySize s E 1 (p ^ a - 1) := by
      have h1 := h (p ^ a * 1) (by have := (Fact.out : p.Prime).pos; positivity)
      rw [coloring_count_sampled t D a 1 (Fact.out : p.Prime).not_dvd_one,
        coloring_count_sampled s E a 1 (Fact.out : p.Prime).not_dvd_one] at h1
      have he := hinj h1
      simpa [hdim] using he
    refine ⟨hdim, hone, ?_⟩
    intro a
    have hsum (u : ℕ) (hu : ¬ p ∣ u) :
        ∑ m ∈ u.divisors.erase 1, primarySize t D m (p ^ a) =
          ∑ m ∈ u.divisors.erase 1, primarySize s E m (p ^ a) := by
      have hu0 : 0 < u := Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero _))
      have h1 := h (p ^ a * u) (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hu0)
      rw [coloring_count_sampled t D a u hu, coloring_count_sampled s E a u hu] at h1
      exact Nat.add_left_cancel (by simpa only [hdim, hone] using hinj h1)
    let F : ℕ → ℤ := fun m => if m = 1 then 0 else
      (primarySize t D m (p ^ a) : ℤ) - primarySize s E m (p ^ a)
    let A : Set ℕ := {m | ¬ p ∣ m}
    have hdown (m n : ℕ) (hmn : m ∣ n) (hn : n ∈ A) : m ∈ A :=
      fun hp => hn (hp.trans hmn)
    have hzero : ∀ n > 0, n ∈ A → (∑ i ∈ n.divisors, F i) = (0 : ℤ) := by
      intro n hn hnp
      have h1mem : 1 ∈ n.divisors := by simp [hn.ne']
      rw [← Finset.sum_erase_add _ _ h1mem]
      simp only [F, ite_eq_left rfl, add_zero]
      have hF : (∑ i ∈ n.divisors.erase 1, F i) =
          (∑ i ∈ n.divisors.erase 1, (primarySize t D i (p ^ a) : ℤ)) -
            ∑ i ∈ n.divisors.erase 1, (primarySize s E i (p ^ a) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp [F, (Finset.mem_erase.mp hi).1]
      rw [hF, ← Nat.cast_sum, ← Nat.cast_sum, hsum n hnp, sub_self]
    intro m hm hmp
    have hz := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
      (f := F) (g := fun _ => (0 : ℤ)) A hdown).mp hzero m (by omega) hmp
    have hf : F m = 0 := by simpa using hz.symm
    have hm1 : m ≠ 1 := by omega
    exact_mod_cast (sub_eq_zero.mp (by simpa [F, hm1] using hf :
      (primarySize t D m (p ^ a) : ℤ) - primarySize s E m (p ^ a) = 0))
  · rintro ⟨hdim, hone, hother⟩ k hk
    obtain ⟨a, u, hu, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p (Fact.out : p.Prime).ne_one
    rw [coloring_count_sampled t D a u hu, coloring_count_sampled s E a u hu, hdim, hone]
    congr 2
    apply Finset.sum_congr rfl
    intro m hm
    have h1 := (Finset.mem_erase.mp hm).1
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hm)
    exact hother a m (by have := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hm); omega)
      (fun h => hu (h.trans hdiv))


/-- The rational cyclic-block model for one scalar eigenvalue of the signed transport. -/
abbrev BlockSpace (lambda : Kˣ) {ι : Type} (size : ι → ℕ) :=
  (i : ι) → K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ size i}

private theorem block_X_unit (lambda : Kˣ) (e : ℕ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X - C (lambda : K)) ^ e}) (X : K[X])) := by
  have hc : IsCoprime (X : K[X]) (X - C (lambda : K)) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (a := (0 : K)) (b := (lambda : K)) (by simp [lambda.isUnit]))
  obtain ⟨a, b, hab⟩ := hc.pow_right (n := e)
  let I := Ideal.span {(X - C (lambda : K)) ^ e}
  have h := congrArg (Ideal.Quotient.mk I) hab
  rw [map_add, map_mul, map_mul, map_one] at h
  have hz : Ideal.Quotient.mk I ((X - C (lambda : K)) ^ e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  rw [hz, mul_zero, add_zero] at h
  exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I a, by rwa [mul_comm]⟩

/-- Invertible transport whose negative is multiplication by X on each block. -/
def blockTransport (lambda : Kˣ) {ι : Type} (size : ι → ℕ) :
    BlockSpace lambda size ≃ₗ[K] BlockSpace lambda size :=
  LinearEquiv.piCongrRight fun i =>
    Units.mulLeftLinearEquiv K _ (-(block_X_unit lambda (size i)).unit)

private theorem blockTransport_apply (lambda : Kˣ) {ι : Type} (size : ι → ℕ)
    (v : BlockSpace lambda size) : blockTransport lambda size v = -(X : K[X]) • v := by
  funext i
  simp only [blockTransport, LinearEquiv.piCongrRight_apply, Units.mulLeftLinearEquiv_apply,
    Units.val_neg, IsUnit.unit_spec, Pi.smul_apply, neg_smul, neg_mul]
  rfl

private def blockDecomposition (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ) :
    PrimaryDecomposition (blockTransport lambda size) where
  Index := ι
  finiteIndex := inferInstance
  factor := fun _ => X - C (lambda : K)
  irreducible := fun _ => irreducible_X_sub_C _
  size := size
  coordinates := LinearEquiv.ofAEval (-(blockTransport lambda size).toLinearMap)
    (LinearEquiv.refl K _) (by
      intro v
      funext i
      simp only [LinearEquiv.refl_apply, Module.End.smul_def, LinearMap.neg_apply, Pi.neg_apply,
        LinearEquiv.coe_coe, blockTransport, LinearEquiv.piCongrRight_apply,
        Units.mulLeftLinearEquiv_apply, Units.val_neg, neg_mul, neg_neg,
        IsUnit.unit_spec, Pi.smul_apply, Algebra.smul_def]
      rfl)

private instance blockFinite (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ) :
    Module.Finite K (BlockSpace lambda size) := by
  haveI (i : ι) : Module.Finite K (K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ size i}) :=
    ((monic_X_sub_C (lambda : K)).pow _).finite_quotient
  infer_instance

private theorem block_dim (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ) :
    Module.finrank K (BlockSpace lambda size) = ∑ i, size i := by
  change Module.finrank K ((i : ι) → K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ size i}) = _
  letI (i : ι) : Module.Finite K (K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ size i}) :=
    ((monic_X_sub_C (lambda : K)).pow _).finite_quotient
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [finrank_quotient_span_eq_natDegree, natDegree_pow, natDegree_X_sub_C, mul_one]

private theorem rootOrder_linear (lambda : Kˣ) :
    rootOrder (X - C (lambda : K)) = orderOf (lambda : K) := by
  let f := X - C (lambda : K)
  letI : Fact (Irreducible f) := ⟨irreducible_X_sub_C _⟩
  have h : AdjoinRoot.root f = algebraMap K (AdjoinRoot f) (lambda : K) := by
    have hz : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk f (X - C (lambda : K)) = 0 at hz
    rw [map_sub, AdjoinRoot.mk_X, sub_eq_zero] at hz
    exact hz
  change orderOf (AdjoinRoot.root f) = _
  rw [h]
  exact orderOf_injective (algebraMap K (AdjoinRoot f)).toMonoidHom
    (algebraMap K (AdjoinRoot f)).injective _

private theorem block_profile (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ)
    (m b : ℕ) :
    primarySize (blockTransport lambda size) (blockDecomposition lambda size) m b =
      if orderOf (lambda : K) = m then ∑ i, min (size i) b else 0 := by
  classical
  unfold primarySize
  change (∑ i : ι, if rootOrder (X - C (lambda : K)) = m then
      (X - C (lambda : K)).natDegree * min (size i) b else 0) = _
  rw [rootOrder_linear, natDegree_X_sub_C]
  by_cases h : orderOf (lambda : K) = m <;> simp [h]

private theorem block_kernel (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ) (r : ℕ) :
    Module.finrank K (LinearMap.ker
      (aeval (-(blockTransport lambda size).toLinearMap) ((X - C (lambda : K)) ^ r))) =
      ∑ i, min (size i) r := by
  rw [primary_kernel_finrank _ (blockDecomposition lambda size)]
  apply Finset.sum_congr rfl
  intro i _
  change (IsBezout.gcd ((X - C (lambda : K)) ^ size i) ((X - C (lambda : K)) ^ r)).natDegree =
    min (size i) r
  rw [gcd_degree_of_multiplicity _ _ (irreducible_X_sub_C _) _ r
    (emultiplicity_pow_self_of_prime (irreducible_X_sub_C (lambda : K)).prime r),
    natDegree_X_sub_C, one_mul]

/-- Linear similarity is conjugacy by an invertible K-linear map. -/
def LinearlySimilar (t : V ≃ₗ[K] V) (s : W ≃ₗ[K] W) : Prop :=
  ∃ e : V ≃ₗ[K] W, ∀ v, e (t v) = s (e v)

/-- The signed transport has split characteristic polynomial with only the given
scalar as a possible eigenvalue. The zero-dimensional transport is included. -/
def FixedScalarSpectrum (lambda : Kˣ) (t : V ≃ₗ[K] V) : Prop :=
  (-t.toLinearMap).charpoly.Splits ∧
    ∀ μ, Module.End.HasEigenvalue (-t.toLinearMap) μ → μ = (lambda : K)

private theorem fixedScalarSpectrum_iff_charpoly (lambda : Kˣ) (t : V ≃ₗ[K] V) :
    FixedScalarSpectrum lambda t ↔
      (-t.toLinearMap).charpoly = (X - C (lambda : K)) ^ Module.finrank K V := by
  let T := -t.toLinearMap
  constructor
  · rintro ⟨hs, he⟩
    have hr := Multiset.eq_replicate_card.mpr (fun μ hμ =>
      he μ ((Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr (isRoot_of_mem_roots hμ)))
    rw [hs.eq_prod_roots_of_monic T.charpoly_monic, hr, Multiset.map_replicate,
      Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, T.charpoly_natDegree]
  · intro h
    refine ⟨h ▸ (Splits.X_sub_C (lambda : K)).pow _, fun μ hμ => ?_⟩
    have hz := (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mp hμ
    rw [Polynomial.IsRoot.def, h, eval_pow, eval_sub, eval_X, eval_C] at hz
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

/-- Every actual cyclic block family at one scalar has the fixed scalar spectrum. -/
theorem block_fixed_scalar_spectrum (lambda : Kˣ) {ι : Type} [Fintype ι] (size : ι → ℕ) :
    FixedScalarSpectrum lambda (blockTransport lambda size) := by
  classical
  rw [fixedScalarSpectrum_iff_charpoly]
  let g : K[X] := X - C (lambda : K)
  let S := -(blockTransport lambda size).toLinearMap
  have hann : aeval S (g ^ (∑ i, size i)) = 0 := by
    let D := blockDecomposition lambda size
    apply LinearMap.ext
    intro v
    apply D.coordinates.injective
    change D.coordinates (Module.AEval'.of S ((aeval S (g ^ (∑ i, size i))) v)) =
      D.coordinates (Module.AEval'.of S 0)
    rw [← Module.End.smul_def, Module.AEval.of_aeval_smul, map_smul, map_zero, map_zero]
    change _ = (0 : BlockSpace lambda size)
    funext i
    have hd : g ^ size i ∣ g ^ (∑ j, size j) :=
      pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (size j)) (Finset.mem_univ i))
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
    change Ideal.Quotient.mk (Ideal.span {g ^ size i}) _ * _ = 0
    rw [hz]
    exact zero_mul _
  have hnil : IsNilpotent (S - (lambda : K) • 1) :=
    ⟨_, by simpa [g, Algebra.algebraMap_eq_smul_one] using hann⟩
  have hpoly := hnil.charpoly_eq_X_pow_finrank
  rw [LinearMap.charpoly_sub_smul] at hpoly
  have hshift := congrArg (fun f : K[X] => f.comp g) hpoly
  simpa [g, Polynomial.comp_assoc, add_comp, X_comp, C_comp,
    sub_add_cancel, pow_comp] using hshift

/-- Exactly the transports with the fixed scalar spectrum have an actual
positive-size cyclic-block presentation. -/
theorem fixed_scalar_blocks (lambda : Kˣ) (t : V ≃ₗ[K] V) :
    FixedScalarSpectrum lambda t ↔
      ∃ (ι : Type) (_ : Fintype ι) (size : ι → ℕ),
        (∀ i, 0 < size i) ∧ LinearlySimilar t (blockTransport lambda size) := by
  classical
  rw [fixedScalarSpectrum_iff_charpoly]
  let g : K[X] := X - C (lambda : K)
  constructor
  · intro h
    obtain ⟨D⟩ := exists_primary_decomposition t
    let ι := { i : D.Index // 0 < D.size i }
    let size (i : ι) := D.size i
    let P (i : D.Index) := K[X] ⧸ Ideal.span {D.factor i ^ D.size i}
    have hideal (i : ι) : Ideal.span {D.factor i ^ size i} = Ideal.span {g ^ size i} := by
      have hf := (dvd_pow_self _ i.property.ne').trans
        (block_pow_dvd_of_aeval_eq_zero t D _ (-t.toLinearMap).aeval_self_charpoly i)
      rw [h] at hf
      have hd := (D.irreducible i).prime.dvd_of_dvd_pow hf
      exact Ideal.span_singleton_eq_span_singleton.mpr
        (((D.irreducible i).associated_of_dvd (irreducible_X_sub_C (lambda : K)) hd).pow_pow)
    let restrict : ((i : D.Index) → P i) →ₗ[K[X]] ((i : ι) → P i) :=
      LinearMap.pi fun i => LinearMap.proj (↑i : D.Index)
    let R := LinearEquiv.ofBijective restrict
        ⟨fun v w hv => funext fun i => by
          by_cases hi : 0 < D.size i
          · exact congrFun hv (⟨i, hi⟩ : ι)
          · have hz : D.size i = 0 := Nat.eq_zero_of_not_pos hi
            haveI : Subsingleton (P i) := Ideal.Quotient.subsingleton_iff.mpr (by simp [hz])
            exact Subsingleton.elim _ _,
          fun v => ⟨fun i => if hi : 0 < D.size i then v ⟨i, hi⟩ else 0,
            funext fun i => dite_eq_left i.property⟩⟩
    let L : Module.AEval' (-t.toLinearMap) ≃ₗ[K[X]] BlockSpace lambda size :=
      (D.coordinates.trans R).trans (LinearEquiv.piCongrRight fun i : ι =>
      (Ideal.quotientEquivAlgOfEq K[X] (hideal i)).toLinearEquiv)
    refine ⟨ι, inferInstance, size, Subtype.property, ⟨(Module.AEval'.of
      (-t.toLinearMap)).trans (L.restrictScalars K), ?_⟩⟩
    intro v
    change L (Module.AEval'.of (-t.toLinearMap) (t v)) =
      blockTransport lambda size (L (Module.AEval'.of (-t.toLinearMap) v))
    rw [blockTransport_apply, ← L.map_smul, neg_smul, Module.AEval'.X_smul_of,
      LinearMap.neg_apply, ← map_neg, neg_neg]
    rfl
  · rintro ⟨ι, _, size, _, e, he⟩
    let S := -(blockTransport lambda size).toLinearMap
    have hconj : e.conj (-t.toLinearMap) = S := by
      apply LinearMap.ext
      intro v
      change e (-(t (e.symm v))) = -(blockTransport lambda size) v
      rw [map_neg, he, e.apply_symm_apply]
    have hblock := (fixedScalarSpectrum_iff_charpoly lambda _).mp
      (block_fixed_scalar_spectrum lambda size)
    rw [← e.charpoly_conj (-t.toLinearMap), hconj, e.finrank_eq]
    exact hblock

private theorem similar_kernel (t : V ≃ₗ[K] V) (s : W ≃ₗ[K] W)
    (h : LinearlySimilar t s) (g : K[X]) :
    Module.finrank K (LinearMap.ker (aeval (-t.toLinearMap) g)) =
      Module.finrank K (LinearMap.ker (aeval (-s.toLinearMap) g)) := by
  obtain ⟨e, he⟩ := h
  let E : Module.AEval' (-t.toLinearMap) ≃ₗ[K[X]] Module.AEval' (-s.toLinearMap) :=
    LinearEquiv.ofAEval (-t.toLinearMap) (e.trans (Module.AEval'.of (-s.toLinearMap))) (by
      intro v
      change Module.AEval'.of (-s.toLinearMap) (e (-(t v))) =
        (X : K[X]) • Module.AEval'.of (-s.toLinearMap) (e v)
      rw [map_neg, he]
      exact (Module.AEval'.X_smul_of (-s.toLinearMap) (e v)).symm)
  have hh (v : V) : v ∈ LinearMap.ker (aeval (-t.toLinearMap) g) ↔
      e v ∈ LinearMap.ker (aeval (-s.toLinearMap) g) := by
    have hmap := E.map_smul g (Module.AEval'.of (-t.toLinearMap) v)
    change e ((aeval (-t.toLinearMap) g) v) = (aeval (-s.toLinearMap) g) (e v) at hmap
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hmap, ← e.map_zero, e.injective.eq_iff]
  have hcard := Nat.card_congr (e.toEquiv.subtypeEquiv hh)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (aeval (-t.toLinearMap) g)),
    Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (aeval (-s.toLinearMap) g))] at hcard
  exact Nat.pow_right_injective (Nat.succ_le_iff.mpr (Finite.one_lt_card (α := K))) hcard

/-- The two-block collision across a missed depth. A zero-sized block is the
zero-dimensional quotient and can be omitted. -/
theorem missed_depth_collision (lambda : Kˣ) (b : ℕ)
    (hgap : ∀ a : ℕ, ((lambda : K) = 1 → p ^ a - 1 ≠ b + 1) ∧
      ((lambda : K) ≠ 1 → p ^ a ≠ b + 1)) :
    let sizes₁ : Fin 2 → ℕ := ![b + 2, b]
    let sizes₂ : Fin 2 → ℕ := ![b + 1, b + 1]
    let t := blockTransport lambda sizes₁
    let s := blockTransport lambda sizes₂
    Module.finrank K (BlockSpace lambda sizes₁) = 2 * (b + 1) ∧
    Module.finrank K (BlockSpace lambda sizes₂) = 2 * (b + 1) ∧
    (∀ k > 0, closedCount t k = closedCount s k) ∧ ¬ LinearlySimilar t s := by
  dsimp only
  have hd₁ : Module.finrank K (BlockSpace lambda (![b + 2, b] : Fin 2 → ℕ)) = 2 * (b + 1) := by
    rw [block_dim, Fin.sum_univ_two]
    simp
    omega
  have hd₂ : Module.finrank K (BlockSpace lambda (![b + 1, b + 1] : Fin 2 → ℕ)) = 2 * (b + 1) := by
    rw [block_dim, Fin.sum_univ_two]
    simp
    omega
  have htrunc (d : ℕ) (hd : d ≠ b + 1) :
      (∑ i : Fin 2, min (![b + 2, b] i) d) =
        ∑ i : Fin 2, min (![b + 1, b + 1] i) d := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    omega
  refine ⟨hd₁, hd₂, ?_, ?_⟩
  · apply (closed_count_eq_iff (p := p) _ _
      (blockDecomposition lambda _) (blockDecomposition lambda _)).mpr
    refine ⟨hd₁.trans hd₂.symm, ?_, ?_⟩
    · intro a
      rw [block_profile, block_profile]
      by_cases h : orderOf (lambda : K) = 1
      · rw [ite_eq_left h, ite_eq_left h]
        exact htrunc _ ((hgap a).1 (orderOf_eq_one_iff.mp h))
      · simp [h]
    · intro a m hm _
      rw [block_profile, block_profile]
      by_cases h : orderOf (lambda : K) = m
      · rw [ite_eq_left h, ite_eq_left h]
        have hn : (lambda : K) ≠ 1 := by intro he; simp [he] at h; omega
        exact htrunc _ ((hgap a).2 hn)
      · simp [h]
  · intro h
    have hk := similar_kernel _ _ h ((X - C (lambda : K)) ^ (b + 1))
    rw [block_kernel, block_kernel, Fin.sum_univ_two, Fin.sum_univ_two] at hk
    simp at hk


private theorem truncation_increment {ι : Type} [Fintype ι] (e : ι → ℕ) (r : ℕ) :
    (∑ i, min (e i) (r + 1)) =
      (∑ i, min (e i) r) + ∑ i, if r < e i then 1 else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

private theorem tail_above_bound {ι : Type} [Fintype ι] (e : ι → ℕ)
    (b r : ℕ) (hr : b ≤ r) (hb : (∑ i, e i) < 2 * (b + 1)) :
    (∑ i, if r < e i then 1 else 0) =
      if r - b < (∑ i, e i) - (∑ i, min (e i) b) then 1 else 0 := by
  classical
  have hd : (∑ i, e i) - (∑ i, min (e i) b) = ∑ i, (e i - b) := by
    have he : (∑ i, e i) = (∑ i, min (e i) b) + ∑ i, (e i - b) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      omega
    omega
  rw [hd]
  by_cases h : ∃ i, b < e i
  · obtain ⟨i, hi⟩ := h
    have huniq (j : ι) (hj : j ≠ i) : e j ≤ b := by
      by_contra! h
      have hle : e i + e j ≤ ∑ k, e k := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (f := e) (show ({i, j} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
        simpa [hj, Ne.symm hj] using this
      omega
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · split <;> split <;> omega
    · intro j _ hj
      exact Nat.sub_eq_zero_of_le (huniq j hj)
    · simp
    · intro j _ hj
      simp [show ¬ r < e j by have := huniq j hj; omega]
    · simp
  · push_neg at h
    have h₁ : (∑ i, if r < e i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [show ¬ r < e i by have := h i; omega]
    have h₂ : (∑ i, (e i - b)) = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (h i)
    simp [h₁, h₂]

private theorem partition_reconstruct {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι → ℕ) (f : κ → ℕ) (he : ∀ i, 0 < e i) (hf : ∀ i, 0 < f i)
    (b : ℕ) (hd : (∑ i, e i) = ∑ j, f j)
    (hb : (∑ i, e i) < 2 * (b + 1))
    (hs : ∀ r ≤ b, (∑ i, min (e i) r) = ∑ j, min (f j) r) :
    ∃ A : ι ≃ κ, ∀ i, f (A i) = e i := by
  classical
  have ht (r : ℕ) : (∑ i, if r < e i then 1 else 0) =
      ∑ j, if r < f j then 1 else 0 := by
    by_cases h : r < b
    · have h₁ := truncation_increment e r
      have h₂ := truncation_increment f r
      rw [hs r (by omega), hs (r + 1) (by omega)] at h₁
      omega
    · rw [tail_above_bound e b r (by omega) hb,
        tail_above_bound f b r (by omega) (by omega), hd, hs b le_rfl]
  have hcount (r : ℕ) : Fintype.card {i // e i = r} = Fintype.card {j // f j = r} := by
    simp only [Fintype.card_subtype]
    cases r with
    | zero =>
      have hE : Finset.univ.filter (fun i => e i = 0) = ∅ := by
        ext i
        simp [Nat.ne_of_gt (he i)]
      have hF : Finset.univ.filter (fun i => f i = 0) = ∅ := by
        ext i
        simp [Nat.ne_of_gt (hf i)]
      simp [hE, hF]
    | succ r =>
      have hE : (∑ i, if r < e i then 1 else 0) =
          (∑ i, if e i = r + 1 then 1 else 0) + ∑ i, if r + 1 < e i then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split <;> split <;> split <;> omega
      have hF : (∑ i, if r < f i then 1 else 0) =
          (∑ i, if f i = r + 1 then 1 else 0) + ∑ i, if r + 1 < f i then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split <;> split <;> split <;> omega
      simp [Finset.sum_boole] at hE hF
      have h₁ := ht r
      have h₂ := ht (r + 1)
      simp [Finset.sum_boole] at h₁ h₂
      simpa using (show (Finset.univ.filter (fun i => e i = r + 1)).card =
          (Finset.univ.filter (fun i => f i = r + 1)).card by omega)
  let A (r : ℕ) : {i // e i = r} ≃ {j // f j = r} :=
    Fintype.equivOfCardEq (hcount r)
  exact ⟨Equiv.ofFiberEquiv A, Equiv.ofFiberEquiv_map A⟩

/-- For fixed scalar block models, all samples up through b determine the
linear similarity class below dimension 2(b+1). -/
theorem fixed_scalar_similarity_below_gap (lambda : Kˣ) {ι κ : Type}
    [Fintype ι] [Fintype κ] (e : ι → ℕ) (f : κ → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, 0 < f i)
    (b : ℕ) (hsamples : ∀ r, 0 < r → r ≤ b →
      ∃ a : ℕ, ((lambda : K) = 1 → p ^ a - 1 = r) ∧
        ((lambda : K) ≠ 1 → p ^ a = r))
    (hb : Module.finrank K (BlockSpace lambda e) < 2 * (b + 1))
    (h : ∀ k > 0, closedCount (blockTransport lambda e) k =
      closedCount (blockTransport lambda f) k) :
    LinearlySimilar (blockTransport lambda e) (blockTransport lambda f) := by
  classical
  have hdata := (closed_count_eq_iff (p := p) _ _
    (blockDecomposition lambda e) (blockDecomposition lambda f)).mp h
  have hdim := hdata.1
  rw [block_dim, block_dim] at hdim
  rw [block_dim] at hb
  have hs : ∀ r ≤ b, (∑ i, min (e i) r) = ∑ j, min (f j) r := by
    intro r hr
    by_cases hpos : 0 < r
    · obtain ⟨a, ha, ha'⟩ := hsamples r hpos hr
      by_cases hlam : (lambda : K) = 1
      · have hh := hdata.2.1 a
        rw [block_profile, block_profile] at hh
        simpa [hlam, ha hlam] using hh
      · have hpos : 0 < orderOf (lambda : K) := by
          rw [orderOf_units]
          exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite lambda)
        have hn : orderOf (lambda : K) ≠ 1 := mt orderOf_eq_one_iff.mp hlam
        have ho : 1 < orderOf (lambda : K) := by omega
        have hh := hdata.2.2 a (orderOf (lambda : K)) ho (order_prime_to_char hpos)
        rw [block_profile, block_profile] at hh
        simpa [ha' hlam] using hh
    · have : r = 0 := by omega
      simp [this]
  obtain ⟨A, hA⟩ := partition_reconstruct e f he hf b hdim hb hs
  let P := fun i : ι => K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ e i}
  let Q := fun j : κ => K[X] ⧸ Ideal.span {(X - C (lambda : K)) ^ f j}
  let L : BlockSpace lambda e ≃ₗ[K[X]] BlockSpace lambda f :=
    (LinearEquiv.piCongrLeft' K[X] P A).trans
      (LinearEquiv.piCongrRight fun j =>
        (Ideal.quotientEquivAlgOfEq K[X] (by
          change Ideal.span {(X - C (lambda : K)) ^ e (A.symm j)} =
            Ideal.span {(X - C (lambda : K)) ^ f j}
          rw [← hA (A.symm j), A.apply_symm_apply])).toLinearEquiv)
  refine ⟨L.restrictScalars K, ?_⟩
  intro v
  change L (blockTransport lambda e v) = blockTransport lambda f (L v)
  rw [blockTransport_apply, blockTransport_apply, map_smul]

private theorem similar_count (t : V ≃ₗ[K] V) (s : W ≃ₗ[K] W)
    (h : LinearlySimilar t s) (k : ℕ) : closedCount t k = closedCount s k := by
  obtain ⟨e, he⟩ := h
  have hk := similar_kernel t s ⟨e, he⟩ (∑ j ∈ Finset.range k, X ^ j)
  rw [aeval_geometric_sum t k, aeval_geometric_sum s k] at hk
  simp only [coloring_count_eq, e.finrank_eq, hk]

/-- The sharp reconstruction bound holds for arbitrary transports with a fixed scalar spectrum. -/
theorem fixed_scalar_reconstruction (lambda : Kˣ) (t : V ≃ₗ[K] V) (s : W ≃ₗ[K] W)
    (ht : FixedScalarSpectrum lambda t) (hs : FixedScalarSpectrum lambda s)
    (b : ℕ) (hsamples : ∀ r, 0 < r → r ≤ b →
      ∃ a : ℕ, ((lambda : K) = 1 → p ^ a - 1 = r) ∧
        ((lambda : K) ≠ 1 → p ^ a = r))
    (hb : Module.finrank K V < 2 * (b + 1))
    (h : ∀ k > 0, closedCount t k = closedCount s k) :
    LinearlySimilar t s := by
  obtain ⟨ι, _, e, he, E, hE⟩ := (fixed_scalar_blocks lambda t).mp ht
  obtain ⟨κ, _, f, hf, F, hF⟩ := (fixed_scalar_blocks lambda s).mp hs
  have hB (k : ℕ) (hk : k > 0) :
      closedCount (blockTransport lambda e) k = closedCount (blockTransport lambda f) k :=
    (similar_count t _ ⟨E, hE⟩ k).symm.trans ((h k hk).trans (similar_count s _ ⟨F, hF⟩ k))
  obtain ⟨G, hG⟩ := fixed_scalar_similarity_below_gap lambda e f he hf b hsamples
    (E.finrank_eq ▸ hb) hB
  refine ⟨(E.trans G).trans F.symm, fun v => F.injective ?_⟩
  change F (F.symm (G (E (t v)))) = F (s (F.symm (G (E v))))
  rw [hE, hG, hF, F.apply_symm_apply, F.apply_symm_apply]

end
end D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
