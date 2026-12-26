/- GID: D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Iterated Cayley-Dickson algebras with arbitrary parameters and their basis products. -/

/-
admission_basis: escape-witness
CD, conj, cdMul, pair, e, basis, nrm, coeff, std: definitions, with the ring and star instances.
  They are consumed by every algebra module of this directory.
pair_operations: bind-only, by definition.  It states the doubling through the ring and star
  operations.  Consumers: `basis_products`, `star_basis`, DoublingOrder.
index_halves: bind-only, three cases of `index_xor` and the splitting of an index.  Consumers:
  `basis_products`, `star_basis`, PlaneSigns.
basis_products: content.  escape_witness: the four half cases of the doubling multiply the frozen
  integer sign by one factor `-g t` for each common digit.
star_basis: content.  escape_witness: the norm of a basis vector acquires the factor `-g n` exactly
  when the top digit of its index is one.
Direct frozen dependencies: `sign` of D5.S3.Algebra.CayleyDicksonLeftRank and `index_xor` of
  D5.S3.Algebra.CayleyDicksonCrossHalfRank.
-/

import D5.S3.Algebra.CayleyDicksonCrossHalfRank
import D5.S3.Algebra.CayleyDicksonLeftRank
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Iterated Cayley–Dickson algebras with parameters

Let `F` be a field and let `g 0, g 1, …` be elements of `F`.  The algebra `CD g 0` is `F`, and
`CD g (n+1)` is `CD g n × CD g n` with product
`(a, b)(c, d) = (a c + g n • d* b, d a + b c*)` and conjugation `(a, b)* = (a*, -b)`.
The binary index `p < 2^n` names the basis vector obtained by choosing the first or the second
copy at each doubling.  The products of basis vectors are recorded with the sign of
`CayleyDicksonRank.sign`, the convention for the rational algebras with all parameters `-1`.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra

universe u
variable {F : Type u} [Field F]

/-- The carrier of the `n`-fold doubling.  The parameters `g` occur in the type because the product
depends on them. -/
def CD (g : ℕ → F) : ℕ → Type u
  | 0 => F
  | n + 1 => CD g n × CD g n

variable (g : ℕ → F)

instance instAddCommGroupCD : ∀ n, AddCommGroup (CD g n)
  | 0 => inferInstanceAs (AddCommGroup F)
  | n + 1 => letI := instAddCommGroupCD n; inferInstanceAs (AddCommGroup (CD g n × CD g n))

instance instModuleCD : ∀ n, Module F (CD g n)
  | 0 => inferInstanceAs (Module F F)
  | n + 1 => letI := instModuleCD n; inferInstanceAs (Module F (CD g n × CD g n))

/-- Conjugation: the identity on `CD g 0`, and `(a, b)* = (a*, -b)` on a doubling. -/
def conj : ∀ n, CD g n →ₗ[F] CD g n
  | 0 => LinearMap.id
  | n + 1 => ((conj n).prodMap (-LinearMap.id) : (CD g n × CD g n) →ₗ[F] (CD g n × CD g n))

/-- The product `(a, b)(c, d) = (a c + g n • d* b, d a + b c*)`, as a bilinear map. -/
def cdMul : ∀ n, CD g n →ₗ[F] CD g n →ₗ[F] CD g n
  | 0 => LinearMap.mul F F
  | n + 1 => (LinearMap.mk₂ F
      (fun x y => (cdMul n x.1 y.1 + g n • cdMul n (conj g n y.2) x.2,
          cdMul n y.2 x.1 + cdMul n x.2 (conj g n y.1)))
      (fun x x' y => by ext <;> simp <;> abel)
      (fun c x y => by ext <;> simp [smul_comm c])
      (fun x y y' => by ext <;> simp <;> abel)
      (fun c x y => by ext <;> simp [smul_comm c]) :
      (CD g n × CD g n) →ₗ[F] (CD g n × CD g n) →ₗ[F] (CD g n × CD g n))

variable {g}

/-- The element `(a, b)` of the doubling `CD g (n+1)`. -/
def pair {n : ℕ} (a b : CD g n) : CD g (n + 1) := (a, b)

variable (g)

/-- The basis vector with binary index `p`.  At each doubling an index below `2^n` lies in the first
copy, and `2^n + p` lies in the second copy. -/
def e : ∀ n, ℕ → CD g n
  | 0, _ => (1 : F)
  | n + 1, p => if p < 2 ^ n then pair (e n p) 0 else pair 0 (e n (p - 2 ^ n))

/-- The scalar `∏ (-g t)` over the positions `t < n` where the binary digit of `a` is `1`.  It is
the norm `e a * star (e a)` of a basis vector. -/
def nrm (n a : ℕ) : F := ∏ t ∈ Finset.range n, if a.testBit t then - g t else 1

/-- The structure constant of `e a * e b`: the rational sign times `∏ (-g t)` over the common binary
digits of `a` and `b`. -/
def coeff (n a b : ℕ) : F :=
  (CayleyDicksonRank.sign n a b : F) *
    ∏ t ∈ Finset.range n, if a.testBit t && b.testBit t then - g t else 1

variable (F) in
/-- The standard parameters `-1`.  Over the real numbers they give the complex numbers, the
quaternions, the octonions, the sedenions and so on. -/
def std : ℕ → F := fun _ => -1

variable {g}

private theorem e_lo {n p : ℕ} (hp : p < 2 ^ n) : e g (n + 1) p = pair (e g n p) 0 := by
  simp [e, hp]
private theorem e_hi {n p : ℕ} : e g (n + 1) (2 ^ n + p) = pair 0 (e g n p) := by
  simp [e]
private theorem mul_pair {n : ℕ} (a b c d : CD g n) : cdMul g (n + 1) (pair a b) (pair c d) =
    pair (cdMul g n a c + g n • cdMul g n (conj g n d) b)
      (cdMul g n d a + cdMul g n b (conj g n c)) := rfl
private theorem conj_pair {n : ℕ} (a b : CD g n) :
    conj g (n + 1) (pair a b) = pair (conj g n a) (-b) := rfl
private theorem smul_pair {n : ℕ} (c : F) (a b : CD g n) :
    c • pair a b = pair (c • a) (c • b) := rfl
omit [Field F] in
private theorem exists_pair {n : ℕ} (x : CD g (n + 1)) : ∃ a b : CD g n, x = pair a b :=
  ⟨x.1, x.2, rfl⟩

private theorem conj_one (n : ℕ) : conj g n (e g n 0) = e g n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [e_lo (by positivity), conj_pair, ih, neg_zero]

private theorem one_mul_mul_one (n : ℕ) (x : CD g n) :
    cdMul g n (e g n 0) x = x ∧ cdMul g n x (e g n 0) = x := by
  induction n with
  | zero => exact ⟨one_mul (M := F) x, mul_one (M := F) x⟩
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := exists_pair x
    rw [e_lo (by positivity), mul_pair, mul_pair, conj_one, (ih a).1, (ih a).2, (ih b).2]
    constructor <;> simp

private theorem conj_conj (n : ℕ) (x : CD g n) : conj g n (conj g n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := exists_pair x
    rw [conj_pair, conj_pair, ih, neg_neg]

private theorem conj_mul (n : ℕ) (x y : CD g n) :
    conj g n (cdMul g n x y) = cdMul g n (conj g n y) (conj g n x) := by
  induction n with
  | zero => exact mul_comm (G := F) x y
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := exists_pair x
    obtain ⟨c, d, rfl⟩ := exists_pair y
    rw [mul_pair, conj_pair, conj_pair, conj_pair, mul_pair, map_add, map_smul, ih, ih, conj_conj,
      conj_conj]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, neg_add]
    rw [add_comm (-cdMul g n d a)]

instance instNonAssocRingCD (n : ℕ) : NonAssocRing (CD g n) :=
  { instAddCommGroupCD g n with
    mul := fun x y => cdMul g n x y
    one := e g n 0
    left_distrib := fun x y z => map_add (cdMul g n x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (cdMul g n) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (cdMul g n) x
    mul_zero := fun x => map_zero (cdMul g n x)
    one_mul := fun x => (one_mul_mul_one n x).1
    mul_one := fun x => (one_mul_mul_one n x).2 }

instance instStarRingCD (n : ℕ) : StarRing (CD g n) where
  star := conj g n
  star_involutive := conj_conj n
  star_mul := conj_mul n
  star_add := map_add (conj g n)

instance instSMulCommClassCD (n : ℕ) : SMulCommClass F (CD g n) (CD g n) :=
  ⟨fun c x y => (map_smul (cdMul g n x) c y).symm⟩

instance instIsScalarTowerCD (n : ℕ) : IsScalarTower F (CD g n) (CD g n) :=
  ⟨fun c x y => LinearMap.map_smul₂ (cdMul g n) c x y⟩

/-- The product and the conjugation of the doubling `CD g (n+1)` in terms of those of `CD g n`. -/
theorem pair_operations {n : ℕ} (a b : CD g n) :
    (∀ c d : CD g n, pair a b * pair c d =
      pair (a * c + g n • (star d * b)) (d * a + b * star c)) ∧
    star (pair a b) = pair (star a) (-b) := ⟨fun _ _ => rfl, rfl⟩

/-! ### The basis -/

private theorem exists_basis (n : ℕ) :
    ∃ b : Module.Basis (Fin (2 ^ n)) F (CD g n), ∀ k, b k = e g n k := by
  induction n with
  | zero => exact ⟨(Module.Basis.singleton (Fin 1) F : Module.Basis (Fin 1) F F),
      Module.Basis.singleton_apply (Fin 1) F⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    let E : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))
    let B : Module.Basis (Fin (2 ^ (n + 1))) F (CD g n × CD g n) := (b.prod b).reindex E
    have hB : ∀ k, B (E k) = e g (n + 1) (E k).val := fun k => by
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rcases k with k | k
      · have h : (E (.inl k)).val = k.val := by simp [E]
        rw [h, e_lo k.2, ← hb]
        exact Prod.ext (b.prod_apply_inl_fst b k) (b.prod_apply_inl_snd b k)
      · have h : (E (.inr k)).val = 2 ^ n + k.val := by simp [E, add_comm]
        rw [h, e_hi, ← hb]
        exact Prod.ext (b.prod_apply_inr_fst b k) (b.prod_apply_inr_snd b k)
    exact ⟨B, fun k => by obtain ⟨k, rfl⟩ := E.surjective k; exact hB k⟩

variable (g) in
/-- The ordered basis `e 0, …, e (2^n - 1)` of `CD g n`. -/
noncomputable def basis (n : ℕ) : Module.Basis (Fin (2 ^ n)) F (CD g n) :=
  .mk (v := fun k : Fin (2 ^ n) => e g n k)
    (by obtain ⟨b, hb⟩ := exists_basis (g := g) n
        rw [show (fun k : Fin (2 ^ n) => e g n k) = b from (funext hb).symm]
        exact b.linearIndependent)
    (by obtain ⟨b, hb⟩ := exists_basis (g := g) n
        rw [show (fun k : Fin (2 ^ n) => e g n k) = b from (funext hb).symm]
        exact b.span_eq.ge)

instance instFiniteCD (n : ℕ) : Module.Finite F (CD g n) := Module.Finite.of_basis (basis g n)

/-! ### Products of basis vectors -/

/-- The two halves of `[0, 2^(n+1))`.  An index lies below `2^n` or has the form `2^n + i` with
`i < 2^n`, and exclusive or acts on the two halves through the residues modulo `2^n`. -/
theorem index_halves (n : ℕ) :
    (∀ a < 2 ^ (n + 1), a < 2 ^ n ∨ ∃ i, i < 2 ^ n ∧ a = 2 ^ n + i) ∧
    ∀ i < 2 ^ n, ∀ j < 2 ^ n, i ^^^ (2 ^ n + j) = 2 ^ n + (i ^^^ j) ∧
      (2 ^ n + i) ^^^ j = 2 ^ n + (i ^^^ j) ∧ (2 ^ n + i) ^^^ (2 ^ n + j) = i ^^^ j := by
  refine ⟨fun a ha => ?_, fun i hi j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [pow_succ] at ha
    by_cases h : a < 2 ^ n
    · exact .inl h
    · exact .inr ⟨a - 2 ^ n, by omega, by omega⟩
  · exact (CayleyDicksonCrossHalfRank.index_xor (.inl ⟨i, hi⟩) (.inr ⟨j, hj⟩)).symm
  · exact (CayleyDicksonCrossHalfRank.index_xor (.inr ⟨i, hi⟩) (.inl ⟨j, hj⟩)).symm
  · exact (CayleyDicksonCrossHalfRank.index_xor (.inr ⟨i, hi⟩) (.inr ⟨j, hj⟩)).symm

private theorem testBit_hi {n i t : ℕ} (ht : t < n) : (2 ^ n + i).testBit t = i.testBit t :=
  Nat.testBit_two_pow_add_gt ht i

private theorem coeff_ll {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    coeff g (n + 1) i j = coeff g n i j := by
  unfold coeff
  rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hi, CayleyDicksonRank.sign]
  simp [hi, hj]

private theorem coeff_lh {n i j : ℕ} (hi : i < 2 ^ n) :
    coeff g (n + 1) i (2 ^ n + j) = coeff g n j i := by
  unfold coeff
  rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hi, CayleyDicksonRank.sign]
  simp only [hi, ↓reduceIte, Nat.add_sub_cancel_left, show ¬ 2 ^ n + j < 2 ^ n by omega,
    Bool.false_and, Bool.false_eq_true, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [testBit_hi (Finset.mem_range.1 ht), Bool.and_comm]

private theorem coeff_hl {n i j : ℕ} (hj : j < 2 ^ n) :
    coeff g (n + 1) (2 ^ n + i) j = (if j = 0 then 1 else -1) * coeff g n i j := by
  unfold coeff
  rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hj, CayleyDicksonRank.sign]
  simp only [hj, ↓reduceIte, Nat.add_sub_cancel_left, show ¬ 2 ^ n + i < 2 ^ n by omega,
    Bool.and_false, Bool.false_eq_true, mul_one]
  rw [← mul_assoc]
  congr 1
  · push_cast; split_ifs <;> simp
  · refine Finset.prod_congr rfl fun t ht => ?_
    rw [testBit_hi (Finset.mem_range.1 ht)]

private theorem coeff_hh {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    coeff g (n + 1) (2 ^ n + i) (2 ^ n + j) =
        g n * ((if j = 0 then 1 else -1) * coeff g n j i) := by
  unfold coeff
  rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj, CayleyDicksonRank.sign]
  have h : ∏ t ∈ Finset.range n,
      (if (2 ^ n + i).testBit t && (2 ^ n + j).testBit t then - g t else 1) =
      ∏ t ∈ Finset.range n, if j.testBit t && i.testBit t then - g t else 1 :=
    Finset.prod_congr rfl fun t ht => by
      rw [testBit_hi (Finset.mem_range.1 ht), testBit_hi (Finset.mem_range.1 ht), Bool.and_comm]
  rw [h]
  simp only [↓reduceIte, Nat.add_sub_cancel_left, show ¬ 2 ^ n + i < 2 ^ n by omega,
    show ¬ 2 ^ n + j < 2 ^ n by omega, Nat.add_eq_left, Bool.not_false, Bool.and_self]
  push_cast
  split_ifs <;> ring

private theorem star_e (n a : ℕ) (ha : a < 2 ^ n) :
    star (e g n a) = (if a = 0 then 1 else -1 : F) • e g n a := by
  induction n generalizing a with
  | zero => obtain rfl : a = 0 := by simpa using ha
            rw [ite_eq_left rfl, one_smul]; rfl
  | succ n ih =>
    rcases (index_halves n).1 a ha with h | ⟨i, hi, rfl⟩
    · rw [e_lo h, (pair_operations _ _).2, ih a h, smul_pair, neg_zero, smul_zero]
    · rw [e_hi, (pair_operations _ _).2, smul_pair, star_zero, smul_zero,
        ite_eq_right (by positivity), neg_one_smul]

private theorem e_mul_e (n a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    e g n a * e g n b = coeff g n a b • e g n (a ^^^ b) := by
  induction n generalizing a b with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    obtain rfl : b = 0 := by simpa using hb
    change e g 0 0 * 1 = _
    rw [mul_one]
    simp [coeff, CayleyDicksonRank.sign]
  | succ n ih =>
    rcases (index_halves n).1 a ha with ha | ⟨i, hi, rfl⟩ <;>
    rcases (index_halves n).1 b hb with hb | ⟨j, hj, rfl⟩
    · rw [e_lo ha, e_lo hb, e_lo (Nat.xor_lt_two_pow ha hb), (pair_operations _ _).1,
        coeff_ll ha hb, ih a b ha hb, smul_pair]
      simp
    · rw [e_lo ha, e_hi, ((index_halves n).2 a ha j hj).1, e_hi, (pair_operations _ _).1,
        coeff_lh ha, ih j a hj ha, smul_pair, Nat.xor_comm j]
      simp
    · rw [e_hi, e_lo hb, ((index_halves n).2 i hi b hb).2.1, e_hi, (pair_operations _ _).1,
        coeff_hl hb, star_e n b hb, mul_smul_comm, ih i b hi hb, smul_pair, smul_smul]
      simp
    · rw [e_hi, e_hi, ((index_halves n).2 i hi j hj).2.2, e_lo (Nat.xor_lt_two_pow hi hj),
        (pair_operations _ _).1, coeff_hh hi hj, star_e n j hj, smul_mul_assoc, ih j i hj hi,
        smul_pair, Nat.xor_comm j, smul_smul, smul_smul]
      simp

/-- The vectors `e 0, …, e (2^n - 1)` form a basis.  The product of two of them is the scalar
`coeff` times the vector whose index is the exclusive or of the two indices.  Consequently left
multiplication by `e a` permutes the coordinates by exclusive or with `a` and rescales them. -/
theorem basis_products (n : ℕ) : (∀ k : Fin (2 ^ n), basis g n k = e g n k) ∧
    (∀ a < 2 ^ n, ∀ b < 2 ^ n, e g n a * e g n b = coeff g n a b • e g n (a ^^^ b)) ∧
    ∀ (a r : Fin (2 ^ n)) (x : CD g n), (basis g n).repr (e g n a * x) r =
      coeff g n a (a ^^^ r) *
        (basis g n).repr x ⟨a ^^^ r, Nat.xor_lt_two_pow a.2 r.2⟩ := by
  have hb : ∀ k : Fin (2 ^ n), basis g n k = e g n k := fun k => by
    unfold basis; exact Module.Basis.mk_apply ..
  refine ⟨hb, fun a ha b hb => e_mul_e n a b ha hb, fun a r x => ?_⟩
  have h : ((basis g n).coord r).comp (LinearMap.mulLeft F (e g n a)) =
      coeff g n a (a ^^^ r) • (basis g n).coord ⟨a ^^^ r, Nat.xor_lt_two_pow a.2 r.2⟩ := by
    refine (basis g n).ext fun k => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hb, e_mul_e n a k a.2 k.2,
      ← hb ⟨a ^^^ k, Nat.xor_lt_two_pow a.2 k.2⟩, ← hb, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    simp only [Fin.ext_iff]
    by_cases h : k.val = a.val ^^^ r.val
    · rw [h, Nat.xor_xor_cancel_left, ite_eq_left rfl, ite_eq_left rfl]
    · have h' : ¬ a.val ^^^ k.val = r.val := fun h' => h (by rw [← h', Nat.xor_xor_cancel_left])
      rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]
  exact LinearMap.congr_fun h x

/-- Conjugation fixes `e 0 = 1` and negates every other basis vector.  The norm `e a * star (e a)`
is the scalar `nrm g n a`. -/
theorem star_basis {n a : ℕ} (ha : a < 2 ^ n) :
    star (e g n a) = (if a = 0 then 1 else -1 : F) • e g n a ∧
    e g n a * star (e g n a) = nrm g n a • 1 := by
  refine ⟨star_e n a ha, ?_⟩
  induction n generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    rw [star_e 0 0 ha, ite_eq_left rfl, one_smul, nrm, Finset.prod_range_zero, one_smul]
    exact mul_one _
  | succ n ih =>
    have h1 : (1 : CD g (n + 1)) = pair 1 0 := e_lo (g := g) (p := 0) (by positivity)
    rcases (index_halves n).1 a ha with ha | ⟨i, hi, rfl⟩
    · have h2 : nrm g (n + 1) a = nrm g n a := by
        rw [nrm, Finset.prod_range_succ, Nat.testBit_lt_two_pow ha]; simp [nrm]
      rw [e_lo ha, (pair_operations _ _).2, (pair_operations _ _).1, ih ha, h1, smul_pair, h2]
      simp
    · have h2 : star (e g n i) * e g n i = nrm g n i • 1 := by
        rw [← ih hi, star_e n i hi, smul_mul_assoc, mul_smul_comm]
      have h3 : nrm g (n + 1) (2 ^ n + i) = g n * - nrm g n i := by
        rw [nrm, Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi,
          nrm, Finset.prod_congr rfl fun t ht => by rw [testBit_hi (Finset.mem_range.1 ht)]]
        simp [mul_comm]
      rw [e_hi, (pair_operations _ _).2, (pair_operations _ _).1, star_neg, neg_mul, h2, h1,
        smul_pair, h3]
      simp [mul_smul]

end D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
