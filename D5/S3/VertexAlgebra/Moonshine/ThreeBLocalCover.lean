/- GID: D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover
   generality: G
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.GroupTheory.SemidirectProduct]
   utility: none
   digest: The coordinate central cover of the local 3B vector-parity group. -/

module

public import D5.S3.VertexAlgebra.Moonshine.QuaternionFourierWitness
import all D5.S3.VertexAlgebra.Moonshine.QuaternionFourierWitness
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Tactic.Abel

/-! Omega original. The cocycles and transposition correction are the explicit
local 3B coordinate presentation. This constructs that presentation as a group;
its identification with a Monster subgroup and the descent of Moonshine classes
are separate bridge obligations. No Monster realization is assumed here. -/

set_option autoImplicit false

public section

namespace D5.S3.VertexAlgebra.Moonshine.ThreeBLocalCover

open QuaternionFourierWitness

variable {K : Type*} [Field K] [CharP K 2]

/-- The deleted five-coordinate space, reused from the Fourier model. -/
abbrev V (K : Type*) [Field K] [CharP K 2] := ↥(deleted (K := K))

/-- Swap the first two coordinates of a deleted word. -/
def trans (v : V K) : V K := ⟨transpose12 v, by
  have hv : ∑ j, v.val j = 0 := v.property
  change v.val 1 + (v.val 0 + (v.val 2 + (v.val 3 + (v.val 4 + 0)))) = 0
  change v.val 0 + (v.val 1 + (v.val 2 + (v.val 3 + (v.val 4 + 0)))) = 0 at hv
  simpa only [add_left_comm] using hv⟩

private theorem trans_trans (v : V K) : trans (trans v) = v := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

private theorem trans_add (v w : V K) : trans (v + w) = trans v + trans w := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

private theorem trans_zero : trans (0 : V K) = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

/-- The first-pair linear form. -/
def ell (v : V K) : K := v.val 0 + v.val 1

/-- The quadratic correction to the transposition. -/
def eta (v : V K) : K := v.val 0 * v.val 1

/-- The ordered bilinear central cocycle, with indices numbered from zero. -/
def cq (v w : V K) : K :=
  v.val 0 * (w.val 1 + w.val 2 + w.val 3 + w.val 4) +
  v.val 1 * (w.val 2 + w.val 3 + w.val 4) +
  v.val 2 * (w.val 3 + w.val 4) + v.val 3 * w.val 4

/-- The Frobenius Hermitian expression before taking trace. -/
def hp (v w : V K) : K := ∑ i, v.val i * w.val i ^ 2

/-- The actual binary trace cocycle, with the prescribed orientation. -/
noncomputable def cf [Algebra (ZMod 2) K] (ω : K) (v w : V K) : ZMod 2 :=
  Algebra.trace (ZMod 2) K (ω * hp v w)

private theorem cq_add_left (u v w : V K) : cq (u + v) w = cq u w + cq v w := by
  simp [cq]; ring

private theorem cq_add_right (u v w : V K) : cq u (v + w) = cq u v + cq u w := by
  simp [cq]; ring

private theorem cf_add_left [Algebra (ZMod 2) K] (ω : K) (u v w : V K) :
    cf ω (u + v) w = cf ω u w + cf ω v w := by
  unfold cf
  rw [show ω * hp (u + v) w = ω * hp u w + ω * hp v w by
    simp [hp, Finset.sum_add_distrib, add_mul, mul_add]]
  exact map_add _ _ _

private theorem cf_add_right [Algebra (ZMod 2) K] (ω : K) (u v w : V K) :
    cf ω u (v + w) = cf ω u v + cf ω u w := by
  unfold cf
  rw [show ω * hp u (v + w) = ω * hp u v + ω * hp u w by
    simp [hp, CharTwo.add_sq, Finset.sum_add_distrib, mul_add]]
  exact map_add _ _ _

private theorem cq_trans (v w : V K) :
    cq (trans v) (trans w) = cq v w + eta (v + w) + eta v + eta w := by
  simp [cq, trans, transpose12, eta]
  ring_nf
  reduce_mod_char!

private theorem eta_trans (v : V K) : eta (trans v) = eta v := by
  simp [eta, trans, transpose12, mul_comm]

private theorem cf_trans [Algebra (ZMod 2) K] (ω : K) (v w : V K) :
    cf ω (trans v) (trans w) = cf ω v w := by
  have hh : hp (trans v) (trans w) = hp v w := by
    simp [hp, trans, transpose12, Fin.sum_univ_succ]
    ring
  exact congrArg (fun x : K => Algebra.trace (ZMod 2) K (ω * x)) hh

private theorem eta_add (v w : V K) :
    eta (v + w) = eta v + eta w + v.val 0 * w.val 1 + v.val 1 * w.val 0 := by
  simp [eta]; ring

/-- The involutive automorphism on the multiplicative copy of the vector space. -/
def transAut : MulAut (Multiplicative (V K)) where
  toFun v := Multiplicative.ofAdd (trans v.toAdd)
  invFun v := Multiplicative.ofAdd (trans v.toAdd)
  left_inv v := trans_trans v.toAdd
  right_inv v := trans_trans v.toAdd
  map_mul' v w := trans_add v.toAdd w.toAdd

private theorem binary_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The binary action defining the vector-parity quotient. -/
def parityAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative (V K)) where
  toFun e := if e.toAdd = 0 then 1 else transAut
  map_one' := by simp
  map_mul' e r := by
    change (if e.toAdd + r.toAdd = 0 then (1 : MulAut _) else transAut) =
      (if e.toAdd = 0 then 1 else transAut) * (if r.toAdd = 0 then 1 else transAut)
    generalize e.toAdd = x, r.toAdd = y
    rcases binary_cases x with rfl | rfl <;>
      rcases binary_cases y with rfl | rfl <;>
      simp only [zero_add, add_zero, CharTwo.add_self_eq_zero, one_ne_zero,
        ↓reduceIte, one_mul, mul_one]
    apply MulEquiv.ext
    intro v
    exact (trans_trans v.toAdd).symm

/-- The genuine semidirect vector-parity group. -/
abbrev Base (K : Type*) [Field K] [CharP K 2] :=
  Multiplicative (V K) ⋊[parityAction (K := K)] Multiplicative (ZMod 2)

/-- Vector coordinate in the quotient. -/
def vec (d : Base K) : V K := d.left.toAdd

/-- Binary parity in the quotient. -/
def parity (d : Base K) : ZMod 2 := d.right.toAdd

/-- The actual action on a vector, in additive coordinates. -/
def act (e : ZMod 2) (v : V K) : V K := if e = 0 then v else trans v

private theorem vec_mul (d h : Base K) : vec (d * h) = vec d + act (parity d) (vec h) := by
  unfold vec act parity
  simp only [SemidirectProduct.mul_left, toAdd_mul]
  congr 1
  change ((if d.right.toAdd = 0 then (1 : MulAut _) else transAut) h.left).toAdd = _
  split <;> rfl
private theorem parity_mul (d h : Base K) : parity (d * h) = parity d + parity h := rfl

/-- The F₄ central component, defined over any characteristic-two coefficient field. -/
def kq [Algebra (ZMod 2) K] (d h : Base K) : K :=
  cq (vec d) (act (parity d) (vec h)) + algebraMap (ZMod 2) K (parity d) * eta (vec h)

/-- The binary component includes the carry giving the transposition square τ. -/
noncomputable def kf [Algebra (ZMod 2) K] (ω : K) (d h : Base K) : ZMod 2 :=
  cf ω (vec d) (act (parity d) (vec h)) + parity d * parity h

private theorem cq_trans_left (v w : V K) :
    cq (trans v) w = cq v (trans w) + eta (v + trans w) + eta v + eta w := by
  simpa only [trans_trans, eta_trans] using cq_trans v (trans w)

private theorem cf_trans_left [Algebra (ZMod 2) K] (ω : K) (v w : V K) :
    cf ω (trans v) w = cf ω v (trans w) := by
  simpa only [trans_trans] using cf_trans ω v (trans w)

/-- Associativity certificate for the two actual central coordinates. -/
theorem center_cocycle_identity [Algebra (ZMod 2) K] (ω : K) (d h j : Base K) :
    (kq d h + kq (d * h) j = kq h j + kq d (h * j)) ∧
    (kf ω d h + kf ω (d * h) j = kf ω h j + kf ω d (h * j)) := by
  simp only [kq, kf, vec_mul, parity_mul]
  generalize vec d = v, vec h = w, vec j = u
  generalize parity d = e, parity h = r, parity j = s
  rcases binary_cases e with rfl | rfl <;>
    rcases binary_cases r with rfl | rfl <;>
    rcases binary_cases s with rfl | rfl <;>
    simp only [act, zero_add, add_zero, CharTwo.add_self_eq_zero, one_ne_zero,
      ↓reduceIte, map_zero, map_one, zero_mul, one_mul, mul_zero, mul_one,
      trans_add, trans_trans, cq_add_left, cq_add_right, cf_add_left, cf_add_right,
      cq_trans_left, cf_trans_left, eta_trans, eta_add] <;>
    constructor <;> (try simp [cq, eta, trans, transpose12]) <;> ring_nf <;> reduce_mod_char!

noncomputable section

variable [Algebra (ZMod 2) K]

private theorem kq_one_left (d : Base K) : kq 1 d = 0 := by
  simp [kq, vec, parity, act, cq]

private theorem kq_one_right (d : Base K) : kq d 1 = 0 := by
  simp [kq, vec, parity, act, cq, eta, trans_zero]

private theorem kf_one_left (ω : K) (d : Base K) : kf ω 1 d = 0 := by
  simp [kf, vec, parity, act, cf, hp]

private theorem kf_one_right (ω : K) (d : Base K) : kf ω d 1 = 0 := by
  simp [kf, vec, parity, act, cf, hp, trans_zero]

/-- The explicit central cover; its multiplication depends on the trace parameter ω. -/
@[ext] structure Cover (ω : K) where
  z : K
  k : ZMod 2
  base : Base K

namespace Cover

variable {ω : K}

instance : One (Cover ω) := ⟨⟨0, 0, 1⟩⟩

instance : Mul (Cover ω) := ⟨fun g h =>
  ⟨g.z + h.z + kq g.base h.base, g.k + h.k + kf ω g.base h.base, g.base * h.base⟩⟩

instance : Inv (Cover ω) := ⟨fun g =>
  ⟨g.z + kq g.base⁻¹ g.base, g.k + kf ω g.base⁻¹ g.base, g.base⁻¹⟩⟩

instance : Group (Cover ω) where
  mul_assoc g h j := by
    have hq := (center_cocycle_identity ω g.base h.base j.base).1
    have hf := (center_cocycle_identity ω g.base h.base j.base).2
    apply Cover.ext
    · change (g.z + h.z + kq g.base h.base) + j.z + kq (g.base * h.base) j.base =
        g.z + (h.z + j.z + kq h.base j.base) + kq g.base (h.base * j.base)
      calc
        _ = g.z + h.z + j.z + (kq g.base h.base + kq (g.base * h.base) j.base) := by abel
        _ = _ := by rw [hq]; abel
    · change (g.k + h.k + kf ω g.base h.base) + j.k + kf ω (g.base * h.base) j.base =
        g.k + (h.k + j.k + kf ω h.base j.base) + kf ω g.base (h.base * j.base)
      calc
        _ = g.k + h.k + j.k + (kf ω g.base h.base + kf ω (g.base * h.base) j.base) := by abel
        _ = _ := by rw [hf]; abel
    · exact mul_assoc _ _ _
  one_mul g := by
    apply Cover.ext
    · change 0 + g.z + kq 1 g.base = g.z
      rw [kq_one_left]; simp
    · change 0 + g.k + kf ω 1 g.base = g.k
      rw [kf_one_left]; simp
    · exact one_mul _
  mul_one g := by
    apply Cover.ext
    · change g.z + 0 + kq g.base 1 = g.z
      rw [kq_one_right]; simp
    · change g.k + 0 + kf ω g.base 1 = g.k
      rw [kf_one_right]; simp
    · exact mul_one _
  inv_mul_cancel g := by
    apply Cover.ext
    · change (g.z + kq g.base⁻¹ g.base) + g.z + kq g.base⁻¹ g.base = 0
      ring_nf
      reduce_mod_char!
    · change (g.k + kf ω g.base⁻¹ g.base) + g.k + kf ω g.base⁻¹ g.base = 0
      ring_nf
      reduce_mod_char!
    · exact inv_mul_cancel _

end Cover

/-- Constructor in the source's coordinate order `(v,z,k,e)`. -/
def ofCoords (ω : K) (v : V K) (z : K) (k e : ZMod 2) : Cover ω :=
  ⟨z, k, ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd e⟩⟩

/-- The central coordinates, included in the constructed group. -/
def central (ω : K) (z : K) (k : ZMod 2) : Cover ω := ofCoords ω 0 z k 0

/-- The exact local multiplication in the source's coordinate order. -/
theorem coordinate_mul (ω : K) (v w : V K) (z z' : K) (k k' e r : ZMod 2) :
    ofCoords ω v z k e * ofCoords ω w z' k' r =
      ofCoords ω (v + act e w)
        (z + z' + (cq v (act e w) + algebraMap (ZMod 2) K e * eta w))
        (k + k' + (cf ω v (act e w) + e * r)) (e + r) := by
  apply Cover.ext <;> try rfl
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd (vec_mul _ _)
  · rfl

/-- Projection to the actual semidirect vector-parity quotient. -/
def vectorParity (ω : K) : Cover ω →* Base K where
  toFun := Cover.base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem vectorParity_surjective (ω : K) : Function.Surjective (vectorParity ω) :=
  fun d => ⟨⟨0, 0, d⟩, rfl⟩

private theorem central_mul (ω : K) (z z' : K) (k k' : ZMod 2) :
    central ω z k * central ω z' k' = central ω (z + z') (k + k') := by
  apply Cover.ext
  · change z + z' + kq 1 1 = z + z'
    rw [kq_one_left, add_zero]
  · change k + k' + kf ω 1 1 = k + k'
    rw [kf_one_left, add_zero]
  · exact one_mul _

private theorem central_commutes (ω : K) (z : K) (k : ZMod 2) (g : Cover ω) :
    central ω z k * g = g * central ω z k := by
  apply Cover.ext
  · change z + g.z + kq 1 g.base = g.z + z + kq g.base 1
    rw [kq_one_left, kq_one_right, add_comm z g.z]
  · change k + g.k + kf ω 1 g.base = g.k + k + kf ω g.base 1
    rw [kf_one_left, kf_one_right, add_comm k g.k]
  · exact (one_mul _).trans (mul_one _).symm

private theorem central_square (ω : K) (z : K) (k : ZMod 2) :
    central ω z k * central ω z k = 1 := by
  rw [central_mul, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  rfl

/-- The kernel is exactly the central exponent-two coordinate subgroup. -/
theorem vectorParity_kernel (ω : K) (g : Cover ω) :
    (vectorParity ω g = 1 ↔ ∃ z k, g = central ω z k) ∧
    (vectorParity ω g = 1 → (∀ h, g * h = h * g) ∧ g * g = 1) := by
  have hh : vectorParity ω g = 1 ↔ ∃ z k, g = central ω z k := by
    constructor
    · intro hg
      exact ⟨g.z, g.k, Cover.ext rfl rfl hg⟩
    · rintro ⟨z, k, rfl⟩
      rfl
  refine ⟨hh, ?_⟩
  intro hg
  obtain ⟨z, k, rfl⟩ := hh.mp hg
  exact ⟨central_commutes ω z k, central_square ω z k⟩

/-- The canonical binary central element. -/
def tau (ω : K) : Cover ω := central ω 0 1

/-- The canonical pure transposition lift. -/
def tLift (ω : K) : Cover ω := ofCoords ω 0 0 0 1

/-- The carry forces the canonical transposition square to be the nontrivial τ. -/
theorem lift_transposition_square (ω : K) :
    tLift ω ^ 2 = tau ω ∧ tau ω ≠ 1 ∧ tau ω * tau ω = 1 := by
  refine ⟨?_, ?_, central_square ω 0 1⟩
  · rw [pow_two, tLift, coordinate_mul]
    simp [act, trans_zero, cq, eta, cf, hp, tau, central, CharTwo.add_self_eq_zero]
  · intro h
    have hk := congrArg Cover.k h
    exact one_ne_zero hk

/-- The scalar multiple of the reused first-pair vector `a`. -/
def pair (c : K) : V K := ⟨c • (a : Fin 5 → K), by
  change ∑ j, c * a j = 0
  simp [a, Fin.sum_univ_succ, CharTwo.add_self_eq_zero]⟩

omit [Algebra (ZMod 2) K] in
private theorem vec_add_self (v : V K) : v + v = 0 := by
  apply Subtype.ext
  funext i
  exact CharTwo.add_self_eq_zero (v.val i)

omit [Algebra (ZMod 2) K] in
private theorem vec_add_trans (v : V K) : v + trans v = pair (ell v) := by
  apply Subtype.ext
  funext i
  change v.val i + transpose12 v.val i = ell v * a i
  fin_cases i
  · exact (mul_one _).symm
  · exact (add_comm _ _).trans (mul_one _).symm
  · exact (CharTwo.add_self_eq_zero _).trans (mul_zero _).symm
  · exact (CharTwo.add_self_eq_zero _).trans (mul_zero _).symm
  · exact (CharTwo.add_self_eq_zero _).trans (mul_zero _).symm

omit [Algebra (ZMod 2) K] in
private theorem cq_pair (c : K) : cq (pair c) (pair c) = c ^ 2 := by
  simp [cq, pair, a, smul_eq_mul, pow_two]

private theorem cf_pair (ω c : K) : cf ω (pair c) (pair c) = 0 := by
  simp [cf, hp, pair, a, Fin.sum_univ_succ, smul_eq_mul, CharTwo.add_self_eq_zero]

private theorem neutral_square (ω : K) (v : V K) (z : K) (k : ZMod 2) :
    ofCoords ω v z k 0 ^ 2 = central ω (cq v v) (cf ω v v) := by
  rw [pow_two, coordinate_mul]
  simp [act, central, vec_add_self, CharTwo.add_self_eq_zero]

private theorem odd_square (ω : K) (v : V K) (z : K) (k : ZMod 2) :
    ofCoords ω v z k 1 ^ 2 =
      ofCoords ω (pair (ell v)) (cq v (trans v) + eta v) (cf ω v (trans v) + 1) 0 := by
  rw [pow_two, coordinate_mul]
  simp [act, vec_add_trans, CharTwo.add_self_eq_zero]

/-- Two squarings compute the fourth power of every element, independently of its center. -/
theorem local_fourth_power (ω : K) (g : Cover ω) :
    g ^ 4 = central ω
      (if parity g.base = 0 then 0 else ell (vec g.base) ^ 2) 0 := by
  have hall (v : V K) (z : K) (k e : ZMod 2) :
      ofCoords ω v z k e ^ 4 = central ω (if e = 0 then 0 else ell v ^ 2) 0 := by
    rcases binary_cases e with rfl | rfl
    · rw [show 4 = 2 * 2 from rfl, pow_mul, neutral_square, pow_two, central_square]
      rfl
    · rw [show 4 = 2 * 2 from rfl, pow_mul, odd_square, neutral_square, cq_pair, cf_pair]
      simp
  exact hall (vec g.base) g.z g.k (parity g.base)

end

/-- The actual four-element coefficient field, supplied by Mathlib. -/
abbrev F4 := GaloisField 2 2

private theorem f4_card : Nat.card F4 = 4 := by
  simpa using GaloisField.card 2 (n := 2) (by decide)

private theorem f4_root_exists : ∃ ω : F4, ω ^ 2 + ω + 1 = 0 := by
  classical
  let : Fintype F4 := Fintype.ofFinite F4
  have hc : Fintype.card F4 = 4 := by rw [Fintype.card_eq_nat_card, f4_card]
  have hn : ({0, 1} : Finset F4) ≠ Finset.univ := by
    intro h
    have hh := congrArg Finset.card h
    norm_num [hc] at hh
  obtain ⟨ω, hω⟩ : ∃ ω : F4, ω ∉ ({0, 1} : Finset F4) := by
    by_contra! h
    apply hn
    ext ω
    simp [h ω]
  have h0 : ω ≠ 0 := by intro he; simp [he] at hω
  have h1 : ω ≠ 1 := by intro he; simp [he] at hω
  have h3 : ω ^ 3 = 1 := by
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one ω h0
  refine ⟨ω, (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h1)⟩
  calc
    (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    _ = 0 := by rw [h3, sub_self]

/-- A genuine root in F₄; existence is proved, not an input to the local model. -/
noncomputable def omega4 : F4 := Classical.choose f4_root_exists

private theorem omega4_root : omega4 ^ 2 + omega4 + 1 = 0 :=
  Classical.choose_spec f4_root_exists

/-- The concrete local coordinate group over F₄. -/
abbrev Local3B := Cover omega4

private theorem f4_trace (x : F4) :
    algebraMap (ZMod 2) F4 (Algebra.trace (ZMod 2) F4 x) = x + x ^ 2 := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow]
  simp [GaloisField.finrank 2 (n := 2) (by decide), Finset.sum_range_succ,
    Nat.card_eq_fintype_card, ZMod.card]

/-- The trace cocycle has exactly the binary orientation of the coordinate source. -/
theorem binary_path_formula (A B C D : ZMod 2) :
    Algebra.trace (ZMod 2) F4
      (omega4 * (algebraMap (ZMod 2) F4 A + omega4 * algebraMap (ZMod 2) F4 B) *
        (algebraMap (ZMod 2) F4 C + omega4 * algebraMap (ZMod 2) F4 D) ^ 2) =
      A * C + B * D + B * C := by
  have : CharP F4 2 := inferInstance
  have h2 : omega4 ^ 2 = omega4 + 1 :=
    CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using omega4_root)
  have h3 : omega4 ^ 3 = 1 := by
    calc
      omega4 ^ 3 = omega4 * omega4 ^ 2 := by ring
      _ = 1 := by rw [h2]; ring_nf; reduce_mod_char!; rw [h2]; ring_nf; reduce_mod_char!
  have h4 : omega4 ^ 4 = omega4 := by
    rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  have h6 : omega4 ^ 6 = 1 := by
    rw [show 6 = 3 + 3 from rfl, pow_add, h3]; simp
  have h8 : omega4 ^ 8 = omega4 ^ 2 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, h4]
  apply (FaithfulSMul.algebraMap_injective (ZMod 2) F4)
  rw [f4_trace]
  rcases binary_cases A with rfl | rfl <;>
    rcases binary_cases B with rfl | rfl <;>
    rcases binary_cases C with rfl | rfl <;>
    rcases binary_cases D with rfl | rfl <;>
    simp only [map_zero, map_one, map_add, zero_add, add_zero, zero_mul,
      mul_zero, mul_one, zero_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] <;>
    ring_nf <;> reduce_mod_char! <;> simp only [h2, h3, h4, h6, h8] <;>
    (try ring_nf) <;> reduce_mod_char!

end D5.S3.VertexAlgebra.Moonshine.ThreeBLocalCover
