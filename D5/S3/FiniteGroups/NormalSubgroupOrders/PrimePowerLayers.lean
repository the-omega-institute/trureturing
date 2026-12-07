/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The invariant subgroups above an irreducible prime residue action are the p-layers. -/

import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

set_option autoImplicit false

abbrev Vectors (n f : ℕ) := Fin f → ZMod n

/-- Coordinatewise reduction between the prescribed residue rings. -/
def reduce {n m f : ℕ} (h : m ∣ n) : Vectors n f →+ Vectors m f where
  toFun x i := ZMod.castHom h (ZMod m) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add (ZMod.castHom h _) (x i) (y i)

/-- The additive image of multiplication by the given power of p. -/
def layer (p k f j : ℕ) : AddSubgroup (Vectors (p ^ k) f) :=
  (nsmulAddMonoidHom (α := Vectors (p ^ k) f) (p ^ j)).range

private theorem nsmul_modulus {n f : ℕ} (x : Vectors n f) : n • x = 0 := by
  funext i
  change n • x i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem reduce_ker {n p f : ℕ} (hp : p ∣ n) [NeZero n] :
    (reduce (f := f) hp).ker = (nsmulAddMonoidHom (α := Vectors n f) p).range := by
  ext x
  constructor
  · intro hx
    have hi (i : Fin f) : p ∣ (x i).val := by
      have he := congrFun (show reduce hp x = 0 from hx) i
      change ZMod.castHom hp (ZMod p) (x i) = 0 at he
      rw [← ZMod.natCast_zmod_val (x i), map_natCast, ZMod.natCast_eq_zero_iff] at he
      exact he
    choose y hy using hi
    refine ⟨fun i => (y i : ZMod n), funext fun i => ?_⟩
    change p • (y i : ZMod n) = x i
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]
  · rintro ⟨x, rfl⟩
    change reduce hp (p • x) = 0
    rw [map_nsmul, nsmul_modulus]

private theorem eq_top_of_residue_surjective {p k f : ℕ} [NeZero (p ^ k)]
    (h : p ∣ p ^ k) (S : AddSubgroup (Vectors (p ^ k) f))
    (hs : S.map (reduce h) = ⊤) : S = ⊤ := by
  have step (x : Vectors (p ^ k) f) : ∃ y ∈ S, ∃ z, x = y + p • z := by
    obtain ⟨y, hy, hey⟩ : reduce h x ∈ S.map (reduce h) :=
      hs ▸ AddSubgroup.mem_top _
    have hz : x - y ∈ (reduce h).ker := by
      change reduce h (x - y) = 0
      rw [map_sub, hey, sub_self]
    rw [reduce_ker h] at hz
    obtain ⟨z, hz⟩ := hz
    change p • z = x - y at hz
    exact ⟨y, hy, z, by rw [hz, add_comm, sub_add_cancel]⟩
  have approx (j : ℕ) (x : Vectors (p ^ k) f) : ∃ y ∈ S, ∃ z, x = y + p ^ j • z := by
    induction j with
    | zero => exact ⟨0, S.zero_mem, x, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy, z, hz⟩ := ih
      obtain ⟨t, ht, w, hw⟩ := step z
      refine ⟨y + p ^ j • t, S.add_mem hy (S.nsmul_mem ht _), w, ?_⟩
      rw [hz, hw, smul_add, add_assoc, smul_smul, pow_succ]
  apply top_unique
  intro x _
  obtain ⟨y, hy, z, hz⟩ := approx k x
  simpa only [nsmul_modulus, add_zero] using hz.symm ▸ (show y + p ^ k • z ∈ S by
    simpa only [nsmul_modulus, add_zero] using hy)

private theorem layer_eq_bot (p k f : ℕ) : layer p k f k = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, rfl⟩
  exact AddSubgroup.mem_bot.mpr (nsmul_modulus x)

/-- A subgroup invariant under an endomorphism with irreducible residue action
is a full power-of-p layer. The endomorphism need only intertwine reduction. -/
theorem invariant_eq_layer {p k f : ℕ} [NeZero (p ^ k)] (hk : 0 < k)
    (T : Vectors (p ^ k) f →+ Vectors (p ^ k) f)
    (T₀ : Vectors p f →+ Vectors p f)
    (hred : ∀ x, reduce (dvd_pow_self p hk.ne') (T x) =
      T₀ (reduce (dvd_pow_self p hk.ne') x))
    (hirr : ∀ B : AddSubgroup (Vectors p f), (∀ x ∈ B, T₀ x ∈ B) → B = ⊥ ∨ B = ⊤)
    (S : AddSubgroup (Vectors (p ^ k) f)) (hS : ∀ x ∈ S, T x ∈ S) :
    ∃ j ≤ k, S = layer p k f j := by
  classical
  let h : p ∣ p ^ k := dvd_pow_self p hk.ne'
  let candidates := (Finset.range (k + 1)).filter fun j => S ≤ layer p k f j
  have hz : 0 ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ k, fun x _ => ⟨x, by simp⟩⟩
  let j := candidates.max' ⟨0, hz⟩
  have hj : j ∈ candidates := Finset.max'_mem _ _
  obtain ⟨hjk, hle⟩ := Finset.mem_filter.mp hj
  have hjk' := Nat.le_of_lt_succ (Finset.mem_range.mp hjk)
  refine ⟨j, hjk', ?_⟩
  by_cases hj' : j = k
  · rw [hj', layer_eq_bot] at hle ⊢
    exact bot_unique hle
  let P := S.comap (nsmulAddMonoidHom (α := Vectors (p ^ k) f) (p ^ j))
  have hinv (x : Vectors p f) (hx : x ∈ P.map (reduce h)) : T₀ x ∈ P.map (reduce h) := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨T y, ?_, hred y⟩
    change p ^ j • T y ∈ S
    rw [← map_nsmul]
    exact hS _ hy
  rcases hirr _ hinv with hbot | htop
  · exfalso
    have hsucc : S ≤ layer p k f (j + 1) := by
      intro x hx
      obtain ⟨y, hy⟩ := hle hx
      have hyp : y ∈ P := by
        change p ^ j • y ∈ S
        change p ^ j • y = x at hy
        rw [hy]
        exact hx
      have hy0 : y ∈ (reduce h).ker := by
        change reduce h y = 0
        have hm : reduce h y ∈ (⊥ : AddSubgroup (Vectors p f)) := by
          rw [← hbot]
          exact ⟨y, hyp, rfl⟩
        exact AddSubgroup.mem_bot.mp hm
      rw [reduce_ker h] at hy0
      obtain ⟨z, hz⟩ := hy0
      exact ⟨z, by
        change p ^ (j + 1) • z = x
        change p • z = y at hz
        rw [pow_succ, ← smul_smul, hz]
        exact hy⟩
    have hmem : j + 1 ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
    exact (Nat.not_succ_le_self j) (Finset.le_max' _ _ hmem)
  · have hP := eq_top_of_residue_surjective h P htop
    apply le_antisymm hle
    rintro x ⟨y, rfl⟩
    exact (hP ▸ AddSubgroup.mem_top y : y ∈ P)

private theorem scalar_layer_card {p k j : ℕ} (hp : p.Prime) (hj : j ≤ k) :
    Nat.card (nsmulAddMonoidHom (α := ZMod (p ^ k)) (p ^ j)).range = p ^ (k - j) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : (nsmulAddMonoidHom (α := ZMod (p ^ k)) (p ^ j)).range =
      AddSubgroup.zmultiples (p ^ j • (1 : ZMod (p ^ k))) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
      refine ⟨z, ?_⟩
      change z • (p ^ j • (1 : ZMod (p ^ k))) = p ^ j • (z : ZMod (p ^ k))
      rw [← zsmul_one (R := ZMod (p ^ k)) z, nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul,
        zsmul_eq_mul, mul_one, mul_one, mul_comm]
    · rintro ⟨z, rfl⟩
      refine ⟨(z : ZMod (p ^ k)), ?_⟩
      change p ^ j • (z : ZMod (p ^ k)) = z • (p ^ j • (1 : ZMod (p ^ k)))
      simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]
  rw [he, Nat.card_zmultiples, addOrderOf_nsmul, ZMod.addOrderOf_one,
    Nat.gcd_eq_right (pow_dvd_pow p hj)]
  have hk : k = (k - j) + j := by omega
  conv_lhs => rw [hk, pow_add]
  exact Nat.mul_div_cancel _ (pow_pos hp.pos _)

/-- A full layer in f dimensions has order p raised to f times its remaining length. -/
theorem card_layer {p k f j : ℕ} (hp : p.Prime) (hj : j ≤ k) :
    Nat.card (layer p k f j) = p ^ (f * (k - j)) := by
  let S := (nsmulAddMonoidHom (α := ZMod (p ^ k)) (p ^ j)).range
  have pointwise (x : Vectors (p ^ k) f) : x ∈ layer p k f j ↔ ∀ i, x i ∈ S := by
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨y i, rfl⟩
    · intro hx
      choose y hy using hx
      exact ⟨y, funext hy⟩
  let e : layer p k f j ≃ (Fin f → S) :=
    { toFun x i := ⟨x.val i, (pointwise x).mp x.property i⟩
      invFun x := ⟨fun i => (x i).val, (pointwise _).mpr fun i => (x i).property⟩
      left_inv x := rfl
      right_inv x := rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, scalar_layer_card hp hj, ← pow_mul, Nat.mul_comm]

end D5.S3.FiniteGroups.NormalSubgroupOrders
