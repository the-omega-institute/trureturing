/- GID: D5/S3/Combinatorics/MarkedBinaryFlows/Elimination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MarkedBinaryFlows/Elimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact signed elimination of the kernel of a linear marking of a binary space. -/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

/-! Signed two-replica sums on marked binary linear spaces. -/
public section

namespace D5.Combinatorics.MarkedBinaryFlows

open scoped BigOperators Classical
open LinearMap

abbrev Bit := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module Bit V]

/-- The integer character of the additive group of the binary field. -/
def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

private lemma sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  revert a b
  decide

private lemma twice (a : Bit) : a + a = 0 := by revert a; decide

private lemma twiceVec (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : Bit => a • x) (twice 1)

variable (B : V →ₗ[Bit] V →ₗ[Bit] Bit) (hs : ∀ x y, B x y = B y x)

def phase (x y : V) : Bit := B x x + B y y + B x y

include hs in
private lemma diagonal_add (x y : V) : B (x+y) (x+y) = B x x + B y y := by
  simp only [map_add, LinearMap.add_apply, hs y x]
  linear_combination (norm := abel) twice (B x y)

private def diagonal : V →ₗ[Bit] Bit where
  toFun x := B x x
  map_add' := diagonal_add B hs
  map_smul' a x := by
    change B (a • x) (a • x) = a * B x x
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl <;> simp

include hs in
private lemma flip_eq : B.flip = B := by ext x y; exact hs y x

include hs in
/-- The range of a symmetric pairing consists of the functionals killing its radical. -/
private lemma range_eq_ann [FiniteDimensional Bit V] :
    range B = (ker B).dualAnnihilator := by
  have e := dualCoannihilator_range_eq_ker_flip B
  rw [flip_eq B hs] at e
  rw [← e, Subspace.dualCoannihilator_dualAnnihilator_eq]

include hs in
private lemma charVector [FiniteDimensional Bit V] :
    ∃ w, ∀ x, B w x = B x x := by
  have h : diagonal B hs ∈ range B := by
    rw [range_eq_ann B hs, Submodule.mem_dualAnnihilator]
    intro x hx
    exact DFunLike.congr_fun (mem_ker.mp hx) x
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x => DFunLike.congr_fun hw x⟩

private lemma sum_character [Fintype V] (f : V →ₗ[Bit] Bit) :
    (∑ x, sign (f x)) = if f = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  let ψ : AddChar V ℤ :=
    ⟨fun x => sign (f x), by simp [sign], fun x y => by rw [map_add, sign_add]⟩
  have trivial : ψ = 0 ↔ f = 0 := by
    constructor
    · intro h
      ext x
      have hx := DFunLike.congr_fun h x
      change sign (f x) = 1 at hx
      change f x = 0
      simpa [sign] using hx
    · rintro rfl
      ext x
      simp [ψ, sign]
  change (∑ x, ψ x) = _
  simpa only [trivial] using AddChar.sum_eq_ite ψ

/-- Sum over one choice of the second background flow. -/
private lemma sum_row [Fintype V] (x : V) :
    (∑ y, sign (phase B x y)) =
      if diagonal B hs + B x = 0 then sign (B x x) * Fintype.card V else 0 := by
  classical
  have h : ∀ y, phase B x y = B x x + (diagonal B hs + B x) y :=
    fun y => (add_assoc ..)
  simp_rw [h, sign_add, ← Finset.mul_sum, sum_character]
  split_ifs <;> simp



/-- The sum of all signs for a pair of unmarked flows. -/
def background [Fintype V] : ℤ := ∑ x, ∑ y, sign (phase B x y)

include hs in
private lemma background_abs [Fintype V] :
    |background B| = (Fintype.card V : ℤ) * Fintype.card (ker B) := by
  classical
  obtain ⟨w, hw⟩ := charVector B hs
  have hd : diagonal B hs = B w := LinearMap.ext (fun y => (hw y).symm)
  have shift := Equiv.sum_comp (Equiv.addRight w)
    (fun x : V => ∑ y, sign (phase B x y))
  change |∑ x, ∑ y, sign (phase B x y)| = _
  rw [← shift]
  have he (x : V) : (∑ y, sign (phase B (x+w) y)) =
      if x ∈ ker B then sign (B w w) * Fintype.card V else 0 := by
    rw [sum_row B hs, hd, map_add]
    have ht : B w + (B x + B w) = B x := by
      ext y
      change B w y + (B x y + B w y) = B x y
      linear_combination (norm := abel) twice (B w y)
    rw [ht]
    by_cases hx : x ∈ ker B
    · have hx' := mem_ker.mp hx
      simp [hx, hx', hs w x]
    · simp [hx, show B x ≠ 0 from hx]
  simp only [Equiv.coe_addRight, he]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hc : (Finset.univ.filter (· ∈ ker B)).card = Fintype.card (ker B) := by
    simp [Fintype.card_subtype]
  rw [hc, nsmul_eq_mul, abs_mul, abs_mul]
  have hsign : |sign (B w w)| = 1 := by unfold sign; split <;> decide
  simp [hsign, mul_comm]

include hs in
private lemma phase_rotate (x y : V) : phase B y (x+y) = phase B x y := by
  unfold phase
  rw [diagonal_add B hs, map_add, hs y x]
  linear_combination (norm := abel) twice (B y y)

include hs in
private lemma background_mod_three [Fintype V] : (background B : ZMod 3) = 1 := by
  classical
  let N := {p : V × V // phase B p.1 p.2 ≠ 0}
  let rot : Function.End N := fun p =>
    ⟨(p.val.2, p.val.1+p.val.2), by simpa only [phase_rotate B hs] using p.property⟩
  have h3 : rot ^ 3 ^ 1 = 1 := by
    funext p
    apply Subtype.ext
    change (p.val.2 + (p.val.1+p.val.2), (p.val.1+p.val.2) + (p.val.2 + (p.val.1+p.val.2))) = _
    have h (x y : V) : y + (x+y) = x := by
      linear_combination (norm := abel) twiceVec y
    rw [h, add_comm (p.val.1+p.val.2) p.val.1, add_comm p.val.1 p.val.2, h]
    rfl
  let _ : IsEmpty rot.fixedPoints := ⟨fun ⟨p, hp⟩ => by
    have h := congrArg Subtype.val hp
    change (p.val.2, p.val.1 + p.val.2) = p.val at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change p.val.2 = p.val.1 at h1
    change p.val.1 + p.val.2 = p.val.2 at h2
    have hx : p.val.1 = 0 := add_right_cancel (h2.trans (zero_add _).symm)
    exact p.property (by simp [phase, h1, hx])⟩
  have hn := Equiv.Perm.card_fixedPoints_modEq h3
  rw [Fintype.card_of_isEmpty (α := rot.fixedPoints), Nat.modEq_zero_iff_dvd] at hn
  have hz : (Fintype.card N : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hn
  have hv : (Fintype.card V : ZMod 3)^2 = 1 := by
    rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, Nat.mul_comm, pow_mul]
    rw [show (2 : ZMod 3)^2 = 1 by decide, one_pow]
  have hsign (a : Bit) : sign a = 1 - 2 * (if a ≠ 0 then (1:ℤ) else 0) := by
    revert a; decide
  have hsum : background B = (Fintype.card (V × V) : ℤ) - 2 * Fintype.card N := by
    unfold background
    rw [← Fintype.sum_prod_type']
    simp_rw [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_boole, Fintype.card_subtype, N]
  rw [hsum, Int.cast_sub, Int.cast_mul]
  simp [hz, Fintype.card_prod, ← sq, hv]

include hs in
/-- Exact integer Gauss sum, including the sign and a possibly nontrivial radical. -/
theorem background_eq [Fintype V] : background B =
    (-2 : ℤ) ^ (Module.finrank Bit V + Module.finrank Bit (ker B)) := by
  classical
  let d := Module.finrank Bit V + Module.finrank Bit (ker B)
  have ha := background_abs B hs
  rw [Module.card_eq_pow_finrank (K := Bit) (V := V), Module.card_eq_pow_finrank (K := Bit) (V := ker B), ZMod.card] at ha
  push_cast at ha
  rw [← pow_add] at ha
  have hab : |background B| = |(-2:ℤ)^d| := by simpa [d, abs_pow] using ha
  rcases abs_eq_abs.mp hab with h | h
  · exact h
  · have hz := congrArg (Int.cast : ℤ → ZMod 3) h
    rw [background_mod_three B hs, Int.cast_neg, Int.cast_pow] at hz
    have hbase : ((-2 : ℤ) : ZMod 3) = 1 := by decide
    rw [hbase, one_pow] at hz
    exact absurd hz (by decide)



variable (K : Submodule Bit V)

/-- A lift is orthogonal to every unmarked flow. -/
def orthogonal (x : V) : Prop := ∀ k : K, B x k = 0

/-- Integer coefficient over a pair of cosets of the background space. -/
noncomputable def fiber [Fintype K] (x y : V) : ℤ :=
  ∑ k : K, ∑ j : K, sign (phase B (x+k) (y+j))

private lemma fiber_shift [Fintype K] (x y : V) (a b : K) :
    fiber B K (x+a) (y+b) = fiber B K x y := by
  unfold fiber
  simp only [add_assoc, ← Submodule.coe_add, add_comm a _, add_comm b _]
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun k : K =>
      ∑ j : K, sign (phase B (x+k) (y+j)))]
  apply Finset.sum_congr rfl
  intro k _
  exact Equiv.sum_comp (Equiv.addRight b) (fun j : K => sign (phase B (x+(k+a:K)) (y+j)))

include hs in
private lemma fiber_swap [Fintype K] (x y : V) : fiber B K x y = fiber B K y x := by
  unfold fiber
  rw [Finset.sum_comm]
  congr 1
  ext j
  congr 1
  ext k
  unfold phase
  rw [hs (x+_) (y+_), add_comm (B (x+_) _) (B (y+_) _)]

include hs in
private lemma fiber_orthogonal [Fintype K] (x y : V)
    (hx : orthogonal B K x) (hy : orthogonal B K y) :
    fiber B K x y = sign (phase B x y) * background (LinearMap.BilinForm.restrict B K) := by
  unfold fiber background
  have e (k j : K) : phase B (x+k) (y+j) = phase B x y + phase (LinearMap.BilinForm.restrict B K) k j := by
    unfold phase
    rw [diagonal_add B hs, diagonal_add B hs]
    simp only [map_add, LinearMap.add_apply, hx j, hs (k:V) y, hy k, zero_add,
      add_zero, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    abel
  simp_rw [e, sign_add, ← Finset.mul_sum]

include hs in
private lemma fiber_cancel [Fintype K] (x y : V)
    (h : ¬ ∃ a : K, orthogonal B K (x+a)) : fiber B K x y = 0 := by
  classical
  let A := LinearMap.BilinForm.restrict B K
  have hA : ∀ a b, A a b = A b a := fun a b => hs a b
  let f := (B x).comp K.subtype
  have hf : f ∉ range A := by
    rintro ⟨a, ha⟩
    apply h
    refine ⟨a, fun k => ?_⟩
    have he := DFunLike.congr_fun ha k
    change B a k = B x k at he
    simp only [map_add, LinearMap.add_apply, he, twice]
  rw [range_eq_ann A hA, Submodule.mem_dualAnnihilator] at hf
  push Not at hf
  obtain ⟨r, hr, hxr⟩ := hf
  have hrk (k : K) : B r k = 0 := DFunLike.congr_fun (mem_ker.mp hr) k
  have he (k j : K) : phase B (x+k) (y+(j+r:K)) =
      phase B (x+k) (y+j) + f r := by
    simp only [Submodule.coe_add, ← add_assoc y (j:V) (r:V)]
    unfold phase
    rw [diagonal_add B hs (y+(j:V)) (r:V), hrk r]
    have hk : B (x+k) r = f r := by
      simp only [map_add, LinearMap.add_apply, hs (k:V) r, hrk k, add_zero]; rfl
    rw [map_add (B (x+k)) (y+(j:V)) (r:V), hk, add_zero]
    abel
  unfold fiber
  apply Finset.sum_eq_zero
  intro k _
  have ht := Equiv.sum_comp (Equiv.addRight r)
    (fun j : K => sign (phase B (x+k) (y+j)))
  simp only [Equiv.coe_addRight, he, sign_add, ← Finset.sum_mul,
    show sign (f r) = -1 by simp [sign, hxr]] at ht
  omega

include hs in
/-- Exact marked coefficient for any pair of affine fibers. Orthogonal representatives
give the surviving phase, and a missing representative on either side gives zero. -/
theorem marked_fiber_eq [Fintype K] (x y : V) :
    fiber B K x y =
      if hx : ∃ a : K, orthogonal B K (x+a) then
        if hy : ∃ b : K, orthogonal B K (y+b) then
          sign (phase B (x+hx.choose) (y+hy.choose)) *
          (-2:ℤ)^(Module.finrank Bit K + Module.finrank Bit (ker (LinearMap.BilinForm.restrict B K)))
        else 0
      else 0 := by
  classical
  split <;> rename_i hx
  · split <;> rename_i hy
    · rw [← fiber_shift B K x y hx.choose hy.choose,
        fiber_orthogonal B hs K _ _ hx.choose_spec hy.choose_spec,
        background_eq (LinearMap.BilinForm.restrict B K) (fun a b => hs a b)]
    · rw [fiber_swap B hs, fiber_cancel B hs K y x hy]
  · exact fiber_cancel B hs K x y hx



variable {M : Type*} [AddCommGroup M] [Module Bit M] (π : V →ₗ[Bit] M)

private def liftEquiv {p : M} (x : V) (hx : π x = p) :
    ker π ≃ {v : V // π v = p} where
  toFun k := ⟨x+k, by rw [map_add, mem_ker.mp k.2, add_zero, hx]⟩
  invFun v := ⟨v.val-x, by rw [mem_ker, map_sub, v.property, hx, sub_self]⟩
  left_inv k := Subtype.ext (by dsimp; abel)
  right_inv v := Subtype.ext (by dsimp; abel)

/-- A surviving label has a lift orthogonal to the entire kernel of the marking. -/
@[expose] def surviving (p : M) : Prop := ∃ x, π x = p ∧ orthogonal B (ker π) x

/-- The surviving labels are finite because their chosen lifts inject into `V`. -/
noncomputable instance survivingFintype [Fintype V] :
    Fintype {p // surviving B π p} := by
  classical
  let chooseP : {p // surviving B π p} → V := fun p => Exists.choose p.property
  have chooseP_inj : Function.Injective chooseP := by
    intro p q h
    apply Subtype.ext
    have hp := Exists.choose_spec p.property
    have hq := Exists.choose_spec q.property
    calc
      p.val = π (chooseP p) := hp.1.symm
      _ = π (chooseP q) := congrArg π h
      _ = q.val := hq.1
  letI : Finite {p // surviving B π p} := Finite.of_injective chooseP chooseP_inj
  exact Fintype.ofFinite _

include hs in
private lemma labeled_sum [Fintype V] (p q : M) :
    (∑ x : {v // π v = p}, ∑ y : {v // π v = q}, sign (phase B x y)) =
      if hp : surviving B π p then
        if hq : surviving B π q then
          sign (phase B hp.choose hq.choose) *
            (-2:ℤ)^(Module.finrank Bit (ker π) +
              Module.finrank Bit (ker (LinearMap.BilinForm.restrict B (ker π))))
        else 0
      else 0 := by
  classical
  have e (x y : V) (hx : π x = p) (hy : π y = q) :
      (∑ a : {v // π v = p}, ∑ b : {v // π v = q}, sign (phase B a b)) =
        fiber B (ker π) x y := by
    unfold fiber
    rw [← Equiv.sum_comp (liftEquiv π x hx)]
    apply Finset.sum_congr rfl
    intro k _
    exact (Equiv.sum_comp (liftEquiv π y hy)
      (fun b : {v // π v = q} => sign (phase B (x+k) b))).symm
  have missing (label : M) (x : V) (hx : π x = label) (h : ¬ surviving B π label) :
      ¬ ∃ a : ker π, orthogonal B (ker π) (x+a) := by
    rintro ⟨a, ha⟩
    exact h ⟨x+a, by rw [map_add, mem_ker.mp a.2, add_zero, hx], ha⟩
  by_cases hp : surviving B π p
  · rw [dite_eq_left hp]
    by_cases hq : surviving B π q
    · rw [dite_eq_left hq, e hp.choose hq.choose hp.choose_spec.1 hq.choose_spec.1,
        fiber_orthogonal B hs _ _ _ hp.choose_spec.2 hq.choose_spec.2,
        background_eq (LinearMap.BilinForm.restrict B (ker π)) (fun a b => hs a b)]
    · rw [dite_eq_right hq]
      by_cases hy : ∃ y, π y = q
      · obtain ⟨y, hy⟩ := hy
        rw [e hp.choose y hp.choose_spec.1 hy, fiber_swap B hs,
          fiber_cancel B hs _ _ _ (missing q y hy hq)]
      · let _ : IsEmpty {v // π v = q} := ⟨fun v => hy ⟨v.val, v.property⟩⟩
        simp
  · rw [dite_eq_right hp]
    by_cases hx : ∃ x, π x = p
    · obtain ⟨x, hx⟩ := hx
      by_cases hy : ∃ y, π y = q
      · obtain ⟨y, hy⟩ := hy
        rw [e x y hx hy, fiber_cancel B hs _ _ _ (missing p x hx hp)]
      · let _ : IsEmpty {v // π v = q} := ⟨fun v => hy ⟨v.val, v.property⟩⟩
        simp
    · let _ : IsEmpty {v // π v = p} := ⟨fun v => hx ⟨v.val, v.property⟩⟩
      simp

include hs in
/-- Eliminate all unmarked coordinates from the weighted two-replica flow sum.
The weight can take values in any ring, including a matrix ring.
Each surviving label is represented by an orthogonal lift. -/
theorem weighted_marked_elimination [Fintype V] {S : Type*} [Ring S]
    (weight : M → M → S) :
    (∑ x : V, ∑ y : V, (sign (phase B x y) : S) * weight (π x) (π y)) =
    (-2:S)^(Module.finrank Bit (ker π) +
      Module.finrank Bit (ker (LinearMap.BilinForm.restrict B (ker π)))) *
      ∑ p : {p // surviving B π p}, ∑ q : {q // surviving B π q},
        (sign (phase B (Exists.choose p.property) (Exists.choose q.property)) : S) * weight p q := by
  classical
  let π' := π.rangeRestrict
  let R := LinearMap.range π
  letI : Finite R := Finite.of_surjective π'
    (by simpa [π'] using LinearMap.surjective_rangeRestrict π)
  letI : Fintype R := Fintype.ofFinite R
  let P : R → Prop := fun p => surviving B π p.val
  let c : ℤ := (-2:ℤ)^(Module.finrank Bit (ker π) +
      Module.finrank Bit (ker (LinearMap.BilinForm.restrict B (ker π))))
  have collect (f : (a : R) → P a → S) :
      (∑ a, if h : P a then f a h else 0) =
        ∑ a : {a // P a}, f a a.property := by
    let g (a : R) := if h : P a then f a h else 0
    have yes (a : {a // P a}) : g a = f a a.2 := dite_eq_left a.2
    have no (a : {a // ¬P a}) : g a = 0 := dite_eq_right a.2
    simpa only [yes, no, Finset.sum_const_zero, add_zero] using
      (Fintype.sum_subtype_add_sum_subtype P g).symm
  let fiberEquiv (p : R) : {v // π v = p.val} ≃ {v // π' v = p} :=
    { toFun := fun v => ⟨v.val, by
          apply Subtype.ext
          exact v.property⟩
      invFun := fun v => ⟨v.val, by
          exact congrArg Subtype.val v.property⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  let val (p q : R) : S :=
    if hp : P p then
      if hq : P q then
        (c:S) * ((sign (phase B hp.choose hq.choose) : S) *
          weight p.val q.val)
      else 0
    else 0
  have block (p q : R) :
      (∑ a : {a // π' a = p}, ∑ b : {b // π' b = q},
        (sign (phase B a b) : S) * weight p.val q.val) = val p q := by
    rw [← Equiv.sum_comp (fiberEquiv p)]
    simp_rw [← Equiv.sum_comp (fiberEquiv q)]
    simp [fiberEquiv]
    simp_rw [← Finset.sum_mul, ← Int.cast_sum]
    rw [labeled_sum B hs π]
    unfold val
    split <;> (try split)
    · simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, c]
      rw [← mul_assoc]
      congr 1
      exact Int.cast_comm ..
    all_goals simp
  have rows (x : V) :
      (∑ y : V, (sign (phase B x y) : S) * weight (π x) (π y)) =
        ∑ q : R, ∑ y : {y // π' y = q},
          (sign (phase B x y) : S) * weight (π x) q.val := by
    rw [← Fintype.sum_fiberwise π']
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    have hy : π (y : V) = q.val := congrArg Subtype.val y.property
    rw [hy]
  let labelEquiv : {p // P p} ≃ {p // surviving B π p} :=
    { toFun := fun p => ⟨p.val.val, p.property⟩
      invFun := fun p =>
        ⟨⟨p.val, by
            obtain ⟨x, hx, _⟩ := p.property
            exact ⟨x, hx⟩⟩, by simpa [P] using p.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hchoose (p : {p // P p}) :
      Exists.choose (labelEquiv p).property = Exists.choose p.property := by
    exact congrArg Exists.choose (Subsingleton.elim _ _)
  have hlabel (p : {p // P p}) :
      (labelEquiv p).val = p.val.val := rfl
  have hinner (p : {p // P p}) :
      (∑ q : {q // surviving B π q},
        (sign (phase B (Exists.choose (labelEquiv p).property)
          (Exists.choose q.property)) : S) * weight (labelEquiv p) q) =
        ∑ q : {q // P q},
          (sign (phase B (Exists.choose p.property) (Exists.choose q.property)) : S) *
            weight p.val q.val := by
    let f : {q // surviving B π q} → S := fun q =>
      (sign (phase B (Exists.choose (labelEquiv p).property)
        (Exists.choose q.property)) : S) * weight (labelEquiv p) q
    simpa [f, hlabel, hchoose] using (Equiv.sum_comp labelEquiv f).symm
  rw [← Fintype.sum_fiberwise π']
  calc
    _ = ∑ p, ∑ x : {x // π' x = p}, ∑ q, ∑ y : {y // π' y = q},
        (sign (phase B x y) : S) * weight p.val q.val := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro x _
      rw [rows x]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      have hx : π (x : V) = p.val := congrArg Subtype.val x.property
      rw [hx]
    _ = ∑ p, ∑ q, val p q := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => block p q)
    _ = _ := by
      have hp (p : R) : (∑ q, val p q) = if h : P p then
          ∑ q : {q // P q}, (c:S) *
            ((sign (phase B h.choose (Exists.choose q.property)) : S) *
              weight p.val q.val)
          else 0 := by
        by_cases h : P p
        · simp only [val, dite_eq_left h]
          exact collect (fun q hq => (c:S) *
            ((sign (phase B h.choose hq.choose) : S) * weight p.val q.val))
        · simp [val, h]
      simp_rw [hp]
      rw [collect]
      rw [← Equiv.sum_comp labelEquiv]
      simp_rw [hinner]
      simp [c, Finset.mul_sum]

end D5.Combinatorics.MarkedBinaryFlows
