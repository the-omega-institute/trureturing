/- GID: D5/S3/Factorization/RomanivClear/Question24
   generality: G
   mirror-B: D5/B/S3/Factorization/RomanivClear/Question24
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Factorization/RomanivClear/Question24.claim; result=D5/S3/Factorization/RomanivClear/Question24.result; claim=D5/S3/Factorization/RomanivClear/Question24.claim
   digest: A countable 2-good domain separates the two stable range conditions. -/

module

public import D5.S3.Factorization.RomanivClear.Extensions
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable

/-! A countable commutative domain answering Romaniv's Question 2.4 negatively. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.Factorization.RomanivClear

open Polynomial

noncomputable section

/-- Every element is a sum of two units. -/
def TwoGood (R : Type*) [CommRing R] : Prop :=
  ∀ c : R, ∃ x y : R, c = x + y ∧ IsUnit x ∧ IsUnit y

/-- Bass stable range one, stated for comaximal pairs in a commutative ring. -/
def StableRangeOne (R : Type*) [CommRing R] : Prop :=
  ∀ c d : R, IsCoprime c d → ∃ t : R, IsUnit (c + d * t)

/-- The defining equation for a unit-regular element. -/
def UnitRegular {R : Type*} [CommRing R] (x : R) : Prop :=
  ∃ v : R, IsUnit v ∧ x = x * v * x

/-- Every element is a sum of a unit-regular element and a unit. -/
def Clear (R : Type*) [CommRing R] : Prop :=
  ∀ c : R, ∃ x y : R, c = x + y ∧ UnitRegular x ∧ IsUnit y

/-- Stable range one with the multiplier required to be unit-regular. -/
def UnitRegularStableRangeOne (R : Type*) [CommRing R] : Prop :=
  ∀ c d : R, IsCoprime c d → ∃ t : R, UnitRegular t ∧ IsUnit (c + d * t)

/-- The assertion asked about in Romaniv's Question 2.4. -/
def claim : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R],
    Clear R → StableRangeOne R → UnitRegularStableRangeOne R

private structure Stage where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [ufd : UniqueFactorizationMonoid R]
  [countable : Countable R]
  a : R
  b : R
  obstruction : Obstruction a b

attribute [local instance] Stage.ring Stage.domain Stage.ufd Stage.countable

private structure Step (S : Stage) where
  target : Stage
  hom : S.R →+* target.R
  injective : Function.Injective hom
  map_a : hom S.a = target.a
  map_b : hom S.b = target.b

private abbrev Task (R : Type*) [CommRing R] :=
  R ⊕ {p : R × R // IsCoprime p.1 p.2}

private def Task.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Task R → Task S
  | .inl c => .inl (f c)
  | .inr ⟨⟨c, d⟩, h⟩ => .inr ⟨⟨f c, f d⟩, h.map f⟩

private theorem Task.map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (q : Task R) :
    Task.map (g.comp f) q = Task.map g (Task.map f q) := by
  rcases q with c | ⟨⟨c, d⟩, h⟩ <;> rfl

private def Task.Solved {R : Type*} [CommRing R] : Task R → Prop
  | .inl c => ∃ x y, c = x + y ∧ IsUnit x ∧ IsUnit y
  | .inr ⟨⟨c, d⟩, _⟩ => ∃ t, IsUnit (c + d * t)

private theorem Task.Solved.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {q : Task R} (h : q.Solved) : (q.map f).Solved := by
  rcases q with c | ⟨⟨c, d⟩, _⟩
  · obtain ⟨x, y, e, hx, hy⟩ := h
    exact ⟨f x, f y, by rw [← map_add, ← e], hx.map f, hy.map f⟩
  · obtain ⟨t, ht⟩ := h
    exact ⟨f t, by simpa only [map_add, map_mul] using ht.map f⟩

private theorem polynomial_countable (R : Type*) [CommRing R] [Countable R] :
    Countable R[X] := by
  exact (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable

private def first : Stage where
  R := ℚ[X]
  countable := polynomial_countable ℚ
  a := X
  b := X ^ 2 + 1
  obstruction := polynomial_obstruction ℚ

private def awayStep (S : Stage) (P : S.R[X]) (hP : P ≠ 0)
    (h : Obstruction (intoAway P S.a) (intoAway P S.b)) : Step S where
  target := {
    R := Localization.Away P
    domain := Localization.Away.isDomain hP
    countable := by
      let _ := polynomial_countable S.R
      exact (IsLocalization.mk'_surjective (S := Localization.Away P)
        (Submonoid.powers P)).countable
    a := intoAway P S.a
    b := intoAway P S.b
    obstruction := h }
  hom := intoAway P
  injective := intoAway_injective hP
  map_a := rfl
  map_b := rfl

private theorem solvable (S : Stage) (q : Task S.R) :
    ∃ e : Step S, (q.map e.hom).Solved := by
  rcases q with c | ⟨⟨c, d⟩, hcd⟩
  · let P : S.R[X] := X * (X - C c)
    have hP : P.Monic := monic_X.mul (monic_X_sub_C c)
    refine ⟨awayStep S P hP.ne_zero (S.obstruction.monicAway hP), ?_⟩
    let f := algebraMap S.R[X] (Localization.Away P)
    change ∃ x y, f (C c) = x + y ∧ IsUnit x ∧ IsUnit y
    refine ⟨f X, -(f (X - C c)), ?_, ?_, ?_⟩
    · rw [← map_neg, ← map_add]
      congr 1
      ring
    · exact IsLocalization.Away.isUnit_of_dvd P (dvd_mul_right _ _)
    · exact (IsLocalization.Away.isUnit_of_dvd P (dvd_mul_left _ _)).neg
  · by_cases hd : d = 0
    · subst d
      refine ⟨⟨S, RingHom.id _, fun _ _ e => e, rfl, rfl⟩, (0 : S.R), ?_⟩
      simpa using isCoprime_zero_right.mp hcd
    · let P : S.R[X] := C d * X + C c
      have hP : Prime P := (irreducible_C_mul_X_add_C hd hcd.isRelPrime.symm).prime
      have hdeg : 0 < P.natDegree := by
        have hdegree : (C d * X + C c).natDegree = 1 := by compute_degree!
        exact hdegree ▸ Nat.zero_lt_one
      refine ⟨awayStep S P hP.ne_zero (S.obstruction.primeAway hP hdeg), ?_⟩
      let f := algebraMap S.R[X] (Localization.Away P)
      change ∃ t, IsUnit (f (C c) + f (C d) * t)
      refine ⟨f X, ?_⟩
      rw [← map_mul, ← map_add, add_comm]
      exact IsLocalization.Away.algebraMap_isUnit P

private def enumerate (S : Stage) : ℕ → Task S.R :=
  haveI : Nonempty (Task S.R) := ⟨.inl 0⟩
  (exists_surjective_nat (Task S.R)).choose

private theorem enumerate_surjective (S : Stage) : Function.Surjective (enumerate S) :=
  haveI : Nonempty (Task S.R) := ⟨.inl 0⟩
  (exists_surjective_nat (Task S.R)).choose_spec

/-- At stage n each row up to n stores the transported enumeration of its original tasks. -/
private structure State (n : ℕ) where
  stage : Stage
  row : ∀ i : ℕ, i ≤ n → ℕ → Task stage.R

private def State.nextStep {n : ℕ} (s : State n) : Step s.stage :=
  (solvable s.stage (s.row n.unpair.1 (Nat.unpair_left_le n) n.unpair.2)).choose

private def State.advance {n : ℕ} (s : State n) : State (n + 1) where
  stage := s.nextStep.target
  row i _ j := if hi : i ≤ n then (s.row i hi j).map s.nextStep.hom
    else enumerate s.nextStep.target j

private def state : (n : ℕ) → State n
  | 0 => ⟨first, fun _ _ => enumerate first⟩
  | n + 1 => (state n).advance

private abbrev stage (n : ℕ) : Stage := (state n).stage
private abbrev Carrier (n : ℕ) : Type := (stage n).R

private def nextMap (n : ℕ) : Carrier n →+* Carrier (n + 1) :=
  (state n).nextStep.hom

private def chainMap (i j : ℕ) (h : i ≤ j) : Carrier i →+* Carrier j :=
  Nat.leRecOn h (fun {n} g => (nextMap n).comp g) (RingHom.id _)

private theorem chainMap_succ {i n : ℕ} (h : i ≤ n) :
    chainMap i (n + 1) (h.trans (Nat.le_succ n)) = (nextMap n).comp (chainMap i n h) :=
  Nat.leRecOn_succ h _

private instance chainSystem : DirectedSystem Carrier (fun i j h => chainMap i j h) where
  map_self := by intro i x; simp [chainMap, Nat.leRecOn_self]
  map_map := by
    intro k j i hij hjk x
    induction hjk with
    | refl => simp [chainMap, Nat.leRecOn_self]
    | @step n hn ih =>
      rw [chainMap_succ hn, chainMap_succ (hij.trans hn), RingHom.comp_apply,
        RingHom.comp_apply, ih]

private theorem chainMap_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (chainMap i j h) := by
  induction h with
  | refl => simpa [chainMap, Nat.leRecOn_self] using Function.injective_id
  | @step k hk ih =>
    rw [chainMap_succ hk]
    exact (state k).nextStep.injective.comp ih

private theorem chainMap_marks {i j : ℕ} (h : i ≤ j) :
    chainMap i j h (stage i).a = (stage j).a ∧
      chainMap i j h (stage i).b = (stage j).b := by
  induction h with
  | refl => simp [chainMap, Nat.leRecOn_self]
  | @step k hk ih =>
    rw [chainMap_succ hk, RingHom.comp_apply, RingHom.comp_apply, ih.1, ih.2]
    exact ⟨(state k).nextStep.map_a, (state k).nextStep.map_b⟩

private theorem row_transport {i n : ℕ} (h : i ≤ n) (j : ℕ) :
    (state n).row i h j = (enumerate (stage i) j).map (chainMap i n h) := by
  induction h with
  | refl =>
    rw [chainMap, Nat.leRecOn_self]
    have hid (q : Task (Carrier i)) : q.map (RingHom.id _) = q := by
      rcases q with c | ⟨⟨c, d⟩, h⟩ <;> rfl
    rw [hid]
    cases i with
    | zero => rfl
    | succ i => exact dite_eq_right (Nat.not_succ_le_self i)
  | @step n hn ih =>
    change (if h' : i ≤ n then ((state n).row i h' j).map (nextMap n)
      else enumerate (stage (n + 1)) j) = _
    split
    · rw [ih, chainMap_succ hn, Task.map_comp]
    · contradiction

private abbrev Limit : Type := Ring.DirectLimit Carrier (fun i j h => chainMap i j h)

private def toLimit (n : ℕ) : Carrier n →+* Limit := Ring.DirectLimit.of _ _ n

private theorem toLimit_chain {i j : ℕ} (h : i ≤ j) (x : Carrier i) :
    toLimit j (chainMap i j h x) = toLimit i x :=
  Ring.DirectLimit.of_f h x

private theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit n) :=
  Ring.DirectLimit.of_injective chainMap chainMap_injective n

private theorem toLimit_surjective (x : Limit) : ∃ n y, toLimit n y = x :=
  Ring.DirectLimit.exists_of x

private theorem task_solved_in_limit (i : ℕ) (q : Task (Carrier i)) :
    (q.map (toLimit i)).Solved := by
  obtain ⟨j, rfl⟩ := enumerate_surjective (stage i) q
  let n := Nat.pair i j
  have hrow : (state n).row n.unpair.1 (Nat.unpair_left_le n) n.unpair.2 =
      (enumerate (stage i) j).map (chainMap i n (Nat.left_le_pair i j)) := by
    rw [row_transport]
    let transport (p : { p : ℕ × ℕ // p.1 ≤ n }) : Task (Carrier n) :=
      (enumerate (stage p.1.1) p.1.2).map (chainMap p.1.1 n p.2)
    exact congrArg transport
      (Subtype.ext (Nat.unpair_pair i j) :
        (⟨n.unpair, Nat.unpair_left_le n⟩ : { p : ℕ × ℕ // p.1 ≤ n }) =
          ⟨(i, j), Nat.left_le_pair i j⟩)
  have hsolved := (solvable (stage n) ((state n).row n.unpair.1
    (Nat.unpair_left_le n) n.unpair.2)).choose_spec
  change (((state n).row n.unpair.1 (Nat.unpair_left_le n) n.unpair.2).map (nextMap n)).Solved
    at hsolved
  rw [hrow] at hsolved
  have h := hsolved.map (toLimit (n + 1))
  rw [← Task.map_comp, ← Task.map_comp, RingHom.comp_assoc, ← chainMap_succ] at h
  have e : (toLimit (n + 1)).comp
      (chainMap i (n + 1) ((Nat.left_le_pair i j).trans (Nat.le_succ n))) = toLimit i := by
    ext x
    exact toLimit_chain _ x
  rwa [e] at h

/-- Move finitely many representatives to a single stage. -/
private theorem common_stage {ι : Type} [Finite ι] (x : ι → Limit) :
    ∃ (n : ℕ) (y : ι → Carrier n), ∀ j, toLimit n (y j) = x j := by
  let _ := Fintype.ofFinite ι
  choose index value h using fun j => toLimit_surjective (x j)
  let n := Finset.univ.sup index
  have le (j : ι) : index j ≤ n := Finset.le_sup (Finset.mem_univ j)
  exact ⟨n, fun j => chainMap (index j) n (le j) (value j),
    fun j => (toLimit_chain (le j) (value j)).trans (h j)⟩

private theorem limit_countable : Countable Limit :=
  Function.Surjective.countable (f := fun x : Σ n, Carrier n => toLimit x.1 x.2)
    (fun x => by obtain ⟨n, y, hy⟩ := toLimit_surjective x; exact ⟨⟨n, y⟩, hy⟩)

private theorem limit_domain : IsDomain Limit := by
  have : Nontrivial Limit := (toLimit_injective 0).nontrivial
  have : NoZeroDivisors Limit := by
    constructor
    intro x y hxy
    obtain ⟨n, v, hv⟩ := common_stage ![x, y]
    have hx : toLimit n (v 0) = x := hv 0
    have hy : toLimit n (v 1) = y := hv 1
    have hp : v 0 * v 1 = 0 := toLimit_injective n (by rw [map_mul, map_zero, hx, hy, hxy])
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (by rw [← hx, h, map_zero])
    · exact Or.inr (by rw [← hy, h, map_zero])
  exact NoZeroDivisors.to_isDomain Limit

private def leftMark : Limit := toLimit 0 (stage 0).a
private def rightMark : Limit := toLimit 0 (stage 0).b

private theorem limit_marks (i : ℕ) :
    toLimit i (stage i).a = leftMark ∧ toLimit i (stage i).b = rightMark := by
  obtain ⟨ha, hb⟩ := chainMap_marks (Nat.zero_le i)
  exact ⟨ha ▸ toLimit_chain (Nat.zero_le i) (stage 0).a,
    hb ▸ toLimit_chain (Nat.zero_le i) (stage 0).b⟩

private theorem mark_nonunit (z : ∀ i, Carrier i) (hz : ∀ i, ¬ IsUnit (z i))
    (hmap : ∀ i, toLimit i (z i) = toLimit 0 (z 0)) : ¬ IsUnit (toLimit 0 (z 0)) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨i, v, rfl⟩ := toLimit_surjective v
  apply hz i
  refine isUnit_iff_exists_inv.mpr ⟨v, toLimit_injective i ?_⟩
  rwa [map_mul, map_one, hmap]

private theorem limit_obstruction : Obstruction leftMark rightMark := by
  refine ⟨(stage 0).obstruction.coprime.map _, ?_, ?_, ?_⟩
  · exact mark_nonunit (fun i => (stage i).a) (fun i => (stage i).obstruction.left_nonunit)
      (fun i => (limit_marks i).1)
  · exact mark_nonunit (fun i => (stage i).b) (fun i => (stage i).obstruction.right_nonunit)
      (fun i => (limit_marks i).2)
  · intro u hu h
    obtain ⟨x, hx⟩ := hu.exists_right_inv
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨i, v, hv⟩ := common_stage ![u, x, y]
    obtain ⟨ha, hb⟩ := limit_marks i
    have hu' : toLimit i (v 0) = u := hv 0
    have hx' : toLimit i (v 1) = x := hv 1
    have hy' : toLimit i (v 2) = y := hv 2
    have hu₁ : IsUnit (v 0) := isUnit_iff_exists_inv.mpr
      ⟨v 1, toLimit_injective i (by rwa [map_mul, map_one, hu', hx'])⟩
    apply (stage i).obstruction.no_unitizer _ hu₁
    exact isUnit_iff_exists_inv.mpr
      ⟨v 2, toLimit_injective i (by rwa [map_mul, map_add, map_mul, map_one, ha, hb, hu', hy'])⟩

private theorem limit_twoGood : TwoGood Limit := by
  intro c
  obtain ⟨i, d, rfl⟩ := toLimit_surjective c
  exact task_solved_in_limit i (.inl d)

private theorem limit_stableRangeOne : StableRangeOne Limit := by
  rintro c d ⟨s, t, h⟩
  obtain ⟨i, v, hv⟩ := common_stage ![c, d, s, t]
  have hc : toLimit i (v 0) = c := hv 0
  have hd : toLimit i (v 1) = d := hv 1
  have hs : toLimit i (v 2) = s := hv 2
  have ht : toLimit i (v 3) = t := hv 3
  have hcd : IsCoprime (v 0) (v 1) := ⟨v 2, v 3,
    toLimit_injective i (by rwa [map_add, map_mul, map_mul, map_one, hc, hd, hs, ht])⟩
  rw [← hc, ← hd]
  exact task_solved_in_limit i (.inr ⟨⟨v 0, v 1⟩, hcd⟩)

/-- A domain witnessing the failure of Romaniv's implication, with the stronger 2-good property. -/
structure Counterexample where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [countable : Countable R]
  twoGood : TwoGood R
  stableRangeOne : StableRangeOne R
  a : R
  b : R
  obstruction : Obstruction a b

/-- The direct limit of the polynomial-localization chain. -/
@[no_expose] def counterexample : Counterexample where
  R := Limit
  domain := limit_domain
  countable := limit_countable
  twoGood := limit_twoGood
  stableRangeOne := limit_stableRangeOne
  a := leftMark
  b := rightMark
  obstruction := limit_obstruction

private theorem isUnit_of_unitRegular_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (h : UnitRegular a) (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨u, _, hu⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨u, ?_⟩
  apply mul_right_cancel₀ ha
  rw [one_mul, ← hu]

/-- Romaniv's Question 2.4 has a negative answer. -/
theorem result : ¬ claim := by
  intro h
  let C := counterexample
  let _ := C.ring
  let _ := C.domain
  have hclear : Clear C.R := by
    intro c
    obtain ⟨x, y, hxy, ⟨u, rfl⟩, hy⟩ := C.twoGood c
    exact ⟨↑u, y, hxy, ⟨↑(u⁻¹), u⁻¹.isUnit, by simp⟩, hy⟩
  obtain ⟨t, ht, hunit⟩ := h C.R hclear C.stableRangeOne C.a C.b C.obstruction.coprime
  by_cases hz : t = 0
  · exact C.obstruction.left_nonunit (by simpa [hz] using hunit)
  · exact C.obstruction.no_unitizer t (isUnit_of_unitRegular_of_ne_zero ht hz) hunit

end
end D5.S3.Factorization.RomanivClear
