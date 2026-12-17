/- GID: D5/S0/Certificates/WilliamsTorusQuestionSixRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/WilliamsTorusQuestionSixRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull, mathlib/module/Mathlib.Algebra.MonoidAlgebra.Basic, mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.claim; result=D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.result; claim=D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.claim
   digest: The dimension-four torus probability region contains a balanced two-step pair outside the symmetric convex hull in Williams Question 6. -/

/- proof_shape: content
   escape_witness: The balanced coloring on side 60 realizes the preregistered pair
   in #44788 and its pullbacks realize it on unbounded even sides. The affine
   separator consumes the exclusion of independent exact 3-covers of the grid.
   admission_basis: escape-witness -/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S0.Certificates.WilliamsTorusQuestionSixRefutation

/-- Coordinate changes by one, with every other coordinate fixed. -/
private def gridAdjacent {m : ℕ} (x y : Fin m → ℤ) : Prop :=
  ∃ i : Fin m, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j ≠ i, y j = x j

private def independentExactCover (m r : ℕ) (C : Set (Fin m → ℤ)) : Prop :=
  (∀ ⦃x y : Fin m → ℤ⦄, x ∈ C → y ∈ C → ¬ gridAdjacent x y) ∧
  (∀ x ∉ C, Nat.card {y : Fin m → ℤ // gridAdjacent x y ∧ y ∈ C} = r)

namespace Finite

private abbrev Torus (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n
private abbrev Class := ZMod 60 × ZMod 4

private def mod60 {n : ℕ} (h : 60 ∣ n) : ZMod n →+* ZMod 60 := ZMod.castHom h _
private def mod4 : ZMod 60 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 60) _
private def residue {n : ℕ} (h : 60 ∣ n) : ZMod n →+* ZMod 4 := mod4.comp (mod60 h)

private def classOf {n : ℕ} (h : 60 ∣ n) : Torus n →+ Class where
  toFun v := (mod60 h v.1,
    residue h v.1 + residue h v.2.1 + residue h v.2.2.1 + 2 * residue h v.2.2.2)
  map_zero' := by simp
  map_add' v w := by
    apply Prod.ext
    · exact map_add (mod60 h) v.1 w.1
    · simp only [Prod.snd_add, Prod.fst_add, map_add, mul_add]
      abel

private def redClass (c : Class) : Bool := decide (40 ≤ c.1.val ∨ c.2 = 0)
private def red {n : ℕ} (h : 60 ∣ n) (v : Torus n) : Bool := redClass (classOf h v)

private theorem class_surjective {n : ℕ} (h : 60 ∣ n) : Function.Surjective (classOf h) := by
  intro c
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective h c.1
  obtain ⟨b, hb⟩ := (ZMod.castHom_surjective (by decide : 4 ∣ 60)).comp
    (ZMod.castHom_surjective h) (c.2 - residue h a)
  refine ⟨(a, b, 0, 0), Prod.ext ha ?_⟩
  change residue h a + residue h b + residue h 0 + 2 * residue h 0 = c.2
  change residue h b = _ at hb
  rw [hb, map_zero, add_zero, mul_zero, add_zero, add_sub_cancel]

-- The eight oriented coordinate moves, in reverse pairs.
private def step (n : ℕ) : Fin 8 → Torus n :=
  ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
    (0,0,0,-1), (0,0,-1,0), (0,-1,0,0), (-1,0,0,0)]

private def classStep : Fin 8 → Class :=
  ![(1,1), (0,1), (0,1), (0,2), (0,2), (0,-1), (0,-1), (-1,-1)]

private def reverseIndex (i : Fin 8) : Fin 8 := 7 - i

private theorem reverseIndex_involutive : Function.Involutive reverseIndex := by
  intro i
  fin_cases i <;> rfl

private def reverse : Fin 8 ≃ Fin 8 := reverseIndex_involutive.toPerm reverseIndex

private theorem step_reverse (n : ℕ) (i : Fin 8) : step n (reverse i) = -step n i := by
  fin_cases i <;> simp [step, reverse, reverseIndex, Function.Involutive.toPerm]

private theorem class_step {n : ℕ} (h : 60 ∣ n) (i : Fin 8) :
    classOf h (step n i) = classStep i := by
  fin_cases i <;> simp [step, classStep, classOf]
  decide +kernel

private def indicator (b color : Bool) : ℕ := if color = b then 1 else 0

private def degree {V : Type*} [Add V] (moves : Fin 8 → V) (color : V → Bool)
    (b : Bool) (v : V) : ℕ :=
  ∑ i, indicator b (color (v + moves i))

private def population {V : Type*} [Fintype V] (color : V → Bool) (b : Bool) : ℕ :=
  ∑ v, indicator b (color v)

private def walkCount {V D : Type*} [Fintype V] [Fintype D] [Add V] (moves : D → V)
    (color : V → Bool) (b : Bool) : ℕ :=
  ∑ v, ∑ i, ∑ j, indicator b (color v) * indicator b (color (v + moves i)) *
    indicator b (color (v + moves i + moves j))

private theorem walkCount_sq {V : Type*} [Fintype V] [AddGroup V] (moves : Fin 8 → V)
    (hm : ∀ i, moves (reverse i) = -moves i) (color : V → Bool) (b : Bool) :
    walkCount moves color b = ∑ v, indicator b (color v) * degree moves color b v ^ 2 := by
  let mark := fun v => indicator b (color v)
  unfold walkCount
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ v, ∑ j, mark v * mark (v + moves i) * mark (v + moves i + moves j)) =
        ∑ i, ∑ v, ∑ j, mark (v + moves (reverse i)) * mark v * mark (v + moves j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv (Equiv.addRight (moves i))
      intro v
      change (∑ j, mark v * mark (v + moves i) * mark (v + moves i + moves j)) =
        ∑ j, mark (v + moves i + moves (reverse i)) * mark (v + moves i) *
          mark (v + moves i + moves j)
      simp only [hm, add_neg_cancel_right]
    _ = ∑ v, ∑ i, ∑ j, mark (v + moves (reverse i)) * mark v * mark (v + moves j) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      unfold degree
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change (∑ i, mark (v + moves (reverse i))) * mark v * (∑ j, mark (v + moves j)) =
        mark v * (∑ i, mark (v + moves i)) ^ 2
      rw [reverse.sum_comp (fun i => mark (v + moves i)), pow_two]
      ac_rfl

private def classEnergy (b : Bool) : ℕ :=
  ∑ c, indicator b (redClass c) * degree classStep redClass b c ^ 2

set_option maxRecDepth 10000 in
private theorem class_counts :
    population redClass true = 120 ∧ population redClass false = 120 ∧
    classEnergy true = 5032 ∧ classEnergy false = 3400 := by
  decide +kernel

private theorem degree_of_class {n : ℕ} (h : 60 ∣ n) (b : Bool) (v : Torus n) :
    degree (step n) (red h) b v = degree classStep redClass b (classOf h v) := by
  simp only [degree, red, map_add, class_step]

private def fiberSize {n : ℕ} [NeZero n] (h : 60 ∣ n) : ℕ :=
  (Finset.univ.filter fun v : Torus n => classOf h v = 0).card

private theorem fiber_pos {n : ℕ} [NeZero n] (h : 60 ∣ n) : 0 < fiberSize h := by
  apply Finset.card_pos.mpr
  exact ⟨0, by simp⟩

private theorem sum_over_classes {n : ℕ} [NeZero n] (h : 60 ∣ n) (f : Class → ℕ) :
    (∑ v : Torus n, f (classOf h v)) = fiberSize h * ∑ c, f c := by
  calc
    _ = ∑ c : Class, ∑ v ∈ Finset.univ.filter (fun v : Torus n => classOf h v = c), f c :=
      (Finset.sum_fiberwise' Finset.univ (classOf h) f).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact congrArg (fun k : ℕ => k * f c)
        (AddMonoidHom.card_fiber_eq_of_mem_range (classOf h)
          (class_surjective h c) (class_surjective h 0))

private theorem torus_counts {n : ℕ} [NeZero n] (h : 60 ∣ n) :
    population (red h) true = fiberSize h * 120 ∧
    population (red h) false = fiberSize h * 120 ∧
    walkCount (step n) (red h) true = fiberSize h * 5032 ∧
    walkCount (step n) (red h) false = fiberSize h * 3400 := by
  obtain ⟨hr, hb, wr, wb⟩ := class_counts
  have hp (b : Bool) : population (red h) b = fiberSize h * population redClass b :=
    sum_over_classes h (fun c => indicator b (redClass c))
  have hw (b : Bool) : walkCount (step n) (red h) b = fiberSize h * classEnergy b := by
    rw [walkCount_sq _ (step_reverse n)]
    simp only [degree_of_class]
    exact sum_over_classes h (fun c => indicator b (redClass c) * degree classStep redClass b c ^ 2)
  exact ⟨(hp true).trans (by rw [hr]), (hp false).trans (by rw [hb]),
    (hw true).trans (by rw [wr]), (hw false).trans (by rw [wb])⟩

private def probability {n : ℕ} [NeZero n] (h : 60 ∣ n) (b : Bool) : ℚ :=
  (walkCount (step n) (red h) b : ℚ) / (64 * (population (red h) b : ℚ))

private theorem torus_point {n : ℕ} [NeZero n] (h : 60 ∣ n) :
    population (red h) true = population (red h) false ∧
    probability h true = 629 / 960 ∧ probability h false = 85 / 192 := by
  obtain ⟨hr, hb, wr, wb⟩ := torus_counts h
  have nz : (fiberSize h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (fiber_pos h))
  refine ⟨hr.trans hb.symm, ?_, ?_⟩
  · unfold probability
    rw [hr, wr]
    push_cast
    field_simp [nz]
    ring
  · unfold probability
    rw [hb, wb]
    push_cast
    field_simp [nz]
    ring

private noncomputable def realProbability {n : ℕ} [NeZero n] (color : Torus n → Bool)
    (b : Bool) : ℝ :=
  (walkCount (step n) color b : ℝ) / (64 * (population color b : ℝ))

private theorem realProbability_eq {n : ℕ} [NeZero n] (h : 60 ∣ n) (b : Bool) :
    realProbability (red h) b = (probability h b : ℝ) := by
  unfold realProbability probability
  push_cast
  rfl

private noncomputable def affine (p : ℝ × ℝ) : ℝ := p.2 - (5 / 4) * p.1 + 3 / 8
private noncomputable def t (r : ℕ) : ℝ := 1 - (r : ℝ) / 8

private theorem generator_value (r : ℕ) :
    affine (t r, (t r)^2) = ((r : ℝ) - 2) * ((r : ℝ) - 4) / 64 := by
  unfold affine t
  ring

private theorem generator_nonneg (r : ℕ) (h : r ≠ 3) : 0 ≤ affine (t r, (t r)^2) := by
  rw [generator_value]
  apply div_nonneg _ (by norm_num)
  rcases (show r ≤ 2 ∨ 4 ≤ r by omega) with hr | hr
  · have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
    exact mul_nonneg (by linarith) (by linarith)

private theorem reflected_generator (r : ℕ) (h : r ≤ 8) :
    (1 / 8 : ℝ) ≤ affine ((t r)^2, t r) := by
  have h0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have h8 : (r : ℝ) ≤ 8 := by exact_mod_cast h
  have ht0 : 0 ≤ t r := by unfold t; linarith
  have ht1 : t r ≤ 1 := by unfold t; linarith
  have ht2 := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  unfold affine
  dsimp
  nlinarith

private def Generators (allowed : ℕ → Prop) : Set (ℝ × ℝ) :=
  {p | ∃ r : ℕ, allowed r ∧
    (p = (t r, (t r)^2) ∨ p = ((t r)^2, t r))}

private theorem hull_nonneg {allowed : ℕ → Prop} (h : ∀ r, allowed r → r ≤ 8 ∧ r ≠ 3) :
    convexHull ℝ (Generators allowed) ⊆ {p | 0 ≤ affine p} := by
  apply convexHull_min
  · rintro p ⟨r, hr, rfl | rfl⟩
    · exact generator_nonneg r (h r hr).2
    · exact le_trans (by norm_num) (reflected_generator r (h r hr).1)
  · intro x hx y hy a b ha hb hab
    change 0 ≤ affine x at hx
    change 0 ≤ affine y at hy
    change 0 ≤ affine (a • x + b • y)
    have hl : affine (a • x + b • y) = a * affine x + b * affine y := by
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      change (a * x₂ + b * y₂) - 5 / 4 * (a * x₁ + b * y₁) + 3 / 8 =
        a * (x₂ - 5 / 4 * x₁ + 3 / 8) + b * (y₂ - 5 / 4 * y₁ + 3 / 8)
      linear_combination (-3 / 8) * hab
    rw [hl]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem separation_value : affine (629 / 960, 85 / 192) = -1 / 768 := by
  norm_num [affine]

private theorem point_outside_hull {allowed : ℕ → Prop} (h : ∀ r, allowed r → r ≤ 8 ∧ r ≠ 3) :
    ((629 / 960, 85 / 192) : ℝ × ℝ) ∉ convexHull ℝ (Generators allowed) := by
  intro hm
  have hp : 0 ≤ affine (629 / 960, 85 / 192) := hull_nonneg h hm
  rw [separation_value] at hp
  norm_num at hp

end Finite

namespace Exclusion

open AddMonoidAlgebra

noncomputable section

private abbrev Lattice := Fin 4 → ℤ

private def axis (i : Fin 4) : Lattice := Pi.single i 1

private def weighted {G R : Type*} [AddCommGroup G] [Semiring R]
    (e : Fin 4 → G) (s : ℤ) (f : G → R) (x : G) : R :=
  3 * f x + ∑ i, (f (x + s • e i) + f (x + (-s) • e i))

section Modular
variable {G R : Type*} [AddCommGroup G] [CommRing R]

private def translation : Multiplicative G →* Module.End R (G → R) where
  toFun v :=
    { toFun := fun f x => f (x + v.toAdd)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f x
    change f (x + 0) = f x
    rw [add_zero]
  map_mul' a b := by
    ext f x
    change f (x + (a.toAdd + b.toAdd)) = f (x + a.toAdd + b.toAdd)
    rw [add_assoc]

private def action : AddMonoidAlgebra R G →ₐ[R] Module.End R (G → R) :=
  AddMonoidAlgebra.lift R _ G translation

private def shiftSum (e : Fin 4 → G) (s : ℤ) : AddMonoidAlgebra R G :=
  (1 + 1 + 1) + ∑ i, (of' R G (s • e i) + of' R G ((-s) • e i))

private theorem action_shiftSum (e : Fin 4 → G) (s : ℤ) (f : G → R) (x : G) :
    action (shiftSum e s) f x = weighted e s f x := by
  unfold action shiftSum weighted
  simp only [map_add, map_one, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
    Pi.add_apply, Finset.sum_apply, Module.End.one_apply, lift_of', translation]
  change f x + f x + f x + ∑ i, (f (x + s • e i) + f (x + (-s) • e i)) =
    3 * f x + ∑ i, (f (x + s • e i) + f (x + (-s) • e i))
  ring

private theorem shiftSum_pow (p : ℕ) [Fact p.Prime] (e : Fin 4 → G) (s : ℤ) :
    (shiftSum (R := ZMod p) e s) ^ p = shiftSum e ((p : ℤ) * s) := by
  let : CharP (AddMonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_ringHom (f := singleZeroRingHom) (fun a b h => by
      simpa using congrArg (fun v : AddMonoidAlgebra (ZMod p) G => v.coeff 0) h) p
  unfold shiftSum
  rw [add_pow_char, sum_pow_char]
  simp only [add_pow_char, one_pow, of'_apply, single_pow, ← natCast_zsmul,
    smul_smul, mul_neg]

private theorem modular (p : ℕ) [Fact p.Prime] (e : Fin 4 → G) (s : ℤ)
    (f : G → ℕ) (h : ∀ x, weighted e s f x = 3) (x : G) :
    ((weighted e ((p : ℤ) * s) f x : ℕ) : ZMod p) = 3 * 11 ^ (p - 1) := by
  let g : G → ZMod p := fun x => f x
  have cast_weighted (t : ℤ) (y : G) :
      ((weighted e t f y : ℕ) : ZMod p) = weighted e t g y := by
    simp only [weighted, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, g]
  let L : Module.End (ZMod p) (G → ZMod p) := action (shiftSum e s)
  have applyL (v : G → ZMod p) (y : G) : L v y = weighted e s v y :=
    action_shiftSum e s v y
  have power_apply (n : ℕ) : (L ^ (n + 1)) g = fun _ => 3 * 11 ^ n := by
    induction n with
    | zero =>
      funext y
      rw [zero_add, pow_one, applyL, ← cast_weighted, h]
      simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      funext y
      rw [applyL]
      simp only [weighted, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, pow_succ]
      ring
  have ppos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp : p - 1 + 1 = p := by omega
  rw [cast_weighted, ← action_shiftSum, ← shiftSum_pow p, map_pow]
  change (L ^ p) g x = _
  have heq : L ^ p = L ^ (p - 1 + 1) := congrArg (fun n : ℕ => L ^ n) hp.symm
  rw [heq, power_apply]

end Modular

section Range
variable {G : Type*} [AddCommGroup G]
variable (e : Fin 4 → G) (f : G → ℕ)

private theorem weighted_le (h01 : ∀ x, f x ≤ 1) (s : ℤ) (x : G) :
    weighted e s f x ≤ 11 := by
  have hsum : (∑ j : Fin 4, (f (x + s • e j) + f (x + (-s) • e j))) ≤ 8 := by
    calc
      _ ≤ ∑ _j : Fin 4, (2 : ℕ) := Finset.sum_le_sum fun j _ =>
        Nat.add_le_add (h01 _) (h01 _)
      _ = 8 := by simp
  unfold weighted
  have := h01 x
  omega

private theorem weighted_extreme (h01 : ∀ x, f x ≤ 1) (s : ℤ) (x : G) (i : Fin 4)
    (h : weighted e s f x = 0 ∨ weighted e s f x = 11) :
    f (x + s • e i) = f x := by
  let a (j : Fin 4) := f (x + s • e j) + f (x + (-s) • e j)
  have split : (∑ j ∈ Finset.univ.erase i, a j) + a i = ∑ j, a j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have rest : (∑ j ∈ Finset.univ.erase i, a j) ≤ 6 := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 : ℕ) := Finset.sum_le_sum fun j _ =>
        Nat.add_le_add (h01 _) (h01 _)
      _ = 6 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  change 3 * f x + ∑ j, a j = 0 ∨ 3 * f x + ∑ j, a j = 11 at h
  have hf := h01 x
  have hp := h01 (x + s • e i)
  have hm := h01 (x + (-s) • e i)
  dsimp only [a] at split rest
  rcases h with h | h <;> dsimp only [a] at h <;> omega

private theorem period11 (h01 : ∀ x, f x ≤ 1) (h : ∀ x, weighted e 1 f x = 3)
    (i : Fin 4) : Function.Periodic f ((11 : ℤ) • e i) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro x
  have ha := modular 11 e 1 f h x
  change ((weighted e 11 f x : ℕ) : ZMod 11) = (3 * 11 ^ (11 - 1) : ZMod 11) at ha
  rw [show (3 * 11 ^ (11 - 1) : ZMod 11) = 0 by decide] at ha
  have hm : weighted e 11 f x % 11 = 0 :=
    (ZMod.natCast_eq_natCast_iff' _ 0 11).mp ha
  have hb := weighted_le e f h01 11 x
  exact weighted_extreme e f h01 11 x i (by omega)

private theorem scale13 (h01 : ∀ x, f x ≤ 1) (s : ℤ)
    (h : ∀ x, weighted e s f x = 3) (x : G) :
    weighted e (13 * s) f x = 3 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ha := modular 13 e s f h x
  change ((weighted e (13 * s) f x : ℕ) : ZMod 13) = (3 * 11 ^ (13 - 1) : ZMod 13) at ha
  rw [show (3 * 11 ^ (13 - 1) : ZMod 13) = 3 by decide] at ha
  have hm : weighted e (13 * s) f x % 13 = 3 :=
    (ZMod.natCast_eq_natCast_iff' _ 3 13).mp ha
  have hb := weighted_le e f h01 (13 * s) x
  omega

end Range

private abbrev Torus := Fin 4 → ZMod 11

private def torusAxis (i : Fin 4) : Torus := Pi.single i 1

private def reduce : Lattice →+ Torus where
  toFun x i := x i
  map_zero' := by ext i; exact Int.cast_zero
  map_add' x y := by ext i; exact Int.cast_add (x i) (y i)

private def representative (u : Torus) : Lattice := fun i => ZMod.cast (u i)

private theorem reduce_representative (u : Torus) : reduce (representative u) = u := by
  funext i
  exact ZMod.intCast_rightInverse (u i)

private theorem reduce_axis (i : Fin 4) : reduce (axis i) = torusAxis i := by
  funext j
  by_cases h : j = i
  · subst j
    change ((axis i i : ℤ) : ZMod 11) = torusAxis i i
    simp [axis, torusAxis]
  · change ((axis i j : ℤ) : ZMod 11) = torusAxis i j
    simp [axis, torusAxis, Pi.single_eq_of_ne h]

private theorem eq_of_reduce_eq (f : Lattice → ℕ)
    (h : ∀ i, Function.Periodic f ((11 : ℤ) • axis i))
    {x y : Lattice} (heq : reduce x = reduce y) : f x = f y := by
  have hdvd (i : Fin 4) : (11 : ℤ) ∣ (y i - x i) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) 11).mp (congrFun heq i)
  choose k hk using hdvd
  have period (s : Finset (Fin 4)) :
      Function.Periodic f (∑ i ∈ s, k i • ((11 : ℤ) • axis i)) := by
    induction s using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert i s his ih =>
      rw [Finset.sum_insert his]
      exact ((h i).zsmul (k i)).add_period ih
  have hsum : (∑ j : Fin 4, k j • ((11 : ℤ) • axis j)) = y - x := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · change k i • ((11 : ℤ) • axis i i) = y i - x i
      simp [axis, hk i, mul_comm]
    · intro j _ hji
      change k j • ((11 : ℤ) • axis j i) = 0
      simp [axis, Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  have hperiod := period Finset.univ x
  rw [hsum, add_comm x, sub_add_cancel] at hperiod
  exact hperiod.symm

private theorem torus_solution (f : Lattice → ℕ) (h01 : ∀ x, f x ≤ 1)
    (h : ∀ x, weighted axis 1 f x = 3) :
    ∃ g : Torus → ℕ, (∀ x, g x ≤ 1) ∧ ∀ x, weighted torusAxis 1 g x = 3 := by
  let g (u : Torus) := f (representative u)
  have hg (x : Lattice) : g (reduce x) = f x :=
    eq_of_reduce_eq f (period11 axis f h01 h) (reduce_representative (reduce x))
  refine ⟨g, fun u => h01 (representative u), ?_⟩
  intro u
  let x := representative u
  have hu : reduce x = u := reduce_representative u
  have hshift (i : Fin 4) (s : ℤ) :
      u + s • torusAxis i = reduce (x + s • axis i) := by
    rw [map_add, map_zsmul, reduce_axis, hu]
  simpa only [weighted, ← hg x, hu, ← hg (x + (1 : ℤ) • axis _),
    ← hg (x + (-(1 : ℤ)) • axis _), ← hshift] using h x

private theorem torus_shift_eq {s t : ℤ} (h : (s : ZMod 11) = (t : ZMod 11)) (i : Fin 4) :
    s • torusAxis i = t • torusAxis i := by
  funext j
  change s • torusAxis i j = t • torusAxis i j
  rw [zsmul_eq_mul, zsmul_eq_mul, h]

private theorem torus_weighted_eq (f : Torus → ℕ) {s t : ℤ}
    (h : (s : ZMod 11) = (t : ZMod 11)) (x : Torus) :
    weighted torusAxis s f x = weighted torusAxis t f x := by
  have hn : ((-s : ℤ) : ZMod 11) = ((-t : ℤ) : ZMod 11) := by
    rw [Int.cast_neg, Int.cast_neg, h]
  simp only [weighted, torus_shift_eq h, torus_shift_eq hn]


private def scale : Fin 5 → ℤ := ![1, 2, 4, 8, 5]

private def signedScale (k : Fin 5 × Bool) : ℤ :=
  if k.2 then scale k.1 else -scale k.1

private def residue (k : Fin 5 × Bool) : ZMod 11 := signedScale k

private theorem residue_injective : Function.Injective residue := by
  change ∀ a b : Fin 5 × Bool, residue a = residue b → a = b
  decide

private theorem residue_covers : ∀ d : ZMod 11, d ≠ 0 → ∃ a, residue a = d := by
  decide

private theorem all_scales (f : Torus → ℕ) (h01 : ∀ x, f x ≤ 1)
    (h : ∀ x, weighted torusAxis 1 f x = 3) (k : Fin 5) :
    ∀ x, weighted torusAxis (scale k) f x = 3 := by
  have next (s t : ℤ) (hst : ((13 * s : ℤ) : ZMod 11) = (t : ZMod 11))
      (hs : ∀ x, weighted torusAxis s f x = 3) (x : Torus) :
      weighted torusAxis t f x = 3 :=
    (torus_weighted_eq f hst x).symm.trans (scale13 torusAxis f h01 s hs x)
  have h2 := next 1 2 (by decide) h
  have h4 := next 2 4 (by decide) h2
  have h8 := next 4 8 (by decide) h4
  have h5 := next 8 5 (by decide) h8
  fin_cases k
  · exact h
  · exact h2
  · exact h4
  · exact h8
  · exact h5

private theorem no_torus_solution (f : Torus → ℕ) (h01 : ∀ x, f x ≤ 1)
    (h : ∀ x, weighted torusAxis 1 f x = 3) : False := by
  let term (x : Torus) (i : Fin 4) (a : Fin 5 × Bool) :=
    f (x + signedScale a • torusAxis i)
  have cover_step (x : Torus) (hx : f x = 1) (i : Fin 4) (a : Fin 5 × Bool) :
      term x i a = 0 := by
    obtain ⟨k, b⟩ := a
    have heq := all_scales f h01 h k x
    simp only [weighted, hx, Nat.mul_one] at heq
    have hle := Finset.single_le_sum
      (f := fun j : Fin 4 => f (x + scale k • torusAxis j) + f (x + (-scale k) • torusAxis j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    cases b <;> simp only [term, signedScale, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have at_most_one (x : Torus) (i : Fin 4) : (∑ a, term x i a) ≤ 1 := by
    apply Finset.sum_le_one_iff.mpr
    intro a b _ _ ha hb
    have ha1 : term x i a = 1 := by
      have := h01 (x + signedScale a • torusAxis i)
      change f (x + signedScale a • torusAxis i) ≠ 0 at ha
      change f (x + signedScale a • torusAxis i) = 1
      omega
    refine ⟨?_, ha1⟩
    by_contra hab
    have hd : residue b - residue a ≠ 0 := by
      intro hz
      exact hab (residue_injective (sub_eq_zero.mp hz).symm)
    obtain ⟨c, hc⟩ := residue_covers _ hd
    have hr : ((signedScale a + signedScale c : ℤ) : ZMod 11) = residue b := by
      rw [Int.cast_add]
      change residue a + residue c = residue b
      rw [hc, add_comm (residue a), sub_add_cancel]
    have hv : (x + signedScale a • torusAxis i) + signedScale c • torusAxis i =
        x + signedScale b • torusAxis i := by
      rw [add_assoc, ← add_zsmul, torus_shift_eq hr]
    have he := cover_step (x + signedScale a • torusAxis i) ha1 i c
    change f ((x + signedScale a • torusAxis i) + signedScale c • torusAxis i) = 0 at he
    rw [hv] at he
    exact hb he
  obtain ⟨x, hx⟩ : ∃ x, f x = 0 := by
    by_contra! hn
    have ho (x : Torus) : f x = 1 := by have := h01 x; have := hn x; omega
    have he := h (0 : Torus)
    simp [weighted, ho] at he
  have count_scale (k : Fin 5) :
      (∑ i : Fin 4, (term x i (k, true) + term x i (k, false))) = 3 := by
    simpa [weighted, hx, term, signedScale] using all_scales f h01 h k x
  have count_total : (∑ i : Fin 4, ∑ a, term x i a) = 15 := by
    calc
      _ = ∑ i : Fin 4, ∑ k : Fin 5, (term x i (k, true) + term x i (k, false)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      _ = ∑ k : Fin 5, ∑ i : Fin 4, (term x i (k, true) + term x i (k, false)) :=
        Finset.sum_comm
      _ = 15 := by simp [count_scale]
  have bound : (∑ i : Fin 4, ∑ a, term x i a) ≤ 4 := calc
    _ ≤ ∑ _i : Fin 4, (1 : ℕ) := Finset.sum_le_sum fun i _ => at_most_one x i
    _ = 4 := by simp
  omega

private theorem no_indicator (f : Lattice → ℕ) (h01 : ∀ x, f x ≤ 1)
    (h : ∀ x, weighted axis 1 f x = 3) : False := by
  obtain ⟨g, hbit, hbase⟩ := torus_solution f h01 h
  exact no_torus_solution g hbit hbase


private def direction (b : Bool) : ℤ := if b then 1 else -1

private def neighbor (x : Lattice) (k : Fin 4 × Bool) : Lattice :=
  x + direction k.2 • axis k.1

private theorem neighbor_coord (x : Lattice) (i j : Fin 4) (b : Bool) :
    neighbor x (i, b) j = x j + (if j = i then direction b else 0) := by
  change x j + direction b • axis i j = _
  by_cases h : j = i
  · subst j
    simp [axis]
  · simp [h, axis]

private theorem neighbor_injective (x : Lattice) : Function.Injective (neighbor x) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have hi := congrFun he i
  rw [neighbor_coord, neighbor_coord, ite_eq_left rfl] at hi
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at hi
    cases b <;> cases c <;> simp_all [direction]
  · rw [ite_eq_right hij, add_zero] at hi
    cases b <;> simp [direction] at hi

private theorem adjacent_iff_neighbor (x y : Lattice) :
    gridAdjacent x y ↔ ∃ k, neighbor x k = y := by
  constructor
  · rintro ⟨i, hi, hrest⟩
    obtain ⟨b, hb⟩ : ∃ b, y i = x i + direction b := by
      rcases hi with hp | hm
      · exact ⟨true, hp⟩
      · exact ⟨false, by simpa [direction, sub_eq_add_neg] using hm⟩
    refine ⟨(i, b), ?_⟩
    funext j
    rw [neighbor_coord]
    by_cases hji : j = i
    · subst j
      simpa using hb.symm
    · rw [ite_eq_right hji, add_zero, hrest j hji]
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · rw [neighbor_coord, ite_eq_left rfl]
      cases b <;> simp [direction, sub_eq_add_neg]
    · intro j hji
      rw [neighbor_coord, ite_eq_right hji, add_zero]

private def indicator (C : Set Lattice) (x : Lattice) : ℕ := by
  classical
  exact if x ∈ C then 1 else 0

private theorem neighbor_count (C : Set Lattice) (x : Lattice) :
    (∑ k : Fin 4 × Bool, indicator C (neighbor x k)) =
      Nat.card {y : Lattice // gridAdjacent x y ∧ y ∈ C} := by
  classical
  let encode (k : {k : Fin 4 × Bool // neighbor x k ∈ C}) :
      {y : Lattice // gridAdjacent x y ∧ y ∈ C} :=
    ⟨neighbor x k, (adjacent_iff_neighbor _ _).mpr ⟨k, rfl⟩, k.property⟩
  have bij : Function.Bijective encode := by
    constructor
    · intro a b h
      exact Subtype.ext (neighbor_injective x (congrArg Subtype.val h))
    · rintro ⟨y, hadj, hy⟩
      obtain ⟨k, rfl⟩ := (adjacent_iff_neighbor _ _).mp hadj
      exact ⟨⟨k, hy⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective encode bij), Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [indicator, Finset.sum_boole, Nat.cast_id]

private theorem step_sum (C : Set Lattice) (x : Lattice) :
    weighted axis 1 (indicator C) x =
      3 * indicator C x + ∑ k : Fin 4 × Bool, indicator C (neighbor x k) := by
  simp only [weighted, Fintype.sum_prod_type, Fintype.sum_bool, neighbor, direction, ite_true,
    Bool.false_eq_true, ite_false]

private theorem cover_indicator (C : Set Lattice) (h : independentExactCover 4 3 C) :
    ∀ x, weighted axis 1 (indicator C) x = 3 := by
  classical
  intro x
  rw [step_sum]
  by_cases hx : x ∈ C
  · have hzero (k : Fin 4 × Bool) : indicator C (neighbor x k) = 0 := by
      have hadj : gridAdjacent x (neighbor x k) := (adjacent_iff_neighbor _ _).mpr ⟨k, rfl⟩
      have hout : neighbor x k ∉ C := fun hy => h.1 hx hy hadj
      simp [indicator, hout]
    rw [show (∑ k : Fin 4 × Bool, indicator C (neighbor x k)) = 0 by
      simp only [hzero, Finset.sum_const_zero]]
    simp [indicator, hx]
  · rw [neighbor_count, h.2 x hx]
    simp [indicator, hx]

/-- The nearest-neighbor lattice ℤ⁴ admits no independent exact 3-cover. -/
private theorem no_independent_exact_three_cover : ¬ ∃ C : Set Lattice, independentExactCover 4 3 C := by
  classical
  rintro ⟨C, h⟩
  apply no_indicator (indicator C) _ (cover_indicator C h)
  intro x
  by_cases hx : x ∈ C <;> simp [indicator, hx]

end
end Exclusion

private abbrev Torus (m n : ℕ) := Fin m → ZMod n
private abbrev Direction (m : ℕ) := Fin m × Bool

-- Each of the 2m directions selects one neighbor on a torus of side at least four.
private def move {m n : ℕ} (d : Direction m) (j : Fin m) : ZMod n :=
  if j = d.1 then (if d.2 then 1 else -1) else 0

private noncomputable def survival {m n : ℕ} [NeZero n] (color : Torus m n → Bool)
    (b : Bool) : ℝ :=
  (Finite.walkCount (move (m := m) (n := n)) color b : ℝ) /
    ((2 * (m : ℝ)) ^ 2 * (Finite.population color b : ℝ))

private def balanced {m n : ℕ} [NeZero n] (color : Torus m n → Bool) : Prop :=
  Finite.population color true = Finite.population color false

-- Gray–Johnson's criterion uses coordinatewise approximation by balanced colorings.
private def grayJohnson (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (_ : 4 ≤ n) (_ : 2 ∣ n) (hn : NeZero n)
        (color : Torus m n → Bool),
      @balanced m n hn color ∧
      |@survival m n hn color true - p.1| < ε ∧
      |@survival m n hn color false - p.2| < ε}

private def allowed (m r : ℕ) : Prop :=
  r ≤ 2 * m ∧ ∃ C, independentExactCover m r C

private noncomputable def vertexValue (m r : ℕ) : ℝ := 1 - (r : ℝ) / (2 * (m : ℝ))

private def generators (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ r : ℕ, allowed m r ∧
    (p = (vertexValue m r, (vertexValue m r) ^ 2) ∨
     p = ((vertexValue m r) ^ 2, vertexValue m r))}

private def tupleToTorus (n : ℕ) : Finite.Torus n ≃+ Torus 4 n where
  toFun v := ![v.1, v.2.1, v.2.2.1, v.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by
    intro v
    funext i
    fin_cases i <;> rfl
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> rfl

private def directionIndex (i : Fin 8) : Direction 4 :=
  ![(0, true), (1, true), (2, true), (3, true),
    (3, false), (2, false), (1, false), (0, false)] i

private noncomputable def directions : Fin 8 ≃ Direction 4 :=
  Equiv.ofBijective directionIndex (by decide)

private theorem tuple_step (n : ℕ) (i : Fin 8) :
    tupleToTorus n (Finite.step n i) = move (directions i) := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

private theorem population_pullback {n : ℕ} [NeZero n] (color : Finite.Torus n → Bool)
    (b : Bool) :
    Finite.population (color ∘ (tupleToTorus n).symm) b = Finite.population color b := by
  symm
  unfold Finite.population
  apply Fintype.sum_equiv (tupleToTorus n).toEquiv
  intro v
  simp

private theorem survival_pullback {n : ℕ} [NeZero n] (color : Finite.Torus n → Bool)
    (b : Bool) :
    survival (color ∘ (tupleToTorus n).symm) b = Finite.realProbability color b := by
  have count :
      Finite.walkCount (move (m := 4) (n := n)) (color ∘ (tupleToTorus n).symm) b =
        Finite.walkCount (Finite.step n) color b := by
    symm
    unfold Finite.walkCount
    apply Fintype.sum_equiv (tupleToTorus n).toEquiv
    intro v
    apply Fintype.sum_equiv directions
    intro i
    apply Fintype.sum_equiv directions
    intro j
    have apply_tuple : (tupleToTorus n).toEquiv v = tupleToTorus n v := rfl
    simp only [apply_tuple, ← tuple_step, ← map_add, Function.comp_apply,
      AddEquiv.symm_apply_apply]
  unfold survival Finite.realProbability
  rw [count, population_pullback]
  norm_num

private noncomputable def witness : ℝ × ℝ := (629 / 960, 85 / 192)

private theorem witness_exact_after (bound : ℕ) :
    ∃ (n : ℕ) (_ : bound < n) (_ : 4 ≤ n) (_ : 2 ∣ n) (hn : NeZero n)
        (color : Torus 4 n → Bool),
      @balanced 4 n hn color ∧
      @survival 4 n hn color true = witness.1 ∧
      @survival 4 n hn color false = witness.2 := by
  let n := 60 * (bound + 1)
  have hn : bound < n ∧ 4 ≤ n := by dsimp [n]; omega
  let inst : NeZero n := ⟨by omega⟩
  have h : 60 ∣ n := dvd_mul_right 60 (bound + 1)
  have heven : 2 ∣ n := dvd_trans (by decide : 2 ∣ 60) h
  obtain ⟨balance, red, blue⟩ := Finite.torus_point h
  refine ⟨n, hn.1, hn.2, heven, inst, Finite.red h ∘ (tupleToTorus n).symm, ?_, ?_, ?_⟩
  · simpa only [balanced, population_pullback] using balance
  · rw [survival_pullback, Finite.realProbability_eq, red]
    norm_num [witness]
  · rw [survival_pullback, Finite.realProbability_eq, blue]
    norm_num [witness]

private theorem witness_mem : witness ∈ grayJohnson 4 := by
  intro ε hε
  obtain ⟨n, _, hn, heven, inst, color, balance, red, blue⟩ := witness_exact_after 0
  exact ⟨n, hn, heven, inst, color, balance, by simpa [red] using hε, by simpa [blue] using hε⟩

private theorem generators_four : generators 4 = Finite.Generators (allowed 4) := by
  ext p
  norm_num [generators, Finite.Generators, vertexValue, Finite.t]

/-- Williams, Question 6. The same equality is proposed in every dimension at least two. -/
def claim : Prop :=
  ∀ m : ℕ, 2 ≤ m → grayJohnson m = convexHull ℝ (generators m)

/-- The balanced coloring in dimension four lies outside the proposed symmetric convex hull. -/
theorem result : ¬ claim := by
  intro h
  have hout : witness ∉ convexHull ℝ (Finite.Generators (allowed 4)) :=
    Finite.point_outside_hull (allowed := allowed 4) (by
      rintro r ⟨hr, C, hC⟩
      refine ⟨by simpa using hr, ?_⟩
      rintro rfl
      exact Exclusion.no_independent_exact_three_cover ⟨C, hC⟩)
  apply hout
  rw [← generators_four, ← h 4 (by decide)]
  exact witness_mem

end D5.S0.Certificates.WilliamsTorusQuestionSixRefutation
