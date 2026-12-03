/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletInsertion
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletInsertion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Insertion and contraction in the spin-one singlet chain. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section

open scoped BigOperators ComplexConjugate
open Finset

namespace FN27269
noncomputable section

abbrev Spin := Fin 3
abbrev Word (n : ℕ) := Fin n → Spin
abbrev State (n : ℕ) := Word n → ℂ

/-- Unnormalized spin-1 singlet in the ordered magnetic basis (-1, 0, 1). -/
def cup (a b : Spin) : ℂ :=
  if a.val + b.val = 2 then (if a.val = 1 then -1 else 1) else 0

def prepend (a : Spin) (w : Word n) : Word (n+1) := Fin.cons a w
def sectionAt (a : Spin) (v : State (n+1)) : State n := fun w => v (prepend a w)

def frontInsert (v : State n) : State (n+2) :=
  fun w => cup (w 0) (Fin.tail w 0) * v (Fin.tail (Fin.tail w))

def frontCap (v : State (n+2)) : State n :=
  fun w => ∑ a : Spin, ∑ b : Spin, cup a b * v (prepend a (prepend b w))

/-- Insertion in the gap following the first `i` letters. -/
def insert : {n : ℕ} → Fin (n+1) → State n → State (n+2)
  | 0, _, v => frontInsert v
  | _n+1, i, v => Fin.cases (frontInsert v)
      (fun j w => insert j (sectionAt (w 0) v) (Fin.tail w)) i

/-- Contraction of the pair beginning at `i`, with the same convention. -/
def cap : {n : ℕ} → Fin (n+1) → State (n+2) → State n
  | 0, _, v => frontCap v
  | _n+1, i, v => Fin.cases (frontCap v)
      (fun j w => cap j (sectionAt (w 0) v) (Fin.tail w)) i

@[simp] theorem insert_zero (v : State n) :
    insert (0 : Fin (n+1)) v = frontInsert v := by cases n <;> rfl

@[simp] theorem cap_zero (v : State (n+2)) :
    cap (0 : Fin (n+1)) v = frontCap v := by cases n <;> rfl

@[simp] theorem insert_succ (i : Fin (n+1)) (v : State (n+1)) (w : Word (n+3)) :
    insert i.succ v w = insert i (sectionAt (w 0) v) (Fin.tail w) := rfl

@[simp] theorem cap_succ (i : Fin (n+1)) (v : State (n+3)) (w : Word (n+1)) :
    cap i.succ v w = cap i (sectionAt (w 0) v) (Fin.tail w) := rfl

@[simp] theorem sectionAt_insert_succ (i : Fin (n+1)) (v : State (n+1)) (a : Spin) :
    sectionAt a (insert i.succ v) = insert i (sectionAt a v) := rfl

@[simp] theorem sectionAt_cap_succ (i : Fin (n+1)) (v : State (n+3)) (a : Spin) :
    sectionAt a (cap i.succ v) = cap i (sectionAt a v) := rfl

theorem cup_symm (a b : Spin) : cup a b = cup b a := by
  fin_cases a <;> fin_cases b <;> norm_num [cup]

@[simp] theorem cup_real (a b : Spin) : conj (cup a b) = cup a b := by
  fin_cases a <;> fin_cases b <;> norm_num [cup]

theorem frontCap_insert (v : State n) :
    frontCap (frontInsert v) = (3 : ℂ) • v := by
  funext w
  simp [frontCap, frontInsert, prepend, Fin.sum_univ_three, cup, Pi.smul_apply]
  ring

theorem cap_insert_same (i : Fin (n+1)) (v : State n) :
    cap i (insert i v) = (3 : ℂ) • v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa using frontCap_insert v
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using frontCap_insert v
    · funext w
      simp [ih, sectionAt, prepend, Fin.cons_self_tail]

theorem contract_cup (f : Spin → ℂ) (a : Spin) :
    (∑ b : Spin, ∑ c : Spin, cup b c * (cup c a * f b)) = f a := by
  fin_cases a <;> simp [Fin.sum_univ_three, cup]

theorem cap_zero_insert_one (v : State (n+1)) :
    cap (0 : Fin (n+2)) (insert (Fin.succ (0 : Fin (n+1))) v) = v := by
  funext w
  simp only [cap_zero, frontCap, insert_succ, insert_zero, frontInsert, prepend,
    Fin.cons_zero, Fin.tail_cons]
  rw [contract_cup]
  simp [sectionAt, prepend, Fin.cons_self_tail]

theorem cap_one_insert_zero (v : State (n+1)) :
    cap (Fin.succ (0 : Fin (n+1))) (insert (0 : Fin (n+2)) v) = v := by
  funext w
  simp only [cap_succ, insert_zero, cap_zero, frontCap, sectionAt, frontInsert,
    prepend, Fin.cons_zero, Fin.tail_cons]
  simp_rw [cup_symm (w 0)]
  rw [Finset.sum_comm]
  have hc (x y : Spin) : cup x y * (cup x (w 0) * v (Fin.cons y (Fin.tail w))) =
      cup y x * (cup x (w 0) * v (Fin.cons y (Fin.tail w))) := by rw [cup_symm x y]
  simp_rw [hc]
  rw [contract_cup]
  simp [Fin.cons_self_tail]

theorem cap_insert_next (i : Fin (n+1)) (v : State (n+1)) :
    cap i.castSucc (insert i.succ v) = v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact cap_zero_insert_one v
  | succ n ih =>
    refine Fin.cases (cap_zero_insert_one v) (fun j => ?_) i
    funext w
    change cap j.castSucc.succ (insert j.succ.succ v) w = v w
    simp [ih, sectionAt, prepend, Fin.cons_self_tail]

theorem cap_insert_prev (i : Fin (n+1)) (v : State (n+1)) :
    cap i.succ (insert i.castSucc v) = v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact cap_one_insert_zero v
  | succ n ih =>
    refine Fin.cases (cap_one_insert_zero v) (fun j => ?_) i
    funext w
    change cap j.succ.succ (insert j.castSucc.succ v) w = v w
    rw [cap_succ, sectionAt_insert_succ, ih]
    simp [sectionAt, prepend, Fin.cons_self_tail]

theorem insert_sum {α : Type*} (s : Finset α) (i : Fin (n+1)) (v : α → State n) :
    insert i (∑ a ∈ s, v a) = ∑ a ∈ s, insert i (v a) := by
  induction n with
  | zero => ext w; simp [insert, frontInsert, mul_sum]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · ext w; simp [frontInsert, mul_sum]
    · funext w
      simp only [insert_succ, Finset.sum_apply]
      have he : sectionAt (w 0) (∑ a ∈ s, v a) =
          ∑ a ∈ s, sectionAt (w 0) (v a) := by ext z; simp [sectionAt]
      rw [he, ih, Finset.sum_apply]

theorem insert_scale (i : Fin (n+1)) (r : ℂ) (v : State n) :
    insert i (r • v) = r • insert i v := by
  induction n with
  | zero => ext w; simp [insert, frontInsert, mul_left_comm]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · ext w; simp [frontInsert, mul_left_comm]
    · funext w
      simp only [insert_succ, Pi.smul_apply]
      exact congrFun (ih j (fun z => v (prepend (w 0) z))) _

@[simp] theorem insert_eq_zero (i : Fin (n+1)) : insert i (0 : State n) = 0 := by
  simpa using insert_sum (∅ : Finset Unit) i (fun _ => (0 : State n))

/-- A disjoint contraction can be carried out before inserting the singlet.
The right-hand side uses the two bond positions in the shortened chain. -/
theorem cap_zero_insert_disjoint (j : Fin (n+1)) (v : State (n+2)) :
    cap (0 : Fin (n+3)) (insert j.succ.succ v) =
      insert j (cap (0 : Fin (n+1)) v) := by
  funext w
  simp only [cap_zero, frontCap, insert_succ, prepend, Fin.cons_zero, Fin.tail_cons]
  have he : (fun z => ∑ a : Spin, ∑ b : Spin, cup a b * v (Fin.cons a (Fin.cons b z))) =
      ∑ a : Spin, ∑ b : Spin, cup a b • sectionAt b (sectionAt a v) := by
    funext z
    simp [sectionAt, prepend]
  change _ = insert j (fun z => ∑ a : Spin, ∑ b : Spin,
    cup a b * v (Fin.cons a (Fin.cons b z))) w
  rw [he, insert_sum, Finset.sum_apply]
  congr 1
  funext a
  rw [insert_sum, Finset.sum_apply]
  congr 1
  funext b
  rw [insert_scale]
  rfl

theorem cap_insert_zero_disjoint (j : Fin (n+1)) (v : State (n+2)) :
    cap j.succ.succ (insert (0 : Fin (n+3)) v) =
      insert (0 : Fin (n+1)) (cap j v) := by
  funext w
  simp only [cap_succ, insert_zero, frontInsert]
  show cap j (cup (w 0) (Fin.tail w 0) • v) (Fin.tail (Fin.tail w)) = _
  induction n with
  | zero => simp [cap, frontCap, mul_sum, mul_left_comm]
  | succ n ih =>
    clear ih
    have hs (m : ℕ) (k : Fin (m+1)) (r : ℂ) (u : State (m+2)) :
        cap k (r • u) = r • cap k u := by
      induction m with
      | zero => ext z; simp [cap, frontCap, mul_sum, mul_left_comm]
      | succ m ih =>
        refine Fin.cases ?_ (fun t => ?_) k
        · ext z; simp [frontCap, mul_sum, mul_left_comm]
        · funext z
          exact congrFun (ih t (sectionAt (z 0) u)) (Fin.tail z)
    rw [hs]
    rfl

/-- The compressed vectors satisfy every adjacent singlet contraction. -/
def Ground (n : ℕ) (v : State n) : Prop :=
  match n with
  | 0 | 1 => True
  | n+2 => ∀ i : Fin (n+1), cap i v = 0

theorem ground_section (v : State (n+1)) (h : Ground (n+1) v) (a : Spin) :
    Ground n (sectionAt a v) := by
  match n with
  | 0 | 1 => trivial
  | k+2 =>
    intro i
    have hi := congrArg (sectionAt a) (h i.succ)
    exact hi

/-- Disjoint compressed overlaps vanish in both orientations, uniformly in the chain length. -/
theorem cap_insert_disjoint (i j : Fin (n+1)) (v : State n) (hv : Ground n v)
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) : cap i (insert j v) = 0 := by
  induction n with
  | zero => have := i.isLt; have := j.isLt; omega
  | succ n ih =>
    revert hij
    refine Fin.cases ?_ (fun a => ?_) i
    · intro hij
      simp only [Fin.val_zero, Nat.zero_add] at hij
      cases n with
      | zero => have := j.isLt; omega
      | succ k =>
        let b : Fin (k+1) := ⟨j.val - 2, by have := j.isLt; omega⟩
        have hb : b.succ.succ = j := Fin.ext (by change j.val - 2 + 1 + 1 = j.val; omega)
        rw [← hb, cap_zero_insert_disjoint, hv 0, insert_eq_zero]
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij
        have h : 2 ≤ a.succ.val := by simpa using hij
        cases n with
        | zero => have := a.isLt; change 2 ≤ a.val + 1 at h; omega
        | succ k =>
          let b : Fin (k+1) := ⟨a.val - 1, by have := a.isLt; omega⟩
          have hb : b.succ = a := by
            apply Fin.ext
            change a.val - 1 + 1 = a.val
            change 2 ≤ a.val + 1 at h
            omega
          rw [← hb, cap_insert_zero_disjoint, hv b, insert_eq_zero]
      · intro hij
        funext w
        have hab : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by
          change a.val + 1 + 2 ≤ b.val + 1 ∨ b.val + 1 + 2 ≤ a.val + 1 at hij
          omega
        rw [cap_succ, sectionAt_insert_succ, ih a b _ (ground_section v hv _) hab]
        rfl

/-- The unnormalized insertion/contraction picture gives the actual orthogonal projection. -/
def singlet (i : Fin (n+1)) (v : State (n+2)) : State (n+2) :=
  (1 / 3 : ℂ) • insert i (cap i v)

def hamiltonian (v : State (n+2)) : State (n+2) := ∑ i : Fin (n+1), singlet i v

/-- Three times the scalar coefficient of the singlet projection on an insertion. -/
def pathGram (i j : Fin (n+1)) : ℂ :=
  if i = j then 3
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

theorem cap_insert_pathGram (i j : Fin (n+1)) (v : State n) (hv : Ground n v) :
    cap i (insert j v) = pathGram i j • v := by
  by_cases he : i = j
  · subst j
    simpa [pathGram] using cap_insert_same i v
  by_cases hn : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · simp only [pathGram, ite_eq_right he, ite_eq_left hn, one_smul]
    cases n with
    | zero => have := i.isLt; have := j.isLt; omega
    | succ n =>
      rcases hn with ht | ht
      · let k : Fin (n+1) := ⟨i.val, by have := j.isLt; omega⟩
        have hi : k.castSucc = i := Fin.ext rfl
        have hj : k.succ = j := Fin.ext ht
        rw [← hi, ← hj, cap_insert_next]
      · let k : Fin (n+1) := ⟨j.val, by have := i.isLt; omega⟩
        have hi : k.succ = i := Fin.ext ht
        have hj : k.castSucc = j := Fin.ext rfl
        rw [← hi, ← hj, cap_insert_prev]
  · simp only [pathGram, ite_eq_right he, ite_eq_right hn, zero_smul]
    apply cap_insert_disjoint i j v hv
    have hh : i.val ≠ j.val := fun h => he (Fin.ext h)
    omega

theorem singlet_insert_pathGram (i j : Fin (n+1)) (v : State n) (hv : Ground n v) :
    singlet i (insert j v) = (pathGram i j / 3) • insert i v := by
  rw [singlet, cap_insert_pathGram i j v hv, insert_scale, smul_smul]
  congr 1
  ring

def pairing (u v : State n) : ℂ := ∑ w, conj (u w) * v w

private theorem sum_words_cons (f : Word (n+1) → ℂ) :
    (∑ w, f w) = ∑ a : Spin, ∑ w : Word n, f (prepend a w) := by
  let e : Spin × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Spin)
  calc
    (∑ w, f w) = ∑ x : Spin × Word n, f (e x) := (Equiv.sum_comp e f).symm
    _ = _ := Fintype.sum_prod_type _

private theorem pairing_frontInsert (u : State n) (v : State (n+2)) :
    pairing (frontInsert u) v = pairing u (frontCap v) := by
  unfold pairing
  rw [sum_words_cons]
  simp_rw [sum_words_cons (n := n)]
  simp only [frontInsert, frontCap, prepend, Fin.cons_zero, Fin.tail_cons, map_mul, cup_real]
  simp only [Finset.mul_sum]
  let term (a b : Spin) (w : Word n) := cup a b * conj (u w) * v (Fin.cons a (Fin.cons b w))
  change (∑ a : Spin, ∑ b : Spin, ∑ w : Word n, term a b w) =
    ∑ w : Word n, ∑ a : Spin, ∑ b : Spin,
      conj (u w) * (cup a b * v (Fin.cons a (Fin.cons b w)))
  calc
    _ = ∑ a : Spin, ∑ w : Word n, ∑ b : Spin, term a b w := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w : Word n, ∑ a : Spin, ∑ b : Spin, term a b w := Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by dsimp [term]; ring


/-- The cap is the adjoint of the physical singlet insertion in the word basis. -/
theorem pairing_insert (i : Fin (n+1)) (u : State n) (v : State (n+2)) :
    pairing (insert i u) v = pairing u (cap i v) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa using pairing_frontInsert u v
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using pairing_frontInsert u v
    · unfold pairing
      rw [sum_words_cons, sum_words_cons (n := n)]
      refine Finset.sum_congr rfl fun a _ => ?_
      change pairing (insert j (sectionAt a u)) (sectionAt a v) =
        pairing (sectionAt a u) (cap j (sectionAt a v))
      exact ih j _ _

theorem insertion_gram (i j : Fin (n+1)) (u v : State n) (hv : Ground n v) :
    pairing (insert i u) (insert j v) = pathGram i j * pairing u v := by
  rw [pairing_insert, cap_insert_pathGram i j v hv]
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem frontCap_weighted_sum {α : Type*} (s : Finset α)
    (f : α → State (n+2)) (c : α → ℂ) :
    frontCap (∑ j ∈ s, c j • f j) = ∑ j ∈ s, c j • frontCap (f j) := by
  funext w
  simp only [frontCap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  let term (a b : Spin) (j : α) :=
    cup a b * (c j * f j (prepend a (prepend b w)))
  change (∑ a : Spin, ∑ b : Spin, ∑ j ∈ s, term a b j) = _
  calc
    _ = ∑ a : Spin, ∑ j ∈ s, ∑ b : Spin, term a b j := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ s, ∑ a : Spin, ∑ b : Spin, term a b j := Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by dsimp [term]; ring

private theorem cap_weighted_sum {α : Type*} (i : Fin (n+1)) (s : Finset α)
    (f : α → State (n+2)) (c : α → ℂ) :
    cap i (∑ j ∈ s, c j • f j) = ∑ j ∈ s, c j • cap i (f j) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa using frontCap_weighted_sum s f c
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using frontCap_weighted_sum s f c
    · funext w
      have hsec : sectionAt (w 0) (∑ j ∈ s, c j • f j) =
          ∑ j ∈ s, c j • sectionAt (w 0) (f j) := by ext z; simp [sectionAt]
      simp only [cap_succ, Finset.sum_apply, Pi.smul_apply]
      rw [hsec, ih k (fun j => sectionAt (w 0) (f j)), Finset.sum_apply]
      rfl

private theorem cap_insertion_sum (d : Fin (n+1) → ℂ) (v : State n) (hv : Ground n v)
    (i : Fin (n+1)) :
    cap i (∑ j, d j • insert j v) = (∑ j, d j * pathGram i j) • v := by
  rw [cap_weighted_sum]
  simp_rw [cap_insert_pathGram _ _ v hv, smul_smul]
  rw [Finset.sum_smul]

/-- Any eigenvector of the path matrix produces a true chain eigenvector on ground input. -/
theorem hamiltonian_insertion_eigen (d : Fin (n+1) → ℂ) (γ : ℂ)
    (hd : ∀ i, ∑ j, d j * pathGram i j = 3 * γ * d i)
    (v : State n) (hv : Ground n v) :
    hamiltonian (∑ j, d j • insert j v) = γ • ∑ j, d j • insert j v := by
  unfold hamiltonian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singlet, cap_insertion_sum d v hv, hd, insert_scale, smul_smul, smul_smul]
  congr 1
  ring

def signedSine (L k : ℕ) : ℝ :=
  (-1 : ℝ)^k * Real.sin ((k : ℝ) * (Real.pi / L))

def gap (L : ℕ) : ℝ := 1 - (2 / 3) * Real.cos (Real.pi / L)

private theorem signedSine_recurrence (L k : ℕ) :
    signedSine L k + signedSine L (k+2) =
      -2 * Real.cos (Real.pi / L) * signedSine L (k+1) := by
  let t := Real.pi / (L : ℝ)
  let x := ((k : ℝ) + 1) * t
  have hx₀ : (k : ℝ) * t = x - t := by dsimp [x]; ring
  have hx₂ : ((k : ℝ) + 2) * t = x + t := by dsimp [x]; ring
  unfold signedSine
  change (-1 : ℝ)^k * Real.sin ((k : ℝ) * t) +
    (-1 : ℝ)^(k+2) * Real.sin (((k+2 : ℕ) : ℝ) * t) =
      -2 * Real.cos t * ((-1 : ℝ)^(k+1) * Real.sin (((k+1 : ℕ) : ℝ) * t))
  push_cast
  change _ = -2 * Real.cos t * ((-1 : ℝ)^(k+1) * Real.sin x)
  rw [hx₀, hx₂, Real.sin_sub, Real.sin_add, pow_add, pow_succ, pow_succ, pow_zero]
  ring

private theorem signedSine_boundary (L : ℕ) (hL : L ≠ 0) : signedSine L L = 0 := by
  have h : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  unfold signedSine
  rw [mul_div_left_comm, div_self h, mul_one, Real.sin_pi, mul_zero]

def sineWeights (n : ℕ) (i : Fin (n+1)) : ℂ :=
  (signedSine (n+2) (i.val+1) : ℂ)

private theorem row_eq (i j : Fin (n+1)) :
    pathGram i j = (if j = i then 3 else 0) +
      (if j.val + 1 = i.val then 1 else 0) + (if j.val = i.val + 1 then 1 else 0) := by
  by_cases he : j = i
  · subst j
    simp [pathGram]
  · have hei : i ≠ j := Ne.symm he
    by_cases h₁ : j.val + 1 = i.val <;> by_cases h₂ : j.val = i.val + 1
    · omega
    · have hor : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inr h₁
      simp only [pathGram, ite_eq_right hei, ite_eq_right he, ite_eq_left hor,
        ite_eq_left h₁, ite_eq_right h₂, zero_add, add_zero]
    · have hor : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inl h₂.symm
      simp only [pathGram, ite_eq_right hei, ite_eq_right he, ite_eq_left hor,
        ite_eq_right h₁, ite_eq_left h₂, zero_add]
    · have hor : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
      simp only [pathGram, ite_eq_right hei, ite_eq_right he, ite_eq_right hor,
        ite_eq_right h₁, ite_eq_right h₂, add_zero]

theorem sineWeights_path_eigen (i : Fin (n+1)) :
    (∑ j, sineWeights n j * pathGram i j) = 3 * (gap (n+2) : ℂ) * sineWeights n i := by
  have hleft : (∑ j : Fin (n+1),
      sineWeights n j * (if j.val + 1 = i.val then 1 else 0)) =
      (signedSine (n+2) i.val : ℂ) := by
    by_cases h : i.val = 0
    · simp [h, signedSine]
    · let j₀ : Fin (n+1) := ⟨i.val-1, by have := i.isLt; omega⟩
      have hj (j : Fin (n+1)) : j.val + 1 = i.val ↔ j = j₀ := by
        have hh : j₀.val = i.val - 1 := rfl
        rw [Fin.ext_iff, hh]
        omega
      simp only [hj]
      rw [Finset.sum_eq_single j₀]
      · simp [sineWeights, show j₀.val + 1 = i.val by change i.val-1+1=i.val; omega]
      · intro b _ hb
        simp [hb]
      · simp
  have hright : (∑ j : Fin (n+1),
      sineWeights n j * (if j.val = i.val+1 then 1 else 0)) =
      (signedSine (n+2) (i.val+2) : ℂ) := by
    by_cases h : i.val+1 < n+1
    · let j₀ : Fin (n+1) := ⟨i.val+1,h⟩
      have hj (j : Fin (n+1)) : j.val = i.val+1 ↔ j = j₀ := by
        change j.val = j₀.val ↔ j = j₀
        exact Fin.ext_iff.symm
      simp only [hj]
      rw [Finset.sum_eq_single j₀]
      · simp [sineWeights, show j₀.val+1=i.val+2 by rfl]
      · intro b _ hb
        simp [hb]
      · simp
    · have hi : i.val+2=n+2 := by have := i.isLt; omega
      have hj (j : Fin (n+1)) : j.val ≠ i.val+1 := by have := j.isLt; omega
      simp [hj, hi, signedSine_boundary]
  have hdiag : (∑ j : Fin (n+1), sineWeights n j * (if j = i then 3 else 0)) =
      3 * sineWeights n i := by
    simp [mul_ite, mul_comm]
  simp_rw [row_eq, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, hleft, hright]
  have hrec := congrArg Complex.ofReal (signedSine_recurrence (n+2) i.val)
  push_cast at hrec
  unfold sineWeights gap
  push_cast
  linear_combination hrec

theorem gap_lower (L : ℕ) : (1 / 3 : ℝ) ≤ gap L := by
  unfold gap
  linarith [Real.cos_le_one (Real.pi / (L : ℝ))]

theorem sineWeights_zero_ne (n : ℕ) : sineWeights n 0 ≠ 0 := by
  have hL : (1 : ℝ) < ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n+2 by omega)
  have hp := Real.pi_pos
  have h₀ : 0 < Real.pi / ((n+2 : ℕ) : ℝ) := div_pos hp (by linarith)
  have h₁ : Real.pi / ((n+2 : ℕ) : ℝ) < Real.pi := by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < ((n+2 : ℕ) : ℝ))).2
    nlinarith
  have h := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
  have hs : signedSine (n+2) 1 ≠ 0 := by
    simp [signedSine]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using ne_of_gt h
  simpa [sineWeights] using hs

theorem exact_insertion_eigen (v : State n) (hv : Ground n v) (hne : v ≠ 0) :
    let t := ∑ j, sineWeights n j • insert j v
    t ≠ 0 ∧ hamiltonian t = (gap (n+2) : ℂ) • t := by
  dsimp only
  refine ⟨?_, hamiltonian_insertion_eigen _ _ sineWeights_path_eigen v hv⟩
  intro ht
  have h := cap_insertion_sum (sineWeights n) v hv 0
  rw [ht, sineWeights_path_eigen] at h
  have hc0 : cap (0 : Fin (n+1)) (0 : State (n+2)) = 0 := by
    ext w
    simp [frontCap]
  rw [hc0] at h
  have hg : (gap (n+2) : ℂ) ≠ 0 := by exact_mod_cast (show gap (n+2) ≠ 0 by linarith [gap_lower (n+2)])
  exact hne ((smul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hg) (sineWeights_zero_ne n)))


def frontSwapWord (w : Word (n+2)) : Word (n+2) :=
  prepend (Fin.tail w 0) (prepend (w 0) (Fin.tail (Fin.tail w)))

def swapWord : {n : ℕ} → Fin (n+1) → Word (n+2) → Word (n+2)
  | 0, _, w => frontSwapWord w
  | _n+1, i, w => Fin.cases (frontSwapWord w)
      (fun j => prepend (w 0) (swapWord j (Fin.tail w))) i

def frontSwap (v : State (n+2)) : State (n+2) :=
  fun w => v (frontSwapWord w)

def swap (i : Fin (n+1)) (v : State (n+2)) : State (n+2) :=
  fun w => v (swapWord i w)

@[simp] theorem swapWord_zero (w : Word (n+2)) :
    swapWord (0 : Fin (n+1)) w = frontSwapWord w := by cases n <;> rfl

@[simp] theorem swapWord_succ (i : Fin (n+1)) (w : Word (n+3)) :
    swapWord i.succ w = prepend (w 0) (swapWord i (Fin.tail w)) := rfl

@[simp] theorem swap_zero (v : State (n+2)) :
    swap (0 : Fin (n+1)) v = frontSwap v := by funext; simp [swap, frontSwap]

@[simp] theorem sectionAt_swap_succ (i : Fin (n+1)) (v : State (n+3)) (a : Spin) :
    sectionAt a (swap i.succ v) = swap i (sectionAt a v) := rfl

@[simp] theorem swap_succ (i : Fin (n+1)) (v : State (n+3)) (w : Word (n+3)) :
    swap i.succ v w = swap i (sectionAt (w 0) v) (Fin.tail w) := rfl

private theorem frontSwap_frontInsert (v : State n) :
    frontSwap (frontInsert v) = frontInsert v := by
  funext w
  simp only [frontSwap, frontSwapWord, frontInsert, prepend, Fin.cons_zero, Fin.tail_cons]
  rw [cup_symm]

theorem swap_insert_same (i : Fin (n+1)) (v : State n) : swap i (insert i v) = insert i v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa using frontSwap_frontInsert v
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using frontSwap_frontInsert v
    · funext w
      simp only [swap_succ, sectionAt_insert_succ, ih, insert_succ]

private theorem contract_touch_left (f : Spin → ℂ) (a : Spin) :
    (∑ b : Spin, ∑ c : Spin, cup b c * (cup a c * f b)) = f a := by
  simpa only [cup_symm a] using contract_cup f a

private theorem contract_touch_right (f : Spin → ℂ) (a : Spin) :
    (∑ b : Spin, ∑ c : Spin, cup b c * (cup a b * f c)) = f a := by
  calc
    _ = ∑ c : Spin, ∑ b : Spin, cup c b * (cup a b * f c) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ => by rw [cup_symm b c]))
    _ = f a := contract_touch_left f a

theorem cap_zero_swap_one_insert_zero (v : State (n+1)) :
    cap (0 : Fin (n+2)) (swap (Fin.succ (0 : Fin (n+1))) (insert (0 : Fin (n+2)) v)) = v := by
  funext w
  simp only [cap_zero, frontCap, swap_succ, swap_zero, frontSwap, frontSwapWord, insert_zero, sectionAt,
    frontInsert, prepend, Fin.cons_zero, Fin.tail_cons]
  have h := contract_touch_right (fun b => v (Fin.cons b (Fin.tail w))) (w 0)
  simp_rw [cup_symm (w 0)] at h
  rw [h, Fin.cons_self_tail]

theorem cap_one_swap_zero_insert_one (v : State (n+1)) :
    cap (Fin.succ (0 : Fin (n+1))) (swap (0 : Fin (n+2))
      (insert (Fin.succ (0 : Fin (n+1))) v)) = v := by
  funext w
  simp only [cap_succ, cap_zero, frontCap, swap_zero, frontSwap, frontSwapWord, insert_succ, insert_zero,
    sectionAt, frontInsert, prepend, Fin.cons_zero, Fin.tail_cons]
  rw [contract_touch_left]
  rw [Fin.cons_self_tail]

/-- A swap on a bond touching the inserted singlet compresses to one third of the identity
when the cup is normalized. For the unnormalized cup the contraction is the identity. -/
theorem cap_insert_swap_next (i : Fin (n+1)) (v : State (n+1)) :
    cap i.castSucc (swap i.succ (insert i.castSucc v)) = v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact cap_zero_swap_one_insert_zero v
  | succ n ih =>
    refine Fin.cases (cap_zero_swap_one_insert_zero v) (fun j => ?_) i
    funext w
    change cap j.castSucc.succ (swap j.succ.succ (insert j.castSucc.succ v)) w = v w
    rw [cap_succ, sectionAt_swap_succ, sectionAt_insert_succ, ih]
    simp [sectionAt, prepend, Fin.cons_self_tail]

theorem cap_insert_swap_prev (i : Fin (n+1)) (v : State (n+1)) :
    cap i.succ (swap i.castSucc (insert i.succ v)) = v := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact cap_one_swap_zero_insert_one v
  | succ n ih =>
    refine Fin.cases (cap_one_swap_zero_insert_one v) (fun j => ?_) i
    funext w
    change cap j.succ.succ (swap j.castSucc.succ (insert j.succ.succ v)) w = v w
    rw [cap_succ, sectionAt_swap_succ, sectionAt_insert_succ, ih]
    simp [sectionAt, prepend, Fin.cons_self_tail]


private theorem cap_zero_swap_disjoint (k : Fin (n+1)) (v : State (n+4)) :
    cap (0 : Fin (n+3)) (swap k.succ.succ v) =
      swap k (cap (0 : Fin (n+3)) v) := by
  funext w
  simp only [cap_zero, frontCap, swap, swapWord_succ, prepend, Fin.cons_zero, Fin.tail_cons]

private theorem cap_swap_zero_disjoint (i : Fin (n+1)) (v : State (n+4)) :
    cap i.succ.succ (swap (0 : Fin (n+3)) v) = swap (0 : Fin (n+1)) (cap i.succ.succ v) := by
  funext w
  simp only [swap_zero, frontSwap, frontSwapWord, cap_succ, prepend,
    Fin.cons_zero, Fin.tail_cons]
  congr 1

@[simp] theorem swap_zero_state (k : Fin (n+1)) : swap k (0 : State (n+2)) = 0 := rfl

theorem cap_swap_eq_zero_of_disjoint (i k : Fin (n+1)) (v : State (n+2))
    (h : cap i v = 0) (hik : i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) :
    cap i (swap k v) = 0 := by
  induction n with
  | zero => have := i.isLt; have := k.isLt; omega
  | succ n ih =>
    revert h hik
    refine Fin.cases ?_ (fun a => ?_) i
    · intro h hik
      simp only [Fin.val_zero, Nat.zero_add] at hik
      cases n with
      | zero => have := k.isLt; omega
      | succ n =>
        let b : Fin (n+1) := ⟨k.val - 2, by have := k.isLt; omega⟩
        have hb : b.succ.succ = k := Fin.ext (by change k.val - 2 + 1 + 1 = k.val; omega)
        rw [← hb, cap_zero_swap_disjoint, h, swap_zero_state]
    · refine Fin.cases ?_ (fun b => ?_) k
      · intro h hik
        have ha : 2 ≤ a.succ.val := by simpa using hik
        cases n with
        | zero => have := a.isLt; change 2 ≤ a.val+1 at ha; omega
        | succ n =>
          let b : Fin (n+1) := ⟨a.val - 1, by have := a.isLt; omega⟩
          have hb : b.succ = a := by
            apply Fin.ext
            change a.val-1+1=a.val
            change 2 ≤ a.val+1 at ha
            omega
          rw [← hb, cap_swap_zero_disjoint]
          rw [← hb] at h
          simp [h]
      · intro h hik
        funext w
        have hab : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by
          change a.val+1+2 ≤ b.val+1 ∨ b.val+1+2 ≤ a.val+1 at hik
          omega
        have hsec := congrArg (sectionAt (w 0)) h
        change cap a (sectionAt (w 0) v) = 0 at hsec
        rw [cap_succ, sectionAt_swap_succ, ih a b _ hsec hab]
        rfl

private theorem frontSwapWord_involutive (w : Word (n+2)) :
    frontSwapWord (frontSwapWord w) = w := by
  simp only [frontSwapWord, prepend, Fin.tail_cons, Fin.cons_zero, Fin.cons_self_tail]

theorem swapWord_involutive (i : Fin (n+1)) (w : Word (n+2)) :
    swapWord i (swapWord i w) = w := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    simpa using frontSwapWord_involutive w
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using frontSwapWord_involutive w
    · simp [prepend, ih, Fin.cons_self_tail]

theorem pairing_swap (i : Fin (n+1)) (u v : State (n+2)) :
    pairing (swap i u) v = pairing u (swap i v) := by
  let e : Word (n+2) ≃ Word (n+2) :=
    ⟨swapWord i, swapWord i, swapWord_involutive i, swapWord_involutive i⟩
  have he := Equiv.sum_comp e (fun w => conj (u w) * v (swapWord i w))
  simpa only [pairing, swap, e, Equiv.coe_fn_mk, swapWord_involutive] using he

/-- A bond that misses at least one of two disjoint cups has zero swap matrix element
between arbitrary ground-space inputs. -/
theorem disjoint_swap_overlap_zero (i j k : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v)
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hk : (i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) ∨
          (j.val + 2 ≤ k.val ∨ k.val + 2 ≤ j.val)) :
    pairing (insert i u) (swap k (insert j v)) = 0 := by
  rcases hk with hk | hk
  · rw [pairing_insert, cap_swap_eq_zero_of_disjoint _ _ _
      (cap_insert_disjoint i j v hv hij) hk]
    simp [pairing]
  · rw [← pairing_swap, ← map_zero (starRingEnd ℂ)]
    have h : pairing (swap k (insert i u)) (insert j v) =
        conj (pairing (insert j v) (swap k (insert i u))) := by
      simp only [pairing, map_sum, map_mul, starRingEnd_apply, star_star]
      simp only [mul_comm]
    rw [h, pairing_insert, cap_swap_eq_zero_of_disjoint _ _ _
      (cap_insert_disjoint j i u hu hij.symm) hk]
    simp [pairing]

private theorem pairing_flip (u v : State n) :
    pairing u v = conj (pairing v u) := by
  simp only [pairing, map_sum, map_mul, starRingEnd_apply, star_star]
  simp only [mul_comm]

private theorem pairing_smul_right (a : ℂ) (u v : State n) :
    pairing u (a • v) = a * pairing u v := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

private theorem pairing_sub_right (u v w : State n) :
    pairing u (v - w) = pairing u v - pairing u w := by
  simp only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sum_right {α : Type*} (s : Finset α) (u : State n) (v : α → State n) :
    pairing u (∑ j ∈ s, v j) = ∑ j ∈ s, pairing u (v j) := by
  simp only [pairing, Finset.sum_apply, mul_sum]
  exact Finset.sum_comm

private theorem pairing_zero (u : State n) : pairing u 0 = 0 := by simp [pairing]

private theorem pairing_self_re (u : State n) : (pairing u u).re = ∑ w, ‖u w‖^2 := by
  unfold pairing
  change Complex.reCLM (∑ w, conj (u w) * u w) = _
  rw [map_sum]
  congr 1
  funext w
  simpa only [Complex.reCLM_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self] using
    (Complex.ofReal_re (Complex.normSq (u w)))

theorem ground_iff_hamiltonian_zero (v : State (n+2)) :
    Ground (n+2) v ↔ hamiltonian v = 0 := by
  constructor
  · intro h
    unfold hamiltonian singlet
    change ∀ j : Fin (n+1), cap j v = 0 at h
    simp [h]
  · intro h i
    have hE : (1 / 3 : ℂ) * ∑ j : Fin (n+1), pairing (cap j v) (cap j v) = 0 := by
      have hv := congrArg (pairing v) h
      rw [hamiltonian, pairing_sum_right, pairing_zero] at hv
      simp_rw [singlet, pairing_smul_right] at hv
      have hp (j : Fin (n+1)) :
          pairing v (insert j (cap j v)) = pairing (cap j v) (cap j v) := by
        calc
          _ = conj (pairing (insert j (cap j v)) v) := pairing_flip _ _
          _ = conj (pairing (cap j v) (cap j v)) := by rw [pairing_insert]
          _ = _ := (pairing_flip _ _).symm
      simpa only [hp, Finset.mul_sum] using hv
    have hSum := (mul_eq_zero.mp hE).resolve_left (by norm_num)
    apply funext
    intro w
    have hReal := congrArg Complex.reCLM hSum
    rw [map_sum, map_zero] at hReal
    have hNorm : ∑ j : Fin (n+1), ∑ z, ‖cap j v z‖ ^ 2 = 0 := by
      simpa only [Complex.reCLM_apply, pairing_self_re] using hReal
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hNorm i (mem_univ _)
    have hsquare := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      hterm w (mem_univ _)
    have hn : ‖cap i v w‖ = 0 := by nlinarith
    simpa only [Pi.zero_apply, norm_eq_zero] using hn

def triplet (i : Fin (n+1)) (v : State (n+2)) : State (n+2) :=
  (1 / 2 : ℂ) • (v - swap i v)

theorem triplet_insert_same (i : Fin (n+1)) (v : State n) :
    triplet i (insert i v) = 0 := by simp [triplet, swap_insert_same]

theorem triplet_insertion_diag_next (i : Fin (n+1)) (u v : State (n+1)) :
    pairing (insert i.castSucc u) (triplet i.succ (insert i.castSucc v)) = pairing u v := by
  rw [triplet, pairing_smul_right, pairing_sub_right, pairing_insert, pairing_insert,
    cap_insert_same, cap_insert_swap_next, pairing_smul_right]
  ring

theorem triplet_insertion_diag_prev (i : Fin (n+1)) (u v : State (n+1)) :
    pairing (insert i.succ u) (triplet i.castSucc (insert i.succ v)) = pairing u v := by
  rw [triplet, pairing_smul_right, pairing_sub_right, pairing_insert, pairing_insert,
    cap_insert_same, cap_insert_swap_prev, pairing_smul_right]
  ring

/-- A distant triplet block vanishes when its bond misses either of the two disjoint cups. -/
theorem triplet_disjoint_overlap_zero (i j k : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v)
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hk : (i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) ∨
          (j.val + 2 ≤ k.val ∨ k.val + 2 ≤ j.val)) :
    pairing (insert i u) (triplet k (insert j v)) = 0 := by
  rw [triplet, pairing_smul_right, pairing_sub_right,
    disjoint_swap_overlap_zero i j k u v hu hv hij hk,
    pairing_insert, cap_insert_disjoint i j v hv hij, pairing_zero, sub_zero, mul_zero]

/-- In the unnormalized convention the insertion sum has squared norm
`3 * gap * sum |d|²` times the original squared norm. -/
theorem insertion_sum_pairing (d : Fin (n+1) → ℂ) (γ : ℂ)
    (hd : ∀ i, ∑ j, d j * pathGram i j = 3 * γ * d i)
    (u v : State n) (hv : Ground n v) :
    pairing (∑ j, d j • insert j u) (∑ j, d j • insert j v) =
      (3 * γ) * (∑ j, conj (d j) * d j) * pairing u v := by
  have hterm (a : ℂ) (x y : State (n+2)) :
      pairing (a • x) y = conj a * pairing x y := by
    rw [pairing_flip (a • x), pairing_smul_right, map_mul, ← pairing_flip x y]
  have hl (y : State (n+2)) :
      pairing (∑ j, d j • insert j u) y = ∑ j, pairing (d j • insert j u) y := by
    rw [pairing_flip (∑ j, d j • insert j u), pairing_sum_right, map_sum]
    exact Finset.sum_congr rfl fun _ _ => (pairing_flip _ _).symm
  rw [hl, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm, pairing_insert, cap_insertion_sum d v hv, hd, pairing_smul_right]
  ring

private theorem swap_zero_insert_far (i : Fin (n+1)) (v : State (n+2)) :
    swap (0 : Fin (n+3)) (insert i.succ.succ v) =
      insert i.succ.succ (swap (0 : Fin (n+1)) v) := by
  funext w
  simp only [swap_zero, frontSwap, frontSwapWord, insert_succ, prepend,
    Fin.cons_zero, Fin.tail_cons]
  congr 1

private theorem swap_far_insert_zero (k : Fin (n+1)) (v : State (n+2)) :
    swap k.succ.succ (insert (0 : Fin (n+3)) v) =
      insert (0 : Fin (n+3)) (swap k v) := by
  funext w
  simp only [swap, swapWord_succ, insert_zero, frontInsert, prepend,
    Fin.cons_zero, Fin.tail_cons]

theorem swap_before_insert (i : Fin (n+3)) (k : Fin (n+1)) (v : State (n+2))
    (h : k.val + 2 ≤ i.val) :
    swap k.castSucc.castSucc (insert i v) = insert i (swap k v) := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    have hi : (0 : Fin 1).succ.succ = i := by
      apply Fin.ext
      change 2 = i.val
      have := i.isLt
      omega
    rw [hk, ← hi]
    exact swap_zero_insert_far 0 v
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun k' => ?_) k
    · intro h
      let b : Fin (n+2) := ⟨i.val - 2, by have := i.isLt; omega⟩
      have hb : b.succ.succ = i := Fin.ext (by change i.val - 2 + 1 + 1 = i.val; omega)
      rw [← hb]
      exact swap_zero_insert_far b v
    · refine Fin.cases ?_ (fun i' => ?_) i
      · intro h
        change k'.val+1+2 ≤ 0 at h
        omega
      · intro h
        change k'.val+1+2 ≤ i'.val+1 at h
        funext w
        change swap k'.castSucc.castSucc.succ (insert i'.succ v) w = _
        rw [swap_succ, sectionAt_insert_succ, insert_succ, sectionAt_swap_succ,
          ih i' k' _ (by omega)]

theorem swap_after_insert (i : Fin (n+3)) (k : Fin (n+1)) (v : State (n+2))
    (h : i.val ≤ k.val) :
    swap k.succ.succ (insert i v) = insert i (swap k v) := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    have hi : i = 0 := by
      apply Fin.ext
      change i.val = 0
      have hk0 : k.val = 0 := congrArg Fin.val hk
      omega
    rw [hk, hi]
    exact swap_far_insert_zero 0 v
  | succ n ih =>
    revert h
    refine Fin.cases (fun _ => swap_far_insert_zero k v) (fun i' => ?_) i
    refine Fin.cases ?_ (fun k' => ?_) k
    · intro h
      change i'.val+1 ≤ 0 at h
      omega
    · intro h
      change i'.val+1 ≤ k'.val+1 at h
      funext w
      rw [swap_succ, sectionAt_insert_succ, insert_succ, sectionAt_swap_succ,
        ih i' k' _ (by omega)]

private theorem insert_sub (i : Fin (n+1)) (v u : State n) :
    insert i (v-u) = insert i v - insert i u := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    ext w
    simp [frontInsert, mul_sub]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · ext w
      simp [frontInsert, mul_sub]
    · ext w
      have he : sectionAt (w 0) (v-u) = sectionAt (w 0) v - sectionAt (w 0) u := rfl
      simp only [insert_succ, Pi.sub_apply, he, ih]

theorem triplet_before_insert (i : Fin (n+3)) (k : Fin (n+1)) (v : State (n+2))
    (h : k.val + 2 ≤ i.val) :
    triplet k.castSucc.castSucc (insert i v) = insert i (triplet k v) := by
  rw [triplet, triplet, swap_before_insert _ _ _ h, insert_scale, insert_sub]

theorem triplet_after_insert (i : Fin (n+3)) (k : Fin (n+1)) (v : State (n+2))
    (h : i.val ≤ k.val) :
    triplet k.succ.succ (insert i v) = insert i (triplet k v) := by
  rw [triplet, triplet, swap_after_insert _ _ _ h, insert_scale, insert_sub]

/-- Far triplet bonds reproduce the original bond form multiplied by the cup Gram
coefficient. The ket of the original form may be taken outside the ground subspace. -/
theorem triplet_insertion_bulk_before (i j : Fin (n+3)) (k : Fin (n+1))
    (u v : State (n+2)) (h : k.val+2 ≤ i.val ∧ k.val+2 ≤ j.val) :
    pairing (insert i u) (triplet k.castSucc.castSucc (insert j v)) =
      if i = j then 3 * pairing u (triplet k v)
      else if i.val+1=j.val ∨ j.val+1=i.val then pairing u (triplet k v)
      else pairing (insert i u) (insert j (triplet k v)) := by
  rw [triplet_before_insert j k v h.2]
  by_cases hEq : i = j
  · subst j
    simp only [ite_true]
    rw [pairing_insert, cap_insert_same, pairing_smul_right]
  · by_cases hNear : i.val+1=j.val ∨ j.val+1=i.val
    · rw [ite_eq_right hEq, ite_eq_left hNear, pairing_insert]
      rcases hNear with hh | hh
      · let a : Fin (n+2) := ⟨i.val, by have := j.isLt; omega⟩
        have hi : a.castSucc = i := Fin.ext rfl
        have hj : a.succ = j := Fin.ext hh
        rw [← hi, ← hj, cap_insert_next]
      · let a : Fin (n+2) := ⟨j.val, by have := i.isLt; omega⟩
        have hi : a.succ = i := Fin.ext hh
        have hj : a.castSucc = j := Fin.ext rfl
        rw [← hi, ← hj, cap_insert_prev]
    · simp [hEq, hNear]


end
end FN27269

end
