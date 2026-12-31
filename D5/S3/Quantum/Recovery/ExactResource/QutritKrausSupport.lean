/- GID: D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QutritKrausSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact qutrit incoherent Choi witness with restricted Kraus rank twenty-seven. -/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators Matrix
namespace D5.S3.Quantum.Recovery.ExactResource.QutritKrausSupport
abbrev Q := Fin 3
abbrev Coord := Q × Q
abbrev V := Coord → ℂ
/-- Output-first coordinates as in the protected Choi convention. -/
def IO (u : V) : Prop := ∀ c r s, u (r,c) ≠ 0 → u (s,c) ≠ 0 → r = s
def SIO (u : V) : Prop := IO u ∧ ∀ r c d, u (r,c) ≠ 0 → u (r,d) ≠ 0 → c = d

def cycle (i : Fin 27) (c : Q) : Q :=
  if c = 0 then ⟨i.val / 9, by omega⟩
  else if c = 1 then ⟨(i.val / 3 % 3 + 3 - i.val / 9) % 3, by omega⟩
  else ⟨(i.val % 3 + 3 - i.val / 3 % 3) % 3, by omega⟩

def next (i : Fin 27) : Fin 27 := ⟨(i.val+1)%27, by omega⟩

theorem cycle_unique : ∀ i j : Fin 27,
    (∀ c : Q, cycle i c = cycle j c) → i = j := by decide

theorem cycle_edges : ∀ i : Fin 27, ∃ c : Q,
    cycle i c ≠ cycle (next i) c ∧ ∀ d : Q, d ≠ c → cycle i d = cycle (next i) d := by decide

def perm (i : Fin 6) : Q → Q :=
  ![![0,1,2], ![0,2,1], ![1,2,0], ![1,0,2], ![2,0,1], ![2,1,0]] i

def nextPerm (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6, by omega⟩

theorem perm_inj : ∀ i : Fin 6, ∀ c d : Q, perm i c = perm i d → c = d := by decide

theorem perm_private_pair : ∀ i j : Fin 6, ∀ c d : Q, c ≠ d →
    perm i c = perm j c → perm i d = perm j d → i = j := by decide

theorem perm_cycle_shared : ∀ i : Fin 6, ∃ c : Q,
    perm i c = perm (nextPerm i) c ∧
    ∀ d : Q, perm i d = perm (nextPerm i) d → c = d := by decide

theorem perm_cycle_distinct : ∀ i : Fin 6, ∀ c : Q,
    perm i c = perm (nextPerm i) c →
    perm (nextPerm i) c ≠ perm (nextPerm (nextPerm i)) c := by decide

/-- Extend any IO support by a total output assignment. -/
theorem io_support (u : V) (h : IO u) :
    ∃ p : Q → Q, ∀ r c, r ≠ p c → u (r,c) = 0 := by
  classical
  let p : Q → Q := fun c => if h : ∃ r, u (r,c) ≠ 0 then Classical.choose h else 0
  refine ⟨p, ?_⟩
  intro r c hr
  by_contra hn
  have hex : ∃ s, u (s,c) ≠ 0 := ⟨r,hn⟩
  apply hr
  simp only [p, dite_eq_left hex]
  exact h c r (Classical.choose hex) hn (Classical.choose_spec hex)

theorem cycle_surjective : ∀ a b c : Q, ∃ i : Fin 27,
    cycle i 0 = a ∧ cycle i 1 = b ∧ cycle i 2 = c := by decide

theorem io_cycle_support (u : V) (h : IO u) :
    ∃ i : Fin 27, ∀ r c, r ≠ cycle i c → u (r,c) = 0 := by
  obtain ⟨p,hp⟩ := io_support u h
  obtain ⟨i, h0,h1,h2⟩ := cycle_surjective (p 0) (p 1) (p 2)
  refine ⟨i, ?_⟩
  intro r c hr
  apply hp r c
  fin_cases c <;> simpa [h0,h1,h2] using hr

/-- A literal complex cofactor kernel vector for three columns. -/
def cross (a b : Q → ℂ) : Q → ℂ :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

theorem cross_kernel (a b : Q → ℂ) :
    (∑ i, a i * cross a b i) = 0 ∧ (∑ i, b i * cross a b i) = 0 := by
  constructor <;> simp [Fin.sum_univ_three, cross] <;> ring

theorem cross_spans (a b x : Q → ℂ)
    (h₁ : ∑ i, a i * x i = 0) (h₂ : ∑ i, b i * x i = 0)
    (hd : cross a b 2 ≠ 0) :
    ∃ t : ℂ, ∀ i, x i = t * cross a b i := by
  let t := x 2 / cross a b 2
  refine ⟨t, ?_⟩
  have h0 : x 0 * cross a b 2 = x 2 * cross a b 0 := by
    simp [Fin.sum_univ_three] at h₁ h₂
    simp [cross]
    linear_combination b 1 * h₁ - a 1 * h₂
  have h1 : x 1 * cross a b 2 = x 2 * cross a b 1 := by
    simp [Fin.sum_univ_three] at h₁ h₂
    simp [cross]
    linear_combination a 0 * h₂ - b 0 * h₁
  intro i
  fin_cases i
  · apply (eq_div_iff hd).mpr at h0
    change x 0 = t * cross a b 0
    rw [h0]
    dsimp [t]
    ring
  · apply (eq_div_iff hd).mpr at h1
    change x 1 = t * cross a b 1
    rw [h1]
    dsimp [t]
    ring
  · exact (div_mul_cancel₀ (x 2) hd).symm

/-- Actual Gaussian-integer dual supplier, columns indexed input/output. -/
def v0 (r c : Q) : ℂ :=
  ![![⟨0,3⟩,⟨-1,2⟩,⟨0,3⟩], ![⟨1,-3⟩,⟨3,-2⟩,⟨-3,0⟩], ![⟨3,2⟩,⟨0,-1⟩,⟨-1,-1⟩]] c r

def v1 (r c : Q) : ℂ :=
  ![![⟨1,2⟩,⟨-3,-3⟩,⟨2,3⟩], ![⟨-3,-2⟩,⟨0,-1⟩,⟨-2,-1⟩], ![⟨-1,3⟩,⟨0,2⟩,⟨-3,-1⟩]] c r

theorem actual_pair_det (r s : Q) :
    v0 r 0 * v1 s 1 - v0 s 1 * v1 r 0 ≠ 0 := by
  fin_cases r <;> fin_cases s <;>
    norm_num [v0, v1, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]

def witness (i : Fin 27) : V := fun z =>
  if z.1 = cycle i z.2 then
    cross (fun c => v0 (cycle i c) c) (fun c => v1 (cycle i c) c) z.2
  else 0

/-- The two equations imposed by the actual dual supplier, for vectorized Kraus. -/
def DualKernel (u : V) : Prop :=
  (∑ c : Q, ∑ r : Q, v0 r c * u (r,c)) = 0 ∧
  (∑ c : Q, ∑ r : Q, v1 r c * u (r,c)) = 0

private theorem support_sum (u : V) (i : Fin 27)
    (h : ∀ r c, r ≠ cycle i c → u (r,c) = 0)
    (f : Q → Q → ℂ) (c : Q) :
    (∑ r : Q, f r c * u (r,c)) = f (cycle i c) c * u (cycle i c,c) := by
  apply Finset.sum_eq_single (cycle i c)
  · intro b _ hb
    rw [h b c hb, mul_zero]
  · simp

theorem actual_kernel_ray (u : V) (hIO : IO u) (hK : DualKernel u) :
    ∃ i : Fin 27, ∃ t : ℂ, ∀ z : Coord, u z = t * witness i z := by
  obtain ⟨i,hi⟩ := io_cycle_support u hIO
  let a : Q → ℂ := fun c => v0 (cycle i c) c
  let b : Q → ℂ := fun c => v1 (cycle i c) c
  let x : Q → ℂ := fun c => u (cycle i c,c)
  have hx0 : ∑ c, a c * x c = 0 := by
    rw [← hK.1]
    exact Finset.sum_congr rfl (fun c _ => (support_sum u i hi v0 c).symm)
  have hx1 : ∑ c, b c * x c = 0 := by
    rw [← hK.2]
    exact Finset.sum_congr rfl (fun c _ => (support_sum u i hi v1 c).symm)
  have hd : cross a b 2 ≠ 0 := actual_pair_det (cycle i 0) (cycle i 1)
  obtain ⟨t,ht⟩ := cross_spans a b x hx0 hx1 hd
  refine ⟨i,t,?_⟩
  intro z
  rcases z with ⟨r,c⟩
  by_cases h : r = cycle i c
  · simpa [witness, h, a, b, x] using ht c
  · simp [witness,h,hi r c h]

theorem witness_kernel (i : Fin 27) : DualKernel (witness i) := by
  have hs : ∀ r c, r ≠ cycle i c → witness i (r,c) = 0 := by
    intro r c h
    simp [witness,h]
  constructor
  · simp only [support_sum (witness i) i hs v0]
    simpa [witness] using (cross_kernel (fun c => v0 (cycle i c) c)
      (fun c => v1 (cycle i c) c)).1
  · simp only [support_sum (witness i) i hs v1]
    simpa [witness] using (cross_kernel (fun c => v0 (cycle i c) c)
      (fun c => v1 (cycle i c) c)).2

/-- Literal unnormalized Choi matrix of finitely many vectorized Kraus factors,
    with the protected output-first convention. -/
def outer (u : V) : Matrix Coord Coord ℂ := Matrix.vecMulVec u (fun z => star (u z))

def choi {ι : Type*} [Fintype ι] (K : ι → V) : Matrix Coord Coord ℂ :=
  ∑ k, outer (K k)

def evaluate (f : V) (u : V) : ℂ := ∑ z, f z * u z

def energy (f : V) : Matrix Coord Coord ℂ →ₗ[ℂ] ℂ where
  toFun J := ∑ z, ∑ w, f z * J z w * star (f w)
  map_add' J L := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c J := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    ring

theorem energy_outer (f u : V) :
    energy f (outer u) = (Complex.normSq (evaluate f u) : ℂ) := by
  rw [← Complex.mul_conj]
  simp only [energy, LinearMap.coe_mk, AddHom.coe_mk, outer, Matrix.vecMulVec_apply,
    evaluate, map_sum, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change f z * (u z * (starRingEnd ℂ) (u w)) * (starRingEnd ℂ) (f w) = _
  ring

theorem zero_energy_each {ι : Type*} [Fintype ι] (K : ι → V) (f : V)
    (h : energy f (choi K) = 0) :
    ∀ k, evaluate f (K k) = 0 := by
  rw [choi, map_sum] at h
  simp only [energy_outer] at h
  have hR : ∑ k, Complex.normSq (evaluate f (K k)) = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom (∑ k, Complex.normSq (evaluate f (K k))) = Complex.ofRealHom 0
    rw [map_sum, map_zero]
    exact h
  intro k
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (evaluate f (K j)))).mp hR k (Finset.mem_univ k))

theorem evaluate_dual (u : V) :
    DualKernel u ↔
      evaluate (fun z => v0 z.1 z.2) u = 0 ∧
      evaluate (fun z => v1 z.1 z.2) u = 0 := by
  simp only [DualKernel, evaluate, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun r c => v0 r c * u (r,c)),
    Finset.sum_comm (f := fun r c => v1 r c * u (r,c))]

def lexIndex (i : Fin 27) : Fin 27 :=
  ⟨9*(cycle i 0).val + 3*(cycle i 1).val + (cycle i 2).val, by omega⟩

def weight (i : Fin 27) : ℚ :=
  1 + (![3278022/2568263,0,0,22717467/2568263,0,0,0,0,0,
    5233254/2568263,0,0,146987939514/21524612203,8838494/2568263,0,0,0,0,0,0,0,0,0,0,
    19767010234/21524612203,0,0] : Fin 27 → ℚ) (lexIndex i)

theorem weight_positive (i : Fin 27) : 0 < weight i := by
  fin_cases i <;> norm_num [weight, lexIndex, cycle]

def actualChoi : Matrix Coord Coord ℂ :=
  ∑ i : Fin 27, (weight i : ℂ) • outer (witness i)

/-- Every incoherent Kraus representation of the actual exposed Choi matrix uses only
    its twenty-seven actual cofactor rays, not substitute supports. -/
theorem choi_factors_are_witness_rays {ι : Type*} [Fintype ι]
    (K : ι → V) (hIO : ∀ k, IO (K k)) (hJ : choi K = actualChoi) :
    ∀ k, ∃ i : Fin 27, ∃ t : ℂ, ∀ z, K k z = t * witness i z := by
  have h0 : energy (fun z => v0 z.1 z.2) (choi K) = 0 := by
    rw [hJ, actualChoi, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, energy_outer, (evaluate_dual _).mp (witness_kernel i) |>.1]
    simp
  have h1 : energy (fun z => v1 z.1 z.2) (choi K) = 0 := by
    rw [hJ, actualChoi, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, energy_outer, (evaluate_dual _).mp (witness_kernel i) |>.2]
    simp
  intro k
  apply actual_kernel_ray (K k) (hIO k)
  exact (evaluate_dual _).mpr ⟨zero_energy_each K _ h0 k, zero_energy_each K _ h1 k⟩

/-- Actual partial trace on the output index. -/
def outputTrace (J : Matrix Coord Coord ℂ) : Matrix Q Q ℂ :=
  fun c d => ∑ r : Q, J (r,c) (r,d)

def diagonalMass : Q → ℚ :=
  ![182103530565681/21524612203,133831661880411/21524612203,
    182861497817333/21524612203]

/-- Computable integer real/imaginary representation of the actual dual. -/
abbrev GI := ℤ × ℤ
def gm (a b : GI) : GI := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def gs (a b : GI) : GI := (a.1-b.1,a.2-b.2)
def embedGI (a : GI) : ℂ := ⟨(a.1 : ℝ),(a.2 : ℝ)⟩
theorem embed_mul (a b : GI) : embedGI (gm a b) = embedGI a * embedGI b := by
  apply Complex.ext <;> simp [embedGI, gm, Complex.mul_re, Complex.mul_im]
theorem embed_sub (a b : GI) : embedGI (gs a b) = embedGI a - embedGI b := by
  apply Complex.ext <;> simp [embedGI, gs, Complex.sub_re, Complex.sub_im]

def zv0 (r c : Q) : GI :=
  ![![(0,3),(-1,2),(0,3)], ![(1,-3),(3,-2),(-3,0)], ![(3,2),(0,-1),(-1,-1)]] c r
def zv1 (r c : Q) : GI :=
  ![![(1,2),(-3,-3),(2,3)], ![(-3,-2),(0,-1),(-2,-1)], ![(-1,3),(0,2),(-3,-1)]] c r

theorem zv0_embed (r c : Q) : embedGI (zv0 r c) = v0 r c := by
  fin_cases r <;> fin_cases c <;> norm_num [embedGI,zv0,v0,Complex.ext_iff]
theorem zv1_embed (r c : Q) : embedGI (zv1 r c) = v1 r c := by
  fin_cases r <;> fin_cases c <;> norm_num [embedGI,zv1,v1,Complex.ext_iff]

def crossZ (a b : Q → GI) : Q → GI :=
  ![gs (gm (a 1) (b 2)) (gm (a 2) (b 1)), gs (gm (a 2) (b 0)) (gm (a 0) (b 2)),
    gs (gm (a 0) (b 1)) (gm (a 1) (b 0))]

def witnessZ (i : Fin 27) : Coord → GI := fun z =>
  if z.1 = cycle i z.2 then
    crossZ (fun c => zv0 (cycle i c) c) (fun c => zv1 (cycle i c) c) z.2
  else (0,0)

theorem witness_embed (i : Fin 27) (z : Coord) :
    embedGI (witnessZ i z) = witness i z := by
  rcases z with ⟨r,c⟩
  by_cases h : r = cycle i c
  · fin_cases c <;> simp [witnessZ,witness,h,crossZ,cross,embed_sub,embed_mul,zv0_embed,zv1_embed]
  · apply Complex.ext <;> simp [witnessZ,witness,h,embedGI]

def reOuterZ (i : Fin 27) (z w : Coord) : ℤ :=
  (witnessZ i z).1*(witnessZ i w).1 + (witnessZ i z).2*(witnessZ i w).2
def imOuterZ (i : Fin 27) (z w : Coord) : ℤ :=
  (witnessZ i z).2*(witnessZ i w).1 - (witnessZ i z).1*(witnessZ i w).2

theorem reOuter_cast (i : Fin 27) (z w : Coord) :
    (reOuterZ i z w : ℝ) = (outer (witness i) z w).re := by
  change _ = (witness i z * star (witness i w)).re
  rw [← witness_embed i z, ← witness_embed i w]
  simp [reOuterZ, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, embedGI]
theorem imOuter_cast (i : Fin 27) (z w : Coord) :
    (imOuterZ i z w : ℝ) = (outer (witness i) z w).im := by
  change _ = (witness i z * star (witness i w)).im
  rw [← witness_embed i z, ← witness_embed i w]
  simp [imOuterZ, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, embedGI]
  ring

def selA : Fin 27 → Coord := ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(0,1),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(1,1),(1,1)]
def selB : Fin 27 → Coord := ![(0,0),(0,1),(0,2),(1,1),(2,2),(1,2),(2,1),(0,1),(0,2),(1,0),(2,1),(0,2),(0,1),(1,2),(2,2),(1,1),(1,2),(2,2),(2,0),(1,1),(0,2),(2,1),(1,2),(2,2),(0,1),(1,1),(0,2)]

def certificate : Matrix (Fin 27) (Fin 27) ℤ := fun i j =>
  reOuterZ j (selA i) (selB i)

def inverse101 : Matrix (Fin 27) (Fin 27) (ZMod 101) := ![![71,79,43,13,26,33,59,52,57,89,1,83,57,9,0,47,71,22,10,46,89,18,6,40,71,67,6],
  ![34,96,28,78,74,91,55,86,20,45,19,46,2,77,53,34,38,100,1,46,50,66,47,25,74,93,56],
  ![31,60,36,85,2,75,29,10,59,25,94,7,64,8,47,5,86,69,33,9,18,18,72,42,76,72,19],
  ![67,80,77,56,61,41,47,55,95,37,65,67,60,88,75,10,29,71,30,67,86,61,97,43,99,63,64],
  ![77,26,46,31,79,86,40,99,52,10,36,86,95,66,81,80,15,3,54,99,71,28,45,48,30,35,74],
  ![81,86,47,64,89,21,86,35,49,72,100,50,85,78,96,55,26,8,65,95,62,29,27,16,55,71,9],
  ![89,92,8,99,13,70,92,21,90,23,60,30,51,67,98,33,56,25,39,57,17,78,97,50,33,83,66],
  ![61,10,54,58,80,35,61,30,27,41,11,2,50,62,95,94,49,76,99,49,29,12,45,83,3,34,84],
  ![70,3,87,52,85,37,30,28,6,56,72,70,53,63,58,100,68,24,52,20,71,64,29,69,75,72,56],
  ![60,64,87,74,55,88,1,78,43,47,100,58,59,67,56,63,93,3,10,73,17,95,67,1,8,64,7],
  ![7,97,17,65,84,36,78,98,75,62,17,85,77,74,62,25,59,69,44,32,38,96,14,72,3,4,56],
  ![77,28,70,98,81,70,46,97,72,30,28,75,18,5,73,62,19,59,6,46,38,73,13,67,67,0,17],
  ![99,59,40,79,11,56,25,44,39,38,2,24,0,17,79,58,36,31,47,66,95,61,36,84,95,14,78],
  ![32,34,18,9,64,12,17,35,81,75,98,95,53,75,22,97,7,62,44,90,18,22,59,78,36,20,17],
  ![72,4,51,18,6,20,3,25,42,26,70,57,95,98,12,96,82,56,15,94,50,16,58,80,65,36,81],
  ![91,15,49,45,34,44,62,96,26,56,43,63,41,65,87,82,4,38,29,5,45,99,55,86,51,84,71],
  ![84,74,31,74,93,76,9,44,87,99,21,92,18,97,97,61,95,1,94,17,59,11,89,76,88,52,47],
  ![53,49,63,61,63,23,98,100,11,60,87,53,82,81,9,27,74,57,22,46,40,55,86,60,83,66,74],
  ![15,80,60,59,99,47,54,6,98,15,77,44,60,80,48,34,14,41,91,72,34,23,96,14,85,77,15],
  ![3,57,49,89,1,79,15,41,20,17,17,61,40,24,91,94,69,37,81,16,10,94,70,5,88,1,31],
  ![52,21,67,39,84,28,56,28,5,86,39,85,74,13,38,68,15,12,13,71,66,91,6,76,15,29,19],
  ![82,77,2,74,73,77,42,43,98,46,84,13,54,32,30,3,15,51,97,16,78,98,45,52,47,53,10],
  ![46,72,44,83,63,22,70,84,75,64,41,77,18,44,21,24,3,81,65,74,56,14,2,80,7,6,82],
  ![52,61,76,1,9,22,33,89,99,43,11,30,89,75,78,57,18,13,34,72,33,5,95,27,82,79,34],
  ![15,85,99,29,77,21,89,1,34,98,23,75,24,12,53,20,27,79,41,28,2,37,71,84,43,58,80],
  ![14,86,3,14,56,59,22,1,7,54,37,44,35,35,9,0,56,84,33,14,72,36,1,46,69,49,94],
  ![41,59,70,15,17,43,13,1,29,30,63,73,41,20,86,35,81,50,47,89,0,63,73,62,75,90,19]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate_inv_mod : inverse101 * (certificate.map (Int.castRingHom (ZMod 101))) = 1 := by
  ext i j
  let P : Fin 27 → Fin 27 → Prop := fun i j =>
    (inverse101 * (certificate.map (Int.castRingHom (ZMod 101)))) i j =
      (1 : Matrix (Fin 27) (Fin 27) (ZMod 101)) i j
  let : ∀ i j, Decidable (P i j) := fun i j => ZMod.decidableEq 101 _ _
  exact (show ∀ i j, P i j by decide) i j

theorem certificate_det_ne_zero : certificate.det ≠ 0 := by
  intro h
  have hh := congrArg Matrix.det certificate_inv_mod
  change (inverse101 * (Int.castRingHom (ZMod 101)).mapMatrix certificate).det = _ at hh
  rw [Matrix.det_mul, ← RingHom.map_det, h, map_zero, mul_zero, Matrix.det_one] at hh
  exact (show (0 : ZMod 101) ≠ 1 by decide) hh

def realCertificate : Matrix (Fin 27) (Fin 27) ℝ :=
  (Int.castRingHom ℝ).mapMatrix certificate

theorem realCertificate_det_ne_zero : realCertificate.det ≠ 0 := by
  rw [realCertificate, ← RingHom.map_det]
  change (certificate.det : ℝ) ≠ 0
  exact Int.cast_ne_zero.mpr certificate_det_ne_zero

def mix (a : Fin 27 → ℝ) : Matrix Coord Coord ℂ :=
  ∑ i : Fin 27, (a i : ℂ) • outer (witness i)

theorem mix_entry (a : Fin 27 → ℝ) (i : Fin 27) :
    (mix a (selA i) (selB i)).re = (realCertificate *ᵥ a) i := by
  change Complex.reAddGroupHom ((∑ j : Fin 27, (a j : ℂ) • outer (witness j)) (selA i) (selB i)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Matrix.mulVec,
    dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change ((a j : ℂ) * outer (witness j) (selA i) (selB i)).re =
    (certificate i j : ℝ) * a j
  simp [Complex.mul_re, ← reOuter_cast, certificate]
  ring

theorem mix_injective : Function.Injective mix := by
  intro a b h
  have hh : realCertificate *ᵥ a = realCertificate *ᵥ b := by
    funext i
    rw [← mix_entry, ← mix_entry, h]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr
    realCertificate_det_ne_zero))) hh

theorem actualChoi_mix : actualChoi = mix (fun i => (weight i : ℝ)) := by
  simp [actualChoi, mix]

theorem scalar_outer (u : V) (t : ℂ) :
    outer (fun z => t*u z) = (Complex.normSq t : ℂ) • outer u := by
  ext z w
  change (t*u z) * (starRingEnd ℂ) (t*u w) =
    (Complex.normSq t : ℂ) * (u z * (starRingEnd ℂ) (u w))
  rw [← Complex.mul_conj]
  rw [map_mul]
  ring

/-- Literal sharp lower bound for arbitrary finite IO decompositions of the actual
    Choi witness (before invertible diagonal trace normalization). -/
theorem actualChoi_io_lower {ι : Type*} [Fintype ι] (K : ι → V)
    (hIO : ∀ k, IO (K k)) (hJ : choi K = actualChoi) :
    27 ≤ Fintype.card ι := by
  classical
  have hr := choi_factors_are_witness_rays K hIO hJ
  choose idx t ht using hr
  let a : Fin 27 → ℝ := fun i => ∑ k, if idx k = i then Complex.normSq (t k) else 0
  have hk : choi K = mix a := by
    unfold choi mix
    calc
      (∑ k, outer (K k)) = ∑ k, (Complex.normSq (t k) : ℂ) • outer (witness (idx k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show K k = (fun z => t k * witness (idx k) z) from funext (ht k)]
        exact scalar_outer _ _
      _ = ∑ i : Fin 27, (a i : ℂ) • outer (witness i) := by
        symm
        change (∑ i : Fin 27, Complex.ofRealHom (∑ k, if idx k = i then Complex.normSq (t k) else 0) • outer (witness i)) = _
        simp only [map_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single (idx k)]
        · simp
        · intro b _ hb
          rw [ite_eq_right (Ne.symm hb), map_zero, zero_smul]
        · simp
  have ha : a = fun i => (weight i : ℝ) := mix_injective (hk.symm.trans (hJ.trans actualChoi_mix))
  have hs : Function.Surjective idx := by
    intro i
    by_contra h
    have hz : a i = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [ite_eq_right (fun hk => h ⟨k,hk⟩)]
    have he := congrFun ha i
    rw [hz] at he
    have hp : (0 : ℝ) < (weight i : ℝ) := by exact_mod_cast weight_positive i
    exact (ne_of_gt hp) he.symm
  simpa using Fintype.card_le_of_surjective idx hs

def weightNum (i : Fin 27) : ℤ :=
  21524612203 + (![27473102382,0,0,190395090927,0,0,0,0,0,
    43859901774,0,0,146987939514,74075418214,0,0,0,0,0,0,0,0,0,0,
    19767010234,0,0] : Fin 27 → ℤ) (lexIndex i)

theorem weight_num (i : Fin 27) : weight i = (weightNum i : ℚ) / 21524612203 := by
  fin_cases i <;> norm_num [weight,weightNum,lexIndex,cycle]

def traceReNum (c d : Q) : ℤ :=
  ∑ r : Q, ∑ i : Fin 27, weightNum i * reOuterZ i (r,c) (r,d)
def traceImNum (c d : Q) : ℤ :=
  ∑ r : Q, ∑ i : Fin 27, weightNum i * imOuterZ i (r,c) (r,d)
def massNum : Q → ℤ := ![182103530565681,133831661880411,182861497817333]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_trace_re : ∀ c d : Q, traceReNum c d = if c = d then massNum c else 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_trace_im : ∀ c d : Q, traceImNum c d = 0 := by
  decide

theorem diagonalMass_num (c : Q) : diagonalMass c = (massNum c : ℚ) / 21524612203 := by
  fin_cases c <;> norm_num [diagonalMass,massNum]

theorem trace_entry_re (c d : Q) :
    (outputTrace actualChoi c d).re = (traceReNum c d : ℝ) / 21524612203 := by
  change Complex.reAddGroupHom (∑ r : Q, (∑ i : Fin 27, (weight i : ℂ) • outer (witness i)) (r,c) (r,d)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  change (∑ r : Q, ∑ i : Fin 27, ((weight i : ℂ) * outer (witness i) (r,c) (r,d)).re) = _
  simp only [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
    ← reOuter_cast]
  simp only [weight_num, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    traceReNum, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem trace_entry_im (c d : Q) :
    (outputTrace actualChoi c d).im = (traceImNum c d : ℝ) / 21524612203 := by
  change Complex.imAddGroupHom (∑ r : Q, (∑ i : Fin 27, (weight i : ℂ) • outer (witness i)) (r,c) (r,d)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  change (∑ r : Q, ∑ i : Fin 27, ((weight i : ℂ) * outer (witness i) (r,c) (r,d)).im) = _
  simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero,
    ← imOuter_cast]
  simp only [weight_num, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    traceImNum, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualChoi_trace (c d : Q) :
    outputTrace actualChoi c d = if c = d then (diagonalMass c : ℂ) else 0 := by
  apply Complex.ext
  · rw [trace_entry_re, exact_trace_re]
    by_cases h : c = d <;> simp [h,diagonalMass_num]
  · rw [trace_entry_im, exact_trace_im]
    by_cases h : c = d <;> simp [h]

theorem mass_positive (c : Q) : 0 < (diagonalMass c : ℝ) := by
  fin_cases c <;> norm_num [diagonalMass]

noncomputable def massRoot (c : Q) : ℝ := Real.sqrt (diagonalMass c : ℝ)
theorem massRoot_ne (c : Q) : massRoot c ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (mass_positive c))
theorem massRoot_sq (c : Q) : massRoot c * massRoot c = (diagonalMass c : ℝ) :=
  Real.mul_self_sqrt (le_of_lt (mass_positive c))

def scaledVec (f : Q → ℝ) (u : V) : V := fun z => (f z.2 : ℂ) * u z
def scaledChoi (f : Q → ℝ) (J : Matrix Coord Coord ℂ) : Matrix Coord Coord ℂ :=
  fun z w => (f z.2 : ℂ) * J z w * (f w.2 : ℂ)

theorem scaled_io (f : Q → ℝ) (u : V) (h : IO u) : IO (scaledVec f u) := by
  intro c r s hr hs
  exact h c r s (right_ne_zero_of_mul hr) (right_ne_zero_of_mul hs)

theorem scaled_choi {ι : Type*} [Fintype ι] (f : Q → ℝ) (K : ι → V) :
    choi (fun k => scaledVec f (K k)) = scaledChoi f (choi K) := by
  ext z w
  simp only [choi, scaledChoi, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  change ((f z.2 : ℂ) * K k z) * (starRingEnd ℂ) ((f w.2 : ℂ) * K k w) =
    (f z.2 : ℂ) * (K k z * (starRingEnd ℂ) (K k w)) * (f w.2 : ℂ)
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem scaled_trace (f : Q → ℝ) (J : Matrix Coord Coord ℂ) (c d : Q) :
    outputTrace (scaledChoi f J) c d = (f c : ℂ) * outputTrace J c d * (f d : ℂ) := by
  simp only [outputTrace, scaledChoi, Finset.mul_sum, Finset.sum_mul]

theorem witness_io (i : Fin 27) : IO (witness i) := by
  intro c r s hr hs
  have h1 : r = cycle i c := by
    by_contra h
    exact hr (by simp [witness,h])
  have h2 : s = cycle i c := by
    by_contra h
    exact hs (by simp [witness,h])
  exact h1.trans h2.symm

noncomputable def rawK (i : Fin 27) : V :=
  fun z => (Real.sqrt (weight i : ℝ) : ℂ) * witness i z

theorem rawK_io (i : Fin 27) : IO (rawK i) := scaled_io (fun _ => Real.sqrt (weight i : ℝ)) _ (witness_io i)
theorem rawK_choi : choi rawK = actualChoi := by
  unfold choi actualChoi
  apply Finset.sum_congr rfl
  intro i _
  rw [show rawK i = (fun z => (Real.sqrt (weight i : ℝ) : ℂ) * witness i z) from rfl,
    scalar_outer, Complex.normSq_ofReal]
  have hw : 0 ≤ (weight i : ℝ) := by exact_mod_cast (weight_positive i).le
  rw [Real.mul_self_sqrt hw, Complex.ofReal_ratCast]

noncomputable def normalizedChoi : Matrix Coord Coord ℂ :=
  scaledChoi (fun c => (massRoot c)⁻¹) actualChoi

theorem normalized_trace : outputTrace normalizedChoi = 1 := by
  ext c d
  rw [normalizedChoi, scaled_trace, actualChoi_trace]
  by_cases h : c = d
  · subst d
    simp only [ite_true, Matrix.one_apply_eq]
    rw [← Complex.ofReal_ratCast, ← massRoot_sq, Complex.ofReal_mul]
    push_cast
    have hn : (massRoot c : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne c
    calc
      (massRoot c : ℂ)⁻¹ * ((massRoot c : ℂ) * (massRoot c : ℂ)) * (massRoot c : ℂ)⁻¹ =
          ((massRoot c : ℂ)⁻¹ * (massRoot c : ℂ)) *
            ((massRoot c : ℂ) * (massRoot c : ℂ)⁻¹) := by ring
      _ = 1 := by simp [hn]
  · simp [h]

theorem normalized_exists :
    ∃ K : Fin 27 → V, (∀ k, IO (K k)) ∧ choi K = normalizedChoi := by
  refine ⟨fun k => scaledVec (fun c => (massRoot c)⁻¹) (rawK k),
    fun k => scaled_io _ _ (rawK_io k), ?_⟩
  rw [scaled_choi, rawK_choi, normalizedChoi]

theorem unscale_normalized : scaledChoi massRoot normalizedChoi = actualChoi := by
  ext z w
  change (massRoot z.2 : ℂ) *
      ((↑((massRoot z.2)⁻¹) : ℂ) * actualChoi z w * (↑((massRoot w.2)⁻¹) : ℂ)) *
      (massRoot w.2 : ℂ) = actualChoi z w
  push_cast
  have hz : (massRoot z.2 : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne z.2
  have hw : (massRoot w.2 : ℂ) ≠ 0 := by exact_mod_cast massRoot_ne w.2
  calc
    (massRoot z.2 : ℂ) * ((massRoot z.2 : ℂ)⁻¹ * actualChoi z w * (massRoot w.2 : ℂ)⁻¹) *
      (massRoot w.2 : ℂ) =
      ((massRoot z.2 : ℂ) * (massRoot z.2 : ℂ)⁻¹) *
        actualChoi z w * ((massRoot w.2 : ℂ)⁻¹ * (massRoot w.2 : ℂ)) := by ring
    _ = _ := by simp [hz,hw]

/-- Explicit trace-preserving incoherent Choi matrix with exact restricted Kraus rank 27. -/
theorem normalized_io_lower {ι : Type*} [Fintype ι] (K : ι → V)
    (hIO : ∀ k, IO (K k)) (hJ : choi K = normalizedChoi) :
    27 ≤ Fintype.card ι := by
  apply actualChoi_io_lower (fun k => scaledVec massRoot (K k))
    (fun k => scaled_io _ _ (hIO k))
  rw [scaled_choi, hJ, unscale_normalized]

end D5.S3.Quantum.Recovery.ExactResource.QutritKrausSupport
