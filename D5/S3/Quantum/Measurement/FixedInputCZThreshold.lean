/- GID: D5/S3/Quantum/Measurement/FixedInputCZThreshold
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/FixedInputCZThreshold
   mirror-E: none(waiver:arbitrary-finite-kraus-count)
   anchors: []
   utility: none
   digest: Eight complementary CZ truth-table probabilities have a sharp threshold for a fixed input's ideal graph-state fidelity. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Omega original.

Kraus matrices use the XX basis on input and its image under CZ on output.
The eight XZ/ZX probes are superpositions of the two ends of the four
square edges. The fixed input is the zeroth XX basis vector |++>. -/
noncomputable section
open scoped BigOperators
namespace D5.S3.Quantum.Measurement.FixedInputCZThreshold

abbrev Gate := Matrix (Fin 4) (Fin 4) ℂ
abbrev Ray := Fin 4 → ℂ
variable {n : ℕ}

/-- Unit column norms and orthogonal columns in the stacked Kraus isometry. -/
def Complete (K : Fin n → Gate) : Prop :=
  (∀ i, ∑ k, ∑ o, Complex.normSq (K k o i) = 1) ∧
  ∀ i j, i ≠ j → ∑ k, ∑ o, star (K k o i) * K k o j = 0

/-- Unnormalized ray with squared norm two for a pair of distinct paths. -/
def edgeRay (i j : Fin 4) (s : ℂ) : Ray :=
  fun z => (if z = i then 1 else 0) + (if z = j then s else 0)

/-- The normalized projector probability for the indicated prepared ray
and its ideal CZ output. Both unnormalized rays have squared norm two. -/
def success (K : Fin n → Gate) (v : Ray) : ℝ :=
  ∑ k, Complex.normSq ((∑ o, ∑ i, star (v o) * K k o i * v i) / 2)

def pairScore (K : Fin n → Gate) (i j : Fin 4) : ℝ :=
  success K (edgeRay i j 1) + success K (edgeRay i j (-1))

/-- Sum of the XZ and ZX means. Each table contains four equally weighted trials. -/
def score (K : Fin n → Gate) : ℝ :=
  (pairScore K 0 1 + pairScore K 2 3 + pairScore K 0 2 + pairScore K 1 3) / 4

def fixedFidelity (K : Fin n → Gate) : ℝ := ∑ k, Complex.normSq (K k 0 0)

private def edge (K : Gate) (i j : Fin 4) : ℝ :=
  Complex.normSq (K i i + K j j) + Complex.normSq (K i j + K j i)

private theorem contract_edge (K : Gate) (i j : Fin 4) (s : ℂ) :
    (∑ o, ∑ l, star (edgeRay i j s o) * K o l * edgeRay i j s l) =
    K i i + s * K i j + star s * K j i + star s * K j j * s := by
  classical
  simp [edgeRay, apply_ite (starRingEnd ℂ), add_mul, mul_add, Finset.sum_add_distrib, mul_comm, mul_left_comm]
  ring

private theorem signs (x y : ℂ) :
    2 * (Complex.normSq ((x+y)/2) + Complex.normSq ((x-y)/2)) =
    Complex.normSq x + Complex.normSq y := by
  simp [Complex.normSq_apply]
  ring

private theorem pair_identity (K : Fin n → Gate) (i j : Fin 4) :
    2 * pairScore K i j = ∑ k, edge (K k) i j := by
  unfold pairScore success
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [contract_edge, star_one, star_neg, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  convert signs (K k i i + K k j j) (K k i j + K k j i) using 2 <;> simp [edge]
  ring_nf

private theorem weighted (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    Complex.normSq (x+y) ≤ (1+v/u)*Complex.normSq x + (1+u/v)*Complex.normSq y := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  field_simp
  nlinarith [sq_nonneg (v*x.re-u*y.re), sq_nonneg (v*x.im-u*y.im)]

/-- Positive amplitudes and the stationarity equation for the two active matchings. -/
structure Calibration where
  a : ℝ
  c : ℝ
  e : ℝ
  ha : 0 < a
  hc : 0 < c
  he : 0 < e
  ha2 : a^2 = 1/2
  hce : c^2 + e^2 = 1
  he_half : e < 1/2
  balance : 1 + 1/(2*e) = 2 + (1+a)/c

def threshold (p : Calibration) : ℝ :=
  ((p.a+p.c)^2+(1+p.c)^2+(1/2+p.e)^2)/4

private def column (K : Gate) (i : Fin 4) : ℝ := ∑ o, Complex.normSq (K o i)
private def l0 (p : Calibration) := 1+2*p.e
private def l1 (p : Calibration) := 1+1/(2*p.e)
private def l3 (p : Calibration) := 2+2*p.c
private def extra (p : Calibration) := 2+2*p.c/p.a-l0 p

private theorem extra_pos (p : Calibration) : 0 < extra p := by
  unfold extra l0
  have := p.he_half
  have hp : 0 < 2*p.c/p.a := div_pos (mul_pos (by norm_num) p.hc) p.ha
  linarith

private theorem one_branch (p : Calibration) (K : Gate) :
    edge K 0 1 + edge K 2 3 + edge K 0 2 + edge K 1 3 ≤
    l0 p * column K 0 + l1 p * column K 1 + l1 p * column K 2 +
    l3 p * column K 3 + extra p * Complex.normSq (K 0 0) := by
  have ha := p.ha
  have hc := p.hc
  have he := p.he
  have he' := p.he_half
  have hmid : 2 ≤ l1 p := by
    unfold l1
    have h : 1 ≤ 1/(2*p.e) := (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith
  have htop : 2 ≤ l3 p := by unfold l3; linarith
  have h0 : 0 ≤ l0 p := by unfold l0; positivity
  have h1 : 0 ≤ l1 p := by linarith
  have h3 : 0 ≤ l3 p := by linarith
  have diag0 : (1+p.c/p.a)+(1+p.c/p.a) = l0 p + extra p := by
    unfold extra; ring
  have diag1 : (1+p.a/p.c)+(1+1/p.c) = l1 p := by
    rw [l1, p.balance]; ring
  have diag3 : (1+p.c/1)+(1+p.c/1) = l3 p := by unfold l3; ring
  have activeA : 1+p.e/(1/2) = l0 p := by unfold l0; ring
  have activeB : 1+(1/2)/p.e = l1 p := by unfold l1; ring
  have diagEdge (i j : Fin 4) (u v : ℝ) (hu : 0<u) (hv : 0<v) :=
    weighted u v hu hv (K i i) (K j j)
  have act (j : Fin 4) := weighted (1/2) p.e (by norm_num) he (K j 0) (K 0 j)
  have pass (i : Fin 4) :
      Complex.normSq (K i 3 + K 3 i) ≤ l3 p * Complex.normSq (K i 3) +
          l1 p * Complex.normSq (K 3 i) := by
    have h := weighted 1 1 (by norm_num) (by norm_num) (K i 3) (K 3 i)
    norm_num at h
    linarith [mul_le_mul_of_nonneg_right htop (Complex.normSq_nonneg (K i 3)),
      mul_le_mul_of_nonneg_right hmid (Complex.normSq_nonneg (K 3 i))]
  have a1 := act 1
  have a2 := act 2
  rw [activeA, activeB, add_comm (K 1 0)] at a1
  rw [activeA, activeB, add_comm (K 2 0)] at a2
  have h := add_le_add (add_le_add (add_le_add (diagEdge 0 1 p.a p.c ha hc) a1)
      (add_le_add (diagEdge 2 3 p.c 1 hc (by norm_num)) (pass 2)))
    (add_le_add (add_le_add (diagEdge 0 2 p.a p.c ha hc) a2)
      (add_le_add (diagEdge 1 3 p.c 1 hc (by norm_num)) (pass 1)))
  unfold edge column
  simp only [Fin.sum_univ_four]
  have z0 := mul_nonneg h0 (Complex.normSq_nonneg (K 3 0))
  have z1 := mul_nonneg h1 (Complex.normSq_nonneg (K 2 1))
  have z2 := mul_nonneg h1 (Complex.normSq_nonneg (K 1 2))
  have z3 := mul_nonneg h3 (Complex.normSq_nonneg (K 0 3))
  linarith only [h,z0,z1,z2,z3,
    congrArg (fun t : ℝ => t * Complex.normSq (K 0 0)) diag0,
    congrArg (fun t : ℝ => t * Complex.normSq (K 1 1)) diag1,
    congrArg (fun t : ℝ => t * Complex.normSq (K 2 2)) diag1,
    congrArg (fun t : ℝ => t * Complex.normSq (K 3 3)) diag3]

private theorem dual_value (p : Calibration) :
    l0 p + 2*l1 p + l3 p + extra p/2 = 8*threshold p := by
  have diag : (l0 p+extra p)*p.a^2+2*l1 p*p.c^2+l3 p =
      2*(p.a+p.c)^2+2*(1+p.c)^2 := by
    unfold extra l1 l3
    rw [p.balance]
    field_simp [p.ha.ne', p.hc.ne']
    ring
  have active : l0 p/2+2*l1 p*p.e^2=2*(1/2+p.e)^2 := by
    unfold l0 l1
    field_simp [p.he.ne']
    ring
  rw [p.ha2] at diag
  have unit := congrArg (fun t : ℝ => 2*l1 p*t) p.hce
  unfold threshold
  linarith only [diag,active,unit]

/-- Upper bound on the eight-probe score if the bare |++> output has
overlap at most one half with its ideal graph state. -/
theorem score_le (p : Calibration) (K : Fin n → Gate) (htp : Complete K)
    (hf : fixedFidelity K ≤ 1/2) : score K ≤ threshold p := by
  have hm := Finset.sum_le_sum (fun (k : Fin n) (_ : k ∈ Finset.univ) => one_branch p (K k))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, column, htp.1, mul_one] at hm
  have h := mul_le_mul_of_nonneg_left hf (extra_pos p).le
  unfold fixedFidelity at h
  have p01 := pair_identity K 0 1
  have p23 := pair_identity K 2 3
  have p02 := pair_identity K 0 2
  have p13 := pair_identity K 1 3
  unfold score
  linarith only [hm,h,p01,p23,p02,p13,dual_value p]

/-- Dressed Kraus amplitudes of the attaining physical CZ channel. -/
def attainer (p : Calibration) (k : Fin 3) : Gate :=
  match k with
  | 0 => fun o i => if o = i then ![(p.a : ℂ),p.c,p.c,1] i else 0
  | 1 => fun o i => if o=1 ∧ i=0 then 1/2 else if o=0 ∧ i=1 then p.e else 0
  | 2 => fun o i => if o=2 ∧ i=0 then 1/2 else if o=0 ∧ i=2 then p.e else 0

private theorem attain_complete (p : Calibration) : Complete (attainer p) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [attainer, Fin.sum_univ_three, Fin.sum_univ_four,
      Complex.normSq_apply, ← sq] <;> linarith [p.ha2,p.hce]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [attainer, Fin.sum_univ_three, Fin.sum_univ_four] at *

private theorem attain_fidelity (p : Calibration) : fixedFidelity (attainer p) = 1/2 := by
  norm_num [fixedFidelity, attainer, Fin.sum_univ_three, Complex.normSq_apply, ← sq, p.ha2]

private theorem attain_score (p : Calibration) : score (attainer p) = threshold p := by
  have recover (i j : Fin 4) : pairScore (attainer p) i j =
      (∑ k, edge (attainer p k) i j)/2 := by linarith [pair_identity (attainer p) i j]
  simp only [score,recover,Fin.sum_univ_three,edge,attainer,threshold]
  norm_num [Complex.normSq_apply]
  ring

/-- The output density of the bare input in the physical CZ image of the XX basis. -/
def fixedOutput (K : Fin n → Gate) : Gate :=
  fun o i => ∑ k, K k o 0 * star (K k i 0)

/-- In the CZ image basis these are the four product rays |0+>, |1->,
|+0> and |-1>, written with squared norm two. -/
def productMixture : Gate :=
  fun o i => (edgeRay 0 1 1 o * star (edgeRay 0 1 1 i)
    + edgeRay 0 1 (-1) o * star (edgeRay 0 1 (-1) i)
    + edgeRay 0 2 1 o * star (edgeRay 0 2 1 i)
    + edgeRay 0 2 (-1) o * star (edgeRay 0 2 (-1) i))/8

private theorem attain_output (p : Calibration) : fixedOutput (attainer p) = productMixture := by
  have ha : (p.a : ℂ)^2=1/2 := by
    rw [← Complex.ofReal_pow, p.ha2]; norm_num
  ext o i
  fin_cases o <;> fin_cases i <;>
    norm_num [fixedOutput,attainer,productMixture,edgeRay,Fin.sum_univ_three,← sq,ha,map_ofNat]

/-- The maximum score over all complete Kraus preparations with fixed graph
fidelity at most one half is attained by a channel with an explicit
four-product-ray output. -/
theorem fixed_input_sharp (p : Calibration) :
    IsGreatest {s : ℝ | ∃ (n : ℕ) (K : Fin n → Gate),
      Complete K ∧ fixedFidelity K ≤ 1/2 ∧ score K = s} (threshold p) ∧
    fixedOutput (attainer p) = productMixture := by
  refine ⟨⟨⟨3,attainer p,attain_complete p,(attain_fidelity p).le,attain_score p⟩,?_⟩,
    attain_output p⟩
  rintro s ⟨n,K,hk,hf,rfl⟩
  exact score_le p K hk hf

/-- The optimality equations have a positive solution before the half-amplitude endpoint. -/
theorem calibration_exists : Nonempty Calibration := by
  let a := Real.sqrt (1/2)
  have ha : 0<a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a^2=1/2 := Real.sq_sqrt (by norm_num)
  let f (x : ℝ) := Real.sqrt (1-x^2)*(1-2*x)-2*x*(1+a)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have f0 : f 0 = 1 := by norm_num [f]
  have f1 : f (1/2) = -(1+a) := by norm_num [f]
  obtain ⟨e,he,hf⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num)
    cf.continuousOn (show 0 ∈ Set.Icc (f (1/2)) (f 0) by rw [f0,f1]; constructor <;> linarith)
  have he0 : 0 < e := lt_of_le_of_ne he.1 (by rintro rfl; linarith)
  have he1 : e < 1/2 := lt_of_le_of_ne he.2 (by rintro rfl; linarith)
  have hc0 : 0 < 1-e^2 := by nlinarith [mul_pos he0 (sub_pos.mpr he1)]
  let c := Real.sqrt (1-e^2)
  have hc : 0<c := Real.sqrt_pos.2 hc0
  have hc2 : c^2=1-e^2 := Real.sq_sqrt hc0.le
  change c*(1-2*e)-2*e*(1+a)=0 at hf
  exact ⟨⟨a,c,e,ha,hc,he0,ha2,by linarith,he1,by field_simp; linarith⟩⟩

/-- Coordinates of a computational-basis product ket in the CZ image of
the XX basis. The minus sign on the computational |11> amplitude is the CZ phase. -/
def productRay (u v : Fin 2 → ℂ) : Ray := fun i =>
  let x := u 0 * v 0
  let y := u 0 * v 1
  let z := u 1 * v 0
  let w := u 1 * v 1
  ![x+y+z-w, x-y+z+w, x+y-z+w, x-y-z-w] i / 2

def UnitQubit (u : Fin 2 → ℂ) : Prop := Complex.normSq (u 0) + Complex.normSq (u 1) = 1

/-- Physical separability in the two computational qubits, expressed in the output basis. -/
def Separable (ρ : Gate) : Prop := ∃ (m : ℕ) (w : Fin m → ℝ) (u v : Fin m → Fin 2 → ℂ),
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧ (∀ j, UnitQubit (u j) ∧ UnitQubit (v j)) ∧
  ∀ o i, ρ o i = ∑ j, w j * productRay (u j) (v j) o * star (productRay (u j) (v j) i)

/-- For one product ket the two complementary graph probabilities in this
identity sum to half the product of the two local squared norms. -/
private theorem product_overlap (u v : Fin 2 → ℂ) (hu : UnitQubit u) (hv : UnitQubit v) :
    Complex.normSq (productRay u v 0) ≤ 1/2 := by
  have h : 2*(Complex.normSq (productRay u v 0)+
      Complex.normSq ((star (u 1)*(v 0+v 1)-star (u 0)*(v 0-v 1))/2)) =
      (Complex.normSq (u 0)+Complex.normSq (u 1)) *
      (Complex.normSq (v 0)+Complex.normSq (v 1)) := by
    simp [productRay,Complex.normSq_apply]
    ring
  rw [show Complex.normSq (u 0)+Complex.normSq (u 1)=1 from hu,
      show Complex.normSq (v 0)+Complex.normSq (v 1)=1 from hv] at h
  linarith [Complex.normSq_nonneg ((star (u 1)*(v 0+v 1)-star (u 0)*(v 0-v 1))/2)]

private theorem separable_overlap (K : Fin n → Gate) (hs : Separable (fixedOutput K)) :
    fixedFidelity K ≤ 1/2 := by
  obtain ⟨m,w,u,v,hw,hw1,hn,hm⟩ := hs
  have eq := congrArg Complex.re (hm 0 0)
  have sq (z : ℂ) : z*star z=(Complex.normSq z : ℂ) := by
    exact Complex.mul_conj z
  simp only [fixedOutput] at eq
  simp only [mul_assoc,sq,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re] at eq
  calc
    fixedFidelity K = ∑ j, w j * Complex.normSq (productRay (u j) (v j) 0) := eq
    _ ≤ ∑ j, w j*(1/2) := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (product_overlap _ _ (hn j).1 (hn j).2) (hw j))
    _ = 1/2 := by rw [← Finset.sum_mul,hw1,one_mul]

private theorem mixture_separable (p : Calibration) : Separable productMixture := by
  let zero : Fin 2 → ℂ := ![1,0]
  let one : Fin 2 → ℂ := ![0,1]
  let plus : Fin 2 → ℂ := ![(p.a : ℂ),p.a]
  let minus : Fin 2 → ℂ := ![(p.a : ℂ),-p.a]
  let u := ![zero,one,plus,minus]
  let v := ![plus,minus,zero,one]
  refine ⟨4,fun _ => 1/4,u,v,by intro j; norm_num,by norm_num,?_,?_⟩
  · intro j
    fin_cases j <;>
      norm_num [u,v,zero,one,plus,minus,UnitQubit,Complex.normSq_apply,← sq,p.ha2]
  · have ha : (p.a : ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,p.ha2]; norm_num
    intro o i
    fin_cases o <;> fin_cases i <;>
      norm_num [u,v,zero,one,plus,minus,Fin.sum_univ_four,productMixture,edgeRay,productRay,
        map_ofNat] <;> ring_nf <;> rw [ha] <;> norm_num

/-- Exact operational boundary. A physical two-qubit CZ experiment whose
eight-probe score exceeds this maximum certifies entanglement of the bare
|++> output. The three-Kraus attainer gives a separable state at equality. -/
theorem separable_fixed_input_sharp :
    ∃ p : Calibration, IsGreatest {s : ℝ | ∃ (n : ℕ) (K : Fin n → Gate),
      Complete K ∧ Separable (fixedOutput K) ∧ score K = s} (threshold p) ∧
      Complete (attainer p) ∧ score (attainer p) = threshold p ∧
      fixedOutput (attainer p) = productMixture := by
  obtain ⟨p⟩ := calibration_exists
  have hs : Separable (fixedOutput (attainer p)) := (attain_output p) ▸ mixture_separable p
  refine ⟨p,⟨⟨3,attainer p,attain_complete p,hs,attain_score p⟩,?_⟩,
    attain_complete p,attain_score p,attain_output p⟩
  rintro s ⟨n,K,hk,hs,rfl⟩
  exact score_le p K hk (separable_overlap K hs)

end D5.S3.Quantum.Measurement.FixedInputCZThreshold
