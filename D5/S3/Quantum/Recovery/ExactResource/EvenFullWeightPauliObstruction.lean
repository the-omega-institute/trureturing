/- GID: D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Full-weight even-qubit tensor Pauli matrices cannot realize a logical Pauli algebra. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.ExactResource.EvenFullWeightPauliObstruction

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BitStrings (m : ℕ) := Fin m → Fin 2
abbrev QMat (m : ℕ) := Matrix (BitStrings m) (BitStrings m) ℂ

/-- Literal single-qubit matrices in the X,Y,Z convention (Y = iXZ). -/
def localPauli : Fin 3 → QubitMatrix :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]
def localY : QubitMatrix := localPauli 1

theorem localY_square : localY * localY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [localY,localPauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]

theorem local_spin_flip (r : Fin 3) :
    localY * (localPauli r)ᵀ * localY = -localPauli r := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp only [localY,localPauli,Matrix.mul_apply,Matrix.transpose_apply, Fin.sum_univ_two] <;>
    norm_num [Complex.I_mul_I]

/-- Tensor factors represented directly as a matrix on bit strings. -/
def tensor {m : ℕ} (A : Fin m → QubitMatrix) : QMat m :=
  fun i j => ∏ r, A r (i r) (j r)

theorem tensor_mul {m : ℕ} (A B : Fin m → QubitMatrix) :
    tensor A * tensor B = tensor (fun r => A r * B r) := by
  ext i j
  simp only [Matrix.mul_apply,tensor]
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin m) (k : Fin 2) => A r (i r) k * B r k (j r))).symm

theorem tensor_transpose {m : ℕ} (A : Fin m → QubitMatrix) :
    (tensor A)ᵀ = tensor (fun r => (A r)ᵀ) := by rfl

theorem tensor_one (m : ℕ) : tensor (fun _ : Fin m => (1 : QubitMatrix)) = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor]
  · have hex : ∃ r, i r ≠ j r := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨r,hr⟩ := hex
    have hp : (∏ s : Fin m, (1 : QubitMatrix) (i s) (j s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    change (∏ s : Fin m, (1 : QubitMatrix) (i s) (j s)) = (1 : QMat m) i j
    rw [hp]
    simp [h]

theorem tensor_neg_even {m : ℕ} (hm : Even m) (A : Fin m → QubitMatrix) :
    tensor (fun r => -A r) = tensor A := by
  ext i j
  calc
    tensor (fun r => -A r) i j = ∏ r : Fin m, (-1:ℂ)*A r (i r) (j r) := by
      simp only [tensor,Matrix.neg_apply,neg_one_mul]
    _ = tensor A i j := by rw [Finset.prod_mul_distrib]; simp [tensor,hm.neg_pow (1:ℂ)]

def tensorY (m : ℕ) : QMat m := tensor (fun _ => localY)
def fullPauli {m : ℕ} (p : Fin m → Fin 3) : QMat m :=
  tensor (fun r => localPauli (p r))

def spinFlip {m : ℕ} (M : QMat m) : QMat m := tensorY m * Mᵀ * tensorY m

theorem tensorY_square (m : ℕ) : tensorY m * tensorY m = 1 := by
  rw [tensorY,tensor_mul]
  simp [localY_square,tensor_one]

theorem spinFlip_mul {m : ℕ} (A B : QMat m) :
    spinFlip (A * B) = spinFlip B * spinFlip A := by
  unfold spinFlip
  rw [Matrix.transpose_mul]
  calc
    tensorY m * (Bᵀ * Aᵀ) * tensorY m =
      tensorY m * Bᵀ * (tensorY m * tensorY m) * Aᵀ * tensorY m := by
        rw [tensorY_square, mul_one]
        simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

theorem spinFlip_smul {m : ℕ} (c : ℂ) (A : QMat m) :
    spinFlip (c • A) = c • spinFlip A := by
  simp [spinFlip,Matrix.transpose_smul]

theorem spinFlip_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QMat m) :
    spinFlip (∑ i ∈ s, f i) = ∑ i ∈ s, spinFlip (f i) := by
  simp [spinFlip,Matrix.transpose_sum,Matrix.mul_sum,Matrix.sum_mul]

/-- Every actual full-weight Pauli tensor is fixed at even m. -/
theorem fullPauli_fixed_even {m : ℕ} (hm : Even m) (p : Fin m → Fin 3) :
    spinFlip (fullPauli p) = fullPauli p := by
  unfold spinFlip fullPauli tensorY
  rw [tensor_transpose,tensor_mul,tensor_mul]
  simp only [local_spin_flip]
  exact tensor_neg_even hm _

def InFullPauliSpan {m : ℕ} (A : QMat m) : Prop :=
  ∃ c : (Fin m → Fin 3) → ℂ, A = ∑ p, c p • fullPauli p

theorem fixed_of_fullPauliSpan {m : ℕ} (hm : Even m) (A : QMat m)
    (h : InFullPauliSpan A) : spinFlip A = A := by
  obtain ⟨c,rfl⟩ := h
  rw [spinFlip_sum]
  simp [spinFlip_smul,fullPauli_fixed_even hm]

/-- The even full-weight span contains no logical Pauli triple with a nonzero third operator. -/
theorem no_even_fullweight_triple {m : ℕ} (hm : Even m) (A B C : QMat m)
    (hA : InFullPauliSpan A) (hB : InFullPauliSpan B) (hC : InFullPauliSpan C)
    (hab : A * B = Complex.I • C) (hba : B * A = -(Complex.I • C)) :
    C = 0 := by
  have hh := congrArg spinFlip hab
  rw [spinFlip_mul,fixed_of_fullPauliSpan hm _ hA,
      fixed_of_fullPauliSpan hm _ hB,spinFlip_smul,fixed_of_fullPauliSpan hm _ hC, hba] at hh
  have hz : Complex.I • C = 0 := by
    have hh2 : Complex.I • C + Complex.I • C = 0 := by
      calc
        _ = -(Complex.I • C) + Complex.I • C := congrArg (fun x => x + Complex.I • C) hh.symm
        _ = 0 := neg_add_cancel _
    have he : (2:ℂ) • (Complex.I • C) = 0 := by simpa [two_smul] using hh2
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero

/-- An actual nonzero logical Pauli algebra cannot be supported in the even full-weight span. -/
theorem no_even_fullweight_logical_pauli {m : ℕ} (hm : Even m) (A B C : QMat m)
    (hA : InFullPauliSpan A) (hB : InFullPauliSpan B) (hC : InFullPauliSpan C)
    (hab : A * B = Complex.I • C) (hba : B * A = -(Complex.I • C))
    (hc : C * C = 1) : False := by
  have hz := no_even_fullweight_triple hm A B C hA hB hC hab hba
  rw [hz,zero_mul] at hc
  have hentry := congrFun (congrFun hc (fun _ => 0)) (fun _ => 0)
  simp at hentry


/-! Direct partial-trace bridge, without any Pauli-basis expansion assumption. -/
def flip (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

theorem flip_flip (i : Fin 2) : flip (flip i) = i := by fin_cases i <;> decide
theorem flip_ne (i : Fin 2) : flip i ≠ i := by fin_cases i <;> decide

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

def complement {m : ℕ} (i : BitStrings m) : BitStrings m := fun r => flip (i r)

theorem complement_involution {m : ℕ} (i : BitStrings m) :
    complement (complement i) = i := by funext r; exact flip_flip _

def phase {m : ℕ} (i : BitStrings m) : ℂ :=
  ∏ r, localY (i r) (flip (i r))

theorem localY_zero_unless_flip (i j : Fin 2) (h : j ≠ flip i) : localY i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [flip] at h
  all_goals norm_num [localY,localPauli]

theorem tensorY_entry {m : ℕ} (i j : BitStrings m) :
    tensorY m i j = if j = complement i then phase i else 0 := by
  classical
  by_cases h : j = complement i
  · subst j; simp [tensorY,tensor,phase,complement]
  · have hex : ∃ r, j r ≠ flip (i r) := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨r,hr⟩ := hex
    have hz : tensorY m i j = 0 := Finset.prod_eq_zero (Finset.mem_univ r) (localY_zero_unless_flip _ _ hr)
    simp [h,hz]

theorem spinFlip_entry {m : ℕ} (M : QMat m) (i j : BitStrings m) :
    spinFlip M i j = phase i * M (complement j) (complement i) * phase (complement j) := by
  classical
  have hleft (k : BitStrings m) :
      (tensorY m * Mᵀ) i k = phase i * M k (complement i) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,tensorY_entry]
    simp [ite_mul]
  have hrev (k : BitStrings m) : j = complement k ↔ k = complement j := by
    constructor
    · intro h; rw [h,complement_involution]
    · intro h; rw [h,complement_involution]
  unfold spinFlip
  simp only [Matrix.mul_apply,hleft,tensorY_entry,hrev]
  simp [mul_ite]

/-- Vanishing of each single-site partial trace, in actual bit-string matrix coordinates. -/
def TracesZero {m : ℕ} (M : QMat m) : Prop :=
  ∀ (r : Fin m) (i j : BitStrings m),
     ∑ b : Fin 2, M (Function.update i r b) (Function.update j r b) = 0

theorem flip_equal_site {m : ℕ} (M : QMat m) (h : TracesZero M)
    (r : Fin m) (i j : BitStrings m) (he : i r = j r) :
    M (Function.update i r (flip (i r))) (Function.update j r (flip (j r))) = -M i j := by
  have hh := h r i j
  rw [Fin.sum_univ_two] at hh
  obtain hc|hc := fin2_cases (i r)
  · have hd : j r = 0 := he.symm.trans hc
    have hu : Function.update i r 0 = i := by rw [← hc,Function.update_eq_self]
    have hv : Function.update j r 0 = j := by rw [← hd,Function.update_eq_self]
    rw [hu,hv] at hh
    rw [hc,hd]
    norm_num [flip]
    exact eq_neg_of_add_eq_zero_right hh
  · have hd : j r = 1 := he.symm.trans hc
    have hu : Function.update i r 1 = i := by rw [← hc,Function.update_eq_self]
    have hv : Function.update j r 1 = j := by rw [← hd,Function.update_eq_self]
    rw [hu,hv] at hh
    rw [hc,hd]
    norm_num [flip]
    exact eq_neg_of_add_eq_zero_left hh

def flipOn {m : ℕ} (s : Finset (Fin m)) (i : BitStrings m) : BitStrings m :=
  fun r => if r ∈ s then flip (i r) else i r

theorem flipOn_insert {m : ℕ} (s : Finset (Fin m)) (r : Fin m) (i : BitStrings m) :
    flipOn (insert r s) i = Function.update (flipOn s i) r (flip (i r)) := by
  funext j
  by_cases hj : j=r
  · subst j; simp [flipOn]
  · simp [flipOn,hj,Function.update_of_ne]

theorem flips_of_equal_sites {m : ℕ} (M : QMat m) (h : TracesZero M)
    (i j : BitStrings m) (s : Finset (Fin m))
    (hs : ∀ r ∈ s, i r = j r) :
    M (flipOn s i) (flipOn s j) = (-1:ℂ)^s.card * M i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hi : flipOn ∅ i = i := by funext r; simp [flipOn]
    have hj : flipOn ∅ j = j := by funext r; simp [flipOn]
    simp [hi,hj]
  | @insert r s hr ih =>
    have hi : flipOn s i r = i r := by simp [flipOn,hr]
    have hj : flipOn s j r = j r := by simp [flipOn,hr]
    have he : flipOn s i r = flipOn s j r := by rw [hi,hj]; exact hs r (Finset.mem_insert_self r s)
    have hh := flip_equal_site M h r (flipOn s i) (flipOn s j) he
    rw [hi,hj,← flipOn_insert,← flipOn_insert] at hh
    rw [hh,ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)),Finset.card_insert_of_notMem hr,pow_succ]
    ring

theorem flipOn_eq_complement {m : ℕ} (i j : BitStrings m) :
    flipOn (Finset.univ.filter (fun r => i r=j r)) i = complement j := by
  funext r
  by_cases h : i r=j r
  · simp [flipOn,h,complement]
  · simp [flipOn,h,complement]
    rcases fin2_cases (i r) with hi|hi <;> rcases fin2_cases (j r) with hj|hj <;> simp [hi,hj,flip] at h ⊢

theorem phase_product {m : ℕ} (i j : BitStrings m) :
    phase i * phase (complement j) = (-1:ℂ)^(Finset.univ.filter (fun r => i r≠j r)).card := by
  unfold phase complement
  rw [← Finset.prod_mul_distrib]
  have hl (r : Fin m) :
      localY (i r) (flip (i r))*localY (flip (j r)) (flip (flip (j r))) =
          if i r = j r then 1 else (-1:ℂ) := by
    rcases fin2_cases (i r) with hi|hi <;> rcases fin2_cases (j r) with hj|hj <;>
      norm_num [flip,localY,localPauli,hi,hj,Complex.I_mul_I]
  calc
    _ = ∏ r : Fin m, if i r ≠ j r then (-1:ℂ) else 1 := by
      apply Finset.prod_congr rfl
      intro r _
      rw [hl]
      by_cases h : i r=j r <;> simp [h]
    _ = _ := by
      rw [← Finset.prod_filter (fun r : Fin m => i r ≠ j r) (fun _ => (-1:ℂ))]
      rw [Finset.prod_const]

/-- A matrix with zero trace over every single site has even spin parity. -/
theorem fixed_of_zero_partial_traces {m : ℕ} (hm : Even m) (M : QMat m)
    (h : TracesZero M) : spinFlip M = M := by
  classical
  ext i j
  let eqs := Finset.univ.filter (fun r : Fin m => i r=j r)
  let nes := Finset.univ.filter (fun r : Fin m => i r≠j r)
  have hf := flips_of_equal_sites M h i j eqs (fun r hr => (Finset.mem_filter.mp hr).2)
  rw [show flipOn eqs i = complement j from flipOn_eq_complement i j,
      show flipOn eqs j = complement i by
        have he : eqs = Finset.univ.filter (fun r => j r = i r) := by
          ext r
          simp [eqs,eq_comm]
        rw [he]
        exact flipOn_eq_complement j i] at hf
  have hcards : eqs.card + nes.card = m := by
    have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun r => i r=j r)
    simpa [eqs,nes] using hc
  rw [spinFlip_entry,hf]
  calc
    phase i * ((-1:ℂ)^eqs.card*M i j) * phase (complement j) =
      (phase i*phase (complement j))*((-1:ℂ)^eqs.card*M i j) := by ring
    _ = M i j := by
      rw [phase_product]
      change (-1:ℂ)^nes.card*((-1:ℂ)^eqs.card*M i j)=M i j
      rw [← mul_assoc,← pow_add,add_comm nes.card eqs.card,hcards,hm.neg_pow (1:ℂ),one_pow,one_mul]

/-- Actual zero partial traces of all logical Pauli operators are impossible on even qubit count. -/
theorem no_even_zero_partial_trace_logical_pauli {m : ℕ} (hm : Even m) (A B C : QMat m)
    (hA : TracesZero A) (hB : TracesZero B) (hC : TracesZero C)
    (hab : A * B = Complex.I • C) (hba : B * A = -(Complex.I • C))
    (hc : C * C = 1) : False := by
  have hh := congrArg spinFlip hab
  rw [spinFlip_mul,fixed_of_zero_partial_traces hm _ hA,
      fixed_of_zero_partial_traces hm _ hB,spinFlip_smul,fixed_of_zero_partial_traces hm _ hC,hba] at hh
  have hz : Complex.I • C = 0 := by
    have hh2 : Complex.I • C + Complex.I • C = 0 := by
      calc
        _ = -(Complex.I • C) + Complex.I • C := congrArg (fun x => x + Complex.I • C) hh.symm
        _ = 0 := neg_add_cancel _
    have he : (2:ℂ) • (Complex.I • C) = 0 := by simpa [two_smul] using hh2
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have hc0 := (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  rw [hc0,zero_mul] at hc
  have hentry := congrFun (congrFun hc (fun _ => 0)) (fun _ => 0)
  simp at hentry


end D5.S3.Quantum.Recovery.ExactResource.EvenFullWeightPauliObstruction
