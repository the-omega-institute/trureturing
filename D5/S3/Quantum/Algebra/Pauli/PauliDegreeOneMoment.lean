/- GID: D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp fourth moment of arbitrary complex degree-one Pauli matrices. -/
import D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The fourth moment of a complex Pauli polynomial of degree at most one is
bounded sharply in every number of qubits. The proof expands centered local
tensor sums and then completes a scalar square. -/

open scoped Matrix BigOperators Kronecker
noncomputable section
namespace D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open D5.S3.Quantum.FiniteDimensional
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence

private def qubitCons (n : ℕ) : (Fin 2 × QubitIndex n) ≃ QubitIndex (n+1) :=
  Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)

private def join {n : ℕ} (D : Matrix (Fin 2) (Fin 2) ℂ)
    (C : RegisterMatrix n) : RegisterMatrix (n+1) :=
  Matrix.reindexAlgEquiv ℂ ℂ (qubitCons n)
    (D ⊗ₖ (1 : RegisterMatrix n) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ C)

private def localPauli (b : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  b 0 • singlePauli 1 + b 1 • singlePauli 2 + b 2 • singlePauli 3

private def localR (b : Fin 3 → ℂ) : ℝ := ∑ k, Complex.normSq (b k)

private def localS (b : Fin 3 → ℂ) : ℂ := ∑ k, (b k)^2

private def centered : (n : ℕ) → (Fin n → Fin 3 → ℂ) → RegisterMatrix n
  | 0, _ => 0
  | n+1, b => join (localPauli (b 0)) (centered n (Fin.tail b))

private def totalR {n : ℕ} (b : Fin n → Fin 3 → ℂ) : ℝ := ∑ i, localR (b i)

private def totalS {n : ℕ} (b : Fin n → Fin 3 → ℂ) : ℂ := ∑ i, localS (b i)

private def totalQ {n : ℕ} (b : Fin n → Fin 3 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (localS (b i))

private lemma local_facts (b : Fin 3 → ℂ) :
    Matrix.trace (localPauli b) = 0 ∧
    Matrix.trace (localPauli b * localPauli b) = 2 * localS b ∧
    Matrix.trace ((localPauli b)ᴴ * localPauli b) = 2 * (localR b : ℂ) ∧
    Matrix.trace ((localPauli b)ᴴ * localPauli b * localPauli b) = 0 ∧
    Matrix.trace (((localPauli b)ᴴ * localPauli b)^2) =
      2 * ((2 * (localR b)^2 - Complex.normSq (localS b) : ℝ) : ℂ) := by
  simp only [localPauli, localR, localS, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp only [singlePauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, pauliMatrix]
  simp only [qubitX, qubitZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two,
    pow_two, map_add, map_mul, Complex.star_def]
  constructor
  · apply Complex.ext <;> simp
  constructor
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  constructor
  · apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  constructor
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

private lemma localR_nonneg (b : Fin 3 → ℂ) : 0 ≤ localR b :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private lemma norm_localS_le (b : Fin 3 → ℂ) : ‖localS b‖ ≤ localR b := by
  calc
    ‖localS b‖ ≤ ∑ k : Fin 3, ‖(b k)^2‖ := norm_sum_le _ _
    _ = localR b := by simp [localR, norm_pow, Complex.normSq_eq_norm_sq]

private lemma trace_reindex {m k : Type*} [Fintype m] [Fintype k]
    (e : m ≃ k) (A : Matrix m m ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => A i i)

private lemma reindex_star {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (e : m ≃ k) (A : Matrix m m ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ e A)ᴴ = Matrix.reindexAlgEquiv ℂ ℂ e Aᴴ :=
  Matrix.conjTranspose_reindex e e A

private lemma trace_star_square {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    Matrix.trace (Aᴴ * Aᴴ) = star (Matrix.trace (A * A)) := by
  rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]

private lemma trace_cubic_star {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) :
    Matrix.trace (Aᴴ * A * Aᴴ) = star (Matrix.trace (Aᴴ * A * A)) := by
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private lemma join_facts {n : ℕ} (D : Matrix (Fin 2) (Fin 2) ℂ)
    (C : RegisterMatrix n) (r R : ℝ) (s S : ℂ) (t T : ℝ)
    (hD : Matrix.trace D = 0)
    (hD2 : Matrix.trace (D * D) = 2 * s)
    (hDr : Matrix.trace (Dᴴ * D) = 2 * (r : ℂ))
    (hD3 : Matrix.trace (Dᴴ * D * D) = 0)
    (hD4 : Matrix.trace ((Dᴴ * D) ^ 2) = 2 * (t : ℂ))
    (hC : Matrix.trace C = 0)
    (hC2 : Matrix.trace (C * C) = (2 : ℂ) ^ n * S)
    (hCr : Matrix.trace (Cᴴ * C) = (2 : ℂ) ^ n * (R : ℂ))
    (hC3 : Matrix.trace (Cᴴ * C * C) = 0)
    (hC4 : Matrix.trace ((Cᴴ * C) ^ 2) = (2 : ℂ) ^ n * (T : ℂ)) :
    Matrix.trace (join D C) = 0 ∧
    Matrix.trace (join D C * join D C) = (2:ℂ)^(n+1)*(s+S) ∧
    Matrix.trace ((join D C)ᴴ * join D C) = (2:ℂ)^(n+1)*((r+R : ℝ) : ℂ) ∧
    Matrix.trace ((join D C)ᴴ * join D C * join D C) = 0 ∧
    Matrix.trace (((join D C)ᴴ * join D C)^2) =
      (2:ℂ)^(n+1)*((t+T+4*r*R : ℝ) + star s*S+s*star S) := by
  classical
  have hDs := trace_star_square D
  have hCs := trace_star_square C
  have hD3s := trace_cubic_star D
  have hC3s := trace_cubic_star C
  simp only [hD2, hC2] at hDs hCs
  simp only [hD3, hC3] at hD3s hC3s
  have hDD : Matrix.trace (D*Dᴴ) = 2*(r : ℂ) := by
    rw [Matrix.trace_mul_comm, hDr]
  have hCC : Matrix.trace (C*Cᴴ) = (2:ℂ)^n*(R : ℂ) := by
    rw [Matrix.trace_mul_comm, hCr]
  have hD4' : Matrix.trace (Dᴴ*D*(Dᴴ*D)) = 2*(t : ℂ) := by
    simpa only [pow_two] using hD4
  have hC4' : Matrix.trace (Cᴴ*C*(Cᴴ*C)) = (2:ℂ)^n*(T : ℂ) := by
    simpa only [pow_two] using hC4
  simp only [join, reindex_star, ← map_mul, ← map_pow]
  simp only [Matrix.coe_reindexAlgEquiv, trace_reindex]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, pow_two, add_mul, mul_add,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one, Matrix.trace_add,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat,
    Matrix.trace_conjTranspose, hD, hD2, hDr, hD3, hD4', hC, hC2, hCr,
    hC3, hC4', hDD, hCC, hDs, hCs, hD3s, hC3s,
    Complex.ofReal_add, Complex.ofReal_mul]
  simp only [Complex.star_def,map_zero,map_mul,map_pow,map_ofNat,
    Complex.ofReal_ofNat]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

private lemma centered_facts (n : ℕ) (b : Fin n → Fin 3 → ℂ) :
    Matrix.trace (centered n b) = 0 ∧
    Matrix.trace (centered n b * centered n b) = (2:ℂ)^n * totalS b ∧
    Matrix.trace ((centered n b)ᴴ * centered n b) = (2:ℂ)^n * (totalR b : ℂ) ∧
    Matrix.trace ((centered n b)ᴴ * centered n b * centered n b) = 0 ∧
    Matrix.trace (((centered n b)ᴴ * centered n b)^2) =
      (2:ℂ)^n * ((2*(totalR b)^2 + Complex.normSq (totalS b) - 2*totalQ b : ℝ) : ℂ) := by
  induction n with
  | zero => simp [centered, totalR, totalS, totalQ]
  | succ n ih =>
    obtain ⟨hD,hD2,hDr,hD3,hD4⟩ := local_facts (b 0)
    obtain ⟨hC,hC2,hCr,hC3,hC4⟩ := ih (Fin.tail b)
    have hj := join_facts (localPauli (b 0)) (centered n (Fin.tail b))
      (localR (b 0)) (totalR (Fin.tail b)) (localS (b 0)) (totalS (Fin.tail b))
      (2*(localR (b 0))^2-Complex.normSq (localS (b 0)))
      (2*(totalR (Fin.tail b))^2+Complex.normSq (totalS (Fin.tail b))-2*totalQ (Fin.tail b))
      hD hD2 hDr hD3 hD4 hC hC2 hCr hC3 hC4
    simp only [totalR, totalS, totalQ, Fin.sum_univ_succ,
      Fin.tail] at hj ⊢
    refine ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,?_⟩
    rw [centered, hj.2.2.2.2]
    congr 1
    apply Complex.ext <;>
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private lemma observable_zero {n : ℕ} : pauliObservable (fun _ : Fin n => 0) = 1 := by
  ext x y
  simp [pauliObservable,singlePauli,pauliMatrix,Matrix.one_apply,
    Fintype.prod_ite_zero,← funext_iff]

private lemma weight_cons {n : ℕ} (k : Fin 4) (p : PauliLabel n) :
    weight (Fin.cons k p) = (if k=0 then 0 else 1) + weight p := by
  simp [weight, Fin.sum_univ_succ]

private lemma weight_pos_of_ne_zero {n : ℕ} (p : PauliLabel n)
    (hp : p ≠ fun _ => 0) : 0 < weight p := by
  classical
  by_contra h
  have hw : weight p = 0 := Nat.eq_zero_of_not_pos h
  apply hp
  funext i
  have hi : (if p i=0 then 0 else 1) ≤ weight p :=
    Finset.single_le_sum (f := fun j => if p j=0 then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hw] at hi
  split_ifs at hi with hp0
  · exact hp0
  · omega

private lemma cutoff_zero_scalar {n : ℕ} (c : PauliLabel n → ℂ)
    (hc : cutoff 0 c) : wordSum c = c (fun _ => 0) • 1 := by
  classical
  unfold wordSum
  rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 4))]
  · rw [observable_zero]
  · intro p _ hp
    rw [hc p (weight_pos_of_ne_zero p hp), zero_smul]
  · simp

private lemma wordSum_cons_entry {n : ℕ} (c : PauliLabel (n + 1) → ℂ)
    (a d : Fin 2) (x y : QubitIndex n) :
    wordSum c (Fin.cons a x) (Fin.cons d y) =
      ∑ k : Fin 4, singlePauli k a d *
        wordSum (fun p => c (Fin.cons k p)) x y := by
  classical
  simp only [wordSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp
    (fun p => c p * pauliObservable p (Fin.cons a x) (Fin.cons d y)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, pauliObservable, Matrix.of_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

private lemma join_scalar {n : ℕ} (a : ℂ)
    (D : Matrix (Fin 2) (Fin 2) ℂ) (C : RegisterMatrix n) :
    join D (a • 1+C) = a • 1+join D C := by
  simp only [join, Matrix.kronecker_add, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, map_add, map_smul, map_one]
  abel

private lemma degree_one_decomposition {n : ℕ} (B : RegisterMatrix n)
    (hB : HasDegree 1 B) :
    ∃ (a : ℂ) (b : Fin n → Fin 3 → ℂ), B = a • 1 + centered n b := by
  classical
  obtain ⟨c,hc,rfl⟩ := hB
  induction n with
  | zero =>
    refine ⟨c (fun _ => 0), fun i => Fin.elim0 i, ?_⟩
    have h0 : cutoff 0 c := by
      intro p hp
      simp [weight] at hp
    simpa [centered] using cutoff_zero_scalar c h0
  | succ n ih =>
    have hc0 : cutoff 1 (fun p : PauliLabel n => c (Fin.cons 0 p)) := by
      intro p hp
      apply hc
      simpa [weight_cons] using hp
    obtain ⟨a,b,hb⟩ := ih (fun p => c (Fin.cons 0 p)) hc0
    let d : Fin 3 → ℂ := fun k => c (Fin.cons k.succ (fun _ => 0))
    refine ⟨a, Fin.cons d b, ?_⟩
    have hs (k : Fin 4) (hk : k ≠ 0) :
        wordSum (fun p : PauliLabel n => c (Fin.cons k p)) =
          c (Fin.cons k (fun _ => 0)) • 1 := by
      apply cutoff_zero_scalar
      intro p hp
      apply hc
      rw [weight_cons, ite_eq_right hk]
      omega
    have hj : wordSum c = join (localPauli d)
        (wordSum (fun p : PauliLabel n => c (Fin.cons 0 p))) := by
      ext x y
      obtain ⟨⟨u,x⟩,rfl⟩ := (qubitCons n).surjective x
      obtain ⟨⟨v,y⟩,rfl⟩ := (qubitCons n).surjective y
      change wordSum c (Fin.cons u x) (Fin.cons v y) = _
      rw [wordSum_cons_entry]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]
      simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Fin.reduceSucc,
        hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
      simp only [join, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply,
        Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, localPauli,
        d, singlePauli, Matrix.cons_val_zero, pauliMatrix]
      norm_num only [Matrix.cons_val,Fin.reduceSucc]
      ring
    rw [hj, hb, join_scalar]
    simp [centered]

private lemma affine_hasDegree (n : ℕ) (a : ℂ) (b : Fin n → Fin 3 → ℂ) :
    HasDegree 1 (a • 1+centered n b) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => a, ?_, ?_⟩
    · intro p hp
      simp [weight] at hp
    · have hc : cutoff 0 (fun _ : PauliLabel 0 => a) := by
        intro p hp
        simp [weight] at hp
      simpa [centered] using cutoff_zero_scalar (fun _ : PauliLabel 0 => a) hc
  | succ n ih =>
    obtain ⟨c0,hc0,he0⟩ := ih (Fin.tail b)
    let d : Fin 4 → ℂ := ![0,b 0 0,b 0 1,b 0 2]
    let c : PauliLabel (n+1) → ℂ := fun p =>
      if p 0=0 then c0 (Fin.tail p) else if Fin.tail p=(fun _ => 0) then d (p 0) else 0
    have hcons (k : Fin 4) (p : PauliLabel n) :
        c (Fin.cons k p) = if k=0 then c0 p else if p=(fun _ => 0) then d k else 0 := by
      simp [c]
    have hc : cutoff 1 c := by
      intro p hp
      have hp' : p = Fin.cons (p 0) (Fin.tail p) := (Fin.cons_self_tail p).symm
      rw [hp',weight_cons] at hp
      change (if p 0=0 then c0 (Fin.tail p) else
        if Fin.tail p=(fun _ => 0) then d (p 0) else 0)=0
      split_ifs with h0 ht
      · apply hc0
        simpa [h0] using hp
      · have hw : weight (Fin.tail p)=0 := by simp [ht,weight]
        simp [h0,hw] at hp
      · rfl
    have hs (k : Fin 4) (hk : k≠0) :
        wordSum (fun p : PauliLabel n => c (Fin.cons k p)) = d k • 1 := by
      have hcut : cutoff 0 (fun p : PauliLabel n => c (Fin.cons k p)) := by
        intro p hp
        change c (Fin.cons k p)=0
        rw [hcons,ite_eq_right hk,ite_eq_right]
        intro hp0
        simp [hp0,weight] at hp
      rw [cutoff_zero_scalar _ hcut,hcons,ite_eq_right hk,ite_eq_left rfl]
    refine ⟨c,hc,?_⟩
    have h0 : wordSum (fun p : PauliLabel n => c (Fin.cons 0 p)) =
        a • 1+centered n (Fin.tail b) := by
      simpa only [hcons,ite_true] using he0
    rw [centered,← join_scalar]
    ext x y
    obtain ⟨⟨u,x⟩,rfl⟩ := (qubitCons n).surjective x
    obtain ⟨⟨v,y⟩,rfl⟩ := (qubitCons n).surjective y
    change wordSum c (Fin.cons u x) (Fin.cons v y) = _
    rw [wordSum_cons_entry]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Fin.reduceSucc,
      h0,hs 1 (by decide),hs 2 (by decide),hs 3 (by decide)]
    simp only [join,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
      Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.add_apply,
      Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,localPauli,
      d,singlePauli,Matrix.cons_val_zero,Matrix.cons_val,pauliMatrix]
    ring

private lemma shifted_facts {n : ℕ} (a : ℂ) (b : Fin n → Fin 3 → ℂ) :
    Matrix.trace ((a • 1 + centered n b)ᴴ * (a • 1 + centered n b)) =
      (2:ℂ)^n * ((Complex.normSq a + totalR b : ℝ) : ℂ) ∧
    Matrix.trace ((((a • 1 + centered n b)ᴴ * (a • 1 + centered n b))^2)) =
      (2:ℂ)^n * ((Complex.normSq a^2 + 4*Complex.normSq a*totalR b +
        2*(totalR b)^2 + 2*(star a^2 * totalS b).re +
        Complex.normSq (totalS b) - 2*totalQ b : ℝ) : ℂ) := by
  classical
  let C := centered n b
  obtain ⟨h0,h2,hr,h3,h4⟩ := centered_facts n b
  change Matrix.trace C = 0 at h0
  change Matrix.trace (C*C) = _ at h2
  change Matrix.trace (Cᴴ*C) = _ at hr
  change Matrix.trace (Cᴴ*C*C) = _ at h3
  change Matrix.trace ((Cᴴ*C)^2) = _ at h4
  have hs := trace_star_square C
  have h3s := trace_cubic_star C
  have hcomm : Matrix.trace (C*Cᴴ) = (2:ℂ)^n*(totalR b : ℂ) := by
    rw [Matrix.trace_mul_comm, hr]
  have h3' : Matrix.trace (C*Cᴴ*C) = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, h3]
  have h3s' : Matrix.trace (Cᴴ*Cᴴ*C) = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, h3s, h3]
    simp only [Complex.star_def,map_zero]
  have h4' : Matrix.trace (Cᴴ*C*Cᴴ*C) =
      (2:ℂ)^n*((2*(totalR b)^2+Complex.normSq (totalS b)-2*totalQ b : ℝ) : ℂ) := by
    simpa only [pow_two, Matrix.mul_assoc] using h4
  simp only [h2, h3] at hs h3s
  change Matrix.trace ((a • 1+C)ᴴ*(a • 1+C)) = _ ∧
    Matrix.trace (((a • 1+C)ᴴ*(a • 1+C))^2) = _
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pow_two, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
    ← Matrix.mul_assoc, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, smul_eq_mul, Matrix.trace_conjTranspose,
    h0,h2,hr,h3,h4',hs,h3s,hcomm,h3',h3s']
  constructor <;> apply Complex.ext <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_pow] <;> ring

private lemma scalar_bound {n : ℕ} (hn : 2 ≤ n) (a : ℂ)
    (b : Fin n → Fin 3 → ℂ) :
    ((n:ℝ)+1) * (Complex.normSq a^2 + 4*Complex.normSq a*totalR b +
      2*(totalR b)^2 + 2*(star a^2*totalS b).re +
      Complex.normSq (totalS b) - 2*totalQ b) ≤
    (3*(n:ℝ)+1)*(Complex.normSq a+totalR b)^2 := by
  let N : ℝ := n
  let A := Complex.normSq a
  let R := totalR b
  let S := totalS b
  let Q := totalQ b
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNp : 0 < N := by linarith
  have hA : 0 ≤ A := Complex.normSq_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => localR_nonneg (b i))
  have hs : ‖S‖ ≤ R := calc
    ‖S‖ ≤ ∑ i, ‖localS (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, localR (b i) := Finset.sum_le_sum (fun i _ => norm_localS_le (b i))
  have hcs : ‖S‖^2 ≤ N*Q := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1:ℝ)) (fun i => ‖localS (b i)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
    have hnq : (∑ i, ‖localS (b i)‖^2) = Q := by
      simp only [Q, totalQ, Complex.normSq_eq_norm_sq]
    rw [hnq] at hc
    have hs0 := norm_nonneg S
    have hs1 := norm_sum_le Finset.univ (fun i : Fin n => localS (b i))
    have hsum : 0 ≤ ∑ i, ‖localS (b i)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact (pow_le_pow_left₀ hs0 hs1 2).trans hc
  have hre : (star a^2*S).re ≤ A*R := by
    calc
      (star a^2*S).re ≤ ‖star a^2*S‖ := Complex.re_le_norm _
      _ = A*‖S‖ := by simp [A, norm_pow, Complex.normSq_eq_norm_sq]
      _ ≤ A*R := mul_le_mul_of_nonneg_left hs hA
  have hs2 : ‖S‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg S) hs 2
  have hstep :
      N*(A^2+4*A*R+2*R^2+2*(star a^2*S).re+‖S‖^2-2*Q) ≤
        N*A^2+6*N*A*R+(3*N-2)*R^2 := by
    have he := mul_le_mul_of_nonneg_left hre hNp.le
    have hd := mul_nonneg (show 0 ≤ N-2 by linarith) (sub_nonneg.mpr hs2)
    nlinarith
  have hstep' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ N+1 by linarith)
  have hfinal :
      N*((N+1)*(A^2+4*A*R+2*R^2+2*(star a^2*S).re+‖S‖^2-2*Q)) ≤
        N*((3*N+1)*(A+R)^2) := by
    nlinarith [sq_nonneg (N*A-R)]
  have hcancel := le_of_mul_le_mul_left hfinal hNp
  simpa only [N,A,R,S,Q,Complex.normSq_eq_norm_sq] using hcancel

private lemma scalar_bound_all (n : ℕ) (a : ℂ) (b : Fin n → Fin 3 → ℂ) :
    ((n:ℝ)+1) * (Complex.normSq a^2 + 4*Complex.normSq a*totalR b +
      2*(totalR b)^2 + 2*(star a^2*totalS b).re +
      Complex.normSq (totalS b) - 2*totalQ b) ≤
    (3*(n:ℝ)+1)*(Complex.normSq a+totalR b)^2 := by
  rcases n with _ | n
  · simp [totalR,totalS,totalQ]
  rcases n with _ | n
  · have hq := Complex.normSq_nonneg (a^2-localS (b 0))
    simp only [totalR,totalS,totalQ,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero] at ⊢
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im,pow_two] at hq ⊢
    norm_num at ⊢
    nlinarith
  · exact scalar_bound (by omega) a b

/-- The optimal fourth-moment bound for every complex Pauli operator of degree at most one. -/
theorem degree_one_fourth_moment (n : ℕ)
    (B : RegisterMatrix n) (hB : HasDegree 1 B) :
    (2 : ℝ)^n * ((n : ℝ)+1) *
        Complex.re (Matrix.trace ((Bᴴ*B)^2)) ≤
      (3*(n : ℝ)+1) * (Complex.re (Matrix.trace (Bᴴ*B)))^2 := by
  obtain ⟨a,b,rfl⟩ := degree_one_decomposition B hB
  obtain ⟨h2,h4⟩ := shifted_facts a b
  rw [h2,h4]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h := mul_le_mul_of_nonneg_left (scalar_bound_all n a b)
    (sq_nonneg ((2:ℝ)^n))
  simp only [Complex.mul_re] at h
  nlinarith

/-- The bound is attained by the actual matrix `I + ∑ᵢ Zᵢ`. -/
theorem degree_one_fourth_moment_sharp (n : ℕ) :
    ∃ B : RegisterMatrix n, HasDegree 1 B ∧ B ≠ 0 ∧
      (2 : ℝ)^n * ((n : ℝ)+1) *
        Complex.re (Matrix.trace ((Bᴴ*B)^2)) =
      (3*(n : ℝ)+1) * (Complex.re (Matrix.trace (Bᴴ*B)))^2 := by
  let b : Fin n → Fin 3 → ℂ := fun _ => ![0,0,1]
  let B : RegisterMatrix n := (1:ℂ) • 1+centered n b
  have hR : totalR b = n := by
    simp [totalR,localR,b,Fin.sum_univ_succ]
  have hS : totalS b = n := by
    simp [totalS,localS,b,Fin.sum_univ_succ]
  have hQ : totalQ b = n := by
    simp [totalQ,localS,b,Fin.sum_univ_succ]
  have ht : Matrix.trace B = (2:ℂ)^n := by
    have h0 := (centered_facts n b).1
    simp [B,Matrix.trace_add,h0,Fintype.card_fin]
  have hne : B ≠ 0 := by
    intro hz
    have h := ht
    rw [hz,Matrix.trace_zero] at h
    exact (pow_ne_zero n (by norm_num : (2:ℂ)≠0)) h.symm
  refine ⟨B,affine_hasDegree n 1 b,hne,?_⟩
  obtain ⟨h2,h4⟩ := shifted_facts (1:ℂ) b
  change Matrix.trace (Bᴴ*B)=_ at h2
  change Matrix.trace ((Bᴴ*B)^2)=_ at h4
  rw [h2,h4,hR,hS,hQ]
  simp only [Complex.star_def,map_one,Complex.natCast_re,
    one_pow,one_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.normSq_natCast,mul_zero,sub_zero]
  ring

end D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
