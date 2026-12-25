/- GID: D5/S3/Combinatorics/Polycubes/FourRowVertex
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourRowVertex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Half-integrality of extreme signed score points with at most four rows. -/
import D5.S3.Combinatorics.Polycubes.ParityScoreRounding
import D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Omega original. Half-integrality of extreme signed score points with at most four rows. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FourRowVertex

open Matrix Module
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open scoped Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def binary {n : ℕ} (A : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if A i j then 1 else 0

private theorem det3_cases :
    ∀ A : Fin 3 → Fin 3 → Bool, (binary A).det ∈ ({-2,-1,0,1,2} : Finset ℤ) := by
  decide

private theorem det2_cases :
    ∀ A : Fin 2 → Fin 2 → Bool, (binary A).det ∈ ({-1,0,1} : Finset ℤ) := by
  decide

private theorem det3_parity :
    ∀ A : Fin 3 → Fin 3 → Bool, (binary A).det.natAbs = 2 →
      ∀ x : Fin 3 → Bool,
        (∀ i, (∑ j, if A i j && x j then (1 : ℕ) else 0) % 2 = 0) →
        (∀ j, x j = false) ∨ (∀ j, x j = true) := by
  decide


private theorem integer_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (hx : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ))
    (m : ℤ) (hd : A.det ∣ m) :
    ∃ z : Fin n → ℤ, (∀ i, (m:ℝ)*x i = z i) ∧ A *ᵥ z = fun i => m*b i := by
  let castInt := Int.castRingHom ℝ
  change castInt.mapMatrix A *ᵥ x = _ at hx
  obtain ⟨c,hc⟩ := hd
  let y := A.adjugate *ᵥ b
  have happlied : ((castInt.mapMatrix A).adjugate * castInt.mapMatrix A) *ᵥ x =
      castInt ∘ y := by
    rw [← Matrix.mulVec_mulVec,hx,← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec castInt A.adjugate b i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at happlied
  let z := fun i => c * y i
  have h : ∀ i, (m:ℝ)*x i = (z i:ℝ) := by
    intro i
    have he : (A.det:ℝ) * x i = y i := congrFun happlied i
    have hcR : (m:ℝ) = (A.det:ℝ) * c := by exact_mod_cast hc
    rw [hcR, mul_right_comm, he, mul_comm]
    simp [z]
  refine ⟨z,h,?_⟩
  ext i
  apply Int.cast_injective (α := ℝ)
  have hcast : (fun j => (z j:ℝ)) = fun j => (m:ℝ)*x j := funext fun j => (h j).symm
  have hd' := RingHom.map_mulVec castInt A z i
  change ((A *ᵥ z) i:ℝ) = ((A.map castInt) *ᵥ fun j => (z j:ℝ)) i at hd'
  rw [hd', hcast, show (fun j => (m:ℝ)*x j) = (m:ℝ) • x from rfl, Matrix.mulVec_smul]
  change ((m:ℝ) • (castInt.mapMatrix A *ᵥ x)) i = _
  rw [hx]
  simp

private theorem integral_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (hx : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ))
    (hd : A.det = 1 ∨ A.det = -1) :
    ∃ z : Fin n → ℤ, ∀ i, 2*x i = z i ∧ z i % 2 = 0 := by
  have hdiv : A.det ∣ (1:ℤ) := by
    rcases hd with h | h <;> rw [h] <;> simp
  obtain ⟨z, hz, _⟩ := integer_scale A b x hx 1 hdiv
  refine ⟨fun i => 2*z i, fun i => ⟨?_, by simp⟩⟩
  push_cast
  rw [← hz i]
  simp

private theorem half_integral_three (A : Fin 3 → Fin 3 → Bool) (b : Fin 3 → ℤ)
    (x : Fin 3 → ℝ) (hx : ((binary A).map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ))
    (hd : (binary A).det ≠ 0) :
    ∃ z : Fin 3 → ℤ, (∀ i, 2*x i = z i) ∧
      ((∀ i, z i % 2 = 0) ∨ (∀ i, z i % 2 = 1)) := by
  have hdet := det3_cases A
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdet
  have hdiv : (binary A).det ∣ (2:ℤ) := by
    rcases hdet with h|h|h|h|h <;> rw [h] <;> first | decide | contradiction
  obtain ⟨z,hz,he⟩ := integer_scale (binary A) b x hx 2 hdiv
  norm_num at hz
  let t (j : Fin 3) := decide (z j % 2 = 1)
  have hmod (i : Fin 3) : (∑ j, if A i j && t j then (1:ℕ) else 0) % 2 = 0 := by
    have hi := congrFun he i
    simp only [Matrix.mulVec, dotProduct, binary, Fin.sum_univ_three] at hi
    simp only [Fin.sum_univ_three, t, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs at hi ⊢ <;> simp_all <;> omega
  refine ⟨z,hz,?_⟩
  by_cases ht : (binary A).det.natAbs = 2
  · rcases det3_parity A ht t hmod with h|h
    · exact Or.inl (fun i => by have hh := h i; simp [t] at hh; omega)
    · exact Or.inr (fun i => by simpa [t] using h i)
  · obtain ⟨v, hv⟩ := integral_unit (binary A) b x hx (by omega)
    left
    intro i
    have heq : z i = v i := by
      exact_mod_cast (show (z i:ℝ) = (v i:ℝ) by rw [← hz i, (hv i).1])
    exact heq.symm ▸ (hv i).2


open Finset Set Metric
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A displacement fixing the endpoints and agreeing with all tight rows must vanish. -/
private theorem active_kernel_zero
    (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (x : Option ι → ℝ) (hx : x ∈ (boundedScore lo hi a c).extremePoints ℝ)
    (d : Option ι → ℝ)
    (hfixed : ∀ i, x (some i) ∉ Ioo (lo i) (hi i) → d (some i) = 0)
    (htight : ∀ j, x none = c j + ∑ i, a j i * x (some i) →
      d none = ∑ i, a j i * d (some i)) :
    d = 0 := by
  classical
  obtain ⟨hfeas,hext⟩ := mem_extremePoints_iff_left.mp hx
  let box := ⋂ i : interiorAxes lo hi x, {s : ℝ |
    x (some i.val) + s * d (some i.val) ∈ Ioo (lo i.val) (hi i.val)}
  let slack := {j : κ // x none < c j + ∑ i, a j i * x (some i)}
  let rows := ⋂ j : slack, {s : ℝ |
    x none + s * d none < c j.val + ∑ i, a j.val i * (x (some i) + s * d (some i))}
  have hbox : IsOpen box := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (by fun_prop)
  have hrows : IsOpen rows := by
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hzero : (0:ℝ) ∈ box ∩ rows := by
    constructor
    · simp [box]
    · simpa [rows] using fun j : slack => j.property
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hbox.inter hrows) 0 hzero
  have hs (s : ℝ) (h : s ∈ Metric.ball (0 : ℝ) ε) :
      x + s • d ∈ boundedScore lo hi a c := by
    obtain ⟨hb,hr⟩ := hball h
    constructor
    · intro i
      by_cases hi' : x (some i) ∈ Ioo (lo i) (hi i)
      · exact Ioo_subset_Icc_self (mem_iInter.mp hb ⟨i,hi'⟩)
      · simpa [Pi.add_apply,Pi.smul_apply,hfixed i hi'] using hfeas.1 i
    · intro j
      by_cases hj : x none = c j + ∑ i, a j i * x (some i)
      · change x none + s*d none ≤ c j + ∑ i, a j i * (x (some i) + s*d (some i))
        have he : (∑ i, a j i * (x (some i) + s*d (some i))) =
            (∑ i, a j i * x (some i)) + s * (∑ i, a j i * d (some i)) := by
          rw [mul_sum,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          ring
        rw [he,htight j hj]
        linarith
      · have hj' := lt_of_le_of_ne (hfeas.2 j) hj
        exact (mem_iInter.mp hr ⟨j,hj'⟩).le
  let s := ε/2
  have hs' : 0 < s := half_pos hε
  have hsε : s < ε := by dsimp [s]; linarith
  have hp := hs s (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hs']; exact hsε)
  have hn := hs (-s) (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_neg,abs_of_pos hs']; exact hsε)
  have hmid : x ∈ openSegment ℝ (x+s•d) (x+(-s)•d) := by
    have hm : midpoint ℝ (x+s•d) (x+(-s)•d) = x := by
      ext i
      simp [midpoint_eq_smul_add,invOf_eq_inv]
      ring
    simpa only [hm] using midpoint_mem_openSegment (𝕜 := ℝ) (x+s•d) (x+(-s)•d)
  ext i
  have he := congrFun (hext _ hp _ hn hmid) i
  change x i + s*d i = x i at he
  simpa using (mul_eq_zero.mp (show s*d i = 0 by linarith)).resolve_left hs'.ne'

private theorem active_row_differences
    (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (x : Option ι → ℝ) (hx : x ∈ (boundedScore lo hi a c).extremePoints ℝ)
    (j₀ : κ) :
    Function.Injective (fun v : interiorAxes lo hi x → ℝ =>
      fun j : {j // x none = c j + ∑ i, a j i * x (some i)} =>
        ∑ i, (a j.val i.val-a j₀ i.val)*v i) := by
  classical
  intro u v huv
  let d : Option ι → ℝ := fun o => match o with
    | none => ∑ i : interiorAxes lo hi x, a j₀ i.val * (u i-v i)
    | some i => if h : x (some i) ∈ Ioo (lo i) (hi i) then u ⟨i,h⟩-v ⟨i,h⟩ else 0
  have hsum (j : κ) :
      (∑ i, a j i * d (some i)) = ∑ i : interiorAxes lo hi x, a j i.val * (u i-v i) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => x (some i) ∈ Ioo (lo i) (hi i))]
    have hzero : ∑ i : {i // x (some i) ∉ Ioo (lo i) (hi i)}, a j i.val * d (some i.val) = 0 := by
      apply sum_eq_zero
      intro i _
      simp only [d,dite_eq_right i.property,mul_zero]
    rw [hzero,add_zero]
    apply sum_congr rfl
    intro i _
    simp only [d,dite_eq_left i.property]
  have hd := active_kernel_zero lo hi a c x hx d (fun i hi => by simp only [d,dite_eq_right hi]) (by
    intro j hj
    rw [hsum]
    have he := congrFun huv ⟨j,hj⟩
    change (∑ i : interiorAxes lo hi x, (a j i.val-a j₀ i.val)*u i) =
      ∑ i : interiorAxes lo hi x, (a j i.val-a j₀ i.val)*v i at he
    simp only [sub_mul,mul_sub,sum_sub_distrib,d] at he ⊢
    linarith)
  ext i
  have he := congrFun hd (some i.val)
  simpa only [d,dite_eq_left i.property,Pi.zero_apply,sub_eq_zero] using he



private theorem small_binary {n : ℕ} (A : Fin n → Fin n → Bool) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (hx : (binary A).map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hd : (binary A).det ≠ 0) (hn : n ≤ 3) :
    ∃ z : Fin n → ℤ, (∀ i, 2*x i = z i) ∧
      ((∀ i, z i % 2 = 0) ∨ (n = 3 ∧ ∀ i, z i % 2 = 1)) := by
  interval_cases n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, Or.inl (fun i => i.elim0)⟩
  · have h : (binary A).det = 1 := by
      rw [det_fin_one] at hd ⊢
      simp only [binary] at hd ⊢
      split_ifs at hd ⊢ <;> simp_all
    obtain ⟨z,hz⟩ := integral_unit _ b x hx (Or.inl h)
    exact ⟨z,fun i => (hz i).1,Or.inl fun i => (hz i).2⟩
  · have h := det2_cases A
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    obtain ⟨z,hz⟩ := integral_unit _ b x hx (by omega)
    exact ⟨z,fun i => (hz i).1,Or.inl fun i => (hz i).2⟩
  · obtain ⟨z,hz,hh⟩ := half_integral_three A b x hx hd
    exact ⟨z,hz,hh.imp id (fun h => ⟨rfl,h⟩)⟩


private theorem small_binary_full_rank {m n : Type*} [Fintype m] [Fintype n]
    (A : m → n → Bool) (b : m → ℤ) (x : n → ℝ)
    (hx : ∀ i, (∑ j, (if A i j then (1 : ℝ) else 0)*x j) = b i)
    (hinj : Function.Injective (fun v : n → ℝ => fun i =>
      ∑ j, (if A i j then (1:ℝ) else 0) * v j))
    (hn : Fintype.card n ≤ 3) :
    ∃ z : n → ℤ, (∀ i, 2*x i = z i) ∧
      ((∀ i, z i % 2 = 0) ∨ (Fintype.card n = 3 ∧ ∀ i, z i % 2 = 1)) := by
  classical
  let q := Fintype.equivFin n
  let B : Matrix m (Fin (Fintype.card n)) ℝ := fun i j => if A i (q.symm j) then 1 else 0
  have hB : Function.Injective B.mulVec := by
    intro u v he
    have h := hinj (a₁ := u ∘ q) (a₂ := v ∘ q) (by
      ext i
      dsimp only
      rw [← Equiv.sum_comp q.symm (fun j => (if A i j then (1:ℝ) else 0) * (u ∘ q) j),
        ← Equiv.sum_comp q.symm (fun j => (if A i j then (1:ℝ) else 0) * (v ∘ q) j)]
      simpa [Function.comp_def, Matrix.mulVec, dotProduct, B] using congrFun he i)
    ext i
    simpa using congrFun h (q.symm i)
  obtain ⟨e,hdet⟩ := exists_square_rows B hB
  let C (i j : Fin (Fintype.card n)) := A (e i) (q.symm j)
  have hmap : (Int.castRingHom ℝ).mapMatrix (binary C) = B.submatrix e id := by
    ext i j
    simp [C,B,binary,Matrix.submatrix,Matrix.map_apply]
  have hd : (binary C).det ≠ 0 := by
    intro he
    apply hdet
    rw [← hmap,← RingHom.map_det,he,map_zero]
  have hC : (binary C).map (Int.castRingHom ℝ) *ᵥ (x ∘ q.symm) = fun i => (b (e i) : ℝ) := by
    ext i
    rw [← hx (e i),← Equiv.sum_comp q.symm (fun j => (if A (e i) j then (1:ℝ) else 0) * x j)]
    simp [Matrix.mulVec, dotProduct, binary, C]
  obtain ⟨z,hz,hpar⟩ := small_binary C (b ∘ e) (x ∘ q.symm) hC hd hn
  refine ⟨z ∘ q,fun i => ?_,hpar.imp (fun h i => h (q i)) (fun h => ⟨h.1,fun i => h.2 (q i)⟩)⟩
  simpa using hz (q i)


/-- On an extreme signed score box with at most four rows of common offset parity,
either all coordinates and the score are integral, or the score and precisely the
three interior coordinates are odd halves. -/
theorem half_grid_vertex [Nonempty κ] (l u : ι → ℤ) (a : κ → ι → ℤ)
    (c : κ → ℤ) (hs : ∀ j i, a j i = 1 ∨ a j i = -1)
    (hc : ∀ j k, (c j - c k) % 2 = 0) (hm : Fintype.card κ ≤ 4)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ) :
    let I := interiorAxes (fun i => l i) (fun i => u i) x
    ∃ z : ι → ℤ, ∃ t : ℤ, (∀ i, 2*x (some i) = z i) ∧ 2*x none = t ∧
      ((t % 2 = 0 ∧ ∀ i, z i % 2 = 0) ∨
        (t % 2 = 1 ∧ Fintype.card I = 3 ∧ ∀ i : I, z i.val % 2 = 1)) := by
  classical
  intro I
  let lo (i : ι) : ℝ := l i
  let hi (i : ι) : ℝ := u i
  let aR (j : κ) (i : ι) : ℝ := a j i
  let cR (j : κ) : ℝ := c j
  let J := {j // x none = cR j + ∑ i, aR j i * x (some i)}
  have h := (mem_extremePoints_iff_left.mp hx).1
  have hcard : Fintype.card I ≤ 3 := by
    have hsize := vertex_interior_card lo hi aR cR x hx
    change Fintype.card I + 1 ≤ Fintype.card κ at hsize
    omega
  have hnonempty : Nonempty J := by
    by_contra hN
    let d : Option ι → ℝ := fun i => if i = none then 1 else 0
    have hd := active_kernel_zero lo hi aR cR x hx d (fun i _ => by simp [d])
      (fun j hj => (hN ⟨⟨j,hj⟩⟩).elim)
    simpa [d] using congrFun hd none
  let j₀ := hnonempty.some
  let A (j : J) (i : I) := decide (a j.val i.val ≠ a j₀.val i.val)
  let y (i : I) := -(aR j₀.val i.val) * x (some i.val)
  have hA (j : J) (i : I) :
      (if A j i then (1:ℝ) else 0) * -(aR j₀.val i.val) =
        (aR j.val i.val-aR j₀.val i.val)/2 := by
    rcases hs j.val i.val with h|h <;> rcases hs j₀.val i.val with h'|h' <;>
      norm_num [A,aR,h,h']
  have hinj : Function.Injective (fun v : I → ℝ => fun j : J =>
      ∑ i, (if A j i then (1:ℝ) else 0)*v i) := by
    intro v w hv
    let v' (i : I) := -(aR j₀.val i.val)*v i
    let w' (i : I) := -(aR j₀.val i.val)*w i
    have he := active_row_differences lo hi aR cR x hx j₀.val (a₁ := v') (a₂ := w') (by
      ext j
      have hj := congrFun hv j
      dsimp only at hj ⊢
      have hterm (t : I → ℝ) (i : I) :
          (aR j.val i.val-aR j₀.val i.val)*(-(aR j₀.val i.val)*t i) =
            2*((if A j i then (1:ℝ) else 0)*t i) := by
        rcases hs j.val i.val with h|h <;> rcases hs j₀.val i.val with h'|h' <;>
          norm_num [A,aR,h,h']
      simp only [v',w',hterm,← mul_sum]
      exact congrArg (fun t : ℝ => 2*t) hj)
    ext i
    have hh := congrFun he i
    dsimp [v',w',aR] at hh
    rcases hs j₀.val i.val with h|h <;> simpa [h] using hh
  let O := {i // x (some i) ∉ Ioo (lo i) (hi i)}
  have hfixed (i : O) : ∃ w : ℤ, x (some i.val) = w := by
    have hbox := h.1 i.val
    have hi' := i.property
    change ¬ ((l i.val:ℝ) < x (some i.val) ∧ x (some i.val) < (u i.val:ℝ)) at hi'
    rcases eq_or_lt_of_le hbox.1 with he | he
    · exact ⟨_,he.symm⟩
    · exact ⟨_,le_antisymm hbox.2 (le_of_not_gt (fun ht => hi' ⟨he,ht⟩))⟩
  choose w hw using hfixed
  let b (j : J) := (c j₀.val-c j.val)/2 -
    ∑ i : O, ((a j.val i.val-a j₀.val i.val)/2)*w i
  have heq (j : J) : (∑ i, (if A j i then (1:ℝ) else 0)*y i) = b j := by
    have hj := j.property
    have hj₀ := j₀.property
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => x (some i) ∈ Ioo (lo i) (hi i))] at hj hj₀
    have hfix (j : J) :
        (∑ i : O, aR j.val i.val * x (some i.val)) = ∑ i : O, aR j.val i.val * (w i:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [hw]
    rw [hfix j] at hj
    rw [hfix j₀] at hj₀
    have hce : (((c j₀.val-c j.val)/2:ℤ):ℝ) = (cR j₀.val-cR j.val)/2 := by
      have hdiv := hc j₀.val j.val
      have hcast : (2:ℝ)*(((c j₀.val-c j.val)/2:ℤ):ℝ) = cR j₀.val-cR j.val := by
        dsimp [cR]
        exact_mod_cast (show 2*((c j₀.val-c j.val)/2)=c j₀.val-c j.val by omega)
      linarith
    have hdiff (i : O) :
        (((a j.val i.val-a j₀.val i.val)/2:ℤ):ℝ) =
          (aR j.val i.val-aR j₀.val i.val)/2 := by
      rcases hs j.val i.val with h|h <;> rcases hs j₀.val i.val with h'|h' <;>
        norm_num [aR,h,h']
    dsimp only [y,b]
    rw [Int.cast_sub,Int.cast_sum,hce]
    simp only [Int.cast_mul,hdiff,← mul_assoc,hA]
    simp only [sub_div,sub_mul,div_mul_eq_mul_div, sum_sub_distrib,← sum_div]
    linarith
  obtain ⟨z,hz,hpar⟩ := small_binary_full_rank A b y heq hinj hcard
  let f (i : ι) := if hi' : x (some i) ∈ Ioo (lo i) (hi i) then
    -(a j₀.val i)*z ⟨i,hi'⟩ else 2*w ⟨i,hi'⟩
  have hf (i : I) : f i.val = -(a j₀.val i.val)*z i := by
    have hi' : x (some i.val) ∈ Ioo (lo i.val) (hi i.val) := i.property
    simp only [f,dite_eq_left hi']
    rfl
  have hfval (i : ι) : 2*x (some i) = f i := by
    by_cases hi' : x (some i) ∈ Ioo (lo i) (hi i)
    · let j : I := ⟨i,hi'⟩
      have he := hz j
      change 2*(-(a j₀.val i:ℝ)*x (some i)) = z j at he
      rw [show f i = -(a j₀.val i)*z j from hf j]
      rcases hs j₀.val i with h|h <;> rw [h] at he ⊢ <;> push_cast at he ⊢ <;> linarith
    · rw [show f i = 2*w ⟨i,hi'⟩ by simp only [f,dite_eq_right hi'],hw ⟨i,hi'⟩]
      push_cast
      rfl
  let t := 2*c j₀.val + ∑ i, a j₀.val i * f i
  have ht : 2*x none = t := by
    rw [j₀.property, mul_add, mul_sum]
    dsimp [t,cR,aR]
    push_cast
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← hfval]
    ring
  have hparity : (t - ∑ i, f i) % 2 = 0 := by
    dsimp [t]
    rw [add_sub_assoc, ← sum_sub_distrib]
    have hh : ∀ i, (a j₀.val i * f i - f i) % 2 = 0 := by
      intro i
      rcases hs j₀.val i with h|h <;> rw [h] <;> omega
    have hv : (∑ i, (a j₀.val i * f i - f i)) % 2 = 0 := by
      apply Int.dvd_iff_emod_eq_zero.mp
      exact Finset.dvd_sum fun i _ => Int.dvd_iff_emod_eq_zero.mpr (hh i)
    omega
  refine ⟨f,t,hfval,ht,?_⟩
  rcases hpar with h|h
  · left
    have heven : ∀ i, f i % 2 = 0 := by
      intro i
      by_cases hi' : x (some i) ∈ Ioo (lo i) (hi i)
      · let j : I := ⟨i,hi'⟩
        have he := h j
        rw [show f i = -(a j₀.val i)*z j from hf j]
        rcases hs j₀.val i with h'|h' <;> rw [h'] <;> omega
      · rw [show f i = 2*w ⟨i,hi'⟩ by simp only [f,dite_eq_right hi']]
        omega
    have he : (∑ i, f i) % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp
      (Finset.dvd_sum fun i _ => Int.dvd_iff_emod_eq_zero.mpr (heven i))
    exact ⟨by omega,heven⟩
  · right
    have hodd (i : I) : f i.val % 2 = 1 := by
      rw [hf]
      have he := h.2 i
      rcases hs j₀.val i.val with h'|h' <;> rw [h'] <;> omega
    refine ⟨?_,h.1,hodd⟩
    have ho : (∑ i : O, f i.val) % 2 = 0 := by
      apply Int.dvd_iff_emod_eq_zero.mp
      apply Finset.dvd_sum
      intro i _
      have h' : x (some i.val) ∉ Ioo (lo i.val) (hi i.val) := i.property
      simp only [f,dite_eq_right h',dvd_mul_right]
    have hi' : (∑ i : I, (f i.val - 1)) % 2 = 0 := by
      apply Int.dvd_iff_emod_eq_zero.mp
      exact Finset.dvd_sum fun i _ => Int.dvd_iff_emod_eq_zero.mpr (by have := hodd i; omega)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,card_univ,h.1] at hi'
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => x (some i) ∈ Ioo (lo i) (hi i))] at hparity
    change (t - ((∑ i : I, f i.val) + (∑ i : O, f i.val))) % 2 = 0 at hparity
    omega

end D5.S3.Combinatorics.Polycubes.FourRowVertex
