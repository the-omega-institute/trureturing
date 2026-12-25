/- GID: D5/S3/Combinatorics/Polycubes/FiveRowVertex
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowVertex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common denominator of at most three for signed score vertices with at most five rows. -/
import D5.S3.Arith.AbsoluteValues.Heights.Hadamard
import D5.S3.Combinatorics.Polycubes.FourRowVertex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A common vertex denominator from the tight signed rows and a binary determinant bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowVertex

open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open Finset Matrix Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem binary_det_four_le (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) : |A.det| ≤ 3 := by
  let U : Matrix (Fin 1) (Fin 4) ℤ := fun _ _ => 1
  let V : Matrix (Fin 4) (Fin 1) ℤ := fun _ _ => 1
  let J : Matrix (Fin 4) (Fin 4) ℤ := fun _ _ => 1
  let B := Matrix.fromBlocks 1 U V (J - (2 : ℤ) • A)
  have hVU : V * U = J := by
    ext i j
    change (∑ k : Fin 1, V i k * U k j) = J i j
    simp [V, U, J]
  have hsub : (J - (2 : ℤ) • A) - J = (-2 : ℤ) • A := by
    ext i j
    change (J i j - 2 * A i j) - J i j = (-2 : ℤ) * A i j
    ring
  have hdetB : B.det = 16 * A.det := by
    change (Matrix.fromBlocks 1 U V (J - (2 : ℤ) • A)).det = _
    rw [Matrix.det_fromBlocks_one₁₁, hVU, hsub, Matrix.det_smul]
    norm_num
  have hb (i j : Fin 1 ⊕ Fin 4) : B i j = 1 ∨ B i j = -1 := by
    rcases i with i | i <;> rcases j with j | j
    · have h : i = j := Subsingleton.elim _ _
      subst j
      simp [B]
    · exact Or.inl (show U i j = 1 from rfl)
    · exact Or.inl (show V i j = 1 from rfl)
    · change (1 : ℤ) - 2 * A i j = 1 ∨ (1 : ℤ) - 2 * A i j = -1
      rcases hA i j with h | h <;> norm_num [h]
  let e : Fin 5 ≃ Fin 1 ⊕ Fin 4 := (finSumFinEquiv (m := 1) (n := 4)).symm
  let C : Matrix (Fin 5) (Fin 5) ℝ := (B.map (Int.castRingHom ℝ)).submatrix e e
  have hc (i j : Fin 5) : C i j = 1 ∨ C i j = -1 := by
    rcases hb (e i) (e j) with h | h <;> simp [C, h]
  have hdetC : C.det = 16 * (A.det : ℝ) := by
    change ((B.map (Int.castRingHom ℝ)).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self]
    change ((Int.castRingHom ℝ).mapMatrix B).det = _
    rw [← (Int.castRingHom ℝ).map_det]
    change (B.det : ℝ) = 16 * (A.det : ℝ)
    rw [hdetB]
    norm_num
  have hrow (i : Fin 5) : C.row i ⬝ᵥ C.row i = 5 := by
    change (∑ j, C i j * C i j) = _
    calc
      (∑ j, C i j * C i j) = ∑ _ : Fin 5, (1 : ℝ) := by
        apply sum_congr rfl
        intro j _
        rcases hc i j with h | h <;> norm_num [h]
      _ = 5 := by simp
  have hhad := Matrix.det_mul_transpose_self_le_prod C
  rw [Matrix.det_mul, Matrix.det_transpose, hdetC] at hhad
  norm_num [hrow] at hhad
  by_contra! h
  have h4 : 4 ≤ |A.det| := by omega
  have hreal : (4 : ℝ) ≤ |(A.det : ℝ)| := by
    exact_mod_cast h4
  have hsq : (4 : ℝ)^2 ≤ (A.det : ℝ)^2 := by
    calc
      (4 : ℝ)^2 ≤ |(A.det : ℝ)|^2 := pow_le_pow_left₀ (by norm_num) hreal 2
      _ = (A.det : ℝ)^2 := sq_abs _
  nlinarith

private theorem binary_det_le_four {n : ℕ} (hn : n ≤ 4)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    |A.det| ≤ 3 := by
  let C := Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin (4 - n)) ℤ)
      (0 : Matrix (Fin (4 - n)) (Fin n) ℤ) 1
  let e : Fin n ⊕ Fin (4 - n) ≃ Fin 4 := finSumFinEquiv.trans (finCongr (by omega))
  have hC (i j : Fin n ⊕ Fin (4 - n)) : C i j = 0 ∨ C i j = 1 := by
    rcases i with i | i <;> rcases j with j | j
    · exact hA i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change (1 : Matrix (Fin (4 - n)) (Fin (4 - n)) ℤ) i j = 0 ∨
        (1 : Matrix (Fin (4 - n)) (Fin (4 - n)) ℤ) i j = 1
      rw [Matrix.one_apply]
      split_ifs <;> simp
  have hdetC : C.det = A.det := by
    change (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin (4 - n)) ℤ)
      (0 : Matrix (Fin (4 - n)) (Fin n) ℤ) 1).det = _
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hbound := binary_det_four_le (C.submatrix e.symm e.symm)
    (fun i j => hC (e.symm i) (e.symm j))
  rwa [Matrix.det_submatrix_equiv_self, hdetC] at hbound

open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod

private theorem binary_system_common_denominator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hAx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hinj : Function.Injective (A.map (Int.castRingHom ℝ)).mulVec)
    (hn : Fintype.card n ≤ 4) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ ∃ z : n → ℤ, ∀ i, (d : ℝ) * x i = z i := by
  classical
  let castInt := Int.castRingHom ℝ
  obtain ⟨e, hdet⟩ := exists_square_rows (A.map castInt) hinj
  let B : Matrix n n ℤ := A.submatrix e id
  let q := (Fintype.equivFin n).symm
  have hmap : castInt.mapMatrix B = (A.map castInt).submatrix e id := rfl
  have hne : B.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hmap, ← castInt.map_det, hz, map_zero]
  have hband : |B.det| ≤ 3 := by
    have H := binary_det_le_four hn (B.submatrix q q) (fun i j => hA (e (q i)) (q j))
    simpa only [Matrix.det_submatrix_equiv_self] using H
  have hnat : B.det.natAbs ≤ 3 := by
    exact_mod_cast (show (B.det.natAbs : ℤ) ≤ 3 by simpa only [Int.natCast_natAbs] using hband)
  have hpos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨sign, hsign⟩ := Int.dvd_natAbs.mpr (dvd_refl B.det)
  let rhs : n → ℤ := b ∘ e
  have hBx : castInt.mapMatrix B *ᵥ x = castInt ∘ rhs := by
    ext i
    exact congrFun hAx (e i)
  let y := B.adjugate *ᵥ rhs
  have hymul : ((castInt.mapMatrix B).adjugate * castInt.mapMatrix B) *ᵥ x = castInt ∘ y := by
    rw [← Matrix.mulVec_mulVec, hBx, ← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec castInt B.adjugate rhs i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at hymul
  refine ⟨_, hpos, hnat, fun i => sign * y i, ?_⟩
  intro i
  have hreal : (B.det.natAbs : ℝ) = (B.det : ℝ) * sign := by
    simpa only [Int.cast_natCast, Int.cast_mul] using congrArg (fun t : ℤ => (t : ℝ)) hsign
  have hyi : (B.det : ℝ) * x i = (y i : ℝ) := congrFun hymul i
  rw [hreal, mul_right_comm, hyi, Int.cast_mul, mul_comm]

/-- In a signed score box of at most five rows with integer endpoints and
common-parity integer offsets, one multiplier from one through three clears
the denominators of every coordinate and the score of a vertex. -/
theorem common_denominator_vertex (l u : ι → ℤ) (a : κ → ι → ℤ)
    (c : κ → ℤ) (hs : ∀ j i, a j i = 1 ∨ a j i = -1)
    (hc : ∀ j k, (c j - c k) % 2 = 0) (hm : Fintype.card κ ≤ 5)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ ∃ z : Option ι → ℤ, ∀ i, (d : ℝ) * x i = z i := by
  classical
  let I := interiorAxes (fun i => l i) (fun i => u i) x
  let lo (i : ι) : ℝ := l i
  let hi (i : ι) : ℝ := u i
  let aR (j : κ) (i : ι) : ℝ := a j i
  let cR (j : κ) : ℝ := c j
  let J := {j // x none = cR j + ∑ i, aR j i * x (some i)}
  have h := (mem_extremePoints_iff_left.mp hx).1
  have hcard : Fintype.card I ≤ 4 := by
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
    rcases hs j.val i.val with h | h <;> rcases hs j₀.val i.val with h' | h' <;>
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
        rcases hs j.val i.val with h | h <;> rcases hs j₀.val i.val with h' | h' <;>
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
      rcases hs j.val i.val with h | h <;> rcases hs j₀.val i.val with h' | h' <;>
        norm_num [aR,h,h']
    dsimp only [y,b]
    rw [Int.cast_sub,Int.cast_sum,hce]
    simp only [Int.cast_mul,hdiff,← mul_assoc,hA]
    simp only [sub_div,sub_mul,div_mul_eq_mul_div, sum_sub_distrib,← sum_div]
    linarith
  let B : Matrix J I ℤ := fun j i => if A j i then 1 else 0
  let castInt := Int.castRingHom ℝ
  have hcast (j : J) (i : I) :
      (B.map castInt) j i = if A j i then (1 : ℝ) else 0 := by
    change ((if A j i then (1 : ℤ) else 0 : ℤ) : ℝ) = _
    split <;> norm_num
  have hBy : B.map castInt *ᵥ y = fun j => (b j : ℝ) := by
    ext j
    simpa only [Matrix.mulVec, dotProduct, hcast] using heq j
  have hB : Function.Injective (B.map castInt).mulVec := by
    intro v w hvw
    apply hinj
    funext j
    simpa only [Matrix.mulVec_apply_eq_sum, hcast] using congrFun hvw j
  have h01 (j : J) (i : I) : B j i = 0 ∨ B j i = 1 := by
    by_cases h : A j i <;> simp [B, h]
  obtain ⟨d, hd, hd3, z, hz⟩ := binary_system_common_denominator B b y h01 hBy hB hcard
  let f (i : ι) := if hi' : x (some i) ∈ Ioo (lo i) (hi i) then
    -(a j₀.val i) * z ⟨i, hi'⟩ else (d : ℤ) * w ⟨i, hi'⟩
  have hf (i : ι) : (d : ℝ) * x (some i) = f i := by
    by_cases hi' : x (some i) ∈ Ioo (lo i) (hi i)
    · have hz' := hz ⟨i, hi'⟩
      change (d : ℝ) * (-(a j₀.val i : ℝ) * x (some i)) = (z ⟨i, hi'⟩ : ℝ) at hz'
      simp only [f, dite_eq_left hi']
      rcases hs j₀.val i with h | h <;> rw [h] at hz' ⊢ <;> push_cast at hz' ⊢ <;> linarith
    · simp only [f, dite_eq_right hi', hw ⟨i, hi'⟩, Int.cast_mul, Int.cast_natCast]
  let t : ℤ := (d : ℤ) * c j₀.val + ∑ i, a j₀.val i * f i
  have ht : (d : ℝ) * x none = t := by
    rw [j₀.property, mul_add, mul_sum]
    dsimp [t, cR, aR]
    push_cast
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← hf]
    ring
  refine ⟨d, hd, hd3, fun i => i.elim t f, ?_⟩
  intro i
  cases i with
  | none => exact ht
  | some j => exact hf j

end D5.S3.Combinatorics.Polycubes.FiveRowVertex
