/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension
   mirror-E: none(waiver:zero-kernel-coordinate-extension)
   anchors: []
   utility: none
   digest: Exact zero-kernel identity coordinate extension and full determinant preservation. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
open scoped BigOperators
open Matrix
variable {I : Type*} [Fintype I] {r : ℕ}

/-- Add a literal integral coordinate measured by its own independent
row. Its kernel entry is zero, and no original row changes. -/
def zeroExtend (D : Matrix (Fin r) I ℤ) : Matrix (Fin (r+1)) (Option I) ℤ :=
  Matrix.of (Fin.cases (fun j=>if j.isNone then 1 else 0)
    (fun i j=>j.elim 0 (D i)))

theorem zero_extend_first (D : Matrix (Fin r) I ℤ) (z : Option I→ℤ) :
    (zeroExtend D *ᵥ z) 0=z none := by
  simp [zeroExtend,mulVec,dotProduct,Fintype.sum_option]

theorem zero_extend_old (D : Matrix (Fin r) I ℤ) (z : Option I→ℤ) (i : Fin r) :
    (zeroExtend D *ᵥ z) i.succ=(D *ᵥ (z∘some)) i := by
  simp [zeroExtend,mulVec,dotProduct,Fintype.sum_option]

theorem zero_extend_surjective (D : Matrix (Fin r) I ℤ)
    (h : Function.Surjective D.mulVec) : Function.Surjective (zeroExtend D).mulVec := by
  intro y
  obtain ⟨z,hz⟩ := h (fun i=>y i.succ)
  refine ⟨Option.elim' (y 0) z,?_⟩
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [zero_extend_first]; rfl
  · rw [zero_extend_old]
    change (D *ᵥ z) j=y j.succ
    exact congrFun hz j

theorem zero_extend_kernel_iff (D : Matrix (Fin r) I ℤ) (z : Option I→ℤ) :
    zeroExtend D *ᵥ z=0 ↔ z none=0 ∧ D *ᵥ (z∘some)=0 := by
  constructor
  · intro h
    exact ⟨(zero_extend_first D z).symm.trans (congrFun h 0),
      funext (fun i=>(zero_extend_old D z i).symm.trans (congrFun h i.succ))⟩
  · rintro ⟨h₀,h₁⟩
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [zero_extend_first,h₀]; rfl
    · rw [zero_extend_old,h₁]; rfl

/-- Every full minor remains bounded by the original full-minor bound.
The first row contributes at most the single new column; repeated column
selections have determinant zero. -/
theorem zero_extend_full_minor_cap (D : Matrix (Fin r) I ℤ) (Δ : ℕ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (f : Fin (r+1)→Option I) :
    (Matrix.of (fun i j=>zeroExtend D i (f j)) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ).det.natAbs≤Δ := by
  classical
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := Matrix.of (fun i j=>zeroExtend D i (f j))
  change A.det.natAbs≤Δ
  by_cases hf : Function.Injective f
  · by_cases hn : ∃ j,f j=none
    · obtain ⟨j₀,hj₀⟩ := hn
      have hA : A.det=(-1:ℤ)^(j₀:ℕ)*(A.submatrix Fin.succ j₀.succAbove).det := by
        rw [Matrix.det_succ_row_zero,Finset.sum_eq_single j₀]
        · simp [A,zeroExtend,hj₀]
        · intro j _ hj
          have hne : f j≠none := fun hh=>hj (hf (hh.trans hj₀.symm))
          simp [A,zeroExtend,hne]
        · simp
      have hs (u : Fin r) : (f (j₀.succAbove u)).isSome := by
        have hne : f (j₀.succAbove u)≠none := fun hh=>Fin.succAbove_ne _ _ (hf (hh.trans hj₀.symm))
        cases h : f (j₀.succAbove u) <;> simp_all
      let g : Fin r→I := fun u=>(f (j₀.succAbove u)).get (hs u)
      have hG : A.submatrix Fin.succ j₀.succAbove=Matrix.of (fun i j=>D i (g j)) := by
        ext i u
        have H := Option.some_get (hs u)
        have He : f (j₀.succAbove u)=some (g u) := H.symm
        simp [A,zeroExtend,He]
      rw [hA,hG,Int.natAbs_mul,Int.natAbs_pow]
      simpa using hD g
    · have H : A.det=0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero 0
        intro j
        have hj : f j≠none := fun h=>hn ⟨j,h⟩
        simp [A,zeroExtend,hj]
      rw [H]; exact Nat.zero_le _
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i,j,hij,hne⟩ := hf
    have H : A.det=0 := Matrix.det_zero_of_column_eq hne (fun t=>by simp [A,hij])
    rw [H]; exact Nat.zero_le _

/-- Every original full minor is attained exactly by adjoining the new
identity column first. -/
theorem zero_extend_full_minor_attainment (D : Matrix (Fin r) I ℤ) (f : Fin r→I) :
    (Matrix.of (fun i j=>zeroExtend D i (Fin.cases none (some∘f) j)) :
      Matrix (Fin (r+1)) (Fin (r+1)) ℤ).det=
    (Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det := by
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := Matrix.of (fun i j=>zeroExtend D i (Fin.cases none (some∘f) j))
  change A.det=_
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · have H : A.submatrix Fin.succ (0 : Fin (r+1)).succAbove=Matrix.of (fun i j=>D i (f j)) := by
      ext i j
      simp [A,zeroExtend]
    rw [H]
    simp [A,zeroExtend]
  · intro j _ hj
    cases j using Fin.cases
    · exact (hj rfl).elim
    · simp [A,zeroExtend]
  · simp

universe u
/-- Iterated new independent-coordinate rows, used to model the forced
zero entries of actual categorical bridge kernels. -/
def ZeroColumns (I : Type u) : ℕ→Type u
  | 0=>I
  | p+1=>Option (ZeroColumns I p)

instance zeroColumnsFintype (I : Type*) [Fintype I] : (p : ℕ)→Fintype (ZeroColumns I p)
  | 0=>inferInstanceAs (Fintype I)
  | p+1=>letI := zeroColumnsFintype I p; inferInstanceAs (Fintype (Option (ZeroColumns I p)))

def zeroOldIndex (I : Type*) : (p : ℕ)→I→ZeroColumns I p
  | 0=>id
  | p+1=>some∘zeroOldIndex I p

theorem zeroOldIndex_injective (I : Type*) (p : ℕ) : Function.Injective (zeroOldIndex I p) := by
  induction p with
  | zero=>exact Function.injective_id
  | succ p ih=>exact fun _ _ h=>ih (Option.some.inj h)

theorem zeroColumns_card (I : Type*) [Fintype I] (p : ℕ) :
    Fintype.card (ZeroColumns I p)=Fintype.card I+p := by
  induction p with
  | zero=>rfl
  | succ p ih=>
    change Fintype.card (Option (ZeroColumns I p))=_
    rw [Fintype.card_option,ih]
    omega

def zeroPad (D : Matrix (Fin r) I ℤ) : (p : ℕ)→Matrix (Fin (r+p)) (ZeroColumns I p) ℤ
  | 0=>D
  | p+1=>zeroExtend (zeroPad D p)

theorem zero_pad_surjective (D : Matrix (Fin r) I ℤ) (hD : Function.Surjective D.mulVec) (p : ℕ) :
    Function.Surjective (zeroPad D p).mulVec := by
  induction p with
  | zero=>exact hD
  | succ p ih=>exact zero_extend_surjective _ ih

theorem zero_pad_full_minor_cap (D : Matrix (Fin r) I ℤ) (Δ : ℕ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (p : ℕ) (f : Fin (r+p)→ZeroColumns I p) :
    (Matrix.of (fun i j=>zeroPad D p i (f j)) : Matrix (Fin (r+p)) (Fin (r+p)) ℤ).det.natAbs≤Δ := by
  induction p with
  | zero=>exact hD f
  | succ p ih=>exact zero_extend_full_minor_cap _ Δ ih f

theorem zero_pad_full_minor_attainment (D : Matrix (Fin r) I ℤ) (Δ : ℕ)
    (hD : ∃ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs=Δ)
    (p : ℕ) :
    ∃ f : Fin (r+p)→ZeroColumns I p,
      (Matrix.of (fun i j=>zeroPad D p i (f j)) : Matrix (Fin (r+p)) (Fin (r+p)) ℤ).det.natAbs=Δ := by
  induction p with
  | zero=>exact hD
  | succ p ih=>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Fin.cases none (some∘f),?_⟩
    change (Matrix.of (fun i j=>zeroExtend (zeroPad D p) i (Fin.cases none (some∘f) j)) :
      Matrix (Fin (r+p+1)) (Fin (r+p+1)) ℤ).det.natAbs=_
    rw [zero_extend_full_minor_attainment,hf]

/-- Exact kernel of every padded matrix: the old coordinates form the
original kernel and every added coordinate is exactly zero. -/
theorem zero_pad_kernel_iff (D : Matrix (Fin r) I ℤ) (p : ℕ) (z : ZeroColumns I p→ℤ) :
    zeroPad D p *ᵥ z=0 ↔ D *ᵥ (z∘zeroOldIndex I p)=0 ∧
      ∀ j,j∉Set.range (zeroOldIndex I p)→z j=0 := by
  induction p with
  | zero=>
    change D *ᵥ z=0 ↔ D *ᵥ (z∘id)=0 ∧ ∀ j,j∉Set.range id→z j=0
    simp
    rfl
  | succ p ih=>
    change (Option (ZeroColumns I p)→ℤ) at z
    change zeroExtend (zeroPad D p) *ᵥ z=0 ↔
      D *ᵥ (z∘(some∘zeroOldIndex I p))=0 ∧
      ∀ j,j∉Set.range (some∘zeroOldIndex I p)→z j=0
    rw [zero_extend_kernel_iff,ih]
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      refine ⟨h₁,fun j hj=>?_⟩
      cases j with
      | none=>exact h₀
      | some k=>
        apply h₂ k
        intro hk
        obtain ⟨i,hi⟩ := hk
        exact hj ⟨i,by simp [hi]⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₂ none (by simp),h₁,fun j hj=>?_⟩
      apply h₂ (some j)
      rintro ⟨i,hi⟩
      exact hj ⟨i,Option.some.inj hi⟩

#print axioms zero_extend_kernel_iff
#print axioms zero_extend_surjective
#print axioms zero_extend_full_minor_cap
#print axioms zero_extend_full_minor_attainment
#print axioms zero_pad_surjective
#print axioms zero_pad_full_minor_cap
#print axioms zero_pad_full_minor_attainment
#print axioms zero_pad_kernel_iff
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
