/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Principal submatrix inertia bounds and generator witnesses give a uniform signature criterion. -/
import D5.S3.Combinatorics.Graph.SpectralBounds.SchmidtTuraProblem84

open Matrix QuadraticForm QuadraticMap
open scoped BigOperators

namespace ThresholdDistance

/-- The paper's zero-threshold dual in the original cell order. -/
noncomputable def signatureDual {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (x i : ℝ) - (discount i : ℝ)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then Real.sqrt 2 else 0

/-- A finite upper bound at each `some` coordinate. The `none` coordinates are unbounded. -/
abbrev SignatureBox (n : ℕ) := Fin n → Option ℕ

def SignatureBox.Contains {n : ℕ} (b : SignatureBox n) (x : Fin n → ℕ) : Prop :=
  ∀ i t, b i = some t → x i ≤ t

abbrev SignatureBox.Bounded {n : ℕ} (b : SignatureBox n) :=
  {i // (b i).isSome}

def SignatureBox.unboundedCount {n : ℕ} (b : SignatureBox n) : ℕ :=
  Fintype.card {i // (b i).isNone}

/-- Restriction to the bounded coordinates preserves their original adjacency and discounts. -/
noncomputable def SignatureBox.principal {n : ℕ} (b : SignatureBox n) :
    Matrix b.Bounded b.Bounded ℝ :=
  (signatureDual (fun i => (b i).getD 0)).submatrix Subtype.val Subtype.val

/-- The box principal submatrix padded by zero rows and columns at the unbounded indices. -/
noncomputable def SignatureBox.masked {n : ℕ} (b : SignatureBox n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (b i).isSome && (b j).isSome then (signatureDual (fun k => (b k).getD 0)) i j else 0

private theorem sigPos_mono {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Module.Finite ℝ X] {q r : QuadraticForm ℝ X} (hle : ∀ x, q x ≤ r x) :
    sigPos q ≤ sigPos r := by
  obtain ⟨S, hdim, hS⟩ := exists_finrank_eq_sigPos_and_posDef q
  rw [← hdim]
  exact le_sigPos_of_posDef r (fun x hx => (hS x hx).trans_le (hle x))

private theorem quadratic_le_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hdiag : ∀ i, A i i ≤ B i i)
    (hoff : ∀ i j, i ≠ j → A i j = B i j) (x : ι → ℝ) :
    A.toQuadraticForm' x ≤ B.toQuadraticForm' x := by
  let d : ι → ℝ := fun i => B i i - A i i
  have hB : B = A + diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [d]
    · simp [h, hoff i j h]
  rw [hB, quadratic_apply, quadratic_apply, add_mulVec, dotProduct_add]
  simp only [le_add_iff_nonneg_right, dotProduct]
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [mulVec_diagonal, ← mul_assoc, mul_comm (x i) (d i), mul_assoc]
  exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (mul_self_nonneg _)

private theorem quadratic_submatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p] (x : ι → ℝ)
    (hx : ∀ i j, (¬ p i ∨ ¬ p j) → x i * (A i j * x j) = 0) :
    (A.submatrix (fun i : Subtype p => i.val) Subtype.val).toQuadraticForm'
      (fun i => x i.val) = A.toQuadraticForm' x := by
  have hsum (f : ι → ℝ) (hf : ∀ i, ¬ p i → f i = 0) :
      (∑ i : Subtype p, f i.val) = ∑ i, f i := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro i _ hi
      exact hf i (by simpa using hi))
  simp only [quadratic_apply, dotProduct, mulVec, submatrix_apply, Finset.mul_sum]
  calc
    (∑ i : Subtype p, ∑ j : Subtype p, x i.val * (A i.val j.val * x j.val)) =
        ∑ i : Subtype p, ∑ j, x i.val * (A i.val j * x j) := by
      exact Finset.sum_congr rfl fun i _ => hsum _ fun j hj => hx _ j (.inr hj)
    _ = _ := hsum _ fun i hi => Finset.sum_eq_zero fun j _ => hx i j (.inl hi)

private theorem finrank_le_sigPos_of_posDef_comp {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (q : QuadraticForm ℝ Y) (f : X →ₗ[ℝ] Y) (hf : (q.comp f).PosDef) :
    Module.finrank ℝ X ≤ sigPos q := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hp := hf x hne
    change 0 < q (f x) at hp
    rw [LinearMap.mem_ker.mp hx, map_zero] at hp
    exact (lt_irrefl 0) hp
  rw [(LinearEquiv.ofInjective f hinj).finrank_eq]
  apply le_sigPos_of_posDef q
  rintro ⟨_, hy⟩ hne
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact hf x (by
    intro hx
    subst x
    apply hne
    exact Subtype.ext (map_zero f))

private theorem sigPos_comp_le {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (q : QuadraticForm ℝ Y) (f : X →ₗ[ℝ] Y) :
    sigPos (q.comp f) ≤ sigPos q := by
  obtain ⟨S, hdim, hS⟩ := exists_finrank_eq_sigPos_and_posDef (q.comp f)
  rw [← hdim]
  exact finrank_le_sigPos_of_posDef_comp q (f.comp S.subtype) hS

/-- Padding by zero rows and columns preserves the strictly positive index. -/
theorem SignatureBox.sigPos_masked_eq_principal {n : ℕ} (b : SignatureBox n) :
    sigPos b.masked.toQuadraticForm' = sigPos b.principal.toQuadraticForm' := by
  let p : Fin n → Prop := fun i => (b i).isSome = true
  let restrict : (Fin n → ℝ) →ₗ[ℝ] (b.Bounded → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val
  let q := b.principal.toQuadraticForm'
  have hmat : b.masked.submatrix (fun i : b.Bounded => i.val) Subtype.val = b.principal := by
    ext i j
    simp [SignatureBox.masked, SignatureBox.principal, i.property, j.property]
  have hform : b.masked.toQuadraticForm' = q.comp restrict := by
    ext x
    change b.masked.toQuadraticForm' x = b.principal.toQuadraticForm' (restrict x)
    rw [← hmat]
    symm
    exact quadratic_submatrix_eq b.masked p x (by
      intro i j hij
      rcases hij with hi | hj
      · simp [SignatureBox.masked, p, hi]
      · simp [SignatureBox.masked, p, hj])
  rw [hform]
  apply le_antisymm (sigPos_comp_le q restrict)
  have hsurj : Function.Surjective restrict :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  obtain ⟨extend, hextend⟩ := restrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hcomp : (q.comp restrict).comp extend = q := by
    ext x
    change q (restrict (extend x)) = q x
    exact congrArg q (LinearMap.congr_fun hextend x)
  simpa only [hcomp] using sigPos_comp_le (q.comp restrict) extend

private theorem sigPos_le_card_add_sigPos_principal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    [DecidablePred (fun i => ¬ p i)] :
    sigPos A.toQuadraticForm' ≤ Fintype.card {i // ¬ p i} +
      sigPos (A.submatrix (fun i : Subtype p => i.val) Subtype.val).toQuadraticForm' := by
  let Q := A.toQuadraticForm'
  let P := (A.submatrix (fun i : Subtype p => i.val) Subtype.val).toQuadraticForm'
  obtain ⟨S, hdim, hS⟩ := exists_finrank_eq_sigPos_and_posDef Q
  let project : S →ₗ[ℝ] ({i // ¬ p i} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp S.subtype
  let restrict : project.ker →ₗ[ℝ] (Subtype p → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp (S.subtype.comp project.ker.subtype)
  have hvanish (x : project.ker) (i : ι) (hi : ¬ p i) : (x : S).val i = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) ⟨i, hi⟩
  have hPos : (P.comp restrict).PosDef := by
    intro x hne
    have hx : (x : S) ≠ 0 := fun he => hne (Subtype.ext he)
    change 0 < P (restrict x)
    rw [show P (restrict x) = Q (x : S).val from
      quadratic_submatrix_eq A p (x : S).val (by
        intro i j hij
        rcases hij with hi | hj
        · rw [hvanish x i hi, zero_mul]
        · rw [hvanish x j hj, mul_zero, mul_zero])]
    exact hS _ hx
  have hker : Module.finrank ℝ project.ker ≤ sigPos P :=
    finrank_le_sigPos_of_posDef_comp (X := ↥project.ker) P restrict hPos
  have hrange : Module.finrank ℝ (LinearMap.range project) ≤ Fintype.card {i // ¬ p i} := by
    simpa only [Module.finrank_pi] using (LinearMap.range project).finrank_le
  have hdim' := project.finrank_range_add_finrank_ker
  rw [hdim] at hdim'
  change sigPos Q ≤ _ + sigPos P
  omega

private theorem sigPos_signatureDual_mono {n : ℕ} {x y : Fin n → ℕ} (hxy : x ≤ y) :
    sigPos (signatureDual x).toQuadraticForm' ≤ sigPos (signatureDual y).toQuadraticForm' := by
  refine sigPos_mono (quadratic_le_of_diagonal (fun i => ?_) (fun i j hij => ?_))
  · simpa only [signatureDual, ite_true, sub_le_sub_iff_right, Nat.cast_le] using hxy i
  · simp [signatureDual, hij]

private theorem sigPos_signatureDual_le_box {n : ℕ} {x : Fin n → ℕ} {b : SignatureBox n}
    (hx : b.Contains x) :
    sigPos (signatureDual x).toQuadraticForm' ≤ b.unboundedCount + sigPos b.principal.toQuadraticForm' := by
  have hcard : Fintype.card {i // ¬ (b i).isSome} = b.unboundedCount := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro i
    cases b i <;> simp
  have hcut := sigPos_le_card_add_sigPos_principal (signatureDual x) (fun i => (b i).isSome = true)
  rw [hcard] at hcut
  apply hcut.trans (Nat.add_le_add_left (sigPos_mono (quadratic_le_of_diagonal ?_ ?_)) _)
  · intro i
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp i.property
    have hxt := hx i.val t ht
    simpa [SignatureBox.principal, signatureDual, ht] using hxt
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    simp [SignatureBox.principal, signatureDual, hne]

private theorem graph_sigPos_signatureDual {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    h + positiveCount (graphDistance_hermitian G) =
      sigPos (signatureDual (cellSize cell)).toQuadraticForm' := by
  have hn : normalizedDual cell = signatureDual (cellSize cell) := by
    ext i j
    change (if i = j then (((cellSize cell i : ℤ) - discount i : ℤ) : ℝ)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then Real.sqrt 2 else 0) = _
    simp [signatureDual, Int.cast_sub]
  rw [graph_dual_positiveCount surj adj, ← sigPos_eq_positiveCount, (dualEntries_equiv cell).sigPos_eq, hn]

/-- For a graph with `h + 1` levels, positive rows and a covered complement
certify the signatures with at least two strictly positive distance eigenvalues. -/
theorem graph_positiveCount_ge_two_iff_of_signature_certificates {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h : ℕ}
    {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1)
    (generators : List (Fin (2 * (h + 1)) → ℕ))
    (boxes : List (SignatureBox (2 * (h + 1))))
    (positive : ∀ row ∈ generators, h + 2 ≤ sigPos (signatureDual row).toQuadraticForm')
    (negative : ∀ b ∈ boxes, b.unboundedCount + sigPos b.principal.toQuadraticForm' ≤ h + 1)
    (cover : ∀ x, (∀ i, 0 < x i) → (¬ ∃ row ∈ generators, row ≤ x) →
      ∃ b ∈ boxes, b.Contains x) :
    2 ≤ positiveCount (graphDistance_hermitian G) ↔ ∃ row ∈ generators, row ≤ cellSize cell := by
  have hgraph := graph_sigPos_signatureDual surj adj
  constructor
  · intro hpos
    by_contra hmiss
    obtain ⟨b, hb, hx⟩ := cover (cellSize cell) (cellSize_pos surj) hmiss
    have hle := (sigPos_signatureDual_le_box hx).trans (negative b hb)
    omega
  · rintro ⟨row, hr, hle⟩
    have hpos := (positive row hr).trans (sigPos_signatureDual_mono hle)
    omega

end ThresholdDistance
