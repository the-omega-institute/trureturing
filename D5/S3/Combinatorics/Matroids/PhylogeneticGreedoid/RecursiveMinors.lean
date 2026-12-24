/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Least-exponent coefficients of arbitrary recursive tree minors. -/

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Degrees
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.OrderedSubsets
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.BlockMinors
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.GenericMinors

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R τ ι : Type*} [CommRing R]

private theorem exponent_zero_of_not_mem_vars {p : MvPolynomial τ R} {m : τ →₀ ℕ}
    (hm : p.coeff m ≠ 0) {x : τ} (hx : x ∉ p.vars) : m x = 0 := by
  by_contra h
  exact hx ((mem_vars_iff_mem_support x).mpr
    ⟨m, MvPolynomial.mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr h⟩)

private theorem coeff_mul_of_disjoint_vars [DecidableEq τ] {p q : MvPolynomial τ R}
    (h : Disjoint p.vars q.vars) {m n : τ →₀ ℕ}
    (hm : p.coeff m ≠ 0) (hn : q.coeff n ≠ 0) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single_of_mem (m, n) (by simp) ?_
  rintro ⟨u, v⟩ huv hne
  change p.coeff u * q.coeff v = 0
  by_cases hu : p.coeff u = 0
  · rw [hu, zero_mul]
  by_cases hv : q.coeff v = 0
  · rw [hv, mul_zero]
  exfalso
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have he' (x : τ) : u x + v x = m x + n x := DFunLike.congr_fun he x
  have hpoint (x : τ) : u x = m x ∧ v x = n x := by
    by_cases hx : x ∈ p.vars
    · have hq : x ∉ q.vars := fun hq => Finset.disjoint_left.mp h hx hq
      have hvx := exponent_zero_of_not_mem_vars hv hq
      have hnx := exponent_zero_of_not_mem_vars hn hq
      exact ⟨by simpa [hvx, hnx] using he' x, hvx.trans hnx.symm⟩
    · have hux := exponent_zero_of_not_mem_vars hu hx
      have hmx := exponent_zero_of_not_mem_vars hm hx
      exact ⟨hux.trans hmx.symm, by simpa [hux, hmx] using he' x⟩
  exact hne (Prod.ext (Finsupp.ext fun x => (hpoint x).1) (Finsupp.ext fun x => (hpoint x).2))

/-- A coefficient-one witness from each factor survives the product when the
factor variable sets are disjoint. The product also inherits the degree bound. -/
theorem renamed_product_witness [Nontrivial R] {V : ι → Type*}
    (s : Finset ι) (e : ∀ i, V i ↪ τ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)))
    (p : ∀ i, MvPolynomial (V i) R) (m : ∀ i, V i →₀ ℕ)
    (hm : ∀ i ∈ s, (p i).coeff (m i) = 1)
    (hdeg : ∀ i ∈ s, ∀ x, (p i).degreeOf x ≤ 1) :
    let q := ∏ i ∈ s, rename (e i) (p i)
    q.coeff (∑ i ∈ s, (m i).embDomain (e i)) = 1 ∧ ∀ x, q.degreeOf x ≤ 1 := by
  classical
  let f (i : ι) := rename (e i) (p i)
  let b (i : ι) := (m i).embDomain (e i)
  have hf (i : ι) (x : τ) (hx : x ∈ (f i).vars) : x ∈ Set.range (e i) := by
    obtain ⟨y, _, hy⟩ := mem_vars_rename (e i) (p i) hx
    exact ⟨y, hy⟩
  have hdegree (i : ι) (x : τ) (hx : x ∉ Set.range (e i)) : (f i).degreeOf x = 0 :=
    not_not.mp fun h => hx (hf i x (mem_vars_iff_degreeOf_ne_zero.mpr h))
  change (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = 1 ∧
    ∀ x, (∏ i ∈ s, f i).degreeOf x ≤ 1
  constructor
  · clear hdeg hdegree
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hci : (f i).coeff (b i) = 1 :=
        (coeff_rename_embDomain (e i) (p i) (m i)).trans (hm i (Finset.mem_insert_self i s))
      have hcs := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      have hd : Disjoint (f i).vars (∏ j ∈ s, f j).vars := by
        apply Finset.disjoint_left.mpr
        intro x hxi hxs
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (vars_prod f hxs)
        exact Set.disjoint_left.mp (hdisj i j (by rintro rfl; exact hi hj))
          (hf i x hxi) (hf j x hxj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        coeff_mul_of_disjoint_vars hd (hci.trans_ne one_ne_zero) (hcs.trans_ne one_ne_zero),
        hci, hcs, mul_one]
  · intro x
    apply (degreeOf_prod_le x s f).trans
    by_cases hx : ∃ i ∈ s, x ∈ Set.range (e i)
    · obtain ⟨i, hi, y, rfl⟩ := hx
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [degreeOf_rename_of_injective (e i).injective]
        exact hdeg i hi y
      · intro j _ hji
        exact hdegree j _ (fun h =>
          Set.disjoint_left.mp (hdisj j i hji) h ⟨y, rfl⟩)
    · rw [Finset.sum_eq_zero fun i hi => hdegree i x (fun h => hx ⟨i, hi, h⟩)]
      exact Nat.zero_le 1

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {A : Type*} [CommRing A]
variable {d k : ℕ} {n a b : Fin d → ℕ}

private theorem submatrix_blockDiagonal_assemble (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) A)
    (u : ∀ i, Fin (a i) ↪o Fin (n i)) (v : ∀ i, Fin (b i) ↪o Fin (n i)) :
    (Matrix.blockDiagonal' M).submatrix
      (fun x : Σ i, Fin (a i) => ⟨x.1, u x.1 x.2⟩)
      (fun x : Σ i, Fin (b i) => ⟨x.1, v x.1 x.2⟩) =
    Matrix.blockDiagonal' (fun i => (M i).submatrix (u i) (v i)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases h : i = j
  · subst j
    simp [Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply_ne, h]

theorem unbalanced_block_minor (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) A)
    (u v : Fin k ↪o Fin (∑ i, n i))
    (hne : ∃ i, (indexFiber n (orderedImage u) i).card ≠
      (indexFiber n (orderedImage v) i).card) :
    ((Matrix.blockDiagonal' M).submatrix
      (finSigmaFinEquiv.symm ∘ u) (finSigmaFinEquiv.symm ∘ v)).det = 0 := by
  let hu := sum_card_orderedImage u
  let hv := sum_card_orderedImage v
  let ul := localOrder (orderedImage u)
  let vl := localOrder (orderedImage v)
  have heu : u = assemble hu ul := eq_assemble_of_fibers u hu ul (orderedImage_localOrder _)
  have hev : v = assemble hv vl := eq_assemble_of_fibers v hv vl (orderedImage_localOrder _)
  rw [heu, hev]
  have reindexU : finSigmaFinEquiv.symm ∘ assemble hu ul =
      (fun x : Σ i, Fin (indexFiber n (orderedImage u) i).card => ⟨x.1, ul x.1 x.2⟩) ∘
        regroup hu := funext (assemble_apply hu ul)
  have reindexV : finSigmaFinEquiv.symm ∘ assemble hv vl =
      (fun x : Σ i, Fin (indexFiber n (orderedImage v) i).card => ⟨x.1, vl x.1 x.2⟩) ∘
        regroup hv := funext (assemble_apply hv vl)
  rw [reindexU, reindexV, ← Matrix.submatrix_submatrix, submatrix_blockDiagonal_assemble]
  exact det_blockDiagonal_minor_eq_zero _ (regroup hu) (regroup hv) (by simpa using hne)

variable {R Γ : Type*} [Field R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

abbrev childVars (child : Fin d → Tree Γ) := Σ i, (child i).Vars

noncomputable def childBlock (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ) :
    Matrix (Σ i, Fin (child i).size) (Σ i, Fin (child i).size)
      (AddMonoidAlgebra (MvPolynomial (childVars child) R) Γ) :=
  Matrix.blockDiagonal' fun i =>
    Matrix.diagonal (fun j : Fin (child i).size =>
      AddMonoidAlgebra.single (φ i j.val - φ i (j.val + 1)) 1) *
    ((child i).matrix R).map
      (AddMonoidAlgebra.mapRingHom Γ (rename (R := R) (Function.Embedding.sigmaMk (β := fun j => (child j).Vars) i)).toRingHom)

noncomputable def childBlockMinor (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ)
    (u v : Fin k ↪o Fin (∑ i, (child i).size)) :
    AddMonoidAlgebra (MvPolynomial (childVars child) R) Γ :=
  ((childBlock child φ).submatrix
    (finSigmaFinEquiv.symm ∘ u) (finSigmaFinEquiv.symm ∘ v)).det

theorem childBlockMinor_balanced (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ)
    (ih : ∀ i, (child i).MinorLeadingCoefficients R)
    (s t : ∀ i, Fin (a i) ↪o Fin (child i).size) (h : (∑ i, a i) = k) :
    let g := ∑ i, ((∑ j, (φ i (s i j).val - φ i ((s i j).val + 1))) +
      (child i).exponent (orderedImage (t i)))
    let p := childBlockMinor (R := R) child φ (assemble h s) (assemble h t)
    Below p g ∧ (∃ m, (p.coeff g).coeff m = 1) ∧ (∀ x, (p.coeff g).degreeOf x ≤ 1) := by
  classical
  dsimp only
  let c (i : Fin d) (j : Fin (child i).size) := φ i j.val - φ i (j.val + 1)
  let e (i : Fin d) := (child i).exponent (orderedImage (t i))
  let f (i : Fin d) : (child i).Vars ↪ childVars child := Function.Embedding.sigmaMk (β := fun j => (child j).Vars) i
  let F (i : Fin d) := AddMonoidAlgebra.mapRingHom Γ (rename (R := R) (f i)).toRingHom
  let P (i : Fin d) := (((child i).matrix R).submatrix (s i) (t i)).det
  let g := ∑ i, ((∑ j, c i (s i j)) + e i)
  have hc (i : Fin d) :
      Below (P i) (e i) ∧ (∃ m, ((P i).coeff (e i)).coeff m = 1) ∧
        (∀ x, ((P i).coeff (e i)).degreeOf x ≤ 1) := ih i (a i) (s i) (t i)
  have hbelow (i : Fin d) : Below (F i (P i)) (e i) := by
    intro x hx
    rw [AddMonoidAlgebra.coeff_mapRingHom, (hc i).1 x hx, map_zero]
  have hdet (i : Fin d) :
      (((child i).matrix R |>.map (F i)).submatrix (s i) (t i)).det = F i (P i) :=
    ((F i).map_det _).symm
  have hblock := scaled_block_minor_coeff
    (fun i => ((child i).matrix R).map (F i)) c e
    (fun i => s i) (fun i => t i)
    (finSigmaFinEquiv.symm : Fin (∑ i, a i) ≃ Σ i, Fin (a i))
    (fun i => by rw [hdet i]; exact hbelow i)
  have hregS : finSigmaFinEquiv.symm ∘ assemble h s =
      (fun x : Σ i, Fin (a i) => ⟨x.1, s x.1 x.2⟩) ∘ regroup h :=
    funext (assemble_apply h s)
  have hregT : finSigmaFinEquiv.symm ∘ assemble h t =
      (fun x : Σ i, Fin (a i) => ⟨x.1, t x.1 x.2⟩) ∘ regroup h :=
    funext (assemble_apply h t)
  let p := childBlockMinor (R := R) child φ (assemble h s) (assemble h t)
  have hp : Below p g ∧ p.coeff g = ∏ i, rename (f i) ((P i).coeff (e i)) := by
    have hcoeff (i : Fin d) : (F i (P i)).coeff (e i) = rename (f i) ((P i).coeff (e i)) :=
      AddMonoidAlgebra.coeff_mapRingHom _ _ _
    dsimp only at hblock
    simp only [hdet, hcoeff] at hblock
    dsimp only [p, childBlockMinor]
    rw [hregS, hregT]
    subst k
    have hreg : regroup (a := a) rfl = finSigmaFinEquiv.symm := by
      apply Equiv.ext
      intro j
      rfl
    rw [hreg]
    exact hblock
  change Below p g ∧ (∃ m, (p.coeff g).coeff m = 1) ∧ (∀ x, (p.coeff g).degreeOf x ≤ 1)
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  choose m hm using fun i => (hc i).2.1
  have hdisj (i j : Fin d) (hne : i ≠ j) : Disjoint (Set.range (f i)) (Set.range (f j)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hne (congrArg Sigma.fst hy).symm
  obtain ⟨hw, hdeg⟩ := renamed_product_witness univ f hdisj
    (fun i => (P i).coeff (e i)) m (fun i _ => hm i) (fun i _ => (hc i).2.2)
  exact ⟨⟨_, hw⟩, hdeg⟩

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R Γ : Type*} [Field R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {d k : ℕ}

theorem childBlockMinor_minimum (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ)
    (hc : ∀ i, Monotone (fun j : Fin (child i).size => φ i j.val - φ i (j.val + 1)))
    (ih : ∀ i, (child i).MinorLeadingCoefficients R)
    (v : Fin k ↪o Fin (∑ i, (child i).size)) :
    let g := (Tree.node d child φ).exponent (orderedImage v)
    let p := fun u => childBlockMinor (R := R) child φ u v
    (∀ u, Below (p u) g) ∧
      (∀ u x, ((p u).coeff g).degreeOf x ≤ 1) ∧
      (∃ u m, ((p u).coeff g).coeff m = 1) := by
  classical
  dsimp only
  let n (i : Fin d) := (child i).size
  let s := orderedImage v
  let a (i : Fin d) := (indexFiber n s i).card
  let h := sum_card_orderedImage v
  let t := localOrder s
  let rowPrefix (i : Fin d) : Fin (a i) ↪o Fin (n i) :=
    prefixOrder (indexFiber_card_le s i)
  let g := (Tree.node d child φ).exponent s
  have hv : v = assemble h t := eq_assemble_of_fibers v h t (orderedImage_localOrder s)
  have hedge (i : Fin d) := min_edge_exponent (indexFiber_card_le s i) (φ i) (hc i)
  have hscore :
      g = ∑ i, ((φ i 0 - φ i (a i)) + (child i).exponent (orderedImage (t i))) := by
    simp only [g, Tree.exponent, t, orderedImage_localOrder, a]
    apply Finset.sum_congr rfl
    intro i _
    exact add_comm _ _
  have hm : ∃ u m, ((childBlockMinor (R := R) child φ u v).coeff g).coeff m = 1 := by
    have hp := childBlockMinor_balanced child φ ih rowPrefix t h
    dsimp only at hp
    have hg : (∑ i, ((∑ j, (φ i (rowPrefix i j).val - φ i ((rowPrefix i j).val + 1))) +
        (child i).exponent (orderedImage (t i)))) = g := by
      rw [hscore]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun x => x + (child i).exponent (orderedImage (t i))) (hedge i).1
    rw [hg, ← hv] at hp
    obtain ⟨m, hm⟩ := hp.2.1
    exact ⟨assemble h rowPrefix, m, hm⟩
  suffices hterm : ∀ u : Fin k ↪o Fin (∑ i, n i),
      Below (childBlockMinor (R := R) child φ u v) g ∧
        (∀ x, ((childBlockMinor (R := R) child φ u v).coeff g).degreeOf x ≤ 1) from
    ⟨fun u => (hterm u).1, fun u => (hterm u).2, hm⟩
  intro u
  by_cases hbal : ∀ i, (indexFiber n (orderedImage u) i).card = a i
  · let r (i : Fin d) := (indexFiber n (orderedImage u) i).orderEmbOfFin (hbal i)
    have hu : u = assemble h r := by
      apply eq_assemble_of_fibers
      intro i
      exact Finset.map_orderEmbOfFin_univ _ _
    have hp := childBlockMinor_balanced child φ ih r t h
    dsimp only at hp
    rw [← hu, ← hv] at hp
    let q := ∑ i, ((∑ j, (φ i (r i j).val - φ i ((r i j).val + 1))) +
      (child i).exponent (orderedImage (t i)))
    have hle : g ≤ q := by
      rw [hscore]
      apply Finset.sum_le_sum
      intro i _
      exact add_le_add ((hedge i).2 (r i)) le_rfl
    refine ⟨fun x hx => hp.1 x (hx.trans_le hle), ?_⟩
    rcases hle.eq_or_lt with he | hlt
    · intro x
      rw [he]
      exact hp.2.2 x
    · intro x
      rw [hp.1 g hlt, degreeOf_zero]
      exact Nat.zero_le _
  · rw [not_forall] at hbal
    have hz := unbalanced_block_minor (n := n)
      (fun i => Matrix.diagonal (fun j : Fin (child i).size =>
        AddMonoidAlgebra.single (φ i j.val - φ i (j.val + 1)) 1) *
        ((child i).matrix R).map
          (AddMonoidAlgebra.mapRingHom Γ
            (rename (R := R) (Function.Embedding.sigmaMk (β := fun j => (child j).Vars) i)).toRingHom)) u v hbal
    have hz' : childBlockMinor (R := R) child φ u v = 0 := hz
    rw [hz']
    exact ⟨fun _ _ => by simp, fun _ => by simp⟩

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R Γ : Type*} [Field R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

omit [IsOrderedAddMonoid Γ] in
private theorem leaf_minorLeadingCoefficients (selected : Bool) :
    (Tree.leaf selected : Tree Γ).MinorLeadingCoefficients R := by
  classical
  intro k u v
  have he (j : Fin k) : u j = v j := by
    cases selected
    · exact @Subsingleton.elim (Fin 0) _ (u j) (v j)
    · exact @Subsingleton.elim (Fin 1) _ (u j) (v j)
  have huv : u = v := DFunLike.ext _ _ he
  subst v
  change Below (((1 : Matrix _ _ _).submatrix u u).det) 0 ∧
    (∃ m, ((((1 : Matrix _ _ _).submatrix u u).det :
      AddMonoidAlgebra (MvPolynomial (Tree.leaf selected : Tree Γ).Vars R) Γ).coeff 0).coeff m = 1) ∧
    (∀ x, ((((1 : Matrix _ _ _).submatrix u u).det :
      AddMonoidAlgebra (MvPolynomial (Tree.leaf selected : Tree Γ).Vars R) Γ).coeff 0).degreeOf x ≤ 1)
  rw [Matrix.submatrix_one (⇑u) u.injective, Matrix.det_one]
  constructor
  · intro a ha
    simp [AddMonoidAlgebra.one_def, ne_of_gt ha]
  · exact ⟨⟨0, by simp⟩, fun x => by simp⟩

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private theorem matrix_node_eq {d : ℕ} (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ) :
    (Tree.node d child φ).matrix R =
      genericMatrix R Γ (∑ i, (child i).size) (childVars child) *
        ((childBlock (R := R) child φ).submatrix
          finSigmaFinEquiv.symm finSigmaFinEquiv.symm).map (gradedRename Sum.inr) := by
  classical
  rw [Tree.matrix]
  congr 1
  let f : AddMonoidAlgebra (MvPolynomial (childVars child) R) Γ →+*
      AddMonoidAlgebra (MvPolynomial (Tree.node d child φ).Vars R) Γ := gradedRename Sum.inr
  suffices h :
      Matrix.blockDiagonal' (fun i =>
        Matrix.diagonal (fun j : Fin (child i).size =>
          AddMonoidAlgebra.single (φ i j.val - φ i (j.val + 1)) 1) *
        ((child i).matrix R).map (gradedRename (fun x : (child i).Vars => Sum.inr ⟨i, x⟩))) =
      (childBlock (R := R) child φ).map f from
    congrArg (fun D => D.submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm) h
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  change _ = f (childBlock (R := R) child φ ⟨i, a⟩ ⟨j, b⟩)
  unfold childBlock
  by_cases h : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    let e : (child i).Vars → childVars child := fun x => ⟨i, x⟩
    let C := (child i).matrix R
    let scale (j : Fin (child i).size) := φ i j.val - φ i (j.val + 1)
    let incl : childVars child → (Tree.node d child φ).Vars := Sum.inr
    let scaleIn (j : Fin (child i).size) : AddMonoidAlgebra (MvPolynomial (childVars child) R) Γ :=
      AddMonoidAlgebra.single (scale j) 1
    let scaleOut (j : Fin (child i).size) :
        AddMonoidAlgebra (MvPolynomial (Tree.node d child φ).Vars R) Γ :=
      AddMonoidAlgebra.single (scale j) 1
    let childIn := C.map (gradedRename e)
    let childOut := C.map (gradedRename (incl ∘ e))
    change (Matrix.diagonal scaleOut * childOut) a b =
      f ((Matrix.diagonal scaleIn * childIn) a b)
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, map_mul]
    have hs : f (scaleIn a) = scaleOut a := by
      simp [f, gradedRename, scaleIn, scaleOut]
    rw [hs]
    exact congrArg (fun x => scaleOut a * x) (gradedRename_comp e incl (C a b)).symm
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h, map_zero]

theorem node_minorLeadingCoefficients {d : ℕ} (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ)
    (hc : ∀ i, Monotone (fun j : Fin (child i).size => φ i j.val - φ i (j.val + 1)))
    (ih : ∀ i, (child i).MinorLeadingCoefficients R) :
    (Tree.node d child φ).MinorLeadingCoefficients R := by
  intro k u v
  dsimp only
  rw [matrix_node_eq]
  obtain ⟨hlo, hdeg, hw⟩ := childBlockMinor_minimum child φ hc ih v
  exact genericMatrix_mul_leading
    ((childBlock (R := R) child φ).submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm)
    u v ((Tree.node d child φ).exponent (orderedImage v)) hlo hdeg hw

theorem recursiveMinorTheorem : RecursiveMinorTheorem R Γ := by
  intro t
  induction t with
  | leaf selected =>
    intro _
    exact leaf_minorLeadingCoefficients selected
  | node d child φ ih =>
    intro hc
    exact node_minorLeadingCoefficients child φ (fun i => (hc i).2) (fun i => ih i (hc i).1)

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
