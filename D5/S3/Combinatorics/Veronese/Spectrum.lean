/- GID: D5/S3/Combinatorics/Veronese/Spectrum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/Spectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Veronese determining matrix has simple positive spectrum. -/

import D5.S3.Combinatorics.Veronese.CompoundExteriorPower
import D5.S3.Combinatorics.Veronese.PositiveBlock
import D5.S3.Combinatorics.Graph.PerronFrobenius.MCMCSupplier.LinearAlgebra.Matrix.PerronFrobenius.Dominance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Order.PiLex

/-!
# Simple positive spectrum of the Veronese determining matrix

Primitivity gives a simple positive dominant root at each compound order.
Triangularization and the exterior-power coordinates identify the compound roots
with products indexed by subsets, with their multiplicities. Strict dominance
orders the factors by modulus, and consecutive positive prefix products give
the positive real roots of the original matrix.
-/

noncomputable section

namespace D5.S3.Combinatorics.Veronese

namespace Perron

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {A : Matrix n n ℝ}

omit [DecidableEq n] [Nonempty n] in
private theorem cast_eigen {r : ℝ} {v : n → ℝ} (h : A *ᵥ v = r • v) :
    (A.map (algebraMap ℝ ℂ)) *ᵥ (fun i => (v i : ℂ)) =
      (r : ℂ) • (fun i => (v i : ℂ)) := by
  ext i
  simpa [Function.comp_def, h, Pi.smul_apply] using
    (RingHom.map_mulVec (algebraMap ℝ ℂ) A v i).symm

omit [Nonempty n] in
private theorem eigen_pow {K : Type*} [Field K] {B : Matrix n n K}
    {lam : K} {x : n → K} (h : B *ᵥ x = lam • x) (k : ℕ) :
    B ^ k *ᵥ x = lam ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

/-- Equality on the spectral circle forces a complex eigenvector to be a multiple
of the positive Perron vector. Ratios are the stochastic similarity coordinates. -/
private theorem circle_eigenvector (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {μ : ℂ} {x : n → ℂ}
    (hx : (A.map (algebraMap ℝ ℂ)) *ᵥ x = μ • x)
    (hμ : ‖μ‖ = r) :
    ∃ c : ℂ, x = c • (fun i => (v i : ℂ)) := by
  obtain ⟨k, _, hAk⟩ := hA.exists_pos_pow
  let z : n → ℂ := fun j => x j / (v j : ℂ)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    Finset.univ_nonempty
  have hz : ∀ j, ‖z j‖ ≤ ‖z i‖ := fun j => hi j (mem_univ j)
  let d : ℝ := r ^ k * v i
  have hd : 0 < d := mul_pos (pow_pos hr _) (hv i)
  let w : n → ℝ := fun j => (A ^ k) i j * v j / d
  have hw : ∀ j, 0 < w j := fun j => div_pos (mul_pos (hAk i j) (hv j)) hd
  have hwSum : ∑ j, w j = 1 := by
    simp only [w, ← Finset.sum_div]
    have h := congr_fun (eigen_pow hAv k) i
    change (∑ j, (A ^ k) i j * v j) = d at h
    rw [h, div_self hd.ne']
  have hpow := eigen_pow hx k
  rw [← Matrix.map_pow A (algebraMap ℝ ℂ) k] at hpow
  have hrow : (∑ j, ((A ^ k) i j : ℂ) * x j) = μ ^ k * x i := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply] using congr_fun hpow i
  have hvC : ∀ j, (v j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hv j).ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have havg : ∑ j, w j • z j = (μ ^ k * x i) / (d : ℂ) := by
    rw [← hrow, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w, z, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hvC j, hdC]
  have havgNorm : ‖∑ j, w j • z j‖ = ‖z i‖ := by
    rw [havg, norm_div, norm_mul, norm_pow, hμ, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
    simp only [z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv i), d]
    field_simp
  have hconst : ∀ j, z j = z i := by
    intro j
    by_contra hne
    have hlt := norm_sum_lt_of_strictConvexSpace
      (t := Finset.univ) (w := w) (z := z) (r := ‖z i‖)
      (fun a _ => (hw a).le) hwSum (mem_univ j) (mem_univ i)
      hne (hw j).ne' (hw i).ne' (fun a _ => hz a)
    exact (not_lt_of_ge havgNorm.ge) hlt
  refine ⟨z i, ?_⟩
  ext j
  have h := hconst j
  change x j / (v j : ℂ) = z i at h
  exact (div_eq_iff (hvC j)).mp h

private theorem circle_eigenvalue (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {μ : ℂ} {x : n → ℂ} (hx0 : x ≠ 0)
    (hx : (A.map (algebraMap ℝ ℂ)) *ᵥ x = μ • x)
    (hμ : ‖μ‖ = r) : μ = (r : ℂ) := by
  obtain ⟨c, hc⟩ := circle_eigenvector hA hr hv hAv hx hμ
  have hc0 : c ≠ 0 := by
    intro he
    exact hx0 (by simp [hc, he])
  obtain ⟨i⟩ := ‹Nonempty n›
  have h := hx
  rw [hc, mulVec_smul, cast_eigen hAv, smul_smul, smul_smul] at h
  have he := congr_fun h i
  change c * (r : ℂ) * (v i : ℂ) = μ * c * (v i : ℂ) at he
  have hv0 : (v i : ℂ) ≠ 0 := by exact_mod_cast (hv i).ne'
  have hcr := mul_right_cancel₀ hv0 he
  exact (mul_right_cancel₀ hc0 ((mul_comm c (r : ℂ)).symm.trans hcr)).symm

omit [DecidableEq n] in
private theorem positive_pairing {u v : n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < u ⬝ᵥ v := by
  exact Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty

private theorem exists_positive_left (hA : A.IsPrimitive) {r : ℝ} {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ Aᵀ *ᵥ u = r • u := by
  obtain ⟨s, u, _, hu, hAu⟩ :=
    Matrix.exists_positive_eigenvector_of_irreducible hA.isIrreducible.transpose
  have he := Matrix.dotProduct_mulVec u A v
  rw [hAv, ← Matrix.mulVec_transpose, hAu, dotProduct_smul, smul_dotProduct] at he
  have hre : r = s := mul_right_cancel₀ (positive_pairing hu hv).ne' he
  exact ⟨u, hu, hre.symm ▸ hAu⟩

/-- The generalized eigenspace equals the line of positive right eigenvectors.
The positive left vector pairs nontrivially with that line and kills the
range of the shifted operator, so every generalized eigenvector is ordinary. -/
private theorem primitive_rootMultiplicity (hA : A.IsPrimitive) {r : ℝ} (hr : 0 < r)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    (A.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (r : ℂ) = 1 := by
  obtain ⟨u, hu, hAu⟩ := exists_positive_left hA hv hAv
  let B := A.map (algebraMap ℝ ℂ)
  let f : Module.End ℂ (n → ℂ) := B.toLin'
  let T := f - (r : ℂ) • (1 : Module.End ℂ (n → ℂ))
  let V : n → ℂ := fun i => (v i : ℂ)
  let U : n → ℂ := fun i => (u i : ℂ)
  have hV : B *ᵥ V = (r : ℂ) • V := cast_eigen hAv
  have hU : U ᵥ* B = (r : ℂ) • U := by
    rw [← Matrix.mulVec_transpose]
    exact cast_eigen hAu
  have hV0 : V ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have he := congr_fun h i
    change (v i : ℂ) = 0 at he
    exact (hv i).ne' (by exact_mod_cast he)
  have hUV : U ⬝ᵥ V ≠ 0 := by
    have hp := (positive_pairing hu hv).ne'
    have he : U ⬝ᵥ V = ((u ⬝ᵥ v : ℝ) : ℂ) := by
      simp [U, V, dotProduct]
    rw [he]
    exact_mod_cast hp
  have hT (x : n → ℂ) : T x = B *ᵥ x - (r : ℂ) • x := by
    simp [T, f, Matrix.toLin'_apply]
  have hkill (x : n → ℂ) : U ⬝ᵥ T x = 0 := by
    rw [hT, dotProduct_sub, Matrix.dotProduct_mulVec, hU,
      smul_dotProduct, dotProduct_smul, sub_self]
  have hline (x : n → ℂ) (hx : T x = 0) : ∃ c : ℂ, x = c • V := by
    rw [hT, sub_eq_zero] at hx
    exact circle_eigenvector hA hr hv hAv hx (by
      simpa [Complex.norm_real, Real.norm_eq_abs] using abs_of_pos hr)
  have hnoChain (x : n → ℂ) (hx : T (T x) = 0) : T x = 0 := by
    obtain ⟨c, hc⟩ := hline (T x) hx
    have he := hkill x
    rw [hc, dotProduct_smul, smul_eq_mul] at he
    have hc0 := (mul_eq_zero.mp he).resolve_right hUV
    simp [hc, hc0]
  have hpow : ∀ k : ℕ, ∀ x : n → ℂ, (T ^ k) x = 0 → T x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have he : x = 0 := by simpa using hx
      simp [he]
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      exact hnoChain x (ih (T x) hx)
  have hspace : f.maxGenEigenspace (r : ℂ) = ℂ ∙ V := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f (r : ℂ) x).mp hx
      obtain ⟨c, hc⟩ := hline x (hpow k x hk)
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · apply Submodule.span_le.mpr
      intro x hx
      have he : x = V := hx
      subst x
      apply (Module.End.mem_maxGenEigenspace f (r : ℂ) V).mpr
      refine ⟨1, ?_⟩
      change (T ^ 1) V = 0
      rw [pow_one, hT, hV, sub_self]
  have hdim := LinearMap.finrank_maxGenEigenspace_eq f (r : ℂ)
  rw [hspace, finrank_span_singleton hV0, Matrix.charpoly_toLin'] at hdim
  exact hdim.symm

/-- The positive Perron value occurs once in the complex characteristic
polynomial and strictly dominates every other root. -/
private theorem primitive_perron (hA : A.IsPrimitive) :
    let r := Matrix.CollatzWielandt.perronRoot A
    let p := (A.map (algebraMap ℝ ℂ)).charpoly
    0 < r ∧ p.rootMultiplicity (r : ℂ) = 1 ∧
      ∀ μ : ℂ, p.IsRoot μ → μ ≠ (r : ℂ) → ‖μ‖ < r := by
  obtain ⟨r, v, hr, hv, hAv, hrEq⟩ :=
    Matrix.perron_root_eq_positive_eigenvalue hA.isIrreducible hA.nonneg
  dsimp only
  rw [hrEq]
  refine ⟨hr, primitive_rootMultiplicity hA hr hv hAv, ?_⟩
  intro μ hroot hne
  have hspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have hle := Matrix.eigenvalue_abs_le_perron_root hA.isIrreducible hA.nonneg hspec
  rw [hrEq] at hle
  apply lt_of_le_of_ne hle
  intro he
  apply hne
  rw [← spectrum.Matrix_toLin'_eq_spectrum] at hspec
  obtain ⟨x, hx0, hx⟩ := Module.End.exists_eigenvector_of_mem_spectrum hspec
  exact circle_eigenvalue hA hr hv hAv hx0 (by simpa [Matrix.toLin'_apply] using hx) he

end Perron

/-- Products of the `k`-element index subsets, retaining all multiplicities. -/
private def indexedProducts {n : ℕ} (roots : Fin n → ℂ) (k : ℕ) : Multiset ℂ :=
  (Finset.univ.powersetCard k).val.map fun s => ∏ i ∈ s, roots i

/-- A positive real value occurs once and strictly dominates every other value in modulus. -/
private def HasSimplePositiveDominant (products : Multiset ℂ) : Prop := by
  classical
  exact ∃ r : ℝ, 0 < r ∧ products.count (r : ℂ) = 1 ∧
    ∀ z ∈ products, z ≠ (r : ℂ) → ‖z‖ < ‖(r : ℂ)‖

/-- The indexed product multiset is invariant under reordering the roots. -/
private theorem indexedProducts_comp_perm {n : ℕ} (roots : Fin n → ℂ) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) : indexedProducts (roots ∘ σ) k = indexedProducts roots k := by
  have hmap := Finset.powersetCard_map σ.toEmbedding k (Finset.univ : Finset (Fin n))
  rw [Finset.map_univ_equiv] at hmap
  conv_rhs =>
    unfold indexedProducts
    rw [hmap, Finset.map_val, Multiset.map_map]
  unfold indexedProducts
  apply congrArg (fun f : Finset (Fin n) → ℂ => (Finset.univ.powersetCard k).val.map f)
  funext s
  change (∏ i ∈ s, roots (σ i)) = ∏ i ∈ s.map σ.toEmbedding, roots i
  rw [Finset.prod_map]
  rfl

/-- The same product multiset in the increasing-tuple coordinates used by compounds. -/
private theorem indexedProducts_eq_tupleProducts {n : ℕ} (roots : Fin n → ℂ) (k : ℕ)
    [Fintype {r : Fin k → Fin n // StrictMono r}] :
    indexedProducts roots k =
      (Finset.univ : Finset {r : Fin k → Fin n // StrictMono r}).val.map
        (fun r => ∏ j : Fin k, roots (r.val j)) := by
  classical
  let image (r : {r : Fin k → Fin n // StrictMono r}) : Finset (Fin n) :=
    Finset.univ.map ⟨r.val, r.property.injective⟩
  have hsize (r : {r : Fin k → Fin n // StrictMono r}) : (image r).card = k := by
    simp [image]
  have hmem (r : {r : Fin k → Fin n // StrictMono r}) (j : Fin k) : r.val j ∈ image r :=
    Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  let e : {r : Fin k → Fin n // StrictMono r} ↪ Finset (Fin n) := ⟨image, by
    intro r t hrt
    apply Subtype.ext
    have hr : ∀ j, r.val j ∈ image t := fun j => hrt ▸ hmem r j
    exact (Finset.orderEmbOfFin_unique (hsize t) hr r.property).trans
      (Finset.orderEmbOfFin_unique (hsize t) (hmem t) t.property).symm⟩
  have he : Finset.univ.map e = (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp only [Finset.mem_map, Finset.mem_univ, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨r, rfl⟩
      exact hsize r
    · intro hs
      exact ⟨⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩,
        s.map_orderEmbOfFin_univ hs⟩
  rw [indexedProducts, ← he, Finset.map_val, Multiset.map_map]
  apply congrArg (fun f : {r : Fin k → Fin n // StrictMono r} → ℂ => Finset.univ.val.map f)
  funext r
  change (∏ i ∈ image r, roots i) = ∏ j : Fin k, roots (r.val j)
  dsimp only [image]
  rw [Finset.prod_map]
  rfl

/-- A simple dominant value gives a unique maximizing subset with positive product. -/
private theorem exists_maximizing_subset {n : ℕ} (roots : Fin n → ℂ) (k : ℕ) :
    HasSimplePositiveDominant (indexedProducts roots k) →
      ∃ s : Finset (Fin n), s.card = k ∧
        (∃ r : ℝ, 0 < r ∧ (∏ i ∈ s, roots i) = (r : ℂ)) ∧
        ∀ t : Finset (Fin n), t.card = k → t ≠ s →
          ‖∏ i ∈ t, roots i‖ < ‖∏ i ∈ s, roots i‖ := by
  classical
  let subsets := (Finset.univ : Finset (Fin n)).powersetCard k
  let product : Finset (Fin n) → ℂ := fun s => ∏ i ∈ s, roots i
  have hmem (s : Finset (Fin n)) : s ∈ subsets ↔ s.card = k := by simp [subsets]
  have hcount (r : ℂ) :
      (indexedProducts roots k).count r = (subsets.filter fun s => r = product s).card :=
    Multiset.count_map _ _ _
  change (∃ r : ℝ, 0 < r ∧ (indexedProducts roots k).count (r : ℂ) = 1 ∧
      ∀ z ∈ indexedProducts roots k, z ≠ (r : ℂ) → ‖z‖ < ‖(r : ℂ)‖) → _
  rintro ⟨r, hr, hc, hdom⟩
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp ((hcount (r : ℂ)).symm.trans hc)
  have hsr := Finset.mem_filter.mp (show s ∈ subsets.filter (fun t => (r : ℂ) = product t) by
    rw [hs]
    exact Finset.mem_singleton_self _)
  refine ⟨s, (hmem s).mp hsr.1, ⟨r, hr, hsr.2.symm⟩, ?_⟩
  intro t ht hts
  have htm := (hmem t).mpr ht
  have hne : product t ≠ (r : ℂ) := by
    intro heq
    have ht' : t ∈ subsets.filter (fun u => (r : ℂ) = product u) :=
      Finset.mem_filter.mpr ⟨htm, heq.symm⟩
    rw [hs] at ht'
    exact hts (Finset.mem_singleton.mp ht')
  change ‖product t‖ < ‖product s‖
  rw [← hsr.2]
  exact hdom (product t) (Multiset.mem_map.mpr ⟨t, htm, rfl⟩) hne

/-- Swapping an included index for an excluded one in a strict maximizing subset
forces a strict modulus inequality across its boundary. -/
private theorem norm_lt_of_notMem_of_mem {n : ℕ} {roots : Fin n → ℂ}
    {s : Finset (Fin n)}
    (hmax : ∀ t : Finset (Fin n), t.card = s.card → t ≠ s →
      ‖∏ i ∈ t, roots i‖ < ‖∏ i ∈ s, roots i‖)
    {i j : Fin n} (hi : i ∉ s) (hj : j ∈ s) : ‖roots i‖ < ‖roots j‖ := by
  let t := insert i (s.erase j)
  have hie : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have htc : t.card = s.card := by
    have hcard := Finset.card_erase_add_one hj
    simpa only [t, Finset.card_insert_of_notMem hie] using hcard
  have hts : t ≠ s := fun h => hi (h ▸ Finset.mem_insert_self i (s.erase j))
  have hlt := hmax t htc hts
  rw [show t = insert i (s.erase j) from rfl, Finset.prod_insert hie,
    ← Finset.mul_prod_erase s roots hj, Complex.norm_mul, Complex.norm_mul] at hlt
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge (mul_le_mul_of_nonneg_right h (norm_nonneg _))) hlt

private def initialIndices {n k : ℕ} (hk : k ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hk)

private theorem mem_initialIndices {n k : ℕ} {hk : k ≤ n} {i : Fin n} :
    i ∈ initialIndices hk ↔ i.val < k := by
  simp only [initialIndices, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i.val, hi⟩, rfl⟩⟩

private theorem card_initialIndices {n k : ℕ} (hk : k ≤ n) : (initialIndices hk).card = k := by
  simp [initialIndices]

private theorem prod_initialIndices_succ {n : ℕ} (roots : Fin n → ℂ) {k : ℕ}
    (hk : k + 1 ≤ n) :
    (∏ i ∈ initialIndices hk, roots i) =
      (∏ i ∈ initialIndices (Nat.le_of_succ_le hk), roots i) * roots ⟨k, hk⟩ := by
  simp only [initialIndices, Finset.prod_map, Fin.prod_univ_castSucc]
  rfl

private theorem dominant_initialIndices {n k : ℕ} {roots : Fin n → ℂ}
    (hsorted : Antitone fun i => ‖roots i‖) (hk : k ≤ n)
    (h : HasSimplePositiveDominant (indexedProducts roots k)) :
    (∃ r : ℝ, 0 < r ∧ (∏ i ∈ initialIndices hk, roots i) = (r : ℂ)) ∧
      ∀ i ∉ initialIndices hk, ∀ j ∈ initialIndices hk, ‖roots i‖ < ‖roots j‖ := by
  obtain ⟨s, hsize, hpos, hmax⟩ := exists_maximizing_subset roots k h
  have hbound {i j : Fin n} (hi : i ∉ s) (hj : j ∈ s) : ‖roots i‖ < ‖roots j‖ :=
    norm_lt_of_notMem_of_mem (fun t ht => hmax t (ht.trans hsize)) hi hj
  have hsub : initialIndices hk ⊆ s := by
    intro i hi
    by_contra his
    have hex : ∃ j ∈ s, j ∉ initialIndices hk := by
      by_contra! hn
      have heq := Finset.eq_of_subset_of_card_le hn (by rw [card_initialIndices, hsize])
      exact his (heq ▸ hi)
    obtain ⟨j, hjs, hj⟩ := hex
    have hij : i ≤ j := by
      have hil := mem_initialIndices.mp hi
      have hjl := not_lt.mp (mt mem_initialIndices.mpr hj)
      exact Fin.le_def.mpr (hil.le.trans hjl)
    exact (not_lt_of_ge (hsorted hij)) (hbound his hjs)
  have heq : initialIndices hk = s :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_initialIndices, hsize])
  subst s
  exact ⟨hpos, fun i hi j hj => hbound hi hj⟩

/-- Simple, strictly dominant positive products at all nonempty subset sizes force
the roots to be positive real in strictly decreasing order after a permutation. -/
private theorem positive_distinct_roots_of_indexedProducts {n : ℕ} (roots : Fin n → ℂ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → HasSimplePositiveDominant (indexedProducts roots k)) :
    ∃ (σ : Equiv.Perm (Fin n)) (realRoots : Fin n → ℝ), StrictAnti realRoots ∧
      (∀ i, 0 < realRoots i) ∧ ∀ i, roots (σ i) = (realRoots i : ℂ) := by
  let key : Fin n → ℝᵒᵈ := fun i => OrderDual.toDual ‖roots i‖
  let σ := Tuple.sort key
  let sorted := roots ∘ σ
  have hsorted : Antitone fun i => ‖sorted i‖ := by
    intro i j hij
    exact Tuple.monotone_sort key hij
  have hpref {k : ℕ} (hk : k ≤ n) (hk₀ : 1 ≤ k) :=
    dominant_initialIndices hsorted hk (by
      simpa only [sorted, indexedProducts_comp_perm] using h k hk₀ hk)
  have hpositive (k : ℕ) (hk : k ≤ n) :
      ∃ r : ℝ, 0 < r ∧ (∏ i ∈ initialIndices hk, sorted i) = (r : ℂ) := by
    cases k with
    | zero => exact ⟨1, zero_lt_one, by simp [initialIndices]⟩
    | succ k => exact (hpref hk (Nat.succ_pos k)).1
  have hsortedPos (i : Fin n) : ∃ r : ℝ, 0 < r ∧ sorted i = (r : ℂ) := by
    obtain ⟨a, ha, hpa⟩ := hpositive i.val i.isLt.le
    obtain ⟨b, hb, hpb⟩ := hpositive (i.val + 1) i.isLt
    refine ⟨b / a, div_pos hb ha, ?_⟩
    rw [Complex.ofReal_div]
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr ha.ne')).mpr
    rw [mul_comm, ← hpa, ← hpb, prod_initialIndices_succ]
  have hstrict : StrictAnti fun i => ‖sorted i‖ := by
    intro i j hij
    exact (hpref i.isLt (Nat.succ_pos i.val)).2 j
      (fun hj => (not_lt_of_ge (Fin.lt_def.mp hij)) (mem_initialIndices.mp hj))
      i (mem_initialIndices.mpr (Nat.lt_succ_self _))
  choose realRoots hpos heq using hsortedPos
  refine ⟨σ, realRoots, ?_, hpos, heq⟩
  intro i j hij
  have hlt := hstrict hij
  simp only [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hpos i), abs_of_pos (hpos j)] at hlt
  exact hlt

namespace CompoundSpectrum

open Matrix Module Polynomial PrincipalMinors CompoundExteriorPower

private theorem minor_eq_zero_of_crossing {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (r c : MinorIndex n k) {p : Fin k}
    (hp : c.val p < r.val p) :
    orderedMinors A k r c = 0 := by
  classical
  change (A.submatrix r.val c.val).det = 0
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hex : ∃ j : Fin k, j ≤ p ∧ p ≤ σ j := by
    by_contra! h
    have hsub : (Finset.Iic p).map σ.toEmbedding ⊆ Finset.Iio p := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_Iio.mpr (h i (Finset.mem_Iic.mp hi))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map] at hle
    have hlt : Finset.Iio p ⊂ Finset.Iic p := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro i hi
        exact Finset.mem_Iic.mpr (Finset.mem_Iio.mp hi).le
      · intro heq
        have hm : p ∈ Finset.Iic p := Finset.mem_Iic.mpr le_rfl
        rw [← heq] at hm
        exact (lt_irrefl p) (Finset.mem_Iio.mp hm)
    exact (Finset.card_lt_card hlt).not_ge hle
  obtain ⟨j, hj, hσj⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ j), smul_zero]
  exact hA ((c.property.monotone hj).trans_lt (hp.trans_le (r.property.monotone hσj)))

private local instance {n k : ℕ} : LinearOrder (MinorIndex n k) :=
  LinearOrder.lift' (fun r : MinorIndex n k => (toLex r.val : Lex (Fin k → Fin n)))
    (fun _ _ h => Subtype.ext (congrArg ofLex h))

private theorem orderedMinors_isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (k : ℕ) : (orderedMinors A k).IsUpperTriangular := by
  intro r c h
  change Pi.Lex (· < ·) (· < ·) c.val r.val at h
  obtain ⟨p, _, hp⟩ := h
  exact minor_eq_zero_of_crossing hA r c hp

private theorem orderedMinors_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) {k : ℕ} (r : MinorIndex n k) :
    orderedMinors A k r r = ∏ i : Fin k, A (r.val i) (r.val i) :=
  Matrix.det_of_isUpperTriangular (fun _ _ hij => hA (r.property hij))

private theorem exists_upperTriangular_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (n : ℕ) (hdim : finrank ℂ V = n) :
    ∃ b : Basis (Fin n) ℂ V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  classical
  induction n generalizing V with
  | zero =>
    exact ⟨Module.finBasisOfFinrankEq ℂ V hdim, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    let : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.zero_lt_succ n)
    obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    let W : Submodule ℂ V := ℂ ∙ v
    have hW : W ≤ W.comap f := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change f (a • v) ∈ W
      rw [map_smul, hv.apply_eq_smul]
      exact W.smul_mem _ (W.smul_mem _ (Submodule.mem_span_singleton_self v))
    have hWdim : finrank ℂ W = 1 := finrank_span_singleton hv0
    have hQdim : finrank ℂ (V ⧸ W) = n := by
      have hrs := W.finrank_quotient_add_finrank
      rw [hWdim, hdim] at hrs
      omega
    obtain ⟨bQ, hbQ⟩ := ih (W.mapQ W f hW) hQdim
    let bW := Module.finBasisOfFinrankEq ℂ W hWdim
    let b := bW.sumQuot bQ
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have e_zero (i : Fin 1) : e (Sum.inl i) = 0 :=
      Fin.ext (by simp [e, Subsingleton.elim i 0])
    have e_succ (i : Fin n) : e (Sum.inr i) = i.succ :=
      Fin.ext (by simp [e])
    refine ⟨b.reindex e, ?_⟩
    intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i
    · rw [e_zero] at hij
      exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    · rcases j with j | j
      · simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply, b, Basis.sumQuot_inl]
        exact Basis.sumQuot_repr_inr_of_mem bW bQ _ (hW (bW j).property) i
      · have hij' : j < i := by simpa only [id, e_succ, Fin.succ_lt_succ_iff] using hij
        simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply, b, Basis.sumQuot_repr_inr]
        rw [show W.mkQ (f (b (Sum.inr j))) = (W.mapQ W f hW) (W.mkQ (b (Sum.inr j))) from rfl,
          W.mkQ_apply, Basis.sumQuot_inr]
        simpa only [LinearMap.toMatrix_apply] using hbQ hij'

private theorem roots_upperTriangular {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} (hA : A.IsUpperTriangular) :
    A.charpoly.roots = Finset.univ.val.map (fun i => A i i) := by
  rw [Matrix.charpoly_of_isUpperTriangular A hA]
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_apply] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => A i i)

/-- The diagonal in a triangular basis indexes the characteristic roots with
their multiplicities, and its indexed products give the roots of each compound. -/
private theorem exists_compound_root_indexing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ roots : Fin n → ℂ,
      (A.map Complex.ofRealHom).charpoly = ∏ i, (X - C (roots i)) ∧
      ∀ k, ((PrincipalMinors.compound A k).map Complex.ofRealHom).charpoly.roots =
        indexedProducts roots k := by
  let b₀ := Pi.basisFun ℂ (Fin n)
  let f := (A.map Complex.ofRealHom).toLin b₀ b₀
  obtain ⟨b, hb⟩ :=
    exists_upperTriangular_basis f n (by simp [Module.finrank_eq_card_basis b₀])
  let T := LinearMap.toMatrix b b f
  let roots (i : Fin n) := T i i
  refine ⟨roots, ?_, ?_⟩
  · rw [← Matrix.charpoly_toLin (A.map Complex.ofRealHom) b₀,
      ← LinearMap.charpoly_toMatrix f b]
    exact Matrix.charpoly_of_isUpperTriangular T hb
  · intro k
    have hmap : (PrincipalMinors.compound A k).map Complex.ofRealHom =
        orderedMinors (A.map Complex.ofRealHom) k := by
      ext r c
      exact Complex.ofRealHom.map_det (A.submatrix r.val c.val)
    have h₀ : (orderedMinors (A.map Complex.ofRealHom) k).charpoly =
        (exteriorPower.map k f).charpoly := by
      simpa only [f, LinearMap.toMatrix_toLin] using
        CompoundExteriorPower.minors_charpoly_eq_exteriorPower b₀ f k
    have hT : (orderedMinors T k).charpoly = (exteriorPower.map k f).charpoly :=
      CompoundExteriorPower.minors_charpoly_eq_exteriorPower b f k
    rw [hmap, h₀, ← hT, roots_upperTriangular (orderedMinors_isUpperTriangular hb k)]
    simp_rw [orderedMinors_diag hb]
    exact (@indexedProducts_eq_tupleProducts n roots k
      (show Fintype (MinorIndex n k) from inferInstance)).symm

end CompoundSpectrum

open Matrix Polynomial

/-- The original real determining matrix has a characteristic polynomial with
exactly one linear factor for each positive root, in strictly decreasing order. -/
theorem determiningMatrix_charpoly_eq_prod_X_sub_C (b m r : ℕ) (hb : 2 ≤ b)
    (hd : 1 ≤ m - r - 1) :
    ∃ roots : Fin (m - r - 1) → ℝ, StrictAnti roots ∧ (∀ i, 0 < roots i) ∧
      ((determiningMatrix b m r).charpoly = ∏ i, (X - C (roots i)) ∧
        ((determiningMatrix b m r).map Complex.ofRealHom).charpoly =
          ∏ i, (X - C (roots i : ℂ))) := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    let A := determiningMatrix b (n + 1) r
    obtain ⟨roots, hchar, hproducts⟩ := CompoundSpectrum.exists_compound_root_indexing A
    have hdominant (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ n + 1 - r - 1) :
        HasSimplePositiveDominant (indexedProducts roots k) := by
      let B := PrincipalMinors.compound A k
      let p := (B.map Complex.ofRealHom).charpoly
      let : Nonempty (PrincipalMinors.MinorIndex (n + 1 - r - 1) k) :=
        ⟨⟨Fin.castLE hk, fun _ _ hij => hij⟩⟩
      have hB : B.IsPrimitive := determiningMatrix_compound_primitive b n r hb hk
      obtain ⟨hr, hsimple, hstrict⟩ := Perron.primitive_perron hB
      let ρ := Matrix.CollatzWielandt.perronRoot B
      have hρ : 0 < ρ := hr
      have hroots : p.roots = indexedProducts roots k := hproducts k
      rw [← hroots]
      exact ⟨ρ, hr, (Polynomial.count_roots p).trans hsimple, fun z hz hne => by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] using
          hstrict z (Polynomial.isRoot_of_mem_roots hz) hne⟩
    obtain ⟨σ, realRoots, horder, hpos, heq⟩ :=
      positive_distinct_roots_of_indexedProducts roots hdominant
    have hcomplex : (A.map Complex.ofRealHom).charpoly =
        ∏ i, (X - C (realRoots i : ℂ)) := by
      rw [hchar]
      calc
        (∏ i, (X - C (roots i))) = ∏ i, (X - C (roots (σ i))) :=
          (Equiv.prod_comp σ (fun i => X - C (roots i))).symm
        _ = ∏ i, (X - C (realRoots i : ℂ)) := by simp [heq]
    refine ⟨realRoots, horder, hpos, ?_, hcomplex⟩
    apply Polynomial.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
    rw [← Matrix.charpoly_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact hcomplex

end D5.S3.Combinatorics.Veronese
