/- GID: D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/EffectiveFillPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A dimension-only stabilization width for the cooperative fill-time correction. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank

/-! An explicit stabilization bound from the extreme points of the score polytope. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open Matrix Module
open scoped Matrix

variable {d : ℕ}

private theorem exists_square_rows {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hinj : Function.Injective A.mulVec) :
    ∃ e : n → m, (A.submatrix e id).det ≠ 0 := by
  classical
  have hrank : A.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj, Module.finrank_pi]
    simpa only [Matrix.coe_mulVecLin] using hinj
  have hrows : finrank ℝ (Submodule.span ℝ (Set.range A.row)) = Fintype.card n :=
    A.rank_eq_finrank_span_row.symm.trans hrank
  obtain ⟨v, hv, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
  choose g hg using hv
  let index : n ≃ Fin (finrank ℝ (Submodule.span ℝ (Set.range A.row))) :=
    (Fintype.equivFin n).trans (finCongr hrows.symm)

  let e : n → m := g ∘ index
  have h : LinearIndependent ℝ (A.submatrix e id).row := by
    convert hi.comp index index.injective using 1
    funext i
    exact hg (index i)
  exact ⟨e, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp h))⟩

def denominatorBound (n : ℕ) : ℕ :=
  (Finset.range (n.factorial + 1)).lcm (fun j => max 1 j)

private theorem uniform_denominator_of_full_column_rank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (hAx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hinj : Function.Injective (A.map (Int.castRingHom ℝ)).mulVec)
    (hcoeff : ∀ i j, |A i j| ≤ 1) :
    ∃ z : n → ℤ, ∀ i, (denominatorBound (Fintype.card n) : ℝ) * x i = z i := by
  classical
  let castInt := Int.castRingHom ℝ
  obtain ⟨e, hdet⟩ := exists_square_rows (A.map castInt) hinj
  let B : Matrix n n ℤ := A.submatrix e id
  have hmap : castInt.mapMatrix B = (A.map castInt).submatrix e id := rfl
  have hdetB : B.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hmap, ← castInt.map_det, hz, map_zero]
  have hcoeffB (i j : n) : (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (B i j) ≤ 1 :=
    hcoeff (e i) j
  have hbound : |B.det| ≤ ((Fintype.card n).factorial : ℤ) := by
    simpa using Matrix.det_le hcoeffB
  have hnat : B.det.natAbs ≤ (Fintype.card n).factorial := by
    exact_mod_cast (show (B.det.natAbs : ℤ) ≤ ((Fintype.card n).factorial : ℤ)
      by simpa only [Int.natCast_natAbs] using hbound)
  have hnz : B.det.natAbs ≠ 0 := by simpa using hdetB
  have hdiv : B.det ∣ (denominatorBound (Fintype.card n) : ℤ) := by
    apply Int.dvd_natCast.mpr
    have h := Finset.dvd_lcm (f := fun j : ℕ => max 1 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnat))
    simpa only [max_eq_right (Nat.one_le_iff_ne_zero.mpr hnz), denominatorBound] using h
  obtain ⟨c, hc⟩ := hdiv
  let rhs : n → ℤ := b ∘ e
  have hBx : castInt.mapMatrix B *ᵥ x = castInt ∘ rhs := by
    ext i
    exact congrFun hAx (e i)
  let z := B.adjugate *ᵥ rhs
  have happlied : ((castInt.mapMatrix B).adjugate * castInt.mapMatrix B) *ᵥ x =
      castInt ∘ z := by
    rw [← Matrix.mulVec_mulVec, hBx, ← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec castInt B.adjugate rhs i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at happlied
  refine ⟨fun i => c * z i, fun i => ?_⟩
  have he : (B.det : ℝ) * x i = z i := congrFun happlied i
  have hcR : (denominatorBound (Fintype.card n) : ℝ) = (B.det : ℝ) * c := by
    exact_mod_cast hc
  rw [hcR, Int.cast_mul, mul_right_comm, he, mul_comm]

private theorem uniform_denominator_extreme_point {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℤ) (b : m → ℤ)
    (x : n → ℝ) (hx : x ∈ (halfspaces M b).extremePoints ℝ)
    (hcoeff : ∀ i j, |M i j| ≤ 1) :
    ∃ z : n → ℤ, ∀ i, (denominatorBound (Fintype.card n) : ℝ)*x i = z i := by
  obtain ⟨A,c,hAx,hinj,hentry⟩ := extremePoint_activeSystem M b x hx
  refine uniform_denominator_of_full_column_rank A c x hAx hinj ?_
  intro i j
  rcases hentry i j with h | h
  · simpa only [h] using hcoeff i j
  · simp [h]


private theorem finite_of_uniform_integer_scale {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (D B : ℤ) (hD : D ≠ 0)
    (hgrid : ∀ x ∈ S, ∃ z : ι → ℤ, (∀ i, (D : ℝ) * x i = z i) ∧
      (∀ i, z i ∈ Set.Icc (-B) B)) :
    S.Finite := by
  classical
  choose z hcast hb using fun x : S => hgrid x x.property
  let emb (x : S) (i : ι) : Set.Icc (-B) B := ⟨z x i, hb x i⟩
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hi : Function.Injective emb := by
    intro x y h
    apply Subtype.ext
    funext i
    have hz : z x i = z y i := congrArg Subtype.val (congrFun h i)
    exact mul_left_cancel₀ hD' ((hcast x i).trans (by rw [hz, ← hcast y i]))
  let : Finite S := Finite.of_injective emb hi
  exact Set.toFinite S

private theorem compact_polyhedron_eq_convexHull_vertices {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hcompact : IsCompact S) (hconvex : Convex ℝ S)
    (hfinite : (S.extremePoints ℝ).Finite) :
    convexHull ℝ (S.extremePoints ℝ) = S := by
  have h := closure_convexHull_extremePoints hcompact hconvex
  rwa [(hfinite.isClosed_convexHull ℝ).closure_eq] at h

private theorem denominatorBound_pos (n : ℕ) : 0 < denominatorBound n := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun j _ => by omega)

private theorem score_vertex_coverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1) (B : ℕ) :
    let C := halfspaces (scoreMatrix A) (scoreRhs A B)
    let M := denominatorBound (Fintype.card (Option ι))
    (∀ x ∈ C.extremePoints ℝ, ∃ z : Option ι → ℤ, ∀ i, (M : ℝ)*x i = z i) ∧
      convexHull ℝ (C.extremePoints ℝ) = C := by
  let C := halfspaces (scoreMatrix A) (scoreRhs A B)
  let M := denominatorBound (Fintype.card (Option ι))
  have coeff (j : ScoreConstraint A) (i : Option ι) : |scoreMatrix A j i| ≤ 1 := by
    rcases j with ⟨s,j⟩ | σ
    · by_cases h : i = j <;> cases s <;> simp [scoreMatrix,h]
    · cases i with
      | none => simp [scoreMatrix]
      | some i => simpa [scoreMatrix] using hcoeff σ.val σ.property i
  have hgrid (x : Option ι → ℝ) (hx : x ∈ C.extremePoints ℝ) :
      ∃ z : Option ι → ℤ, ∀ i, (M : ℝ)*x i = z i :=
    uniform_denominator_extreme_point _ _ x hx coeff
  obtain ⟨hcompact,hconvex,_⟩ := score_polytope A B
  refine ⟨hgrid, compact_polyhedron_eq_convexHull_vertices hcompact hconvex ?_⟩
  have hM : 0 < M := denominatorBound_pos _
  apply finite_of_uniform_integer_scale (M : ℤ) ((M : ℤ)*(B+1))
    (by exact_mod_cast hM.ne')
  intro x hx
  obtain ⟨z,hz⟩ := hgrid x hx
  refine ⟨z,hz,fun i => ?_⟩
  have hbox := ((score_constraints A B x).mp (extremePoints_subset hx)).1 i
  have hin : |x i| ≤ (B : ℝ)+1 := by
    refine hbox.trans ?_
    cases i <;> simp [scoreBound]
  have hMR : 0 ≤ (M : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hin hMR
  rw [← abs_of_nonneg hMR, ← abs_mul, hz] at hm
  rw [abs_of_nonneg hMR] at hm
  have hzB : |z i| ≤ (M : ℤ)*(B+1) := by exact_mod_cast hm
  exact abs_le.mp hzB

private theorem exists_large_optimal_weight {ι : Type*} (s : Finset ι)
    (a score : ι → ℝ) (δ M k q r : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = r)
    (hmax : ∀ i ∈ s, score i ≤ δ)
    (hgap : ∀ i ∈ s, score i ≠ δ → 1 ≤ M * (δ - score i))
    (hM : 0 < M) (hmass : k * M < r)
    (herror : r * δ - ∑ i ∈ s, a i * score i ≤ k)
    (hscale : k * M + (s.filter (fun i => score i = δ)).card * q ≤ r) :
    ∃ i ∈ s, score i = δ ∧ q ≤ a i := by
  classical
  let opt := s.filter (fun i => score i = δ)
  let bad := s.filter (fun i => score i ≠ δ)
  have hbad : ∑ i ∈ bad, a i ≤ k * M := by
    calc
      ∑ i ∈ bad, a i ≤ ∑ i ∈ bad, a i * (M * (δ - score i)) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, hin⟩ := Finset.mem_filter.mp hi
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgap i his hin) (ha i his)
      _ ≤ ∑ i ∈ s, a i * (M * (δ - score i)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i his _
        exact mul_nonneg (ha i his) (mul_nonneg hM.le (sub_nonneg.mpr (hmax i his)))
      _ = M * (r * δ - ∑ i ∈ s, a i * score i) := by
        rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ k * M := by simpa only [mul_comm k M] using mul_le_mul_of_nonneg_left herror hM.le
  have hsplit : ∑ i ∈ opt, a i + ∑ i ∈ bad, a i = r := by
    rw [← hsum]
    exact Finset.sum_filter_add_sum_filter_not s (fun i => score i = δ) a
  by_contra h
  push Not at h
  have hoptnonempty : opt.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, zero_add] at hsplit
    linarith
  have hlt : ∑ i ∈ opt, a i < ∑ _i ∈ opt, q := by
    exact Finset.sum_lt_sum_of_nonempty hoptnonempty
      (fun i hi => let ⟨his, hie⟩ := Finset.mem_filter.mp hi; h i his hie)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  change k * M + (opt.card : ℝ) * q ≤ r at hscale
  linarith

universe u

private theorem extract_optimal_vertex {V : Type u} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {C : Set V} (score : V →ₗ[ℝ] ℝ) (hscore : score ≠ 0)
    (δ M k q r : ℝ) (hM : 0 < M) (hq : 0 < q) (hr : 0 < r)
    (hC : ∀ v ∈ C, score v ≤ δ)
    (hgrid : ∀ v ∈ C, ∃ z : ℤ, M * score v = z)
    (hδ : ∃ z : ℤ, M * δ = z)
    (hscale : k * M + (Module.finrank ℝ V : ℝ) * q ≤ r)
    {x : V} (hx : x ∈ convexHull ℝ C) (herror : r * (δ - score x) ≤ k) :
    ∃ (ι : Type u) (_ : Fintype ι) (vertex : ι → V) (weights : ι → ℝ) (j : ι),
      (∀ i, vertex i ∈ C) ∧
      (∀ i, 0 ≤ weights i) ∧
      (∑ i, weights i = r) ∧
      (∑ i, weights i • vertex i = r • x) ∧
      score (vertex j) = δ ∧ q ≤ weights j := by
  classical
  obtain ⟨ι, hι, v, w, hv, hind, hw, htotal, hxsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let weights (i : ι) := r * w i
  have hvC (i : ι) : v i ∈ C := hv ⟨i,rfl⟩
  have ha (i : ι) : 0 ≤ weights i := mul_nonneg hr.le (hw i).le
  have hs : ∑ i, weights i = r := by
    simp only [weights, ← Finset.mul_sum, htotal, mul_one]
  have hvsum : ∑ i, weights i • v i = r • x := by
    simp only [weights, mul_smul, ← Finset.smul_sum, hxsum]
  obtain ⟨zmax, hmaxint⟩ := hδ
  have hgap (i : ι) (hi : score (v i) ≠ δ) : 1 ≤ M * (δ - score (v i)) := by
    obtain ⟨z, hz⟩ := hgrid (v i) (hvC i)
    have hlt : (z : ℝ) < zmax := by
      rw [← hz, ← hmaxint]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (hC _ (hvC i)) hi) hM
    have hzmax : z < zmax := by exact_mod_cast hlt
    rw [mul_sub, hmaxint, hz, ← Int.cast_sub]
    exact_mod_cast (show (1 : ℤ) ≤ zmax - z by omega)
  let opt := (Finset.univ : Finset ι).filter fun i => score (v i) = δ
  let optVertex (i : opt) : V := v i.val
  have hopt i : score (optVertex i) = δ := (Finset.mem_filter.mp i.property).2
  have hindOpt : AffineIndependent ℝ optVertex :=
    hind.comp_embedding (Function.Embedding.subtype _)
  have hspan : vectorSpan ℝ (Set.range optVertex) ≤ score.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change score (optVertex i - optVertex j) = 0
    rw [map_sub, hopt i, hopt j, sub_self]
  have hker : Module.finrank ℝ score.ker < Module.finrank ℝ V := by
    have hlt : score.ker < ⊤ := lt_top_iff_ne_top.mpr (LinearMap.ker_eq_top.not.mpr hscore)
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt
  have hc : opt.card ≤ Module.finrank ℝ V := by
    have hdim := Submodule.finrank_mono hspan
    have hcard := hindOpt.card_le_finrank_succ
    rw [Fintype.card_coe] at hcard
    omega
  have herror' : r * δ - ∑ i, weights i * score (v i) ≤ k := by
    have h := congrArg score hvsum
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [h, ← mul_sub]
    exact herror
  have hcR : (opt.card : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hc
  have hscale' : k * M + (opt.card : ℝ) * q ≤ r :=
    (add_le_add (le_refl (k * M)) (mul_le_mul_of_nonneg_right hcR hq.le)).trans hscale
  have hdimpos : 0 < (Module.finrank ℝ V : ℝ) := by
    exact_mod_cast (Nat.zero_le _ |>.trans_lt hker)
  have hmass : k * M < r :=
    (lt_add_of_pos_right _ (mul_pos hdimpos hq)).trans_le hscale
  obtain ⟨j, _, hoptj, hweight⟩ := exists_large_optimal_weight (Finset.univ : Finset ι)
    weights (score ∘ v) δ M k q r (fun i _ => ha i) hs (fun i _ => hC _ (hvC i))
    (fun i _ => hgap i) hM hmass herror' hscale'
  exact ⟨ι, hι, v, weights, j, hvC, ha, hs, hvsum, hoptj, hweight⟩

private theorem scaled_halfspace_subtract_vertex {ι V J : Type*}
    [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (weights : ι → ℝ) (v : ι → V)
    (row : J → V →ₗ[ℝ] ℝ) (rhs : J → ℝ) (r q : ℝ)
    (j : ι) (hj : j ∈ s)
    (hnonneg : ∀ i ∈ s, 0 ≤ weights i)
    (htotal : ∑ i ∈ s, weights i = r) (hq : q ≤ weights j)
    (hvertex : ∀ i ∈ s, ∀ l, row l (v i) ≤ rhs l) (l : J) :
    row l ((∑ i ∈ s, weights i • v i) - q • v j) ≤ (r - q) * rhs l := by
  classical
  let removed (i : ι) : ℝ := if j = i then q else 0
  let weights' (i : ι) := weights i - removed i
  have hnonneg' (i : ι) (hi : i ∈ s) : 0 ≤ weights' i := by
    by_cases h : j = i
    · subst i
      simpa [weights', removed] using sub_nonneg.mpr hq
    · simpa [weights', removed, h] using hnonneg i hi
  have htotal' : ∑ i ∈ s, weights' i = r - q := by
    simp [weights', removed, Finset.sum_sub_distrib, htotal, hj]
  have hshift : ∑ i ∈ s, weights' i • v i = (∑ i ∈ s, weights i • v i) - q • v j := by
    simp only [weights', sub_smul, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ i ∈ s, removed i • v i = ∑ i ∈ s, if j = i then q • v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : j = i <;> simp [removed, h]
      _ = q • v j := by simp [hj]
  rw [← hshift, map_sum, ← htotal', Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hvertex i hi l) (hnonneg' i hi)
private theorem exists_parity_probe {ι : Type*} (r : ℕ) (y : ι → ℤ)
    (hbox : ∀ i, |y i| ≤ (r : ℤ))
    (hparity : ∀ i, Even (y i + (r : ℤ))) :
    ∃ t : ι → Fin (r+1), ∀ i, y i = 2*(t i).val - (r : ℤ) := by
  classical
  choose z hz using hparity
  have hbound (i : ι) : 0 ≤ z i ∧ z i ≤ (r : ℤ) := by
    have hi := abs_le.mp (hbox i)
    have he := hz i
    omega
  let t (i : ι) : Fin (r+1) :=
    ⟨(z i).toNat, by have := hbound i; omega⟩
  refine ⟨t, fun i => ?_⟩
  change y i = 2*((z i).toNat : ℤ) - (r : ℤ)
  rw [Int.toNat_of_nonneg (hbound i).1]
  have he := hz i
  omega

private theorem backward_parity_probe {ι : Type*} (r q : ℕ) (hq : q ≤ r)
    (hqeven : Even q) (t : ι → Fin (r + 1))
    (v : ι → ℤ) (hveven : ∀ i, Even (v i))
    (hbox : ∀ i, |(2 * (t i).val : ℤ) - (r : ℤ) - v i| ≤ ((r - q : ℕ) : ℤ)) :
    ∃ u : ι → Fin (r-q+1), ∀ i,
      (2*(u i).val : ℤ) - ((r-q : ℕ) : ℤ) =
        (2*(t i).val : ℤ) - (r : ℤ) - v i := by
  let y (i : ι) : ℤ := 2*(t i).val - (r : ℤ) - v i
  have hqZ : ((r-q : ℕ) : ℤ) = (r : ℤ) - q := Int.ofNat_sub hq
  obtain ⟨a, ha⟩ := hqeven
  have ha' : (q : ℤ) = 2*(a : ℤ) := by exact_mod_cast (show q = 2*a by omega)
  have hparity (i : ι) : Even (y i + ((r-q : ℕ) : ℤ)) := by
    obtain ⟨z,hz⟩ := hveven i
    refine ⟨(t i).val - (a : ℤ) - z, ?_⟩
    dsimp [y]
    rw [hqZ, ha', hz]
    ring
  obtain ⟨u,hu⟩ := exists_parity_probe (r-q) y hbox hparity
  exact ⟨u, fun i => (hu i).symm⟩

private theorem rounded_centered_score {ι : Type*} [Fintype ι] (A : Finset (ι → ℤ))
    (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1) (r : ℕ) (x : ι → ℝ) (δ : ℝ)
    (hbox : ∀ i, |x i| ≤ 1) (hσ : ∀ σ ∈ A, δ ≤ ∑ i, (σ i : ℝ) * x i) :
    ∃ t : ι → Fin (r+1), ∀ σ ∈ A,
      (r : ℝ)*δ-Fintype.card ι ≤ ∑ i, (σ i : ℝ) * (2*(t i).val - (r : ℝ)) := by
  have hr : 0 ≤ (r : ℝ) := by positivity
  have happ (i : ι) : ∃ t : Fin (r+1),
      |(2 : ℝ)*(t.val : ℝ)-(r : ℝ)-(r : ℝ)*x i| ≤ 1 := by
    obtain ⟨t,ht⟩ := centeredGridApproximation (r+1) (by omega) ((r : ℝ)*x i) (by
      rw [abs_mul,abs_of_nonneg hr]
      simpa using mul_le_mul_of_nonneg_left (hbox i) hr)
    exact ⟨t,by simpa using ht⟩
  choose t ht using happ
  refine ⟨t,fun σ hσA => ?_⟩
  have hpoint (i : ι) :
      (σ i : ℝ)*((r : ℝ)*x i)-1 ≤ (σ i : ℝ)*(2*(t i).val-(r : ℝ)) := by
    have hc : |(σ i : ℝ)| ≤ 1 := by exact_mod_cast hcoeff σ hσA i
    have hm : |(σ i : ℝ)*(2*(t i).val-(r : ℝ)-(r : ℝ)*x i)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hc (ht i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    nlinarith only [(abs_le.mp hm).1]
  calc
    (r : ℝ)*δ-Fintype.card ι ≤ (r : ℝ)*(∑ i, (σ i : ℝ)*x i)-Fintype.card ι :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (hσ σ hσA) hr) _
    _ = ∑ i, ((σ i : ℝ)*((r : ℝ)*x i)-1) := by
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hpoint i

private theorem grid_witness_of_even_optimum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1)
    (p : ℕ) (hp : 0 < p) (hpe : Even p) (x : Option ι → ℝ)
    (hx : x ∈ halfspaces (scoreMatrix A) (scoreRhs A (Fintype.card ι)))
    (hxmax : ∀ y ∈ halfspaces (scoreMatrix A) (scoreRhs A (Fintype.card ι)), y none ≤ x none)
    (hcert : ∀ i : ι, ∃ z : ℤ, (p : ℝ) * x (some i) = 2 * (z : ℝ)) :
    ∃ s : ℤ, 0 ≤ s ∧ Even s ∧ (p : ℝ) * x none = (s : ℝ) ∧
      ∀ r, gridLevel A hA r + s ≤ gridLevel A hA (r+p) := by
  classical
  obtain ⟨m,hm⟩ := hpe
  choose z hz using hcert
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpm : (p : ℝ) = 2*(m : ℝ) := by exact_mod_cast (show p = 2*m by omega)
  have hpmZ : (p : ℤ) = 2*(m : ℤ) := by exact_mod_cast (show p = 2*m by omega)
  have hxbox := (score_constraints A (Fintype.card ι) x).mp hx
  have hzbox (i : ι) : -(m : ℤ) ≤ z i ∧ z i ≤ m := by
    have h : |x (some i)| ≤ 1 := by simpa [scoreBound] using hxbox.1 (some i)
    have hm' := mul_le_mul_of_nonneg_left h hpR.le
    rw [← abs_of_pos hpR, ← abs_mul, hz, abs_mul, hpm, abs_of_pos (by norm_num : (0:ℝ) < 2),
      mul_one] at hm'
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(m : ℝ))] at hm'
    have hR : |(z i : ℝ)| ≤ (m : ℝ) := by linarith
    exact abs_le.mp (by exact_mod_cast hR)
  let t : ι → Fin (p+1) := fun i => ⟨(z i + (m : ℤ)).toNat, by
    have := hzbox i
    omega⟩
  have ht (i : ι) : 2*((t i).val : ℤ)-(p : ℤ) = 2*z i := by
    have hn : 0 ≤ z i + (m : ℤ) := by have := hzbox i; omega
    change 2*((z i + (m : ℤ)).toNat : ℤ)-(p : ℤ) = 2*z i
    rw [Int.toNat_of_nonneg hn, hpmZ]
    ring
  let s := probeMin A hA t
  have hdot (σ : ι → ℤ) : (probeDot t σ : ℝ) =
      (p : ℝ) * ∑ i, (σ i : ℝ)*x (some i) := by
    unfold probeDot
    simp_rw [ht]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hz]; ring
  obtain ⟨σ,hσ,hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
  change probeDot t σ = s at hmin
  have hlo : (p : ℝ)*x none ≤ s := by
    rw [← hmin, hdot]
    exact mul_le_mul_of_nonneg_left (hxbox.2 σ hσ) hpR.le
  let y : Option ι → ℝ := fun i => i.elim ((s : ℝ)/p) (fun j => x (some j))
  have hy : y ∈ halfspaces (scoreMatrix A) (scoreRhs A (Fintype.card ι)) := by
    apply (score_constraints A (Fintype.card ι) y).mpr
    constructor
    · intro i
      cases i with
      | none =>
        change |(s : ℝ)/p| ≤ (Fintype.card ι : ℤ)
        rw [abs_div, abs_of_pos hpR, div_le_iff₀ hpR, mul_comm]
        exact_mod_cast probeMin_bound A hA hcoeff t
      | some i =>
        exact hxbox.1 (some i)
    · intro σ' hσ'
      change (s : ℝ)/p ≤ ∑ i, (σ' i : ℝ)*x (some i)
      apply (div_le_iff₀ hpR).mpr
      rw [mul_comm, ← hdot]
      exact_mod_cast probeMin_le_dot A hA t hσ'
  have heq : (p : ℝ)*x none = s := by
    apply le_antisymm hlo
    have hu : (s : ℝ)/p ≤ x none := hxmax y hy
    simpa only [mul_comm] using (div_le_iff₀ hpR).mp hu
  obtain ⟨_,_,hzero⟩ := score_polytope A (Fintype.card ι)
  have hx0 : 0 ≤ x none := hxmax 0 hzero
  have hs0 : 0 ≤ s := by
    have hpδ : 0 ≤ (p : ℝ)*x none := mul_nonneg hpR.le hx0
    rw [heq] at hpδ
    exact_mod_cast hpδ
  have hse : Even s := by
    rw [← hmin]
    unfold probeDot
    simp_rw [ht]
    refine ⟨∑ i, σ i*z i, ?_⟩
    rw [← two_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact ⟨s,hs0,hse,heq,fun r => grid_shift A hA r p s t
    (fun _ hσ' => probeMin_le_dot A hA t hσ')⟩

private theorem constant_under_certified_step (f : ℕ → ℝ) {q p K : ℕ}
    (hq : 0 < q) (hperiod : ∀ r ≥ K, f (r+q) = f r)
    (hadvance : ∀ r, f r ≤ f (r+p)) :
    ∀ r ≥ K, f (r+p) = f r := by
  intro r hr
  have hqmul (j : ℕ) : f (r+j*q) = f r := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, hperiod _ (by omega), ih]
  have hpmono (i j : ℕ) (hij : i ≤ j) : f (r+i*p) ≤ f (r+j*p) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hadvance _)
  have hu := hpmono 1 q hq
  rw [one_mul, mul_comm q p, hqmul] at hu
  exact le_antisymm hu (hadvance r)

private theorem uniform_grid_period {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1) :
    let k := Fintype.card ι
    let M := denominatorBound (k+1)
    let q := 2*M
    let C := halfspaces (scoreMatrix A) (scoreRhs A k)
    ∃ v ∈ C, (∀ w ∈ C, w none ≤ v none) ∧
      ∃ s : ℤ, 0 ≤ s ∧ Even s ∧ (q : ℝ)*v none = (s : ℝ) ∧
      (∀ r, gridLevel A hA r + s ≤ gridLevel A hA (r+q)) ∧
      (∀ r ≥ 3*k*M, gridLevel A hA (r+q) = gridLevel A hA r + s) := by
  classical
  let k := Fintype.card ι
  let M := denominatorBound (k+1)
  let q := 2*M
  let C := halfspaces (scoreMatrix A) (scoreRhs A k)
  let score : (Option ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none
  have hM : 0 < M := denominatorBound_pos _
  have hq : 0 < q := by dsimp [q]; omega
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hqR : (q : ℝ) = 2*(M : ℝ) := by simp [q]
  obtain ⟨hcompact,_,hzero⟩ := score_polytope A k
  obtain ⟨v,hvC,hmax⟩ := max_coordinate_extremePoint
    (scoreMatrix A) (scoreRhs A k) none hcompact ⟨0,hzero⟩
  have hv := extremePoints_subset hvC
  let δ := v none
  have hopt (w : Option ι → ℝ) (hw : w ∈ C) : score w ≤ δ := hmax w hw
  have hcard : Fintype.card (Option ι) = k+1 := by simp [k]
  obtain ⟨hvertex_grid,hvertices⟩ := score_vertex_coverage A hcoeff k
  rw [hcard] at hvertex_grid
  obtain ⟨z,hz⟩ := hvertex_grid v hvC
  obtain ⟨s,hs0,hse,hs,hadvance⟩ := grid_witness_of_even_optimum A hA hcoeff q hq
    ⟨M,by simp [q,two_mul]⟩ v hv hmax (fun i => ⟨z (some i),by rw [hqR,mul_assoc,hz]⟩)
  have hvbox := (score_constraints A k v).mp hv
  have hlower (r : ℕ) : (r : ℝ)*δ-k ≤ (gridLevel A hA r : ℝ) := by
    obtain ⟨t,ht⟩ := rounded_centered_score A hcoeff r (fun i => v (some i)) δ
      (fun i => by simpa [scoreBound] using hvbox.1 (some i))
      hvbox.2
    have hm := Finset.min'_mem _ (hA.image (probeDot t))
    obtain ⟨σ,hσ,hmin⟩ := Finset.mem_image.mp hm
    have hp : (r : ℝ)*δ-k ≤ (probeDot t σ : ℝ) := by
      simpa [probeDot,k] using ht σ hσ
    rw [hmin] at hp
    have hgrid : probeMin A hA t ≤ gridLevel A hA r :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
    exact hp.trans (by exact_mod_cast hgrid)
  refine ⟨v,hv,hmax,s,hs0,hse,hs,hadvance,?_⟩
  intro r hr
  apply le_antisymm ?_ (hadvance r)
  let R := r+q
  have hR : 0 < R := by dsimp [R]; omega
  have hRR : 0 < (R : ℝ) := by exact_mod_cast hR
  have hmaxgrid := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := R)))
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmaxgrid
  change probeMin A hA t = gridLevel A hA R at ht
  let p : Option ι → ℝ := fun
    | none => (gridLevel A hA R : ℝ)/(R : ℝ)
    | some i => (2*((t i).val : ℝ)-(R : ℝ))/(R : ℝ)
  have hp : p ∈ C := by
    apply (score_constraints A k p).mpr
    refine ⟨fun i => ?_,fun σ hσ => ?_⟩
    · cases i with
      | none =>
        change |(gridLevel A hA R : ℝ)/(R : ℝ)| ≤ (k : ℝ)
        rw [abs_div, abs_of_pos hRR, div_le_iff₀ hRR, mul_comm]
        rw [← ht]
        exact_mod_cast probeMin_bound A hA hcoeff t
      | some i =>
        simp only [p, scoreBound, Int.cast_one]
        rw [abs_div, abs_of_pos hRR, div_le_iff₀ hRR, one_mul]
        have hi : ((t i).val : ℝ) ≤ R := by exact_mod_cast (Nat.le_of_lt_succ (t i).isLt)
        have hnonneg : (0 : ℝ) ≤ (t i).val := by positivity
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change (gridLevel A hA R : ℝ)/R ≤ ∑ i, (σ i : ℝ)*((2*((t i).val : ℝ)-R)/R)
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, ← ht]
      apply div_le_div_of_nonneg_right _ hRR.le
      have h : (probeMin A hA t : ℝ) ≤ (probeDot t σ : ℝ) := by
        exact_mod_cast probeMin_le_dot A hA t hσ
      simpa [probeDot] using h
  have herror : (R : ℝ)*(δ-score p) ≤ k := by
    have h := hlower R
    change (R : ℝ)*(δ-(gridLevel A hA R : ℝ)/(R : ℝ)) ≤ k
    rw [mul_sub, mul_div_cancel₀ _ hRR.ne']
    linarith
  have hfinrank : Module.finrank ℝ (Option ι → ℝ) = k+1 := by rw [Module.finrank_pi,hcard]
  have hscale : (k : ℝ)*M + (Module.finrank ℝ (Option ι → ℝ) : ℝ)*q ≤ R := by
    have hrr : ((3*k*M : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [hfinrank]
    push_cast at *
    have hR' : (R : ℝ) = (r : ℝ) + q := by simp [R]
    rw [hR',hqR]
    nlinarith only [hrr]
  have hdeltaInt : ∃ z : ℤ, (M : ℝ)*δ = z := ⟨z none,hz none⟩
  have hscore : score ≠ 0 := by
    intro he
    have hone := congrArg (fun f : (Option ι → ℝ) →ₗ[ℝ] ℝ => f (fun _ => 1)) he
    simp [score] at hone
  obtain ⟨κ,hκ,V,a,j,hVC,ha,hasum,hVsum,hjopt,hjweight⟩ :=
    extract_optimal_vertex score hscore δ M k q R hMR (by positivity) hRR
      (fun v hv => hopt v (extremePoints_subset hv))
      (fun v hv => let ⟨z,hz⟩ := hvertex_grid v hv; ⟨z none,hz none⟩)
      hdeltaInt hscale (hvertices.symm ▸ hp) herror
  obtain ⟨w,hw⟩ := hvertex_grid (V j) (hVC j)
  let row (j : ScoreConstraint A) : (Option ι → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp (((scoreMatrix A).map (Int.castRingHom ℝ)).mulVecLin)
  have hsub (l : ScoreConstraint A) :
      row l ((R : ℝ) • p - (q : ℝ) • V j) ≤ (r : ℝ)*(scoreRhs A k l : ℝ) := by
    have h := scaled_halfspace_subtract_vertex (Finset.univ : Finset κ) a V row
      (fun l => (scoreRhs A k l : ℝ)) R q j (Finset.mem_univ j)
      (fun i _ => ha i) hasum hjweight
      (fun i _ l => extremePoints_subset (hVC i) l) l
    rw [hVsum] at h
    have hshift : (R : ℝ)-(q : ℝ) = (r : ℝ) := by simp [R]
    rwa [hshift] at h
  have hcoord (i : Option ι) : (q : ℝ)*V j i = (2*w i : ℤ) := by
    rw [hqR,mul_assoc,hw]
    push_cast
    ring
  have hrad : ∀ i : ι, |(2*(t i).val : ℤ) - (R : ℤ) - 2*w (some i)| ≤ ((R-q : ℕ) : ℤ) := by
    intro i
    have hplus := hsub (Sum.inl (true,some i))
    have hminus := hsub (Sum.inl (false,some i))
    simp [row,scoreMatrix,scoreRhs,scoreBound,Matrix.mulVec,dotProduct,apply_ite] at hplus hminus
    have hpcoord : (R : ℝ) * p (some i) = 2*((t i).val : ℝ)-(R : ℝ) := by
      change (R : ℝ)*((2*((t i).val : ℝ)-(R : ℝ))/(R : ℝ)) = _
      rw [mul_div_cancel₀ _ hRR.ne']
    rw [hpcoord,hcoord] at hplus hminus
    have hrR : ((R-q : ℕ) : ℝ) = (r : ℝ) := by simp [R]
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs,Int.cast_natCast,hrR]
    push_cast at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨t',ht'⟩ := backward_parity_probe R q (by dsimp [R]; omega)
    ⟨M, by simp [q, two_mul]⟩ t (fun i => 2*w (some i))
    (fun i => ⟨w (some i),by ring⟩) hrad
  have hrsub : R-q = r := by simp [R]
  let T : ι → Fin (r+1) := fun i => Fin.cast (congrArg (·+1) hrsub) (t' i)
  have hT (i : ι) : 2*((T i).val : ℤ)-(r : ℤ) =
      2*((t i).val : ℤ)-(R : ℤ)-2*w (some i) := by
    simpa [T,hrsub] using ht' i
  have hnew (σ : ι → ℤ) (hσ : σ ∈ A) :
      gridLevel A hA R - s ≤ probeDot T σ := by
    have h := hsub (Sum.inr ⟨σ,hσ⟩)
    have he : row (Sum.inr ⟨σ,hσ⟩) ((R : ℝ) • p - (q : ℝ) • V j) =
      ((gridLevel A hA R - s : ℤ) : ℝ) - (probeDot T σ : ℝ) := by
      have hscore : ((R : ℝ) • p - (q : ℝ) • V j) none =
          (gridLevel A hA R - s : ℤ) := by
        change (R : ℝ)*((gridLevel A hA R : ℝ)/(R : ℝ)) -
          (q : ℝ)*score (V j) = _
        rw [hjopt,hs,mul_div_cancel₀ _ hRR.ne']
        push_cast
        ring
      have hsome (i : ι) : ((R : ℝ) • p - (q : ℝ) • V j) (some i) =
          (2*((T i).val : ℤ)-(r : ℤ) : ℤ) := by
        change (R : ℝ)*((2*((t i).val : ℝ)-(R : ℝ))/(R : ℝ)) -
          (q : ℝ)*V j (some i) = _
        rw [hcoord,mul_div_cancel₀ _ hRR.ne',hT]
        push_cast
        ring
      simp only [row, LinearMap.comp_apply,LinearMap.proj_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec,dotProduct,Fintype.sum_option,Matrix.map_apply,scoreMatrix,
        Option.elim_none,Option.elim_some,RingHom.map_one,map_neg,one_mul,neg_mul]
      rw [hscore]
      simp_rw [hsome]
      rw [Finset.sum_neg_distrib]
      simp [probeDot,sub_eq_add_neg]
    rw [he] at h
    simp [scoreRhs] at h
    have he' : gridLevel A hA R ≤ probeDot T σ + s := by exact_mod_cast h
    omega
  have hm := Finset.min'_mem _ (hA.image (probeDot T))
  obtain ⟨σ,hσ,hmin⟩ := Finset.mem_image.mp hm
  have hlo := hnew σ hσ
  rw [hmin] at hlo
  change gridLevel A hA R - s ≤ probeMin A hA T at hlo
  have hgrid : probeMin A hA T ≤ gridLevel A hA r :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨T,Finset.mem_univ _,rfl⟩)
  change gridLevel A hA R ≤ gridLevel A hA r + s
  omega

/-- A dimension-only even shift and stabilization bound for the optimal fill time. -/
theorem effective_optimal_fill_period (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hne : (feasibleVectors left right D).Nonempty) :
    let k := (bilateralAxes left right).card
    let M := denominatorBound (k+1)
    let q := 2*M
    let K := 3*k*M+1
    0 < q ∧ Even q ∧
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
      ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
        ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
      (∀ w, 0 < w → (N w : ℝ) + (q : ℝ)*
        ((D : ℝ)-k/2+l1Norm v/2) ≤ (N (w+q) : ℝ)) ∧
      ∀ w ≥ K, (N (w+q) : ℝ) = (N w : ℝ) + (q : ℝ)*
        ((D : ℝ)-k/2+l1Norm v/2) := by
  classical
  let A := signFamily left right D
  have hA : A.Nonempty := signFamily_nonempty left right D hne
  have hcoeff := signFamily_coeff left right D
  let k := (bilateralAxes left right).card
  let M := denominatorBound (k+1)
  let q := 2*M
  let K := 3*k*M
  have hq : 0 < q := Nat.mul_pos (by decide) (denominatorBound_pos _)
  have hqe : Even q := ⟨M, by simp [q,two_mul]⟩
  have hkcount : Fintype.card (Axis left right) = k := by simp [Axis,k]
  obtain ⟨_,_,_,s,hs,hsev,_,hadvance,hperiod⟩ := uniform_grid_period A hA hcoeff
  rw [hkcount] at hadvance hperiod
  change ∀ r, gridLevel A hA r + s ≤ gridLevel A hA (r+q) at hadvance
  change ∀ r ≥ K, gridLevel A hA (r+q) = gridLevel A hA r + s at hperiod
  exact ⟨hq,hqe,optimal_fill_period_of_grid_increment left right D hk hne hA q K s
    hq hqe hs hsev hadvance hperiod⟩

#print axioms effective_optimal_fill_period

/-- An even step with an integral optimal probe uses the same stabilization width. -/
theorem optimal_fill_period_of_even_optimal_probe (left right : Fin d → ℕ) (D p : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hne : (feasibleVectors left right D).Nonempty)
    (hp : 0 < p) (hpe : Even p)
    (x : Option (Axis left right) → ℝ)
    (hx : x ∈ halfspaces (scoreMatrix (signFamily left right D))
      (scoreRhs (signFamily left right D) (bilateralAxes left right).card))
    (hxmax : ∀ y ∈ halfspaces (scoreMatrix (signFamily left right D))
      (scoreRhs (signFamily left right D) (bilateralAxes left right).card), y none ≤ x none)
    (hcert : ∀ i : Axis left right, ∃ z : ℤ, (p : ℝ)*x (some i) = 2*(z : ℝ)) :
    let k := (bilateralAxes left right).card
    let M := denominatorBound (k+1)
    let K := 3*k*M+1
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
      ∃ N : ℕ → ℕ,
        (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
          ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
        (∀ w, 0 < w → (N w : ℝ) + (p : ℝ)*
          ((D : ℝ)-k/2+l1Norm v/2) ≤ (N (w+p) : ℝ)) ∧
        ∀ w ≥ K, (N (w+p) : ℝ) = (N w : ℝ) + (p : ℝ)*
          ((D : ℝ)-k/2+l1Norm v/2) := by
  classical
  let A := signFamily left right D
  have hA := signFamily_nonempty left right D hne
  have hcoeff := signFamily_coeff left right D
  let k := (bilateralAxes left right).card
  let M := denominatorBound (k+1)
  let q := 2*M
  let K := 3*k*M
  have hkcount : Fintype.card (Axis left right) = k := by simp [Axis,k]
  have hq : 0 < q := Nat.mul_pos (by decide) (denominatorBound_pos _)
  obtain ⟨v,hv,hvmax,s,_,_,hs,_,hperiod⟩ := uniform_grid_period A hA hcoeff
  rw [hkcount] at hv hvmax hperiod hs
  change ∀ r ≥ K, gridLevel A hA (r+q) = gridLevel A hA r + s at hperiod
  change x ∈ halfspaces (scoreMatrix A) (scoreRhs A k) at hx
  change ∀ y ∈ halfspaces (scoreMatrix A) (scoreRhs A k), y none ≤ x none at hxmax
  have hδ : v none = x none := le_antisymm (hxmax v hv) (hvmax x hx)
  have hx' : x ∈ halfspaces (scoreMatrix A) (scoreRhs A (Fintype.card (Axis left right))) := by
    rw [hkcount]
    exact hx
  have hxmax' : ∀ y ∈ halfspaces (scoreMatrix A)
      (scoreRhs A (Fintype.card (Axis left right))), y none ≤ x none := by
    rw [hkcount]
    exact hxmax
  obtain ⟨t,ht0,hte,ht,hadvance⟩ :=
    grid_witness_of_even_optimum A hA hcoeff p hp hpe x hx' hxmax' hcert
  let f (r : ℕ) := (gridLevel A hA r : ℝ)-(r : ℝ)*x none
  have hqperiod (r : ℕ) (hr : K ≤ r) : f (r+q) = f r := by
    have he : (gridLevel A hA (r+q) : ℝ) = (gridLevel A hA r : ℝ) + (s : ℝ) := by
      exact_mod_cast hperiod r hr
    dsimp [f]
    rw [he, Nat.cast_add, ← hs, hδ]
    ring
  have hmono (r : ℕ) : f r ≤ f (r+p) := by
    have he : (gridLevel A hA r : ℝ)+(t : ℝ) ≤ (gridLevel A hA (r+p) : ℝ) := by
      exact_mod_cast hadvance r
    rw [← ht] at he
    dsimp [f]
    rw [Nat.cast_add, add_mul]
    linarith
  have hpperiod (r : ℕ) (hr : K ≤ r) :
      gridLevel A hA (r+p) = gridLevel A hA r + t := by
    have he := constant_under_certified_step f hq hqperiod hmono r hr
    dsimp [f] at he
    rw [Nat.cast_add,add_mul, ht] at he
    have he' : (gridLevel A hA (r+p) : ℝ) =
        (gridLevel A hA r : ℝ)+(t : ℝ) := by linarith
    exact_mod_cast he'
  exact optimal_fill_period_of_grid_increment left right D hk hne hA p K t
    hp hpe ht0 hte hadvance hpperiod

#print axioms optimal_fill_period_of_even_optimal_probe

end D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
