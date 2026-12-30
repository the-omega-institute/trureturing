/- GID: D5/S3/Combinatorics/Polycubes/FillTimePeriodicity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FillTimePeriodicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eventual periodicity of the optimal cooperative fill-time correction. -/
import D5.S3.Combinatorics.Polycubes.ConvexFillRate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

open Matrix
open scoped Matrix

private theorem rational_of_full_column_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (hAx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hinj : Function.Injective (A.map (Int.castRingHom ℝ)).mulVec) :
    ∃ d : ℤ, 0 < d ∧ ∃ z : n → ℤ, ∀ i, (d : ℝ) * x i = z i := by
  classical
  let castInt := Int.castRingHom ℝ
  let B : Matrix n n ℤ := Aᵀ * A
  let c : n → ℤ := Aᵀ *ᵥ b
  have hmap : castInt.mapMatrix B = (A.map castInt)ᵀ * A.map castInt := by
    ext i j
    exact RingHom.map_matrix_mul Aᵀ A i j castInt
  have hpos : (castInt.mapMatrix B).PosDef := by
    rw [hmap, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self _ hinj
  have hdet : 0 < B.det := by
    have hcast : 0 < castInt B.det := by rw [castInt.map_det]; exact hpos.det_pos
    change (0 : ℝ) < (B.det : ℝ) at hcast
    exact_mod_cast hcast
  have hB : castInt.mapMatrix B *ᵥ x = castInt ∘ c := by
    rw [hmap, ← Matrix.mulVec_mulVec, hAx]
    ext i
    exact (RingHom.map_mulVec castInt Aᵀ b i).symm
  let z : n → ℤ := B.adjugate *ᵥ c
  refine ⟨B.det, hdet, z, fun i => ?_⟩
  have happlied : ((castInt.mapMatrix B).adjugate * castInt.mapMatrix B) *ᵥ x = castInt ∘ z := by
    rw [← Matrix.mulVec_mulVec, hB, ← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec castInt B.adjugate c i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at happlied
  exact congrFun happlied i

def halfspaces {m n : Type*} [Fintype n] (M : Matrix m n ℤ) (b : m → ℤ) :
    Set (n → ℝ) :=
  {x | ∀ i, (M.map (Int.castRingHom ℝ) *ᵥ x) i ≤ b i}

theorem extremePoint_activeSystem {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (hx : x ∈ (halfspaces M b).extremePoints ℝ) :
    ∃ A : Matrix m n ℤ, ∃ c : m → ℤ,
      A.map (Int.castRingHom ℝ) *ᵥ x = (fun i => (c i : ℝ)) ∧
      Function.Injective (A.map (Int.castRingHom ℝ)).mulVec ∧
      ∀ i j, A i j = M i j ∨ A i j = 0 := by
  classical
  let R := M.map (Int.castRingHom ℝ)
  let active (i : m) := (R *ᵥ x) i = (b i : ℝ)
  let A : Matrix m n ℤ := fun i j => if active i then M i j else 0
  let c : m → ℤ := fun i => if active i then b i else 0
  let S := A.map (Int.castRingHom ℝ)
  have hrow (u : n → ℝ) (i : m) :
      (S *ᵥ u) i = if active i then (R *ᵥ u) i else 0 := by
    change (∑ j, ((if active i then M i j else 0 : ℤ) : ℝ)*u j) =
      if active i then ∑ j, (M i j : ℝ)*u j else 0
    by_cases hi : active i <;> simp [hi]
  have hxlaw := mem_extremePoints_iff_left.mp hx
  have hxle : ∀ i, (R *ᵥ x) i ≤ b i := hxlaw.1
  have hinj : Function.Injective S.mulVec := by
    suffices hker : ∀ v : n → ℝ, S *ᵥ v = 0 → v = 0 by
      intro u v huv
      apply sub_eq_zero.mp
      apply hker
      rw [Matrix.mulVec_sub, huv, sub_self]
    intro v hv
    let interior := {i : m // (R *ᵥ x) i < (b i : ℝ)}
    let neighborhood : Set ℝ :=
      ⋂ i : interior, {a : ℝ | (R *ᵥ x) i.val + a*(R *ᵥ v) i.val < b i.val}
    have hopen : IsOpen neighborhood := by
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt (by fun_prop) continuous_const
    have hzero : (0 : ℝ) ∈ neighborhood := by
      simpa [neighborhood] using fun i : interior => i.property
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    have hfeasible (a : ℝ) (ha : a ∈ Metric.ball (0:ℝ) ε) :
        x + a • v ∈ halfspaces M b := by
      have hn := Set.mem_iInter.mp (hball ha)
      intro i
      change (R *ᵥ (x + a • v)) i ≤ b i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      change (R *ᵥ x) i + a*(R *ᵥ v) i ≤ b i
      by_cases hi : active i
      · have hz := congrFun hv i
        rw [hrow v i, ite_eq_left hi] at hz
        rw [hi, hz]
        simp
      · have hs : (R *ᵥ x) i < (b i : ℝ) := lt_of_le_of_ne (hxle i) hi
        exact le_of_lt (hn ⟨i,hs⟩)
    let a := ε/2
    have ha : 0 < a := half_pos hε
    have hsmall : a < ε := by dsimp [a]; linarith
    have hxplus := hfeasible a (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ha]; exact hsmall)
    have hxminus := hfeasible (-a) (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos ha]; exact hsmall)
    have hmid : x ∈ openSegment ℝ (x+a•v) (x+(-a)•v) := by
      have he : midpoint ℝ (x+a•v) (x+(-a)•v) = x := by
        ext i
        simp [midpoint_eq_smul_add, invOf_eq_inv]
        ring
      simpa only [he] using midpoint_mem_openSegment (𝕜 := ℝ) (x+a•v) (x+(-a)•v)
    have he := hxlaw.2 _ hxplus _ hxminus hmid
    ext i
    have hei := congrFun he i
    change x i + a*v i = x i at hei
    have hmul : a*v i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
  have hAx : S *ᵥ x = fun i => (c i : ℝ) := by
    ext i
    rw [hrow]
    by_cases hi : active i
    · rw [ite_eq_left hi]
      exact (hi : (R *ᵥ x) i = (b i : ℝ)).trans (by simp [c,hi])
    · simp [c,hi]
  refine ⟨A,c,hAx,hinj,fun i j => ?_⟩
  by_cases hi : active i
  · exact Or.inl (by simp [A,hi])
  · exact Or.inr (by simp [A,hi])

private theorem rational_extreme_point {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (hx : x ∈ (halfspaces M b).extremePoints ℝ) :
    ∃ d : ℤ, 0 < d ∧ ∃ z : n → ℤ, ∀ i, (d : ℝ) * x i = z i := by
  obtain ⟨A,c,hAx,hinj,_⟩ := extremePoint_activeSystem M b x hx
  exact rational_of_full_column_rank A c x hAx hinj

theorem max_coordinate_extremePoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℤ) (b : m → ℤ) (j : n)
    (hcompact : IsCompact (halfspaces M b)) (hne : (halfspaces M b).Nonempty) :
    ∃ x ∈ (halfspaces M b).extremePoints ℝ, (∀ y ∈ halfspaces M b, y j ≤ x j) := by
  obtain ⟨v,hv,hm⟩ := hcompact.exists_isMaxOn hne (continuous_apply j).continuousOn
  let F := halfspaces M b ∩ {y : n → ℝ | y j = v j}
  have hcF : IsCompact F := hcompact.inter_right (isClosed_eq (continuous_apply j) continuous_const)
  obtain ⟨x,hx⟩ := hcF.extremePoints_nonempty ⟨v,hv,rfl⟩
  have hxF := mem_extremePoints_iff_left.mp hx
  have hxmax : x j = v j := hxF.1.2
  have hxP : x ∈ (halfspaces M b).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.mpr ⟨hxF.1.1, ?_⟩
    intro u hu w hw hseg
    obtain ⟨α,β,hα,hβ,hsum,he⟩ := hseg
    have hcoord := congrFun he j
    change α*u j + β*w j = x j at hcoord
    rw [hxmax] at hcoord
    have h1 : u j ≤ v j := hm hu
    have h2 : w j ≤ v j := hm hw
    have hz1 := mul_nonneg hα.le (sub_nonneg.mpr h1)
    have hz2 := mul_nonneg hβ.le (sub_nonneg.mpr h2)
    have htotal : α*(v j-u j)+β*(v j-w j)=0 := by linear_combination v j * hsum - hcoord
    have hu' : u j = v j :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (show α*(v j-u j)=0 by linarith)).resolve_left hα.ne')).symm
    have hw' : w j = v j :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (show β*(v j-w j)=0 by linarith)).resolve_left hβ.ne')).symm
    exact hxF.2 u ⟨hu,hu'⟩ w ⟨hw,hw'⟩ ⟨α,β,hα,hβ,hsum,he⟩
  exact ⟨x,hxP,fun y hy => hxmax ▸ hm hy⟩

private theorem rational_max_coordinate {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℤ) (b : m → ℤ) (j : n)
    (hcompact : IsCompact (halfspaces M b)) (hne : (halfspaces M b).Nonempty) :
    ∃ x ∈ halfspaces M b, (∀ y ∈ halfspaces M b, y j ≤ x j) ∧
      ∃ d : ℤ, 0 < d ∧ ∃ z : n → ℤ, ∀ i, (d : ℝ) * x i = z i := by
  obtain ⟨x,hx,hmax⟩ := max_coordinate_extremePoint M b j hcompact hne
  exact ⟨x,extremePoints_subset hx,hmax,rational_extreme_point M b x hx⟩

def scoreBound (B : ℕ) {ι : Type*} : Option ι → ℤ
  | none => B
  | some _ => 1

abbrev ScoreConstraint {ι : Type*} (A : Finset (ι → ℤ)) :=
  (Bool × Option ι) ⊕ ↥A

def scoreMatrix {ι : Type*} [DecidableEq ι] (A : Finset (ι → ℤ)) :
    Matrix (ScoreConstraint A) (Option ι) ℤ :=
  fun row j => match row with
  | Sum.inl (s,i) => if j = i then (if s then 1 else -1) else 0
  | Sum.inr σ => j.elim 1 (fun i => -σ.val i)

def scoreRhs {ι : Type*} (A : Finset (ι → ℤ)) (B : ℕ) :
    ScoreConstraint A → ℤ
  | Sum.inl (_,i) => scoreBound B i
  | Sum.inr _ => 0

theorem score_constraints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (B : ℕ) (x : Option ι → ℝ) :
    x ∈ halfspaces (scoreMatrix A) (scoreRhs A B) ↔
      (∀ i, |x i| ≤ scoreBound B i) ∧ (∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ)*x (some i)) := by
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have hbox (s : Bool) (i : Option ι) :
      (M *ᵥ x) (Sum.inl (s,i)) = if s then x i else -x i := by
    cases s <;> simp [M,scoreMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,apply_ite]
  have hs (σ : ↥A) : (M *ᵥ x) (Sum.inr σ) = x none - ∑ i, (σ.val i : ℝ)*x (some i) := by
    simp [M,scoreMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_option,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  change (∀ k, (M *ᵥ x) k ≤ (scoreRhs A B k : ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨fun i => ?_, fun σ hmem => ?_⟩
    · have hp := h (Sum.inl (true,i))
      have hn := h (Sum.inl (false,i))
      rw [hbox] at hp hn
      exact abs_le.mpr ⟨by simpa [scoreRhs] using (neg_le_neg hn), by simpa [scoreRhs] using hp⟩
    · have hσ := h (Sum.inr ⟨σ,hmem⟩)
      rw [hs] at hσ
      simpa [scoreRhs, sub_nonpos] using hσ
  · rintro ⟨hbound,hσ⟩ (⟨s,i⟩ | σ)
    · rw [hbox]
      have hi := abs_le.mp (hbound i)
      cases s
      · simpa [scoreRhs] using (neg_le_neg hi.1)
      · simpa [scoreRhs] using hi.2
    · rw [hs]
      simpa [scoreRhs,sub_nonpos] using hσ σ.val σ.property

theorem score_polytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (B : ℕ) :
    IsCompact (halfspaces (scoreMatrix A) (scoreRhs A B)) ∧
      Convex ℝ (halfspaces (scoreMatrix A) (scoreRhs A B)) ∧
      (0 : Option ι → ℝ) ∈ halfspaces (scoreMatrix A) (scoreRhs A B) := by
  let M := scoreMatrix A
  let b := scoreRhs A B
  let row (j : ScoreConstraint A) : (Option ι → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp ((M.map (Int.castRingHom ℝ)).mulVecLin)
  have he : halfspaces M b =
      ⋂ j : ScoreConstraint A, {x | row j x ≤ (b j : ℝ)} := by
    ext x
    simp [halfspaces, row]
  have hclosed : IsClosed (halfspaces M b) := by
    rw [he]
    apply isClosed_iInter
    intro j
    apply isClosed_le (by dsimp [row]; fun_prop) continuous_const
  have boxCompact : IsCompact (Set.pi Set.univ fun i : Option ι =>
      Set.Icc (-(scoreBound B i : ℝ)) (scoreBound B i : ℝ)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨boxCompact.of_isClosed_subset hclosed ?_, ?_, ?_⟩
  · intro x hx i _
    exact abs_le.mp (((score_constraints A B x).mp hx).1 i)
  · rw [he]
    exact convex_iInter fun j => convex_halfSpace_le (row j).isLinear _
  · apply (score_constraints A B 0).mpr
    exact ⟨fun i => by cases i <;> simp [scoreBound], fun σ _ => by simp⟩

private theorem signed_lp_optimum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ι → ℤ)) (B : ℕ) :
    ∃ x : Option ι → ℝ,
      ((∀ i, |x i| ≤ scoreBound B i) ∧ (∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ)*x (some i))) ∧
      (∀ y : Option ι → ℝ,
        (∀ i, |y i| ≤ scoreBound B i) →
        (∀ σ ∈ A, y none ≤ ∑ i, (σ i : ℝ)*y (some i)) → y none ≤ x none) ∧
      ∃ d : ℤ, 0 < d ∧ ∃ z : Option ι → ℤ, ∀ i, (d : ℝ)*x i = z i := by
  obtain ⟨hcomp,_,hzero⟩ := score_polytope A B
  obtain ⟨x,hx,hmax,hrat⟩ := rational_max_coordinate (scoreMatrix A) (scoreRhs A B)
    none hcomp ⟨0,hzero⟩
  exact ⟨x,(score_constraints A B x).mp hx,
    fun y hby hsy => hmax y ((score_constraints A B y).mpr ⟨hby,hsy⟩),hrat⟩

private theorem nonnegative_step_stabilizes (g : ℕ → ℤ) (q : ℕ) (hq : 0 < q)
    (hpos : ∀ n, 0 ≤ g n) (hstep : ∀ n, g (n + q) ≤ g n) :
    ∃ K : ℕ, ∀ n ≥ K, g (n + q) = g n := by
  classical
  have hres (a : Fin q) : ∃ ka : ℕ, ∀ j ≥ ka, g (a.val + q * j) = g (a.val + q * ka) := by
    let f : ℕ → ℕ := fun j => (g (a.val + q * j)).toNat
    have ha : Antitone f := antitone_nat_of_succ_le fun j => by
      apply Int.toNat_le_toNat
      simpa [f, Nat.mul_succ, Nat.add_assoc] using hstep (a.val + q*j)
    let reached : ℕ → Prop := fun v => ∃ j, f j = v
    have hn : ∃ v, reached v := ⟨f 0, 0, rfl⟩
    obtain ⟨ka,hka⟩ := Nat.find_spec hn
    refine ⟨ka,fun j hj => ?_⟩
    have hv : f j = f ka := le_antisymm (ha hj) (hka ▸ Nat.find_min' hn ⟨j,rfl⟩)
    have hm := congrArg (fun x : ℕ => (x : ℤ)) hv
    simpa only [f, Int.toNat_of_nonneg (hpos _)] using hm
  choose k hk using hres
  let cap := Finset.univ.sup k
  refine ⟨q * cap, fun n hn => ?_⟩
  let a : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let j := n / q
  have hj : k a ≤ j := (Finset.le_sup (f := k) (Finset.mem_univ a)).trans
    ((Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm] using hn))
  have hex : a.val + q*j = n := Nat.mod_add_div n q
  have hnext : a.val + q*(j+1) = n+q := by rw [Nat.mul_succ,← Nat.add_assoc, hex]
  calc
    g (n+q) = g (a.val+q*(j+1)) := by rw [hnext]
    _ = g (a.val+q*k a) := hk a (j+1) (by omega)
    _ = g (a.val+q*j) := (hk a j hj).symm
    _ = g n := by rw [hex]

private theorem eventual_integer_increment (P : ℕ → ℤ) (q : ℕ) (s : ℤ) (hq : 0 < q)
    (hupper : ∀ n, (q : ℤ) * P n ≤ (n : ℤ) * s)
    (hshift : ∀ n, P n + s ≤ P (n+q)) :
    ∃ K : ℕ, ∀ n ≥ K, P (n+q) = P n + s := by
  let g : ℕ → ℤ := fun n => (n : ℤ)*s - q*P n
  have hpos (n : ℕ) : 0 ≤ g n := sub_nonneg.mpr (hupper n)
  have hstep (n : ℕ) : g (n+q) ≤ g n := by
    have h := mul_le_mul_of_nonneg_left (hshift n) (show 0 ≤ (q : ℤ) by positivity)
    dsimp [g]
    nlinarith only [h]
  obtain ⟨K,hK⟩ := nonnegative_step_stabilizes g q hq hpos hstep
  refine ⟨K,fun n hn => ?_⟩
  have h := hK n hn
  change ((n+q : ℕ) : ℤ)*s - q*P (n+q) = (n : ℤ)*s - q*P n at h
  push_cast at h
  have he : (q : ℤ)*(P (n+q) - (P n+s)) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hq.ne'))

open scoped BigOperators

def probeDot {ι : Type*} [Fintype ι] {r : ℕ} (t : ι → Fin (r+1)) (σ : ι → ℤ) : ℤ :=
  ∑ i, σ i * (2*(t i).val - (r : ℤ))

noncomputable def probeMin {ι : Type*} [Fintype ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) {r : ℕ} (t : ι → Fin (r+1)) : ℤ :=
  (A.image (probeDot t)).min' (hA.image _)

noncomputable def gridLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (r : ℕ) : ℤ :=
  (Finset.univ.image (probeMin A hA (r := r))).max'
    (Finset.univ_nonempty.image _)

theorem probeMin_le_dot {ι : Type*} [Fintype ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) {r : ℕ} (t : ι → Fin (r+1)) {σ : ι → ℤ}
    (hσ : σ ∈ A) : probeMin A hA t ≤ probeDot t σ :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨σ,hσ,rfl⟩)

private theorem dot_add_probe {ι : Type*} [Fintype ι] (r q : ℕ)
    (t : ι → Fin (r+1)) (u : ι → Fin (q+1)) (σ : ι → ℤ) :
    let v : ι → Fin (r+q+1) := fun i => ⟨(t i).val+(u i).val, by
      have ht := (t i).isLt
      have hu := (u i).isLt
      omega⟩
    probeDot v σ = probeDot t σ + probeDot u σ := by
  intro v
  unfold probeDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change σ i * (2*((((t i).val+(u i).val : ℕ) : ℤ)) - ((r+q : ℕ) : ℤ)) =
    σ i * (2*(t i).val - (r : ℤ)) + σ i * (2*(u i).val - (q : ℤ))
  push_cast
  ring

theorem grid_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (r q : ℕ) (s : ℤ)
    (u : ι → Fin (q+1)) (hu : ∀ σ ∈ A, s ≤ probeDot u σ) :
    gridLevel A hA r + s ≤ gridLevel A hA (r+q) := by
  classical
  have hmax := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmax
  let v : ι → Fin (r+q+1) := fun i => ⟨(t i).val+(u i).val, by
    have ht := (t i).isLt
    have hu := (u i).isLt
    omega⟩
  have hmin := Finset.min'_mem _ (hA.image (probeDot v))
  obtain ⟨σ,hσ,hm⟩ := Finset.mem_image.mp hmin
  have hv : probeMin A hA v ≤ gridLevel A hA (r+q) :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  calc
    gridLevel A hA r + s = probeMin A hA t + s := by rw [ht]; rfl
    _ ≤ probeDot t σ + probeDot u σ := add_le_add (probeMin_le_dot A hA t hσ) (hu σ hσ)
    _ = probeDot v σ := (dot_add_probe r q t u σ).symm
    _ = probeMin A hA v := hm
    _ ≤ gridLevel A hA (r+q) := hv

private theorem grid_increment_of_witness {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ι → ℤ)) (hA : A.Nonempty)
    (q : ℕ) (s : ℤ) (hq : 0 < q) (u : ι → Fin (q+1)) (hu : ∀ σ ∈ A, s ≤ probeDot u σ)
    (hupper : ∀ r, (q : ℤ) * gridLevel A hA r ≤ (r : ℤ)*s) :
    ∃ K : ℕ, ∀ r ≥ K, gridLevel A hA (r+q) = gridLevel A hA r + s :=
  eventual_integer_increment _ q s hq hupper (fun r => grid_shift A hA r q s u hu)

private theorem centered_bound_int {r : ℕ} (t : Fin (r+1)) :
    |2*(t.val : ℤ) - (r : ℤ)| ≤ (r : ℤ) := by
  have ht := t.isLt
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem probeDot_bound {ι : Type*} [Fintype ι] {r : ℕ}
    (t : ι → Fin (r+1)) (σ : ι → ℤ) (hs : ∀ i, |σ i| ≤ 1) :
    |probeDot t σ| ≤ (r : ℤ) * (Fintype.card ι : ℤ) := by
  unfold probeDot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : ι, |σ i*(2*(t i).val-(r : ℤ))| ≤ ∑ _i : ι, (r : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      simpa using mul_le_mul (hs i) (centered_bound_int (t i)) (abs_nonneg _) (by norm_num : (0:ℤ) ≤ 1)
    _ = _ := by simp [mul_comm]

theorem probeMin_bound {ι : Type*} [Fintype ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1)
    {r : ℕ} (t : ι → Fin (r+1)) :
    |probeMin A hA t| ≤ (r : ℤ) * (Fintype.card ι : ℤ) := by
  have hm := Finset.min'_mem _ (hA.image (probeDot t))
  obtain ⟨σ,hσ,he⟩ := Finset.mem_image.mp hm
  change probeDot t σ = probeMin A hA t at he
  rw [← he]
  exact probeDot_bound t σ (hcoeff σ hσ)

theorem min_le_scaled_optimum {ι : Type*} [Fintype ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1)
    (x : Option ι → ℝ)
    (hx : ∀ y : Option ι → ℝ,
        (∀ i, |y i| ≤ scoreBound (Fintype.card ι) i) →
        (∀ σ ∈ A, y none ≤ ∑ i, (σ i : ℝ)*y (some i)) → y none ≤ x none)
    {r : ℕ} (t : ι → Fin (r+1)) :
    (probeMin A hA t : ℝ) ≤ (r : ℝ)*x none := by
  by_cases hr : 0 < r
  · have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    let y : Option ι → ℝ := fun
      | none => (probeMin A hA t : ℝ)/(r : ℝ)
      | some i => (2*((t i).val : ℝ)-(r : ℝ))/(r : ℝ)
    have hbox (i : Option ι) : |y i| ≤ scoreBound (Fintype.card ι) i := by
      cases i with
      | none =>
        change |(probeMin A hA t : ℝ)/r| ≤ ((Fintype.card ι : ℤ) : ℝ)
        rw [abs_div, abs_of_pos hrR, div_le_iff₀ hrR, mul_comm]
        exact_mod_cast probeMin_bound A hA hcoeff t
      | some i =>
        simp only [y, scoreBound, Int.cast_one]
        rw [abs_div, abs_of_pos hrR, div_le_iff₀ hrR, one_mul]
        have ht : ((t i).val : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt_succ (t i).isLt)
        have h0 : (0 : ℝ) ≤ (t i).val := by positivity
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hsign (σ : ι → ℤ) (hσ : σ ∈ A) : y none ≤ ∑ i, (σ i : ℝ)*y (some i) := by
      change (probeMin A hA t : ℝ)/r ≤ ∑ i, (σ i : ℝ)*((2*((t i).val : ℝ)-r)/r)
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hrR.le
      have hm : (probeMin A hA t : ℝ) ≤ (probeDot t σ : ℝ) := by
        exact_mod_cast probeMin_le_dot A hA t hσ
      simpa [probeDot] using hm
    exact (div_le_iff₀ hrR).mp (hx y hbox hsign) |>.trans_eq (mul_comm _ _)
  · have hz : r = 0 := by omega
    subst r
    have hm := probeMin_bound A hA hcoeff t
    simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hm
    simp [hm]

private theorem eventual_grid_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ Even q ∧ ∃ s : ℤ, 0 ≤ s ∧ Even s ∧
      (∀ r, gridLevel A hA r + s ≤ gridLevel A hA (r+q)) ∧
      ∃ K : ℕ, ∀ r ≥ K, gridLevel A hA (r+q) = gridLevel A hA r + s := by
  classical
  obtain ⟨x,⟨hbox,hσ⟩,hopt,d,hd,z,hz⟩ := signed_lp_optimum A (Fintype.card ι)
  let q := 2*d.toNat
  let s := 2*z none
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 0 < q := by dsimp [q]; omega
  have hq_int : (q : ℤ) = 2*d := by simp [q,Int.toNat_of_nonneg hd.le]
  have hqR : (q : ℝ) = 2*d := by exact_mod_cast hq_int
  have hscale : (q : ℝ)*x none = (s : ℝ) := by
    rw [hqR, mul_assoc, hz]
    simp [s]
  have hx0 : 0 ≤ x none := hopt 0 (fun i => by cases i <;> simp [scoreBound]) (by simp)
  have hs0 : 0 ≤ s := by
    have hp : 0 ≤ (q : ℝ)*x none := by positivity
    rw [hscale] at hp
    exact_mod_cast hp
  have hzbound (i : ι) : -d ≤ z (some i) ∧ z (some i) ≤ d := by
    have hi : |x (some i)| ≤ 1 := by simpa [scoreBound] using hbox (some i)
    have hi' := mul_le_mul_of_nonneg_left hi hdR.le
    rw [← abs_of_pos hdR, ← abs_mul, hz, abs_of_pos hdR, mul_one] at hi'
    exact abs_le.mp (by exact_mod_cast hi')
  let u : ι → Fin (q+1) := fun i => ⟨(z (some i)+d).toNat, by
    have := hzbound i
    omega⟩
  have huval (i : ι) : 2*((u i).val : ℤ)-(q : ℤ) = 2*z (some i) := by
    have hn : 0 ≤ z (some i)+d := by linarith [ (hzbound i).1 ]
    change 2*((z (some i)+d).toNat : ℤ)-(q : ℤ) = 2*z (some i)
    rw [Int.toNat_of_nonneg hn,hq_int]
    ring
  have hu (σ : ι → ℤ) (hσA : σ ∈ A) : s ≤ probeDot u σ := by
    have h := mul_le_mul_of_nonneg_left (hσ σ hσA) (show 0 ≤ (q : ℝ) by positivity)
    rw [hscale, Finset.mul_sum] at h
    unfold probeDot
    simp_rw [huval]
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    calc
      (q : ℝ) * ((σ i : ℝ) * x (some i)) = σ i * (2 * ((d : ℝ) * x (some i))) := by rw [hqR]; ring
      _ = _ := by rw [hz]
  have hupper (r : ℕ) : (q : ℤ)*gridLevel A hA r ≤ (r : ℤ)*s := by
    have hm := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hm
    change probeMin A hA t = gridLevel A hA r at ht
    have h := mul_le_mul_of_nonneg_left (min_le_scaled_optimum A hA hcoeff x hopt t)
      (show 0 ≤ (q : ℝ) by positivity)
    rw [ht, mul_left_comm, hscale] at h
    exact_mod_cast h
  exact ⟨q,hq,⟨d.toNat,by dsimp [q]; omega⟩,s,hs0,⟨z none,by dsimp [s]; omega⟩,
    (fun r => grid_shift A hA r q s u hu), grid_increment_of_witness A hA q s hq u hu hupper⟩

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate

variable {d : ℕ}

def reversedSign (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (i : Axis left right) : ℤ :=
  if σ i.val then -1 else 1

noncomputable def signFamily (left right : Fin d → ℕ) (D : ℕ) :
    Finset (Axis left right → ℤ) :=
  open Classical in
  (Finset.univ.filter (feasible left right D)).image (reversedSign left right)

theorem mem_signFamily {left right : Fin d → ℕ} {D : ℕ} {s : Axis left right → ℤ} :
    s ∈ signFamily left right D ↔ ∃ σ, feasible left right D σ ∧ reversedSign left right σ = s := by
  classical
  simp [signFamily]

theorem signFamily_nonempty (left right : Fin d → ℕ) (D : ℕ)
    (hne : (feasibleVectors left right D).Nonempty) :
    (signFamily left right D).Nonempty := by
  classical
  obtain ⟨v,σ,hσ,_⟩ := hne
  exact ⟨reversedSign left right σ, mem_signFamily.mpr ⟨σ,hσ,rfl⟩⟩

theorem signFamily_coeff (left right : Fin d → ℕ) (D : ℕ) :
    ∀ σ ∈ signFamily left right D, ∀ i, |σ i| ≤ 1 := by
  intro s hs i
  obtain ⟨σ,_,rfl⟩ := mem_signFamily.mp hs
  unfold reversedSign
  split <;> norm_num

theorem savings_plus_dot (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (r : ℕ) (t : Point d (r+1)) :
    (2 : ℤ)*(∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) +
        probeDot (fun i : Axis left right => t i.val) (reversedSign left right σ) =
      (bilateralAxes left right).card*(r : ℤ) := by
  classical
  have hsum : (∑ i : Axis left right, (probeValue σ t i.val : ℤ)) =
      (∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_coe_sort (bilateralAxes left right) (fun i => (probeValue σ t i : ℤ))
  rw [← hsum, Finset.mul_sum, probeDot, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Axis left right, (r : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (t i.val).val ≤ r := Nat.le_of_lt_succ (t i.val).isLt
      by_cases hs : σ i.val = true
      · simp [probeValue,reversedSign,hs]
      · simp [probeValue,reversedSign,hs,Nat.cast_sub hi]
        ring
    _ = _ := by simp [Axis]

theorem exact_timing_inequality (left right : Fin d → ℕ) (D r n : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hA : (signFamily left right D).Nonempty) :
    AttainableBy left right (r+1) D n ↔
      (2 : ℤ)*(r+1)*D + gridLevel (signFamily left right D) hA r ≤
      2*n+(bilateralAxes left right).card*(r : ℤ) := by
  classical
  let A := signFamily left right D
  rw [AttainableBy, timing_criterion (by omega : 0 < r+1) left right D n hk]
  constructor
  · intro h
    have hmax := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmax
    let tt : Point d (r+1) := fun i =>
      if hi : i ∈ bilateralAxes left right then t ⟨i,hi⟩ else 0
    have ht' : (fun i : Axis left right => tt i.val) = t := by
      funext i
      simp [tt,i.property]
    obtain ⟨σ,hs,hreach⟩ := h tt
    have hsA : reversedSign left right σ ∈ A := mem_signFamily.mpr ⟨σ, hs, rfl⟩
    have hdot := probeMin_le_dot A hA t hsA
    have htotal := savings_plus_dot left right σ r tt
    rw [ht'] at htotal
    have hreach' : ((r+1 : ℕ) : ℤ)*(D : ℤ) ≤ (n : ℤ)+(∑ i ∈ bilateralAxes left right, probeValue σ tt i : ℕ) := by
      exact_mod_cast hreach
    change probeMin A hA t = gridLevel A hA r at ht
    rw [ht] at hdot
    change (2 : ℤ)*(r+1)*D + gridLevel A hA r ≤
      2*n+(bilateralAxes left right).card*(r : ℤ)
    push_cast at hreach'
    push_cast at htotal
    nlinarith only [hdot, htotal, hreach']
  · intro h t
    let subprobe : Axis left right → Fin (r+1) := fun i => t i.val
    have hmin := Finset.min'_mem _ (hA.image (probeDot subprobe))
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hmin
    obtain ⟨σ,hσ,rfl⟩ := mem_signFamily.mp hs
    refine ⟨σ,hσ,?_⟩
    have hv : probeMin A hA subprobe ≤ gridLevel A hA r :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨subprobe,Finset.mem_univ _,rfl⟩)
    have htotal := savings_plus_dot left right σ r t
    change 2*(∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) +
        probeDot subprobe (reversedSign left right σ) = _ at htotal
    change probeDot subprobe (reversedSign left right σ) = probeMin A hA subprobe at he
    rw [he] at htotal
    change (2 : ℤ)*(r+1)*D+gridLevel A hA r ≤ 2*n+(bilateralAxes left right).card*(r : ℤ) at h
    have h' : ((r+1 : ℕ) : ℤ)*(D : ℤ) ≤ (n : ℤ)+(∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) := by
      push_cast
      push_cast at htotal
      nlinarith only [h,hv,htotal]
    exact_mod_cast h'


private theorem recurrence_slope (N : ℕ → ℕ) (q c K : ℕ) (ρ lo hi : ℝ)
    (hrec : ∀ w ≥ K, N (w+q) = N w+c)
    (hbound : ∀ w, 0 < w → lo ≤ (N w : ℝ)-(w : ℝ)*ρ ∧ (N w : ℝ)-(w : ℝ)*ρ ≤ hi) :
    (c : ℝ) = (q : ℝ)*ρ := by
  let w := K+1
  have hwp : 0 < w := by dsimp [w]; omega
  have hk : K ≤ w := by dsimp [w]; omega
  have hiter (a : ℕ) : N (w+a*q) = N w+a*c := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hrec _ (hk.trans (Nat.le_add_right _ _)),ih,Nat.succ_mul]
      omega
  let E := (c : ℝ)-(q : ℝ)*ρ
  let E₀ := (N w : ℝ)-(w : ℝ)*ρ
  have hE (a : ℕ) : lo ≤ E₀+a*E ∧ E₀+a*E ≤ hi := by
    have hb := hbound (w+a*q) (by omega)
    have he : (N (w+a*q) : ℝ)-((w+a*q : ℕ) : ℝ)*ρ = E₀+(a : ℝ)*E := by
      rw [hiter]
      push_cast
      dsimp [E₀,E]
      ring
    rw [he] at hb
    exact hb
  by_contra hne
  have hEnz : E ≠ 0 := sub_ne_zero.mpr hne
  have hEpos : 0 < |E| := abs_pos.mpr hEnz
  obtain ⟨a,ha⟩ := exists_nat_gt ((hi-lo)/|E|)
  have hg : |(a : ℝ)*E| ≤ hi-lo := abs_le.mpr ⟨by linarith [(hbound w hwp).2,(hE a).1],
    by linarith [(hbound w hwp).1,(hE a).2]⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a : ℝ))] at hg
  exact (not_lt_of_ge hg) ((div_lt_iff₀ hEpos).mp ha)

theorem optimal_fill_period_of_grid_increment (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hne : (feasibleVectors left right D).Nonempty)
    (hA : (signFamily left right D).Nonempty)
    (q K : ℕ) (s : ℤ) (hq : 0 < q) (hqev : Even q) (hs : 0 ≤ s) (hsev : Even s)
    (hadvance : ∀ r, gridLevel (signFamily left right D) hA r + s ≤
      gridLevel (signFamily left right D) hA (r+q))
    (hperiod : ∀ r ≥ K, gridLevel (signFamily left right D) hA (r+q) =
      gridLevel (signFamily left right D) hA r + s) :
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
      ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
        ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
      (∀ w, 0 < w → (N w : ℝ) + (q : ℝ)*
        ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) ≤ (N (w+q) : ℝ)) ∧
      ∀ w ≥ K+1, (N (w+q) : ℝ) = (N w : ℝ) + (q : ℝ)*
        ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) := by
  classical
  let A := signFamily left right D
  change ∀ r, gridLevel A hA r + s ≤ gridLevel A hA (r+q) at hadvance
  change ∀ r ≥ K, gridLevel A hA (r+q) = gridLevel A hA r + s at hperiod
  have hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1 := signFamily_coeff left right D
  obtain ⟨q₀,hq₀⟩ := hqev
  obtain ⟨s₀,hs₀⟩ := hsev
  obtain ⟨v,hv,hmin,hcomp,N,hN,hlim⟩ := optimal_fill_rate left right D hk hne
  let k := (bilateralAxes left right).card
  let G (r : ℕ) : ℤ := 2*((r : ℤ)+1)*D+gridLevel A hA r-(k : ℤ)*r
  let C : ℤ := (q₀ : ℤ)*(2*(D : ℤ)-k)+s₀
  let c := C.toNat
  have hC : 0 ≤ C := by
    have hk' : (k : ℤ) ≤ D := by exact_mod_cast hk
    have hs' : 0 ≤ s₀ := by omega
    exact add_nonneg (mul_nonneg (by positivity) (by omega)) hs'
  have hc : (c : ℤ) = C := Int.toNat_of_nonneg hC
  have hchar (r n : ℕ) : AttainableBy left right (r+1) D n ↔ G r ≤ 2*(n : ℤ) := by
    refine (exact_timing_inequality left right D r n hk hA).trans ?_
    dsimp [G,k]
    constructor <;> intro h <;> linarith only [h]
  have hG0 (r : ℕ) : 0 ≤ G r := by
    have hmax := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmax
    change probeMin A hA t = gridLevel A hA r at ht
    have hmin := (abs_le.mp (probeMin_bound A hA hcoeff t)).1
    rw [ht] at hmin
    have hkcount : Fintype.card (Axis left right) = k := by simp [Axis,k]
    rw [hkcount] at hmin
    have hdk := mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ D by exact_mod_cast hk)
      (show 0 ≤ (r : ℤ) by positivity)
    have hD0 : 0 ≤ (D : ℤ) := by positivity
    dsimp [G]
    nlinarith only [hmin,hdk,hD0]
  have hGstep (r : ℕ) : G (r+q) = G r + 2*(c : ℤ) +
      (gridLevel A hA (r+q) - (gridLevel A hA r + s)) := by
    have hqZ : (q : ℤ) = q₀+q₀ := by exact_mod_cast hq₀
    dsimp [G]
    rw [hc, hqZ, hs₀]
    dsimp [C]
    ring
  have hleast_advance (r : ℕ) : N (r+1)+c ≤ N (r+q+1) := by
    have hmin := (hchar (r+q) _).mp (hN (r+q+1) (by omega)).1
    have hshift := hGstep r
    have hscore := hadvance r
    have hnonneg := hG0 r
    have hcN : c ≤ N (r+q+1) := by omega
    have hlo : N (r+1) ≤ N (r+q+1)-c := by
      apply (hN _ (by omega)).2.1
      apply (hchar _ _).mpr
      rw [Nat.cast_sub hcN]
      omega
    omega
  have hrec (w : ℕ) (hw : K+1 ≤ w) : N (w+q) = N w+c := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    change N (r+1+q) = N (r+1)+c
    have hr : K ≤ r := by omega
    have hidx : r+1+q = r+q+1 := by omega
    rw [hidx]
    have h := (hchar r _).mp (hN (r+1) (by omega)).1
    have hshift := hGstep r
    rw [hperiod r hr, sub_self, add_zero] at hshift
    have hup : N (r+q+1) ≤ N (r+1)+c := by
      apply (hN _ (by omega)).2.1
      apply (hchar _ _).mpr
      push_cast
      linarith only [h,hshift]
    exact le_antisymm hup (hleast_advance r)
  let ρ : ℝ := (D : ℝ)-(k : ℝ)/2+l1Norm v/2
  have hρ : (c : ℝ) = (q : ℝ)*ρ := by
    apply recurrence_slope N q c (K+1) ρ (-(l1Norm v)/2) (((k : ℝ)-l1Norm v)/2) hrec
    intro w hw
    obtain ⟨_,_,hl,hu⟩ := hN w hw
    change (w : ℝ)*ρ-l1Norm v/2 ≤ (N w : ℝ) at hl
    change (N w : ℝ) ≤ (w : ℝ)*ρ+((k : ℝ)-l1Norm v)/2 at hu
    constructor <;> linarith
  refine ⟨v,hv,hmin,N,fun w hw => ⟨(hN w hw).1,(hN w hw).2.1⟩,?_,?_⟩
  · intro w hw
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    rw [← hρ, ← Nat.cast_add]
    exact_mod_cast (show N (r+1)+c ≤ N (r+1+q) by
      have hidx : r+1+q = r+q+1 := by omega
      rw [hidx]
      exact hleast_advance r)
  · intro w hw
    rw [hrec w hw, Nat.cast_add, hρ]

/-- The least full-target tick has an exact eventual recurrence with the convex rate. -/
theorem eventual_optimal_fill_period (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hne : (feasibleVectors left right D).Nonempty) :
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
      ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
        ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
      ∃ q : ℕ, 0 < q ∧ Even q ∧
        (∀ w, 0 < w → (N w : ℝ) + (q : ℝ)*
          ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) ≤ (N (w+q) : ℝ)) ∧
        ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℝ) = (N w : ℝ) + (q : ℝ)*
          ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) := by
  classical
  let A := signFamily left right D
  have hA : A.Nonempty := signFamily_nonempty left right D hne
  have hcoeff : ∀ σ ∈ A, ∀ i, |σ i| ≤ 1 := signFamily_coeff left right D
  obtain ⟨q,hq,hqev,s,hs,hsev,hadvance,K,hperiod⟩ := eventual_grid_increment A hA hcoeff
  obtain ⟨v,hv,hmin,N,hN,hstep,hrec⟩ :=
    optimal_fill_period_of_grid_increment left right D hk hne hA q K s hq hqev hs hsev
      hadvance hperiod
  exact ⟨v,hv,hmin,N,hN,q,hq,hqev,hstep,K+1,hrec⟩

#print axioms eventual_optimal_fill_period

/-! The rational optimum and residue stabilization used by both fill-time comparisons. -/
namespace RationalShift

export FillTimePeriodicity (rational_max_coordinate eventual_integer_increment)

end RationalShift

end D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
