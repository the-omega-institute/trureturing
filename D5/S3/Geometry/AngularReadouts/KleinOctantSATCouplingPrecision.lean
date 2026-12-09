/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCouplingPrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCouplingPrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The squared cosine coupling of each raw angular edge is nonexpansive in its scalar. The finite order-one scalar alphabet gives a size-independent bound on every ideal factor, with unit slack for perturbations. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDataPrecision
import D5.S3.Geometry.AngularReadouts.GridEdgeProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCouplingPrecision
set_option autoImplicit false

open TwoSquareTransfer GridIncidence Finset
open D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame

private theorem cosine_bounds (p r : Vertex) :
    0≤(p.dot r:ℚ)^2/((p.sqNorm:ℚ)*r.sqNorm) ∧
    (p.dot r:ℚ)^2/((p.sqNorm:ℚ)*r.sqNorm)≤1 := by
  refine ⟨by positivity,?_⟩
  by_cases z : (p.sqNorm:ℚ)*r.sqNorm=0
  · simp [z]
  · have d : 0<(p.sqNorm:ℚ)*r.sqNorm := lt_of_le_of_ne (by positivity) (Ne.symm z)
    apply (div_le_one d).mpr
    simp only [Vertex.sqNorm,Vertex.dot,Nat.cast_add,Nat.cast_mul]
    nlinarith [sq_nonneg ((p.x:ℚ)*r.y-p.y*r.x),sq_nonneg ((p.x:ℚ)*r.z-p.z*r.x),
      sq_nonneg ((p.y:ℚ)*r.z-p.z*r.y)]

/-- The physical edge response is affine in its parameter with slope in [0,1]. -/
theorem slope (i j : Address) : 0≤coupling 2 i j-1 ∧ coupling 2 i j-1≤1 := by
  unfold coupling
  norm_num only [Nat.reduceAdd,show (2:ℚ)-1=1 by norm_num,one_mul,add_sub_cancel_left]
  exact cosine_bounds _ _

theorem difference (u v : ℚ) (i j : Address) :
    coupling u i j-coupling v i j=(u-v)*(coupling 2 i j-1) := by
  unfold coupling
  ring

theorem coupling_dist (u v : ℚ) (i j : Address) :
    |coupling u i j-coupling v i j|≤|u-v| := by
  rw [difference,abs_mul,abs_of_nonneg (slope i j).1]
  simpa using mul_le_mul_of_nonneg_left (slope i j).2 (abs_nonneg (u-v))

private def width {α : Type} [Fintype α] (f : α → ℚ) :=
  (univ.sup (fun a => ⌈|f a|⌉₊)).size+2

private theorem finite_scale {α : Type} [Fintype α] (f : α → ℚ) :
    ∃ b : ℕ, b=width f ∧ 4≤(2:ℚ)^b ∧ ∀ a, |f a|+3≤(2:ℚ)^b := by
  refine ⟨width f,rfl,?_⟩
  let M := univ.sup (fun a => ⌈|f a|⌉₊)
  change 4≤(2:ℚ)^(M.size+2) ∧ ∀ a, |f a|+3≤(2:ℚ)^(M.size+2)
  constructor
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left 2 M.size))
  · intro a
    have h : ⌈|f a|⌉₊≤M := le_sup (f:=fun a => ⌈|f a|⌉₊) (mem_univ a)
    have h₁ : |f a|≤M := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h₂ : (M:ℚ)<2^M.size := by exact_mod_cast Nat.lt_size_self M
    have h₃ : (1:ℚ)≤2^M.size := one_le_pow₀ (by norm_num)
    rw [pow_add]; norm_num; linarith

private def scalar (e : EdgeId 1) := (label e).elim id (fun _ => 0)
noncomputable def scalarBits := (finite_scale scalar).choose

theorem scalarBits_eq : scalarBits=width scalar :=
  (finite_scale scalar).choose_spec.1

def parameter {q : ℕ} (X : Cell q → ℚ) (e : EdgeId q) := (label e).elim id X

theorem factor_bound {q : ℕ} (X : Cell q → ℚ) (unit : ∀ c, |X c|≤1)
    (e : EdgeId q) (i j : Address) : |coupling (parameter X e) i j|+1≤2^scalarBits := by
  let w := parameter X e
  have one : coupling 1 i j=1 := by simp [coupling]
  have read := coupling_dist w 1 i j
  rw [one] at read
  have h : |coupling w i j|+1≤|w|+3 := by
    have tri := abs_sub_le (coupling w i j) 1 0
    have tri2 := abs_sub_le w 0 1
    simp only [sub_zero,zero_sub,abs_neg,abs_one] at tri tri2
    linarith
  apply h.trans
  obtain ⟨big,lim⟩ := (finite_scale scalar).choose_spec.2
  rcases eq : label e with c|c
  · obtain ⟨a,ha⟩ := constants_at_one e c eq
    simpa only [w,parameter,eq,scalar,ha,Sum.elim_inl,id_eq,scalarBits] using lim a
  · change (4:ℚ)≤2^scalarBits at big
    simpa only [w,parameter,eq,Sum.elim_inr] using (show |X c|+3≤(2:ℚ)^scalarBits by linarith [unit c])


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCouplingPrecision
