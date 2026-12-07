/- GID: D5/S3/Geometry/AngularReadouts/ShellProductRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ShellProductRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The matrix of independent shell tests has rank equal to the product of the local rational ranks, including rectangular cuts and the empty family. -/
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.ShellProductRank
set_option autoImplicit false

/-- Factor through the column space and recover its identity by linear maps on both sides. -/
theorem split_rank {I J : Type} [Fintype I] [Fintype J] (m : Matrix I J ℚ) :
    ∃ (l : Matrix I (Fin m.rank) ℚ) (r : Matrix (Fin m.rank) J ℚ)
      (p : Matrix (Fin m.rank) I ℚ) (q : Matrix J (Fin m.rank) ℚ),
      l*r=m ∧ p*m*q=1 := by
  classical
  unfold Matrix.rank
  let f := m.mulVecLin
  let e : f.range ≃ₗ[ℚ] (Fin (Module.finrank ℚ f.range) → ℚ) := (Module.finBasis ℚ (LinearMap.range f)).equivFun
  obtain ⟨a,ha⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨b,hb⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let l := f.range.subtype ∘ₗ e.symm.toLinearMap
  let r := e.toLinearMap ∘ₗ f.rangeRestrict
  let p := e.toLinearMap ∘ₗ a
  let q := b ∘ₗ e.symm.toLinearMap
  have lr : l ∘ₗ r=f := by ext v i; simp [l,r]
  have pmq : (p ∘ₗ f) ∘ₗ q=LinearMap.id := by
    apply LinearMap.ext
    intro v
    have bval := DFunLike.congr_fun hb (e.symm v)
    have aval := DFunLike.congr_fun ha (e.symm v)
    change f.rangeRestrict (b (e.symm v))=e.symm v at bval
    change a (e.symm v).val=e.symm v at aval
    change e (a (f (b (e.symm v)))) = v
    rw [show f (b (e.symm v))=(e.symm v).val from congrArg Subtype.val bval,aval,e.apply_symm_apply]
  have mat : LinearMap.toMatrix' f=m := by
    rw [show f=Matrix.toLin' m from (Matrix.toLin'_apply' _).symm,LinearMap.toMatrix'_toLin']
  refine ⟨LinearMap.toMatrix' l,LinearMap.toMatrix' r,LinearMap.toMatrix' p,LinearMap.toMatrix' q,?_,?_⟩
  · exact (LinearMap.toMatrix'_comp l r).symm.trans ((congrArg _ lr).trans mat)
  · calc
      _ = LinearMap.toMatrix' p * LinearMap.toMatrix' f * LinearMap.toMatrix' q :=
        congrArg (fun z : Matrix I J ℚ => LinearMap.toMatrix' p * z * LinearMap.toMatrix' q) mat.symm
      _ = _ := by
        rw [←LinearMap.toMatrix'_comp p f,←LinearMap.toMatrix'_comp (p ∘ₗ f) q,pmq,LinearMap.toMatrix'_id]

variable {k : ℕ} {I J H : Fin k → Type}
def product (a : (j : Fin k) → Matrix (I j) (J j) ℚ) : Matrix ((j : Fin k) → I j) ((j : Fin k) → J j) ℚ :=
  Matrix.of fun l r => ∏ j, a j (l j) (r j)

private theorem mul [(j : Fin k) → Fintype (J j)] (a : ∀ j, Matrix (I j) (J j) ℚ)
    (b : ∀ j, Matrix (J j) (H j) ℚ) :
    product a * product b=product (fun j => a j*b j) := by
  ext x y
  simp only [Matrix.mul_apply,product,Matrix.of_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j t => a j (x j) t*b j t (y j))).symm

private theorem unit [(j : Fin k) → DecidableEq (I j)] :
    product (fun j => (1 : Matrix (I j) (I j) ℚ))=1 := by
  ext x y
  simp only [product,Matrix.of_apply,Matrix.one_apply,Fintype.prod_ite_zero,Finset.prod_const_one,funext_iff]

theorem rank [(j : Fin k) → Fintype (I j)] [(j : Fin k) → Fintype (J j)]
    (a : ∀ j, Matrix (I j) (J j) ℚ) : (product a).rank=∏ j, (a j).rank := by
  classical
  choose l r p q lr pq using fun j => split_rank (a j)
  apply Nat.le_antisymm
  · have h : product l * product r=product a := by rw [mul]; simp only [lr]
    have le := (Matrix.rank_mul_le_left (product l) (product r)).trans (product l).rank_le_card_width
    simpa only [h,Fintype.card_pi,Fintype.card_fin] using le
  · have h : product p*product a*product q=1 := by rw [mul,mul]; simp only [pq,unit]
    have le := (Matrix.rank_mul_le_left (product p*product a) (product q)).trans
      (Matrix.rank_mul_le_right (product p) (product a))
    simpa only [h,Matrix.rank_one,Fintype.card_pi,Fintype.card_fin] using le

end D5.S3.Geometry.AngularReadouts.ShellProductRank
