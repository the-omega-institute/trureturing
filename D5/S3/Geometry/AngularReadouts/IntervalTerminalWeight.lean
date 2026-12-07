/- GID: D5/S3/Geometry/AngularReadouts/IntervalTerminalWeight
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalTerminalWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Appending one freely weighted raw frame multiplies the entire compiled window partition by one plus that weight. -/
import D5.S3.Geometry.AngularReadouts.IntervalWeightedSum

namespace D5.S3.Geometry.AngularReadouts.IntervalTerminalWeight
open IntervalDifferenceCompiler IntervalRecordCount IntervalTape IntervalWeightedSum
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The extra position has independent true weight t. All tests use the same extended tape. -/
noncomputable def padded (es : List (Ban n)) (w : Fin n → R) (t : R) :=
  ∑ xs ∈ records (length es+1) (compile es),
    monomial w (decode xs) * (if xs[length es]?.getD false then t else 1)

private def snoc (p : List Bool × Bool) := p.1 ++ [p.2]

theorem padded_eq (es : List (Ban n)) (w : Fin n → R) (t : R) :
    padded es w t = partition w es * (1+t) := by
  classical
  let l := length es
  let s := records l (compile es)
  let pairs := s ×ˢ (Finset.univ : Finset Bool)
  have size (x : List Bool) (hx : x ∈ s) : x.length=l := ((mem_records _ _ _).mp hx).1
  have pass (x : List Bool) (hx : x.length=l) (b : Bool) :
      passes (compile es) (x++[b]) ↔ passes (compile es) x :=
    passes_keep _ _ _ (by simpa only [hx] using compile_fits es)
  have image_eq : records (l+1) (compile es) = pairs.image snoc := by
    ext z
    rw [mem_records,Finset.mem_image]
    constructor
    · rintro ⟨hl,hw⟩
      obtain ⟨v,rfl⟩ := represent hl
      let x := List.ofFn (fun i : Fin l => v i.castSucc)
      let b := v (Fin.last l)
      have split : List.ofFn v=x++[b] := List.ofFn_succ_last
      have lx : x.length=l := List.length_ofFn
      refine ⟨(x,b),Finset.mem_product.mpr ⟨(mem_records _ _ _).mpr ⟨lx,?_⟩,Finset.mem_univ _⟩,split.symm⟩
      exact (pass x lx b).mp (split ▸ hw)
    · rintro ⟨⟨x,b⟩,hp,rfl⟩
      obtain ⟨lx,hx⟩ := (mem_records _ _ _).mp (Finset.mem_product.mp hp).1
      exact ⟨by simp [snoc,lx],(pass x lx b).mpr hx⟩
  have inj : Function.Injective snoc := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    obtain ⟨h₁,h₂⟩ := List.append_inj' (show x++[b]=y++[c] from h) (by simp)
    simp_all
  have value (x : List Bool) (hx : x ∈ s) (b : Bool) : @decode n (x++[b]) = decode x := by
    funext i
    have bound := i.isLt
    have lx := size x hx
    have hi : slot i < x.length := by simp only [lx,l,length,slot]; omega
    simp [decode,List.getElem?_append_left hi]
  unfold padded
  rw [image_eq,Finset.sum_image (fun _ _ _ _ h => inj h),Finset.sum_product]
  change (∑ x ∈ s, ∑ b : Bool, monomial w (decode (x++[b])) *
    (if (x++[b])[l]?.getD false then t else 1)) = (∑ x ∈ s, monomial w (decode x)) * (1+t)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have lx := size x hx
  simp only [value x hx,List.getElem?_append_right lx.le,lx,Nat.sub_self,List.getElem?_cons_zero,
    Option.getD_some,Fintype.sum_bool]
  simp [mul_add,add_comm]

end D5.S3.Geometry.AngularReadouts.IntervalTerminalWeight
