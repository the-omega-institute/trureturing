/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotWiring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotWiring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One equality window per occurrence identifies path endpoints bearing the same vertex name and preserves the weighted sum over colors. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotTransfer

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring
open IntervalTape FreeSlotPrefixSum DiagonalSlotTransfer
set_option autoImplicit false
variable {n : ℕ} {V : Type*} {R : Type*} [CommRing R]

private def tie (i j : Fin (n+1)) : Window := ⟨min i.val j.val,max i.val j.val,0⟩

private theorem cut_val (i : Fin (n+1)) : cut n i.val=i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem tie_eq (p : Path n) (i j : Fin (n+1)) : endpoint p (tie i j) ↔ p i=p j := by
  have cancel : ∀ x y : Color, 1+y-x=1 ↔ x=y := by decide
  unfold endpoint tie
  by_cases h : i.val≤j.val
  · simp [Nat.min_eq_left h,Nat.max_eq_right h,Nat.max_eq_left h,cut_val,IntervalRayColoring.obs,cancel]
  · have l : j.val ≤ i.val := by omega
    simp [Nat.min_eq_right l,Nat.max_eq_left l,cut_val,IntervalRayColoring.obs,cancel,eq_comm]

def ties (name : Fin (n+1) → V) (anchor : V → Fin (n+1)) : List Window :=
  List.ofFn (fun i => tie i (anchor (name i)))

theorem tie_count (name : Fin (n+1) → V) (anchor : V → Fin (n+1)) :
    (ties name anchor).length=n+1 := List.length_ofFn

theorem consistent (name : Fin (n+1) → V) (anchor : V → Fin (n+1)) (p : Path n) :
    (∀ w ∈ ties name anchor, endpoint p w) ↔ (p ∘ anchor) ∘ name=p := by
  simp only [ties,List.forall_mem_ofFn_iff,tie_eq,funext_iff,Function.comp_apply]
  exact forall_congr' (fun _ => eq_comm)

def pathWeight (z : Fin n → R) (p : Path n) := ∏ i, kernel (z i) (p i.castSucc) (p i.succ)

def allowed (p : Path n) (ws : List Window) : Prop := p 0=1 ∧ ∀ w ∈ ws, endpoint p w
instance (p : Path n) (ws : List Window) : Decidable (allowed p ws) := by unfold allowed; infer_instance

/-- The extra windows may pin distinguished colors, using the initial residue one. -/
theorem contract_weight {S : Type*} [AddCommMonoid S] [Fintype V] [DecidableEq V] (name : Fin (n+1) → V) (anchor : V → Fin (n+1))
    (rep : ∀ v, name (anchor v)=v) (ws : List Window) (weight : Path n → S) :
    (∑ p : Path n, if allowed p (ties name anchor ++ ws) then weight p else 0) =
    ∑ c : V → Color, if allowed (c ∘ name) ws then weight (c ∘ name) else 0 := by
  classical
  let embed (c : V → Color) := c ∘ name
  have inverse (c : V → Color) : embed c ∘ anchor=c := funext (fun v => congrArg c (rep v))
  have inj : Function.Injective embed := fun _ _ h => by
    simpa only [inverse] using congrArg (fun p => p ∘ anchor) h
  have off (p : Path n) (_ : p ∈ Finset.univ) (out : p ∉ Finset.univ.image embed) :
      (if allowed p (ties name anchor ++ ws) then weight p else 0)=0 := by
    apply ite_eq_right
    rintro ⟨_,h⟩
    have valid := (consistent name anchor p).mp (fun w hw => h w (List.mem_append_left _ hw))
    exact out (Finset.mem_image.mpr ⟨p ∘ anchor,Finset.mem_univ _,valid⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed)) off,
    Finset.sum_image (fun _ _ _ _ h => inj h)]
  apply Finset.sum_congr rfl
  intro c _
  have joined : allowed (embed c) (ties name anchor ++ ws) ↔ allowed (embed c) ws := by
    simp only [allowed,List.forall_mem_append,consistent,inverse]
    simp [embed]
  simp only [joined,embed]

theorem contract [Fintype V] [DecidableEq V] (name : Fin (n+1) → V) (anchor : V → Fin (n+1))
    (rep : ∀ v, name (anchor v)=v) (ws : List Window) (z : Fin n → R) :
    (∑ p : Path n, if allowed p (ties name anchor ++ ws) then pathWeight z p else 0) =
    ∑ c : V → Color, if allowed (c ∘ name) ws then pathWeight z (c ∘ name) else 0 :=
  contract_weight name anchor rep ws (pathWeight z)

end D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring
