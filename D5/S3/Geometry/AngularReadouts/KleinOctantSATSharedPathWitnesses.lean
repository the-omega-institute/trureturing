/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSharedPathWitnesses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSharedPathWitnesses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decompose shared-endpoint paths into one public axis assignment and two private choices per path subject to their local restrictions. Each path may use a different permutation of the common reference axes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedListPath

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathWitnesses
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisListPalette
set_option autoImplicit false
variable {V E : Type}
abbrev Site (V E : Type) := V ⊕ (E × Bool)

def edges (d : E → V × V) : E × Fin 3 → Site V E × Site V E
  | (e,j) => ![(.inl (d e).1,.inr (e,false)),(.inr (e,false),.inr (e,true)),(.inr (e,true),.inl (d e).2)] j

def bans (σ : E → Equiv.Perm Axis) : E × Bool → Site V E × Axis
  | (e,b) => (.inr (e,b),σ e (if b then 1 else 0))

def Good (x y : Axis) (p : Axis × Axis) := x≠p.1 ∧ p.1≠p.2 ∧ p.2≠y ∧ p.1≠0 ∧ p.2≠1
abbrev Local (x y : Axis) := {p : Axis × Axis // Good x y p}

instance (x y : Axis) (p : Axis × Axis) : Decidable (Good x y p) := by unfold Good; infer_instance

theorem local_count : ∀ x y : Axis,Fintype.card (Local x y)=KleinOctantSATPairedListPath.counts x y := by decide +kernel

variable (d : E → V × V) (σ : E → Equiv.Perm Axis)
abbrev Choices (a : V → Axis) := (e : E) → Local ((σ e).symm (a (d e).1)) ((σ e).symm (a (d e).2))

def assemble (a : V → Axis) (b : Choices d σ a) : Site V E → Axis
  | .inl v => a v
  | .inr (e,false) => σ e (b e).val.1
  | .inr (e,true) => σ e (b e).val.2

private theorem allowed (a : V → Axis) (b : Choices d σ a) :
    Proper (edges d) (assemble d σ a b) ∧ ∀ i,assemble d σ a b ((bans σ i).1)≠(bans (V:=V) σ i).2 := by
  constructor
  · rintro ⟨e,j⟩
    obtain ⟨left,mid,right,_,_⟩ := (b e).property
    fin_cases j
    · exact fun h => left ((σ e).symm_apply_eq.mpr h)
    · exact (σ e).injective.ne mid
    · exact fun h => right ((σ e).eq_symm_apply.mpr h)
  · rintro ⟨e,b'⟩
    cases b'
    · exact (σ e).injective.ne (b e).property.2.2.2.1
    · exact (σ e).injective.ne (b e).property.2.2.2.2

def extract (z : Allowed (edges d) (bans σ)) : Choices d σ (z.val ∘ Sum.inl) := fun e =>
  ⟨((σ e).symm (z.val (.inr (e,false))),(σ e).symm (z.val (.inr (e,true)))),by
    refine ⟨(σ e).symm.injective.ne (z.property.1 (e,0)),(σ e).symm.injective.ne (z.property.1 (e,1)),
      (σ e).symm.injective.ne (z.property.1 (e,2)),?_,?_⟩
    · exact fun h => z.property.2 (e,false) ((σ e).symm_apply_eq.mp h)
    · exact fun h => z.property.2 (e,true) ((σ e).symm_apply_eq.mp h)⟩

def assignments : ((a : V → Axis) × Choices d σ a) ≃ Allowed (edges d) (bans σ) where
  toFun p := ⟨assemble d σ p.1 p.2,allowed d σ p.1 p.2⟩
  invFun z := ⟨z.val ∘ Sum.inl,extract d σ z⟩
  left_inv := by
    rintro ⟨a,b⟩
    apply congrArg (Sigma.mk (β:=Choices d σ) a)
    funext e
    apply Subtype.ext
    exact Prod.ext ((σ e).symm_apply_apply _) ((σ e).symm_apply_apply _)
  right_inv z := by
    apply Subtype.ext; funext v
    rcases v with v|⟨e,b⟩
    · rfl
    · cases b <;> exact (σ e).apply_symm_apply _

theorem loopless : ∀ j,(edges d j).1≠(edges d j).2 := by
  rintro ⟨e,j⟩; fin_cases j
  · exact Sum.inl_ne_inr
  · exact fun h => Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj h))
  · exact Sum.inr_ne_inl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathWitnesses
