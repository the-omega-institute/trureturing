/- GID: D5/S3/Geometry/AngularReadouts/ExactOneRookBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneRookBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Block-diagonal rook matchings with literal equalities encode positive one-in-three assignments bijectively, including repeated literals and unused variables. -/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks
set_option autoImplicit false

abbrev Formula (v m : ℕ) := Fin m → Fin 3 → Fin v
def Satisfies {v m : ℕ} (F : Formula v m) (a : Fin v → Bool) :=
  ∀ c, ∃! t, a (F c t)=true
abbrev Board (v m : ℕ) := (Fin v × Fin 2) ⊕ (Fin m × Fin 3)
def vr {v m : ℕ} (x : Fin v) (t : Fin 2) : Board v m := .inl (x,t)
def cr {v m : ℕ} (c : Fin m) (t : Fin 3) : Board v m := .inr (c,t)

def clauseEdge (r s : Fin 3) := decide ((r,s)≠(1,2) ∧ (r,s)≠(2,0))
def adjacent {v m : ℕ} : Board v m → Board v m → Bool
  | .inl (x,_),.inl (y,_) => decide (x=y)
  | .inr (c,r),.inr (d,s) => decide (c=d) && clauseEdge r s
  | _,_ => false

def Valid {v m : ℕ} (F : Formula v m) (π : Equiv.Perm (Board v m)) :=
  (∀ u, adjacent u (π u)=true) ∧ ∀ c t,
    (π (vr (F c t) 0)=vr (F c t) 0 ↔ π (cr c 0)=cr c t)

def varMap (b : Bool) (r : Fin 2) : Fin 2 := if b then r else ![1,0] r
def clauseMap (hit r : Fin 3) : Fin 3 := ![![0,1,2],![1,0,2],![2,0,1]] hit r
def hit (a : Fin 3 → Bool) : Fin 3 := if a 0 then 0 else if a 1 then 1 else 2

private theorem hit_spec : ∀ a : Fin 3 → Bool, (∃! t, a t=true) →
    ∀ t, hit a=t ↔ a t=true := by unfold ExistsUnique; decide
private theorem var_unique : ∀ f : Fin 2 → Fin 2, Function.Injective f →
    ∀ r, f r=varMap (decide (f 0=0)) r := by unfold Function.Injective; decide
private theorem clause_unique : ∀ f : Fin 3 → Fin 3, Function.Injective f →
    (∀ r, clauseEdge r (f r)=true) → ∀ r, f r=clauseMap (f 0) r := by unfold Function.Injective; decide

private def move {v m : ℕ} (F : Formula v m) (a : Fin v → Bool) : Board v m → Board v m
  | .inl (x,r) => vr x (varMap (a x) r)
  | .inr (c,r) => cr c (clauseMap (hit (a ∘ F c)) r)

private theorem move_inj {v m : ℕ} (F : Formula v m) (a : Fin v → Bool) : Function.Injective (move F a) := by
  have vi : ∀ b, Function.Injective (varMap b) := by unfold Function.Injective; decide
  have ci : ∀ t, Function.Injective (clauseMap t) := by unfold Function.Injective; decide
  rintro (⟨x,r⟩|⟨c,r⟩) (⟨y,s⟩|⟨d,s⟩) h <;> simp only [move,vr,cr,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h ⊢
  · obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,vi _ h⟩
  · contradiction
  · contradiction
  · obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,ci _ h⟩

noncomputable def assemble {v m : ℕ} (F : Formula v m) (a : Fin v → Bool) : Equiv.Perm (Board v m) :=
  Equiv.ofBijective (move F a) ⟨move_inj F a,Finite.surjective_of_injective (move_inj F a)⟩

def read {v m : ℕ} (π : Equiv.Perm (Board v m)) (x : Fin v) := decide (π (vr x 0)=vr x 0)

private theorem var_zero : ∀ b, varMap b 0=0 ↔ b=true := by decide
private theorem clause_zero : ∀ t, clauseMap t 0=t := by decide

theorem read_assemble {v m : ℕ} (F : Formula v m) (a : Fin v → Bool) : read (assemble F a)=a := by
  funext x
  apply Bool.eq_iff_iff.mpr
  change decide (vr (m:=m) x (varMap (a x) 0)=vr x 0)=true ↔ _
  simp [vr,var_zero]

private theorem valid_assemble {v m : ℕ} {F : Formula v m} {a : Fin v → Bool} (sat : Satisfies F a) :
    Valid F (assemble F a) := by
  constructor
  · rintro (⟨x,r⟩|⟨c,r⟩)
    · change decide (x=x)=true; simp
    · change (decide (c=c) && clauseEdge r (clauseMap _ r))=true
      simp [show ∀ t r, clauseEdge r (clauseMap t r)=true by decide]
  · intro c t
    change (vr (m:=m) _ (varMap _ 0)=vr _ 0 ↔ cr (v:=v) c (clauseMap _ 0)=cr c t)
    simpa [vr,cr,var_zero,clause_zero] using (hit_spec (a ∘ F c) (sat c) t).symm

private theorem decode {v m : ℕ} {F : Formula v m} {π : Equiv.Perm (Board v m)} (valid : Valid F π) :
    Satisfies F (read π) ∧ assemble F (read π)=π := by
  have varPart (x : Fin v) (r : Fin 2) : ∃ s, π (vr x r)=vr x s := by
    have h := valid.1 (vr x r)
    cases he : π (vr x r) with
    | inl u => obtain ⟨y,s⟩ := u; rw [he] at h; simp [vr,adjacent] at h; exact ⟨s,by rw [h]; rfl⟩
    | inr u => rw [he] at h; simp [vr,adjacent] at h
  have clausePart (c : Fin m) (r : Fin 3) : ∃ s, π (cr c r)=cr c s ∧ clauseEdge r s=true := by
    have h := valid.1 (cr c r)
    cases he : π (cr c r) with
    | inl u => rw [he] at h; simp [cr,adjacent] at h
    | inr u =>
      obtain ⟨d,s⟩ := u
      rw [he] at h; simp [cr,adjacent] at h
      exact ⟨s,by rw [h.1]; rfl,h.2⟩
  choose V hv using varPart
  choose C hc using clausePart
  have vb (x : Fin v) : read π x=decide (V x 0=0) := by
    unfold read; rw [hv]; simp [vr]
  have pick (c : Fin m) (t : Fin 3) : read π (F c t)=true ↔ C c 0=t := by
    change decide (_=_)=true ↔ _
    rw [decide_eq_true_eq,valid.2 c t,(hc c 0).1]
    simp [cr]
  have sat : Satisfies F (read π) := fun c => ⟨C c 0,(pick c _).mpr rfl,fun t ht => ((pick c t).mp ht).symm⟩
  refine ⟨sat,Equiv.ext ?_⟩
  rintro (⟨x,r⟩|⟨c,r⟩)
  · change vr _ (varMap _ r)=π (vr x r)
    rw [hv,vb]
    apply congrArg (vr x)
    apply (var_unique _ _ r).symm
    intro r s eq
    have h := π.injective ((hv x r).trans ((congrArg (vr x) eq).trans (hv x s).symm))
    simpa [vr] using h
  · change cr _ (clauseMap _ r)=π (cr c r)
    have sel := (hit_spec (read π ∘ F c) (sat c) (C c 0)).mpr ((pick c _).mpr rfl)
    rw [(hc c r).1,sel]
    apply congrArg (cr c)
    apply (clause_unique _ _ (fun r => (hc c r).2) r).symm
    intro r s eq
    have h := π.injective ((hc c r).1.trans ((congrArg (cr c) eq).trans (hc c s).1.symm))
    simpa [cr] using h

noncomputable def blockEquiv {v m : ℕ} (F : Formula v m) :
    {a // Satisfies F a} ≃ {π // Valid F π} where
  toFun a := ⟨assemble F a.val,valid_assemble a.property⟩
  invFun π := ⟨read π.val,(decode π.property).1⟩
  left_inv a := Subtype.ext (read_assemble F a.val)
  right_inv π := Subtype.ext (decode π.property).2

end D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks
