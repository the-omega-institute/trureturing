/- GID: D5/S3/Geometry/AngularReadouts/ExactOneFourCellBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneFourCellBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-by-four clause has three perfect matchings. Each literal has two disjoint cells recording its truth. Block-diagonal permutations are uniquely determined by variable bits and clause choices. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks

namespace D5.S3.Geometry.AngularReadouts.ExactOneFourCellBlocks
open ExactOneRookBlocks (Formula Satisfies varMap)
set_option autoImplicit false

abbrev Board (v m : ℕ) := (Fin v × Fin 2) ⊕ (Fin m × Fin 4)
abbrev Choices (v m : ℕ) := (Fin v → Bool) × (Fin m → Fin 3)

def permRow (h : Fin 3) : Fin 4 → Fin 4 := ![![0,1,2,3],![3,0,2,1],![2,0,1,3]] h
def allowed (r s : Fin 4) : Bool := decide (∃ h, permRow h r=s)
def socket (outgoing : Bool) (t : Fin 3) : Fin 4 × Fin 4 :=
  if outgoing then ![(1,1),(3,1),(2,1)] t else ![(0,0),(0,3),(0,2)] t

theorem socket_read : ∀ b t h, permRow h (socket b t).1=(socket b t).2 ↔ h=t := by decide
theorem socket_unique : ∀ b t d u, socket b t=socket d u → b=d ∧ t=u := by decide

def adjacent {v m : ℕ} : Board v m → Board v m → Bool
  | .inl (x,_),.inl (y,_) => decide (x=y)
  | .inr (c,r),.inr (d,s) => decide (c=d) && allowed r s
  | _,_ => false

private def readHit (r : Fin 4) : Fin 3 := ![0,0,2,1] r

private theorem read_hit : ∀ h, readHit (permRow h 0)=h := by decide
set_option maxRecDepth 8192 in
private theorem recover_hit : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ r, allowed r (f r)=true) → ∀ r, permRow (readHit (f 0)) r=f r := by
  unfold Function.Injective
  decide

private noncomputable def permOf {n : ℕ} (f : Fin n → Fin n) (inj : Function.Injective f) :=
  Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

noncomputable def assemble {v m : ℕ} (z : Choices v m) : Equiv.Perm (Board v m) :=
  Equiv.sumCongr
    (Equiv.prodCongrRight fun x => permOf (varMap (z.1 x))
      ((by unfold Function.Injective; decide : ∀ b, Function.Injective (varMap b)) _))
    (Equiv.prodCongrRight fun c => permOf (permRow (z.2 c))
      ((by unfold Function.Injective; decide : ∀ h, Function.Injective (permRow h)) _))

theorem legal {v m : ℕ} (z : Choices v m) : ∀ u, adjacent u (assemble z u)=true := by
  rintro (⟨x,r⟩|⟨c,r⟩)
  · change decide (x=x)=true; simp
  · change (decide (c=c) && allowed r (permRow (z.2 c) r))=true
    simp [allowed,show ∃ h, permRow h r=permRow (z.2 c) r from ⟨_,rfl⟩]

theorem assemble_inj {v m : ℕ} : Function.Injective (assemble (v:=v) (m:=m)) := by
  intro z w eq
  apply Prod.ext
  · funext x
    have e := Equiv.congr_fun eq (Sum.inl (x,0))
    change Sum.inl (β:=Fin m × Fin 4) (x,varMap (z.1 x) 0)=Sum.inl (x,varMap (w.1 x) 0) at e
    exact (by decide : ∀ b d, varMap b 0=varMap d 0 → b=d) _ _ (congrArg Prod.snd (Sum.inl.inj e))
  · funext c
    have e := Equiv.congr_fun eq (Sum.inr (c,0))
    change Sum.inr (α:=Fin v × Fin 2) (c,permRow (z.2 c) 0)=Sum.inr (c,permRow (w.2 c) 0) at e
    simpa only [read_hit] using congrArg readHit (congrArg Prod.snd (Sum.inr.inj e))

theorem classify {v m : ℕ} (π : Equiv.Perm (Board v m)) (ok : ∀ u, adjacent u (π u)=true) :
    ∃ z : Choices v m, assemble z=π := by
  have V (x : Fin v) (r : Fin 2) : ∃ s, π (.inl (x,r))=.inl (x,s) := by
    have h := ok (.inl (x,r))
    cases e : π (.inl (x,r)) with
    | inl p => obtain ⟨y,s⟩ := p; rw [e] at h; simp [adjacent] at h; exact ⟨s,by rw [h]⟩
    | inr p => simp [e,adjacent] at h
  have C (c : Fin m) (r : Fin 4) : ∃ s, π (.inr (c,r))=.inr (c,s) ∧ allowed r s=true := by
    have h := ok (.inr (c,r))
    cases e : π (.inr (c,r)) with
    | inl p => simp [e,adjacent] at h
    | inr p =>
      obtain ⟨d,s⟩ := p; rw [e] at h; simp [adjacent] at h
      exact ⟨s,by rw [h.1],h.2⟩
  choose vrow hv using V
  choose crow hc using C
  refine ⟨(fun x => decide (vrow x 0=0),fun c => readHit (crow c 0)),Equiv.ext ?_⟩
  rintro (⟨x,r⟩|⟨c,r⟩)
  · change Sum.inl (x,varMap _ r)=π (.inl (x,r))
    rw [hv]
    congr 2
    have vi : Function.Injective (vrow x) := by
      intro a b h
      have same := π.injective ((hv x a).trans ((congrArg (fun s => Sum.inl (β:=Fin m × Fin 4) (x,s)) h).trans (hv x b).symm))
      exact congrArg Prod.snd (Sum.inl.inj same)
    exact (by unfold Function.Injective; decide :
      ∀ f : Fin 2 → Fin 2, Function.Injective f → ∀ r, varMap (decide (f 0=0)) r=f r) _ vi r
  · change Sum.inr (c,permRow _ r)=π (.inr (c,r))
    rw [(hc c r).1]
    congr 2
    apply recover_hit _ _ (fun t => (hc c t).2)
    intro a b h
    have same := π.injective ((hc c a).1.trans ((congrArg (fun s => Sum.inr (α:=Fin v × Fin 2) (c,s)) h).trans (hc c b).1.symm))
    exact congrArg Prod.snd (Sum.inr.inj same)

def Consistent {v m : ℕ} (F : Formula v m) (z : Choices v m) :=
  ∀ c t, z.1 (F c t)=true ↔ z.2 c=t

noncomputable def satisfyingChoices {v m : ℕ} (F : Formula v m) :
    {a // Satisfies F a} ≃ {z // Consistent F z} where
  toFun a := ⟨(a.val,fun c => (a.property c).choose),fun c t =>
    ⟨fun h => ((a.property c).choose_spec.2 t h).symm,fun eq => eq ▸ (a.property c).choose_spec.1⟩⟩
  invFun z := ⟨z.val.1,fun c => ⟨z.val.2 c,(z.property c _).mpr rfl,fun t ht => ((z.property c t).mp ht).symm⟩⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext c
    exact ((z.property c _).mp (Exists.choose_spec (p:=fun t => z.val.1 (F c t)=true ∧
      ∀ s, z.val.1 (F c s)=true → s=t) _).1).symm

end D5.S3.Geometry.AngularReadouts.ExactOneFourCellBlocks
