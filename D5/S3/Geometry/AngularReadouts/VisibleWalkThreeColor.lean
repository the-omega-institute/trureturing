/- GID: D5/S3/Geometry/AngularReadouts/VisibleWalkThreeColor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleWalkThreeColor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One exact count of visible histories of a covered reciprocal walk recovers its rooted proper three-colorings with a known factor per nonroot vertex. -/
import D5.S3.Geometry.AngularReadouts.VisibleGateResidue

namespace D5.S3.Geometry.AngularReadouts.VisibleWalkThreeColor
open VisibleGateResidue RawGateColorCount DiagonalSlotTransfer DiagonalSlotWiring
set_option autoImplicit false
variable {m r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

abbrev Ternary (hm : 0<m) (word : Fin m → V) := {a : V → Fin 3 // a (visit hm word 0)=1 ∧
  ∀ i : Fin m, a (visit hm word i.val)≠a (visit hm word (i.val+1))}

private def high (x : Color) : Fin 3 := ⟨x.val/3,by omega⟩
private def pack (a b : Fin 3) : Color := ⟨3*b.val+a.val,by omega⟩

omit [Fintype V] in
def lifts (hm : 0<m) (word : Fin m → V) (rev : Reciprocal hm word) :
    Rooted hm word ≃ Ternary hm word × ({v : V // v≠visit hm word 0} → Fin 3) := by
  let root := visit hm word 0
  let atHigh (h : {v : V // v≠root} → Fin 3) (v : V) := if e : v=root then 0 else h ⟨v,e⟩
  have digit : ∀ a b : Fin 3, residue3 (pack a b)=a ∧ high (pack a b)=b := by decide
  have inv : ∀ x : Color, pack (residue3 x) (high x)=x := by decide
  refine {
    toFun := fun c => (⟨residue3 ∘ c.val,?_,(reciprocal_good hm word rev c.val).mp c.property.2⟩,
      fun v => high (c.val v.val))
    invFun := fun (a,h) => ⟨fun v => pack (a.val v) (atHigh h v),?_,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change residue3 (c.val (visit hm word 0))=1
    rw [c.property.1]; rfl
  · change pack (a.val (visit hm word 0)) _=1
    rw [a.property.1]; simp [atHigh,root,pack]
  · apply (reciprocal_good hm word rev _).mpr
    simpa only [(digit ..).1] using a.property.2
  · intro c
    apply Subtype.ext
    funext v
    change pack (residue3 (c.val v)) (atHigh (fun j => high (c.val j.val)) v)=c.val v
    by_cases e : v=root
    · subst v
      have s : c.val root=1 := c.property.1
      simp [s,atHigh]; rfl
    · simpa only [atHigh,dite_eq_right e] using inv (c.val v)
  · rintro ⟨a,h⟩
    apply Prod.ext
    · exact Subtype.ext (funext (fun v => (digit ..).1))
    · funext v
      exact (digit ..).2.trans (by simp [atHigh,root,v.property])

theorem fiber (hm : 0<m) (word : Fin m → V) (rev : Reciprocal hm word) :
    Nat.card (Rooted hm word) = Nat.card (Ternary hm word)*3^(Fintype.card V-1) := by
  classical
  rw [Nat.card_congr (lifts hm word rev),Nat.card_prod,Nat.card_fun]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

theorem recover (hm : 0<m) (word : Fin m → V) (rev : Reciprocal hm word)
    (anchor : V → Fin (r*m+1)) (rep : ∀ v, timeline hm word r (anchor v)=v)
    (large : Nat.card (Rooted hm word)<8^r) :
    decode (3*(r*m)) r (visible (r*m) (ties (timeline hm word r) anchor)) /
      3^(Fintype.card V-1) = Nat.card (Ternary hm word) := by
  have h := VisibleGateResidue.residue hm word anchor rep
  rw [show (343:ℕ)^(r*m)=7^(3*(r*m)) by rw [pow_mul (7:ℕ) 3 (r*m)]; rfl] at h
  rw [decode_eq h large,fiber hm word rev,Nat.mul_div_cancel _ (by positivity)]

end D5.S3.Geometry.AngularReadouts.VisibleWalkThreeColor
