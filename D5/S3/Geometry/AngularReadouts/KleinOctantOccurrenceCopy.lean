/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantOccurrenceCopy
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantOccurrenceCopy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive exact-one link with unique Boolean extension can be attached independently at each literal occurrence. The expanded assignments correspond bijectively to the original assignments. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy
open ExactOneRookBlocks
set_option autoImplicit false
structure Link (k h : ℕ) where
  rows : Formula (k+1) h
  tip : Fin (k+1)
  bits : Bool → Fin (k+1) → Bool
  ends : ∀ b, bits b 0=b ∧ bits b tip=b
  exactBits : ∀ a, Satisfies rows a ↔ a=bits (a 0)

variable {k h v m : ℕ} (F : Formula v m) (L : Link k h)
abbrev Occ (m : ℕ) := Fin m × Fin 3

def index {l m k : ℕ} : Fin l ⊕ (Occ m × Fin k) ≃ Fin (l+(m*3)*k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv

def port (o : Occ m) : Fin (k+1) → Fin (v+(m*3)*k) :=
  Fin.cases (index (.inl (F o.1 o.2))) (fun i => index (.inr (o,i)))

def formula : Formula (v+(m*3)*k) (m+(m*3)*h) := fun c =>
  Sum.elim (fun i t => port F (i,t) L.tip) (fun z t => port F z.1 (L.rows z.2 t)) (index.symm c)

def pack {A : Type*} (a : Fin v → A) (localBits : Occ m → Fin (k+1) → A) : Fin (v+(m*3)*k) → A :=
  fun x => Sum.elim a (fun z => localBits z.1 z.2.succ) (index.symm x)

theorem at_port {A : Type*} (a : Fin v → A) (w : Occ m → Fin (k+1) → A) (agree : ∀ o, w o 0=a (F o.1 o.2))
    (o : Occ m) (s : Fin (k+1)) : pack a w (port F o s)=w o s := by
  refine Fin.cases ?_ (fun i => ?_) s
  · simpa [pack,port] using (agree o).symm
  · simp [pack,port]

def fill (a : Fin v → Bool) := pack a (fun o => L.bits (a (F o.1 o.2)))
def root (z : Fin (v+(m*3)*k) → Bool) (x : Fin v) := z (index (.inl x))

private theorem fill_port (a : Fin v → Bool) (o : Occ m) (s : Fin (k+1)) :
    fill F L a (port F o s)=L.bits (a (F o.1 o.2)) s :=
  at_port F a _ (fun o => (L.ends (a (F o.1 o.2))).1) o s

theorem fill_ok (a : Fin v → Bool) (ok : Satisfies F a) : Satisfies (formula F L) (fill F L a) := by
  intro c
  obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective c
  · simpa only [formula,Equiv.symm_apply_apply,Sum.elim_inl,fill_port,
      (L.ends _).2] using ok i
  · have valid := (L.exactBits (L.bits (a (F o.1 o.2)))).mpr (by rw [(L.ends _).1])
    simpa only [formula,Equiv.symm_apply_apply,Sum.elim_inr,fill_port] using valid j

theorem read_ok {z : Fin (v+(m*3)*k) → Bool} (ok : Satisfies (formula F L) z) :
    Satisfies F (root z) ∧ fill F L (root z)=z := by
  have eq (o : Occ m) : z ∘ port F o=L.bits (root z (F o.1 o.2)) := by
    apply (L.exactBits _).mp
    intro j
    simpa [formula,Function.comp_apply] using ok (index (.inr (o,j)))
  have atSlot (o : Occ m) (j : Fin (k+1)) := congrFun (eq o) j
  constructor
  · intro c
    have h := ok (index (.inl c))
    simpa only [formula,Equiv.symm_apply_apply,Sum.elim_inl,← Function.comp_apply (f:=z),
      eq,(L.ends _).2] using h
  · funext x
    obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective x
    · simp [fill,pack,root]
    · simpa [fill,pack,port,Function.comp_apply] using (atSlot o j.succ).symm

def solutions : {a // Satisfies F a} ≃ {z // Satisfies (formula F L) z} where
  toFun a := ⟨fill F L a.val,fill_ok F L a.val a.property⟩
  invFun z := ⟨root z.val,(read_ok F L z.property).1⟩
  left_inv a := Subtype.ext (funext fun x => by simp [root,fill,pack])
  right_inv z := Subtype.ext (read_ok F L z.property).2

end D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy
