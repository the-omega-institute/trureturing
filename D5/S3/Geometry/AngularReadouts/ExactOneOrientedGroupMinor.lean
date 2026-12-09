/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedGroupMinor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedGroupMinor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabel each surviving group fiber by the port list with its unique occupied index skipped. Inactive untouched fibers carry the identity matrix, including the empty fiber. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedFullSelectorSum

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupMinor
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedPortBlock ExactOneOrientedCrossingSum ExactOnePrescribedMinor
open ExactOneOrientedGroupProduct ExactOneOrientedFullSelectorSum ExactOneOrientedSelectorBalance
set_option autoImplicit false
variable {q : ℕ} {R : Type*} [CommSemiring R]

def Sole (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q)) (g : Group q) (k : Slot (q*q)) : Prop :=
  k∈S ∧ groupOf (f k)=g ∧ ∀ t∈S, groupOf (f t)=g → t=k

private def skipEquiv {n : ℕ} (b : Fin n) : Fin (n-1) ≃ {j : Fin n // j≠b} := by
  cases n with
  | zero => exact Fin.elim0 b
  | succ n => exact finSuccAboveEquiv b

private theorem skip_val {n : ℕ} (b : Fin n) (i) : (skipEquiv b i).val=skipPort b i := by
  cases n with
  | zero => exact Fin.elim0 b
  | succ n => rfl

private noncomputable def punctured (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q))
    (s k : Slot (q*q)) (cut : Sole S f (group (triples q) s) k)
    (b : Fin (ports s).length) (at_b : port s b=f k) :
    Fin ((ports s).length-1) ≃ Fiber (fun a : Free (fun t : S => f t.val) => groupOf a.val) (group (triples q) s) := by
  have injective : Function.Injective (port s) := List.nodup_iff_injective_get.mp (ring_nodup ..)
  have belongs (j) : groupOf (port s j)=group (triples q) s := (mem_ring ..).mp (List.get_mem ..)
  let e (j : {i : Fin (ports s).length // i≠b}) :
      Fiber (fun a : Free (fun t : S => f t.val) => groupOf a.val) (group (triples q) s) :=
    ⟨⟨port s j.val,by
      intro t eq
      have same := cut.2.2 t.val t.property ((congrArg groupOf eq).trans (belongs j.val))
      exact j.property (injective (eq.symm.trans ((congrArg f same).trans at_b.symm)))⟩,belongs j.val⟩
  apply (skipEquiv b).trans
  apply Equiv.ofBijective e
  constructor
  · intro i j eq
    exact Subtype.ext (injective (congrArg (fun x : Fiber (fun a : Free (fun t : S => f t.val) => groupOf a.val) _ =>
      x.val.val) eq))
  · intro a
    obtain ⟨j,h⟩ := List.mem_iff_get.mp ((mem_ring ..).mpr a.property)
    have other : j≠b := by
      rintro rfl
      exact a.val.property ⟨k,cut.1⟩ (at_b.symm.trans h)
    exact ⟨⟨j,other⟩,Subtype.ext (Subtype.ext h)⟩

theorem sole_pair_mass (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q)))
    (s r c : Slot (q*q)) (enable : s.2=1 ∨ s.2=2)
    (hr : Sole S parent (group (triples q) s) r) (hc : Sole S target (group (triples q) s) c)
    (entrance : (target c).2≠(target c).1.2) : groupMass X S (group (triples q) s)=1 := by
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp ((mem_ring ..).mpr hr.2.1)
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp ((mem_ring ..).mpr hc.2.1)
  change port s b=parent r at hb
  change port s a=target c at ha
  have before : a≤pivot s := (lt_of_not_ge (fun h => entrance (ha ▸ ((exit_iff s a).mpr h)))).le
  have after : pivot s≤b := (exit_iff s b).mp (by rw [hb]; rfl)
  calc
    _ = ((square X s).submatrix (skipPort b) (skipPort a)).permanent := by
      apply block_relabel (fun v : Rows S => groupOf v.val) (fun v : Cols S => groupOf v.val)
        (fun u v => internalBlock X u.val v.val) _ (punctured S parent s r hr b hb) (punctured S target s c hc a ha)
      intro i j
      change weights X (number (.inr (port s (skipPort b i)))) (number (.inr (port s (skipPort a j)))) =
        internalBlock X (port s (skipEquiv b i).val) (port s (skipEquiv a j).val)
      simp [skip_val,weights,internalBlock]
    _ = 1 := by rw [one_pair X s enable,ite_eq_left ⟨before,after⟩]

private def untouchedFiber (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q))
    (g : Group q) (clear : ∀ t∈S, groupOf (f t)≠g) :
    Fiber (fun a : Anchor (q*q) => groupOf a) g ≃ Fiber (fun a : Free (fun t : S => f t.val) => groupOf a.val) g where
  toFun a := ⟨⟨a.val,fun t eq => clear t.val t.property ((congrArg groupOf eq).trans a.property)⟩,a.property⟩
  invFun a := ⟨a.val.val,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem inactive_mass (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) (g : Group q)
    (hr : ∀ k∈S, groupOf (parent k)≠g) (hc : ∀ k∈S, groupOf (target k)≠g)
    (off : ∀ a : Anchor (q*q), groupOf a=g → active a=false) : groupMass X S g=1 := by
  let T := Fiber (fun a : Anchor (q*q) => groupOf a) g
  rw [← Matrix.permanent_one (n:=T) (R:=R)]
  apply block_relabel (fun v : Rows S => groupOf v.val) (fun v : Cols S => groupOf v.val)
    (fun u v => internalBlock X u.val v.val) _ (untouchedFiber S parent g hr) (untouchedFiber S target g hc)
  intro a b
  change (1 : Matrix T T R) a b=entry X (.inr a.val) (.inr b.val)
  by_cases eq : a=b
  · subst b
    simp [entry,off a.val a.property]
  · have ne : a.val≠b.val := fun h => eq (Subtype.ext h)
    simp [eq,entry,ne,off a.val a.property]

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupMinor
