/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantEndpointLifts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantEndpointLifts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer endpoint arrays on the third and half grids that share all required zeros lift the same rational array at every signed root. Such certificates compose independently along a folded chain. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedAnchors

namespace D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval KleinOctantFoldedChain ColorSameLayerWire

abbrev Array107 (R : Type) := Fin 107 → R
def equations {R : Type} [Add R] [Zero R] (d : R) (a : Array107 R) :=
  (∀ c, a (rows c 0)+a (rows c 1)+a (rows c 2)=d) ∧ ∀ e∈marks, a (slack e)=0
def root {R : Type} [Sub R] (d : R) (a : Array107 R) := d-a (coord 0 2)
def supports (a : Array107 ℚ) (u : Array107 ℤ) := ∀ j, a j=0 → u j=0
def endpoint (d : ℤ) (a : Array107 ℚ) (u : Array107 ℤ) :=
  equations d u ∧ root d u=1 ∧ supports a u
def covered (a : Array107 ℚ) := ∃ l r, endpoint 3 a l ∧ endpoint 2 a r
def compatible (a : Array107 ℚ) (z : Array107 ℤ) := model (fun j => (a j,z j))

theorem interpolate {a : Array107 ℚ} (pos : ∀ j, 0≤a j) (eqs : equations 1 a)
    {l r : Array107 ℤ} (hl : endpoint 3 a l) (hr : endpoint 2 a r) (T : ℤ) :
    ∃ z, compatible a z ∧ root 1 z=T := by
  let L := 1-2*T
  let R := 3*T-1
  let z (i : Fin 107) := L*l i+R*r i
  refine ⟨z,⟨fun j => ⟨pos j,fun zero => by simp [z,hl.2.2 j zero,hr.2.2 j zero]⟩,?_,?_⟩,?_⟩
  · intro c
    apply Prod.ext (eqs.1 c)
    change z (rows c 0)+z (rows c 1)+z (rows c 2)=1
    dsimp [z,L,R]
    linear_combination (1-2*T)*(hl.1.1 c)+(3*T-1)*(hr.1.1 c)
  · intro e he
    apply Prod.ext (eqs.2 e he)
    change z (slack e)=0
    simp [z,hl.1.2 e he,hr.1.2 e he]
  · have t := hl.2.1
    have u := hr.2.1
    unfold root at *
    dsimp [z,L,R]
    linear_combination (1-2*T)*t+(3*T-1)*u

-- A rational array is counted once, even when many signed lifts realize it.
def projects {m : ℕ} (a : Fin (m+1) → Array107 ℚ) :=
  ∃ f : Chain m, fits f ∧ ∀ i j, (f i j).1=a i j

theorem glue_lifts {m : ℕ} (a : Fin (m+1) → Array107 ℚ) (T : ℤ)
    (liftAt : ∀ i, ∃ z, compatible (a i) z ∧ root 1 z=iter T i.val)
    (glue : ∀ i : Fin m, a i.castSucc (slack 47)+a i.succ (coord 0 2)=1)
    (last : 0<1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2)) :
    ∃ f : Chain m, fits f ∧ (∀ i j, (f i j).1=a i j) ∧ (mass (f 0)).2=T := by
  choose z hz ht using liftAt
  let f : Chain m := fun i j => (a i j,z i j)
  refine ⟨f,⟨hz,?_,⟨last.le,fun eq => (last.ne' eq).elim⟩⟩,fun _ _ => rfl,ht 0⟩
  intro i
  apply Prod.ext (glue i)
  have port := congrArg Prod.snd (ports (hz i.castSucc)).2.2.2
  change z i.castSucc (slack 47)=4*root 1 (z i.castSucc)-1 at port
  rw [ht] at port
  have next : 1-z i.succ (coord 0 2)=4*iter T i.val-1 := ht i.succ
  change z i.castSucc (slack 47)+z i.succ (coord 0 2)=1
  change z i.castSucc (slack 47)=4*iter T i.val-1 at port
  linear_combination port-next

theorem compose {m : ℕ} (a : Fin (m+1) → Array107 ℚ) (nonneg : ∀ i j, 0≤a i j)
    (eqs : ∀ i, equations 1 (a i)) (cover : ∀ i, covered (a i))
    (glue : ∀ i : Fin m, a i.castSucc (slack 47)+a i.succ (coord 0 2)=1)
    (last : 0<1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2)) :
    ∀ T : ℤ, ∃ f : Chain m, fits f ∧ (∀ i j, (f i j).1=a i j) ∧ (mass (f 0)).2=T := by
  intro T
  have liftAt (i : Fin (m+1)) : ∃ z, compatible (a i) z ∧ root 1 z=iter T i.val := by
    obtain ⟨l,r,hl,hr⟩ := cover i
    exact interpolate (nonneg i) (eqs i) hl hr _
  exact glue_lifts a T liftAt glue last


end D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts
