/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralResidualMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralResidualMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: After removing specified ports, the internal matching sum factors by clause even for rectangular remaining blocks. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralSourceMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching
open Finset
open ThreeLiteralSourceMatrix
open scoped Classical
set_option autoImplicit false
variable {C R B : Type*} [Fintype C] [Fintype R] [Fintype B]
abbrev Fiber {A : Type*} (f : A → B) (b : B) := {a : A // f a = b}

/-- A tag-preserving global bijection is exactly a family of bijections on the fibers. -/
def fiberIso (f : C → B) (g : R → B) :
    (∀ b, Fiber f b ≃ Fiber g b) ≃ {e : C ≃ R // ∀ c, g (e c) = f c} where
  toFun es := ⟨Equiv.ofFiberEquiv es,Equiv.ofFiberEquiv_map es⟩
  invFun e b := e.val.subtypeEquiv (fun a => by rw [e.property a])
  left_inv es := by
    funext b
    ext a
    obtain ⟨a,rfl⟩ := a
    rfl
  right_inv e := by apply Subtype.ext; ext; rfl

/-- The empty sum over bijections makes rectangular blocks of unequal size contribute zero. -/
noncomputable def matching [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) := ∑ e : C ≃ R, ∏ c, A (e c) c

theorem sum_factor {W : Type*} [CommSemiring W] [DecidableEq B] [DecidableEq R] [DecidableEq C] (f : C → B) (g : R → B) (A : R → C → W)
    (off : ∀ r c, g r ≠ f c → A r c = 0) :
    (∑ e : C ≃ R, ∏ c, A (e c) c) =
      ∏ b : B, ∑ e : Fiber f b ≃ Fiber g b, ∏ c : Fiber f b, A (e c).val c.val := by
  classical
  let ok (e : C ≃ R) := ∀ c, g (e c) = f c
  let w (e : C ≃ R) := ∏ c, A (e c) c
  have restrict (e : C ≃ R) : w e = if ok e then w e else 0 := by
    by_cases h : ok e
    · simp [h]
    · obtain ⟨c,hc⟩ := not_forall.mp h
      simp only [ite_eq_right h]
      exact prod_eq_zero (mem_univ c) (off _ _ hc)
  calc
    (∑ e : C ≃ R, ∏ c, A (e c) c) = ∑ e : C ≃ R, if ok e then w e else 0 := sum_congr rfl fun e _ => restrict e
    _ = ∑ e : {e : C ≃ R // ok e}, w e.val := by
      rw [← sum_filter, sum_subtype (p := ok) (F := inferInstance) _ (fun _ => by simp)]
    _ = ∑ es : ∀ b, Fiber f b ≃ Fiber g b, w (Equiv.ofFiberEquiv es) :=
      ((fiberIso f g).sum_comp (fun e => w e.val)).symm
    _ = ∏ b : B, ∑ e : Fiber f b ≃ Fiber g b, ∏ c : Fiber f b, A (e c).val c.val := by
      rw [Fintype.prod_sum (fun b (e : Fiber f b ≃ Fiber g b) => ∏ c : Fiber f b, A (e c).val c.val)]
      apply sum_congr rfl
      intro es _
      unfold w
      rw [← (Equiv.sigmaFiberEquiv f).prod_comp, Fintype.prod_sigma]
      apply prod_congr rfl
      intro b _
      apply prod_congr rfl
      rintro ⟨c,rfl⟩ _
      rfl

theorem factor [DecidableEq B] [DecidableEq R] [DecidableEq C] (f : C → B) (g : R → B) (A : R → C → ℤ)
    (off : ∀ r c, g r ≠ f c → A r c = 0) :
    matching A = ∏ b : B, matching (fun (r : Fiber g b) (c : Fiber f b) => A r.val c.val) :=
  sum_factor f g A off

theorem matching_card_ne [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (h : Fintype.card C ≠ Fintype.card R) : matching A = 0 := by
  let : IsEmpty (C ≃ R) := ⟨fun e => h (Fintype.card_congr e)⟩
  simp [matching]

/-- Delete a set of columns whose unit entries prescribe a bijection to the occupied rows. -/
theorem peel [DecidableEq C] [DecidableEq R] (s : Set C) (t : Set R) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)]
    (u : s ≃ t) (A : R → C → ℤ)
    (cols : ∀ c : s, ∀ r, A r c.val = if r = (u c).val then 1 else 0) :
    matching A = matching (fun (r : (tᶜ : Set R)) (c : (sᶜ : Set C)) => A r.val c.val) := by
  classical
  let agrees (p : C ≃ R) := ∀ c : s, p c.val = (u c).val
  let w (p : C ≃ R) := ∏ c, A (p c) c
  have restrict (p : C ≃ R) : w p = if agrees p then w p else 0 := by
    by_cases hp : agrees p
    · simp [hp]
    · obtain ⟨c,hc⟩ := not_forall.mp hp
      rw [ite_eq_right hp]
      apply prod_eq_zero (mem_univ c.val)
      rw [cols,ite_eq_right hc]
  calc
    matching A = ∑ p : C ≃ R, if agrees p then w p else 0 := sum_congr rfl fun p _ => restrict p
    _ = ∑ p : {p : C ≃ R // agrees p}, w p.val := by
      rw [← sum_filter, sum_subtype (p := agrees) (F := inferInstance) _ (fun _ => by simp)]
    _ = _ := by
      unfold matching
      rw [← (Equiv.Set.compl u).sum_comp]
      apply sum_congr rfl
      intro p _
      unfold w
      rw [← (Equiv.Set.sumCompl s).prod_comp,Fintype.prod_sum_type]
      have fixed : (∏ c : s, A (p.val c.val) c.val) = 1 :=
        prod_eq_one fun c _ => (cols c _).trans (ite_eq_left (p.property c))
      change (∏ c : s, A (p.val c.val) c.val) * _ = _
      rw [fixed,one_mul]
      rfl

variable {n m : ℕ}

/-- Variable vertices have no internal edges. Each clause keeps its own block. -/
def owner : Vertex n m → Option (Fin m)
  | .inl _ => none
  | .inr (c,_) => some c

/-- Arbitrary and independently chosen sets of rows and columns survive deletion. -/
theorem residual_factor (rows cols : Finset (Vertex n m)) :
    matching (fun (r : rows) (c : cols) => internal r.val c.val) =
      ∏ b : Option (Fin m), matching
        (fun (r : Fiber (fun i : rows => owner i.val) b)
             (c : Fiber (fun j : cols => owner j.val) b) => internal r.val.val c.val.val) := by
  apply factor (fun j : cols => owner j.val) (fun i : rows => owner i.val)
  rintro ⟨r,_⟩ ⟨c,_⟩ h
  cases r with
  | inl _ => cases c <;> rfl
  | inr i =>
    cases c with
    | inl _ => rfl
    | inr j =>
      change (if i.1 = j.1 then _ else 0) = 0
      exact ite_eq_right (fun eq => h (congrArg some eq))

abbrev Used (L : ThreeLiteralWireContraction.Layout n m) (x : ThreeLiteralWireContraction.Edges L) :=
  {e : Wire L // x e.1 e.2 = true}

def fromRow (L : ThreeLiteralWireContraction.Layout n m) (x : ThreeLiteralWireContraction.Edges L)
    (e : Used L x) := src L e.val
def toCol (L : ThreeLiteralWireContraction.Layout n m) (x : ThreeLiteralWireContraction.Edges L)
    (e : Used L x) := dst L e.val

/-- For a collision-free selection the forced edges disappear with weight one.
Only internal entries on the unused rows and columns remain. -/
theorem selected_peel (L : ThreeLiteralWireContraction.Layout n m) (x : ThreeLiteralWireContraction.Edges L)
    (hr : Function.Injective (fromRow L x)) (hc : Function.Injective (toCol L x)) :
    (selected L x).permanent = matching
      (fun (r : ((Set.range (fromRow L x))ᶜ : Set _)) (c : ((Set.range (toCol L x))ᶜ : Set _)) =>
        internal r.val c.val) := by
  classical
  let s := Set.range (toCol L x)
  let t := Set.range (fromRow L x)
  let u : s ≃ t := (Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective _ hr)
  have forced (c : s) (i : Vertex n m) : selected L x i c.val =
      if i = (u c).val then 1 else 0 := by
    obtain ⟨j,⟨e,rfl⟩⟩ := c
    let a : At L (toCol L x e) := ⟨e.val,rfl⟩
    have singleton : byDestination L x (toCol L x e) = {a} := by
      ext f
      change f ∈ univ.filter _ ↔ _
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hf
        let g : Used L x := ⟨f.val,hf⟩
        have same : g = e := hc f.property
        exact Subtype.ext (congrArg (fun j : Used L x => j.val) same)
      · rintro rfl
        exact e.property
    have eq : (u ((Equiv.ofInjective _ hc) e)).val = fromRow L x e := by
      change fromRow L x ((Equiv.ofInjective _ hc).symm ((Equiv.ofInjective _ hc) e)) = _
      rw [Equiv.symm_apply_apply]
    change column L i _ (byDestination L x _) = if i = (u ((Equiv.ofInjective _ hc) e)).val then 1 else 0
    rw [singleton,column_singleton,eq]
    change (if src L e.val = i then (1 : ℤ) else 0) = if i = src L e.val then 1 else 0
    by_cases hi : src L e.val = i
    · simp [hi]
    · rw [ite_eq_right hi,ite_eq_right (Ne.symm hi)]
  have empty (c : (sᶜ : Set _)) : byDestination L x c.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    change f ∈ univ.filter _ at hf
    exact c.property ⟨⟨f.val,(mem_filter.mp hf).2⟩,f.property⟩
  calc
    _ = matching (fun i j => selected L x i j) := rfl
    _ = _ := (peel s t u (fun i j => selected L x i j) forced).trans (by
      apply congrArg matching
      funext r c
      change column L r.val c.val (byDestination L x c.val) = _
      simp [empty c,column])

end D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching
