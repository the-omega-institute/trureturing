/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each reduced observation branch is a graph of disequalities with unary pins. Given one two-coloring, all colorings are obtained by independent component flips, and the full weighted sum factors into two terms per component. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityBranches

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityFactors
open KleinOctantPartialReadings KleinOctantParityBranches ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (p : Plan m)

def edge (x y : Fin v) := ∃ c j, p c=some j ∧ x=F c (j+1) ∧ y=F c (j+2)
def Coloring (a : Fin v → Bool) := ∀ x y, edge F p x y → a x≠a y

private def required (q : Option (Fin 3)) (j s : Fin 3) (val : Bool) : Prop :=
  match q with
  | none => val=decide (s=j)
  | some k => s=k → val=false

def pins (T : Trace F) (b : Branch p) (x : Fin v) (val : Bool) :=
  unary F T x val ∧ ∀ c s, F c s=x → required (p c) (atClause p b c) s val

private theorem decompose (q : Option (Fin 3)) (j : Fin 3) (a : Fin 3 → Bool) :
    row q j a ↔ (∀ s, required q j s (a s)) ∧ ∀ k, q=some k → a (k+1)≠a (k+2) := by
  cases q with
  | none => revert j a; unfold row required; decide +kernel
  | some k => revert k j a; unfold row required; decide +kernel

theorem graph_iff (T : Trace F) (b : Branch p) (a : Fin v → Bool) :
    residual F T p b a ↔ sources F T ∧ Coloring F p a ∧ ∀ x, pins F p T b x (a x) := by
  constructor
  · rintro ⟨⟨src,mask⟩,rows⟩
    refine ⟨src,?_,fun x => ⟨mask x,?_⟩⟩
    · rintro _ _ ⟨c,j,h,rfl,rfl⟩
      exact ((decompose ..).mp (rows c)).2 j h
    · rintro c s rfl
      exact ((decompose ..).mp (rows c)).1 s
  · rintro ⟨src,edges,ok⟩
    exact ⟨⟨src,fun x => (ok x).1⟩,fun c => (decompose ..).mpr
      ⟨fun s => (ok (F c s)).2 c s rfl,fun k h => edges _ _ ⟨c,k,h,rfl,rfl⟩⟩⟩

abbrev Component := Quotient (Relation.EqvGen.setoid (edge F p))
def component (x : Fin v) : Component F p := Quotient.mk _ x
abbrev Colors := {a : Fin v → Bool // Coloring F p a}

private theorem flip_equal (a b c d : Bool) : a≠b → c≠d → (a ^^ c)=(b ^^ d) := by
  revert a b c d; decide

def flips (base : Colors F p) : (Component F p → Bool) ≃ Colors F p where
  toFun b := ⟨fun x => base.val x ^^ b (component F p x),by
    intro x y h
    have eq : component F p x=component F p y := Quotient.sound (.rel x y h)
    change (base.val x ^^ b (component F p x)) ≠ (base.val y ^^ b (component F p y))
    rw [eq]
    have ne := base.property x y h
    cases b (component F p y) <;> simpa⟩
  invFun a := Quotient.lift (fun x => base.val x ^^ a.val x) (by
    intro x y eq
    induction eq with
    | rel x y h => exact flip_equal _ _ _ _ (base.property x y h) (a.property x y h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  left_inv b := by
    funext c
    induction c using Quotient.inductionOn with
    | _ x => change (base.val x ^^ (base.val x ^^ b (component F p x)))=_
             cases base.val x <;> simp [component]
  right_inv a := by
    apply Subtype.ext
    funext x
    change (base.val x ^^ (base.val x ^^ a.val x))=_
    cases base.val x <;> simp

noncomputable local instance componentType : Fintype (Component F p) := Fintype.ofFinite _
noncomputable local instance colorType : Fintype (Colors F p) := Fintype.ofFinite _

noncomputable def side {R : Type*} [CommMonoid R] (W : Fin v → Bool → R) (base : Colors F p)
    (c : Component F p) (b : Bool) : R := open scoped Classical in
  ∏ x ∈ Finset.univ.filter (fun x => component F p x=c), W x (base.val x ^^ b)

theorem factor {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) (base : Colors F p) :
    (∑ a : Colors F p, ∏ x, W x (a.val x)) =
      ∏ c, (side F p W base c true + side F p W base c false) := by
  classical
  rw [←(flips F p base).sum_comp (fun a => ∏ x, W x (a.val x))]
  simp_rw [←Fintype.sum_bool (side F p W base _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.prod_fiberwise Finset.univ (component F p)
     (fun x => W x (((flips F p base) b).val x))]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro x hx
  change W x (base.val x ^^ b (component F p x))=_
  rw [(Finset.mem_filter.mp hx).2]

end D5.S3.Geometry.AngularReadouts.KleinOctantParityFactors
