/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DirectedColorClassTransport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DirectedColorClassTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact component certificates compose across seams and preserve arbitrary raw pins. -/
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic

namespace DirectedColorClass

/-- An exact, split certificate for the equality closure of a directed arrow relation. -/
structure Certificate {V : Type*} (r : V → V → Prop) (C : Type*) where
  classOf : V → C
  repr : C → V
  section_eq : ∀ c, classOf (repr c) = c
  arrow_eq : ∀ v w, r v w → classOf v = classOf w
  reaches : ∀ v, Relation.EqvGen r (repr (classOf v)) v

variable {V C K Y : Type*} {r : V → V → Prop}

/-- Colors constant on arrows are constant on their undirected connectivity classes. -/
theorem respects_eqv (f : V → Y) (hr : ∀ v w, r v w → f v = f w)
    {v w : V} (h : Relation.EqvGen r v w) : f v = f w := by
  induction h with
  | rel x y e => exact hr x y e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every raw relation pin and every external seam equality transports literally. -/
def pinnedEquiv (p : Certificate r C) (pin : K → V) (predicate : (K → Y) → Prop) :
    {f : V → Y // (∀ v w, r v w → f v = f w) ∧ predicate (f ∘ pin)} ≃
    {g : C → Y // predicate (g ∘ p.classOf ∘ pin)} where
  toFun f := ⟨f.val ∘ p.repr, by
    have h : ((f.val ∘ p.repr) ∘ p.classOf ∘ pin) = f.val ∘ pin := by
      funext k
      exact respects_eqv f.val f.property.1 (p.reaches (pin k))
    rw [h]
    exact f.property.2⟩
  invFun g := ⟨g.val ∘ p.classOf, fun v w e => congrArg g.val (p.arrow_eq v w e),
    g.property⟩
  left_inv f := Subtype.ext (funext fun v =>
    respects_eqv f.val f.property.1 (p.reaches v))
  right_inv g := Subtype.ext (funext fun c => congrArg g.val (p.section_eq c))

theorem exact_classes (p : Certificate r C) {a b : V} :
    Relation.EqvGen r a b ↔ p.classOf a = p.classOf b := by
  constructor
  · exact respects_eqv p.classOf p.arrow_eq
  · intro h
    have hb : Relation.EqvGen r (p.repr (p.classOf a)) b := by
      rw [h]
      exact p.reaches b
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (p.reaches a)) hb

/-- Two exact eliminations compose: first remove local raw flags, then connector classes. -/
def twoStage (p : Certificate r C) {s : C → C → Prop} {D : Type*}
    (q : Certificate s D) (pin : K → V) (predicate : (K → Y) → Prop) :
    {f : V → Y // (∀ v w, r v w → f v = f w) ∧
      (∀ a b, s a b → f (p.repr a) = f (p.repr b)) ∧ predicate (f ∘ pin)} ≃
    {g : D → Y // predicate (g ∘ q.classOf ∘ p.classOf ∘ pin)} := by
  let e := pinnedEquiv (Y := Y) p (Sum.elim p.repr pin)
    (fun h => (∀ a b, s a b → h (.inl a) = h (.inl b)) ∧ predicate (h ∘ Sum.inr))
  let e' := pinnedEquiv q (p.classOf ∘ pin) predicate
  have he : {g : C → Y // (∀ a b, s a b → g a = g b) ∧ predicate (g ∘ p.classOf ∘ pin)} ≃
      {g : C → Y // (∀ a b, s a b → g (p.classOf (p.repr a)) = g (p.classOf (p.repr b))) ∧
        predicate (g ∘ p.classOf ∘ pin)} :=
    Equiv.subtypeEquivRight (fun _ => by simp only [p.section_eq])
  exact e.trans (he.symm.trans e')


/-- The class-level wire stores exactly the endpoints of a raw seam. -/
def imageWire (m : V → C) {W : Type*} (l h : W → V) (a b : C) : Prop :=
  ∃ w, a = m (l w) ∧ b = m (h w)

/-- The raw arrow relation after adding all indexed seams. -/
def withWire (r : V → V → Prop) {W : Type*} (l h : W → V) (a b : V) : Prop :=
  r a b ∨ ∃ w, a = l w ∧ b = h w

/-- Quotienting tile arrows and then sewing is the exact quotient of the sewn raw graph. -/
def sewCertificate (p : Certificate r C) {W D : Type*} (l h : W → V)
    (q : Certificate (imageWire p.classOf l h) D) :
    Certificate (withWire r l h) D := by
  have localLift (v : V) : Relation.EqvGen (withWire r l h) (p.repr (p.classOf v)) v :=
    Relation.EqvGen.mono (fun _ _ e => Or.inl e) _ _ (p.reaches v)
  have wireLift {a b : C} (e : imageWire p.classOf l h a b) :
      Relation.EqvGen (withWire r l h) (p.repr a) (p.repr b) := by
    obtain ⟨w, rfl, rfl⟩ := e
    exact Relation.EqvGen.trans _ _ _ (localLift (l w))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨w, rfl, rfl⟩))
        (Relation.EqvGen.symm _ _ (localLift (h w))))
  have pathLift {a b : C} (e : Relation.EqvGen (imageWire p.classOf l h) a b) :
      Relation.EqvGen (withWire r l h) (p.repr a) (p.repr b) := by
    induction e with
    | rel a b e => exact wireLift e
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  refine ⟨q.classOf ∘ p.classOf, p.repr ∘ q.repr, ?_, ?_, ?_⟩
  · intro d
    change q.classOf (p.classOf (p.repr (q.repr d))) = d
    rw [p.section_eq, q.section_eq]
  · intro v w e
    change q.classOf (p.classOf v) = q.classOf (p.classOf w)
    rcases e with raw | ⟨t, rfl, rfl⟩
    · rw [p.arrow_eq v w raw]
    · exact q.arrow_eq _ _ ⟨t, rfl, rfl⟩
  · intro v
    exact .trans _ _ _ (pathLift (q.reaches (p.classOf v))) (localLift v)

/-- A finite descending-parent table turns decidable local checks into a full certificate. -/
def byDescending (classOf : V → C) (repr : C → V)
    (section_eq : ∀ c, classOf (repr c) = c)
    (arrow_eq : ∀ v w, r v w → classOf v = classOf w)
    (depth : V → ℕ) (par : V → V)
    (step : ∀ v, v = repr (classOf v) ∨
      (depth (par v) < depth v ∧ (r (par v) v ∨ r v (par v)))) :
    Certificate r C := by
  refine ⟨classOf, repr, section_eq, arrow_eq, ?_⟩
  have go (n : ℕ) : ∀ v, depth v = n → Relation.EqvGen r (repr (classOf v)) v := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hn
      rcases step v with same | ⟨hd, arc⟩
      · exact (congrArg (Relation.EqvGen r (repr (classOf v))) same).mpr (.refl _)
      · have eq : classOf (par v) = classOf v := arc.elim (arrow_eq _ _) (fun e => (arrow_eq _ _ e).symm)
        have before := ih (depth (par v)) (by simpa only [hn] using hd) (par v) rfl
        rw [eq] at before
        exact .trans _ _ _ before (arc.elim (.rel _ _) (fun e => .symm _ _ (.rel _ _ e)))
  exact fun v => go (depth v) v rfl

/-- Local certificates on disjoint dependent tiles assemble without any finiteness hypothesis. -/
def sigmaCertificate {J : Type*} {V₀ C₀ : J → Type*}
    {r₀ : ∀ j, V₀ j → V₀ j → Prop} (p : ∀ j, Certificate (r₀ j) (C₀ j)) :
    Certificate (fun (a b : Sigma V₀) => ∃ j x y, a = ⟨j,x⟩ ∧ b = ⟨j,y⟩ ∧ r₀ j x y)
      (Sigma C₀) := by
  refine ⟨fun a => ⟨a.1, (p a.1).classOf a.2⟩, fun c => ⟨c.1, (p c.1).repr c.2⟩, ?_, ?_, ?_⟩
  · rintro ⟨j,c⟩
    exact congrArg (Sigma.mk j) ((p j).section_eq c)
  · rintro _ _ ⟨j,x,y,rfl,rfl,e⟩
    exact congrArg (Sigma.mk j) ((p j).arrow_eq x y e)
  · rintro ⟨j,v⟩
    have lift {a b : V₀ j} (e : Relation.EqvGen (r₀ j) a b) :
        Relation.EqvGen
          (fun (u w : Sigma V₀) => ∃ k x y, u = ⟨k,x⟩ ∧ w = ⟨k,y⟩ ∧ r₀ k x y)
          ⟨j,a⟩ ⟨j,b⟩ := by
      induction e with
      | rel a b e => exact .rel _ _ ⟨j,a,b,rfl,rfl,e⟩
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact lift ((p j).reaches v)

/-- Closure transfers both ways, even before choosing representatives for the sewn classes. -/
theorem exact_sewn_relation (p : Certificate r C) {W : Type*} (l h : W → V) (x y : V) :
    Relation.EqvGen (withWire r l h) x y ↔
      Relation.EqvGen (imageWire p.classOf l h) (p.classOf x) (p.classOf y) := by
  constructor
  · intro e
    induction e with
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    | rel x y e =>
      rcases e with a | ⟨w,rfl,rfl⟩
      · rw [p.arrow_eq x y a]
        exact .refl _
      · exact .rel _ _ ⟨w,rfl,rfl⟩
  · intro e
    have localLift (v : V) : Relation.EqvGen (withWire r l h) (p.repr (p.classOf v)) v :=
      Relation.EqvGen.mono (fun _ _ e => Or.inl e) _ _ (p.reaches v)
    have pathLift {a b : C} (e : Relation.EqvGen (imageWire p.classOf l h) a b) :
        Relation.EqvGen (withWire r l h) (p.repr a) (p.repr b) := by
      induction e with
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
      | rel a b e =>
        obtain ⟨w,rfl,rfl⟩ := e
        exact .trans _ _ _ (localLift (l w))
          (.trans _ _ _ (.rel _ _ (Or.inr ⟨w,rfl,rfl⟩)) (.symm _ _ (localLift (h w))))
    exact .trans _ _ _ (.symm _ _ (localLift x)) (.trans _ _ _ (pathLift e) (localLift y))

#print axioms pinnedEquiv
#print axioms exact_classes
#print axioms twoStage
#print axioms sewCertificate
#print axioms byDescending
#print axioms sigmaCertificate
#print axioms exact_sewn_relation
end DirectedColorClass
