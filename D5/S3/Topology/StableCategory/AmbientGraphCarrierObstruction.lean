/- GID: D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AmbientGraphCarrierObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Homologous meridians obstruct old-face preserving ambient graph factors. -/

import D5.S3.Topology.StableCategory.AlternatingContactCocycle

/-! A graph factor would preserve the integral of every symmetric edge weight
under mod-two homology. Restrict a weight successively to the carriers of two
other homologous meridians to obtain an incompatible cut integral. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AmbientGraphCarrierObstruction

open BarycentricGraphDistance (Vertex oneSkeleton)

variable {V W : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- Sum an edge cochain along a walk of the simplicial complex. -/
def integral (w : Vertex K → Vertex K → ZMod 2) {a b : Vertex K} :
    (oneSkeleton K).Walk a b → ZMod 2
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ a v _ _ p => w a v + integral w p

private theorem integral_congr_on_walk {w w' : Vertex K → Vertex K → ZMod 2}
    {a b : Vertex K} (p : (oneSkeleton K).Walk a b)
    (same : ∀ x ∈ p.support, ∀ y ∈ p.support, w x y = w' x y) :
    integral w p = integral w' p := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    change w a b + integral w p = w' a b + integral w' p
    rw [same a (by simp) b (by simp [p.start_mem_support])]
    exact congrArg (w' a b + ·) (ih fun x hx y hy =>
      same x (by simp [hx]) y (by simp [hy]))

private theorem integral_potential (w : Vertex K → ZMod 2) {a b : Vertex K}
    (p : (oneSkeleton K).Walk a b) :
    integral (fun x y => w x + w y) p = w a + w b := by
  induction p with
  | @nil a => exact (ZModModule.add_self (w a)).symm
  | @cons a b c h p ih =>
    change (w a + w b) + integral (fun x y => w x + w y) p = _
    rw [ih, add_assoc, ← add_assoc (w b), ZModModule.add_self, zero_add]

private theorem integral_zero {w : Vertex K → Vertex K → ZMod 2}
    {a b : Vertex K} (p : (oneSkeleton K).Walk a b)
    (hz : ∀ x ∈ p.support, ∀ y ∈ p.support, w x y = 0) :
    integral w p = 0 := by
  rw [integral_congr_on_walk p (w' := fun _ _ => 0) hz]
  clear hz
  induction p with
  | nil => rfl
  | cons h p ih => simpa [integral] using ih

/-- Two routes with common endpoints integrate every closed mod-two cochain
equally. Each route is presented as two walks from a common intermediate
vertex. This expresses equality of their relative first homology classes. -/
def SameClosedIntegrals {a b c d : Vertex K}
    (first : (oneSkeleton K).Walk a b) (second : (oneSkeleton K).Walk a c)
    (otherFirst : (oneSkeleton K).Walk d b) (otherSecond : (oneSkeleton K).Walk d c) :
    Prop :=
  ∀ w : Vertex K → Vertex K → ZMod 2,
    (∀ x y, w x y = w y x) → (∀ x, w x x = 0) →
    (∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      w x y + w y z + w z x = 0) →
    integral w first + integral w second = integral w otherFirst + integral w otherSecond

private theorem potential_on_subcomplex
    {P : PreAbstractSimplicialComplex V} (hP : P ≤ K)
    (exactness : AlternatingContactCocycle.EdgeCochainExactness P)
    (w : Vertex K → Vertex K → ZMod 2)
    (symm : ∀ x y, w x y = w y x) (diag : ∀ x, w x x = 0)
    (closed : ∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      w x y + w y z + w z x = 0) :
    ∃ g : V → ZMod 2, ∀ x y : Vertex K, ({x.val, y.val} : Finset V) ∈ P →
      w x y = g x.val + g y.val := by
  classical
  let extend (x y : V) := if hx : ({x} : Finset V) ∈ K then
    if hy : ({y} : Finset V) ∈ K then w ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have ext (x y : Vertex K) : extend x.val y.val = w x y := by
    simp [extend, x.property, y.property]
  have ext_symm (x y : V) : extend x y = extend y x := by
    by_cases hx : ({x} : Finset V) ∈ K <;> by_cases hy : ({y} : Finset V) ∈ K <;>
      simp [extend, hx, hy, symm]
  have ext_diag (x : V) : extend x x = 0 := by
    by_cases hx : ({x} : Finset V) ∈ K <;> simp [extend, hx, diag]
  have ext_closed (x y z : V) (h : ({x, y, z} : Finset V) ∈ P) :
      extend x y + extend y z + extend z x = 0 := by
    let asVertex (a : V) (ha : a ∈ ({x, y, z} : Finset V)) : Vertex K :=
      ⟨a, (K.isRelLowerSet_faces (hP h)).2
        (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)⟩
    let X := asVertex x (by simp)
    let Y := asVertex y (by simp)
    let Z := asVertex z (by simp)
    change extend X.val Y.val + extend Y.val Z.val + extend Z.val X.val = 0
    rw [ext X Y, ext Y Z, ext Z X]
    exact closed X Y Z (hP h)
  obtain ⟨g, hg⟩ := exactness extend ext_symm ext_diag (fun x y z hz => by
    apply ext_closed
    convert hz using 1 <;> ext t <;> simp)
  refine ⟨g, fun x y h => (ext x y).symm.trans (hg x.val y.val ?_)⟩
  convert h using 1 <;> ext t <;> simp

private theorem integral_on_full
    {P : PreAbstractSimplicialComplex V}
    (hP : BarycentricNeighborhoodIteration.FullIn P K)
    (w : Vertex K → Vertex K → ZMod 2) (g : V → ZMod 2)
    (hg : ∀ x y : Vertex K, ({x.val, y.val} : Finset V) ∈ P →
      w x y = g x.val + g y.val)
    {a b : Vertex K} (p : (oneSkeleton K).Walk a b)
    (carried : ∀ x ∈ p.support, ({x.val} : Finset V) ∈ P) :
    integral w p = g a.val + g b.val := by
  induction p with
  | @nil a => exact (ZModModule.add_self (g a.val)).symm
  | @cons a b c adj p ih =>
    have hab : ({a.val, b.val} : Finset V) ∈ P := hP.2 ⟨_, adj.2⟩ (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hb
      · exact carried a (by simp)
      · obtain rfl := Finset.mem_singleton.mp hb
        exact carried b (by simp [p.start_mem_support]))
    change w a b + integral w p = _
    rw [hg a b hab, ih (fun x hx => carried x (by simp [hx])), add_assoc,
      ← add_assoc (g b.val), ZModModule.add_self, zero_add]

/-- If two exact full subcomplexes each contain one side of two routes,
a walk in their intersection identifies the integrals of the routes. -/
theorem same_closed_integrals_of_exact_sides
    {P Q : PreAbstractSimplicialComplex V}
    (hP : BarycentricNeighborhoodIteration.FullIn P K)
    (hQ : BarycentricNeighborhoodIteration.FullIn Q K)
    (exactP : AlternatingContactCocycle.EdgeCochainExactness P)
    (exactQ : AlternatingContactCocycle.EdgeCochainExactness Q)
    {a b c d : Vertex K}
    (first : (oneSkeleton K).Walk a b) (second : (oneSkeleton K).Walk a c)
    (otherFirst : (oneSkeleton K).Walk d b) (otherSecond : (oneSkeleton K).Walk d c)
    (bridge : (oneSkeleton K).Walk a d)
    (first_in : ∀ x ∈ first.support, ({x.val} : Finset V) ∈ P)
    (second_in : ∀ x ∈ second.support, ({x.val} : Finset V) ∈ Q)
    (ofirst_in : ∀ x ∈ otherFirst.support, ({x.val} : Finset V) ∈ P)
    (osecond_in : ∀ x ∈ otherSecond.support, ({x.val} : Finset V) ∈ Q)
    (bridge_P : ∀ x ∈ bridge.support, ({x.val} : Finset V) ∈ P)
    (bridge_Q : ∀ x ∈ bridge.support, ({x.val} : Finset V) ∈ Q) :
    SameClosedIntegrals first second otherFirst otherSecond := by
  intro w symm diag closed
  obtain ⟨g, hg⟩ := potential_on_subcomplex hP.1 exactP w symm diag closed
  obtain ⟨f, hf⟩ := potential_on_subcomplex hQ.1 exactQ w symm diag closed
  have same := (integral_on_full hP w g hg bridge bridge_P).symm.trans
    (integral_on_full hQ w f hf bridge bridge_Q)
  rw [integral_on_full hP w g hg first first_in,
    integral_on_full hQ w f hf second second_in,
    integral_on_full hP w g hg otherFirst ofirst_in,
    integral_on_full hQ w f hf otherSecond osecond_in]
  have pair : g a.val + f a.val = g d.val + f d.val := by
    apply (eq_neg_of_add_eq_zero_left _).trans (ZModModule.neg_eq_self _)
    rw [add_add_add_comm, same, ZModModule.add_self]
  rw [add_add_add_comm, add_add_add_comm (g d.val), pair]

private noncomputable def restrict (S : Set W) (w : W → W → ZMod 2) (x y : W) :
    ZMod 2 :=
  open Classical in if x ∈ S ∧ y ∈ S then w x y else 0

private theorem restrict_symm (S : Set W) {w : W → W → ZMod 2}
    (hw : ∀ x y, w x y = w y x) (x y : W) :
    restrict S w x y = restrict S w y x := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [restrict, hx, hy, hw x y]

private theorem restrict_diag (S : Set W) {w : W → W → ZMod 2}
    (hw : ∀ x, w x x = 0) (x : W) : restrict S w x x = 0 := by
  simp [restrict, hw]

private theorem closed_pulled_back {u : Vertex K → W}
    (hgraph : ∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      u x = u y ∨ u y = u z ∨ u z = u x)
    {w : W → W → ZMod 2} (symm : ∀ x y, w x y = w y x) (diag : ∀ x, w x x = 0)
    (x y z : Vertex K) (face : ({x.val, y.val, z.val} : Finset V) ∈ K) :
    w (u x) (u y) + w (u y) (u z) + w (u z) (u x) = 0 := by
  rcases hgraph x y z face with eq | eq | eq
  · rw [eq, diag, zero_add, symm (u z) (u y), ZModModule.add_self]
  · rw [eq, diag, add_zero, symm (u z) (u x), ZModModule.add_self]
  · rw [eq, diag, add_zero, symm (u y) (u x), ZModModule.add_self]

/-- Three homologous routes obstruct a graph factor when their common
carrier misses the cut of one route. The two other routes may lie in
different old faces. The graph factor is constrained only on the six
given walks and at one endpoint. -/
theorem no_graph_factor_on_homologous_routes
    {a b c : Vertex K} {via : Fin 2 → Vertex K}
    (first : (oneSkeleton K).Walk a b) (second : (oneSkeleton K).Walk a c)
    (otherFirst : ∀ i, (oneSkeleton K).Walk (via i) b)
    (otherSecond : ∀ i, (oneSkeleton K).Walk (via i) c)
    (same : ∀ i, SameClosedIntegrals first second (otherFirst i) (otherSecond i))
    (u : Vertex K → W)
    (graph : ∀ x y z, ({x.val, y.val, z.val} : Finset V) ∈ K →
      u x = u y ∨ u y = u z ∨ u z = u x)
    (S T U : Set W) (F : Fin 2 → Set W)
    (hfirst : ∀ x ∈ first.support, u x ∈ S)
    (hsecond : ∀ x ∈ second.support, u x ∈ T)
    (hend : u b ∈ U)
    (hotherFirst : ∀ i, ∀ x ∈ (otherFirst i).support, u x ∈ F i)
    (hotherSecond : ∀ i, ∀ x ∈ (otherSecond i).support, u x ∈ F i)
    (disj : Disjoint (S ∩ T) U)
    (common : ∀ x ∈ S, x ∈ F 0 → x ∈ F 1 → x ∈ U) : False := by
  classical
  let g (x : W) : ZMod 2 := if x ∈ S ∩ T then 1 else 0
  let w := restrict S (fun x y => g x + g y)
  have g_out {x : W} (hx : x ∈ U) : g x = 0 := by
    exact ite_eq_right fun h => Set.disjoint_left.mp disj h hx
  have g_in {x : W} (hx : x ∈ S) (hy : x ∈ T) : g x = 1 := ite_eq_left ⟨hx, hy⟩
  have w_symm : ∀ x y, w x y = w y x := restrict_symm _ (fun x y => add_comm _ _)
  have w_diag : ∀ x, w x x = 0 := restrict_diag _ (fun x => ZModModule.add_self _)
  let total (f : W → W → ZMod 2) :=
    integral (fun x y => f (u x) (u y)) first +
    integral (fun x y => f (u x) (u y)) second
  have htotal : total w = 1 := by
    have hf := integral_congr_on_walk (w := fun x y => w (u x) (u y))
      (w' := fun x y => g (u x) + g (u y)) first (fun x hx y hy =>
        ite_eq_left ⟨hfirst x hx, hfirst y hy⟩)
    have hs := integral_zero (w := fun x y => w (u x) (u y)) second (by
      intro x hx y hy
      by_cases both : u x ∈ S ∧ u y ∈ S
      · change restrict S _ _ _ = 0
        rw [restrict, ite_eq_left both, g_in both.1 (hsecond x hx), g_in both.2 (hsecond y hy),
          ZModModule.add_self]
      · exact ite_eq_right both)
    dsimp [total]
    rw [hf, integral_potential (fun x => g (u x)), hs, add_zero,
      g_in (hfirst a first.start_mem_support) (hsecond a second.start_mem_support),
      g_out hend, add_zero]
  have equal_total (i : Fin 2)
      (f : W → W → ZMod 2) (symm : ∀ x y, f x y = f y x) (diag : ∀ x, f x x = 0) :
      total f = total (restrict (F i) f) := by
    have left := same i (fun x y => f (u x) (u y))
      (fun x y => symm (u x) (u y)) (fun x => diag (u x))
      (closed_pulled_back graph symm diag)
    have right := same i (fun x y => restrict (F i) f (u x) (u y))
      (fun x y => restrict_symm (F i) symm (u x) (u y))
      (fun x => restrict_diag (F i) diag (u x))
      (closed_pulled_back graph (restrict_symm (F i) symm) (restrict_diag (F i) diag))
    have hRouteFirst := integral_congr_on_walk (otherFirst i)
      (w := fun x y => f (u x) (u y)) (w' := fun x y => restrict (F i) f (u x) (u y))
      (fun x hx y hy => (ite_eq_left ⟨hotherFirst i x hx, hotherFirst i y hy⟩).symm)
    have hRouteSecond := integral_congr_on_walk (otherSecond i)
      (w := fun x y => f (u x) (u y)) (w' := fun x y => restrict (F i) f (u x) (u y))
      (fun x hx y hy => (ite_eq_left ⟨hotherSecond i x hx, hotherSecond i y hy⟩).symm)
    exact left.trans ((congrArg₂ (· + ·) hRouteFirst hRouteSecond).trans right.symm)
  have descent := (equal_total 0 w w_symm w_diag).trans
    (equal_total 1 _ (restrict_symm (F 0) w_symm) (restrict_diag (F 0) w_diag))
  have vanished (x y : Vertex K) : restrict (F 1) (restrict (F 0) w) (u x) (u y) = 0 := by
    by_cases hf₂ : u x ∈ F 1 ∧ u y ∈ F 1
    · rw [restrict, ite_eq_left hf₂]
      by_cases hf₁ : u x ∈ F 0 ∧ u y ∈ F 0
      · rw [restrict, ite_eq_left hf₁]
        by_cases hs : u x ∈ S ∧ u y ∈ S
        · change restrict S _ _ _ = 0
          rw [restrict, ite_eq_left hs, g_out (common _ hs.1 hf₁.1 hf₂.1),
            g_out (common _ hs.2 hf₁.2 hf₂.2), add_zero]
        · exact ite_eq_right hs
      · exact ite_eq_right hf₁
    · exact ite_eq_right hf₂
  have zero : total (restrict (F 1) (restrict (F 0) w)) = 0 := by
    simp only [total, integral_zero first (fun x _ y _ => vanished x y),
      integral_zero second (fun x _ y _ => vanished x y), add_zero]
  exact one_ne_zero (htotal.symm.trans (descent.trans zero))

end D5.S3.Topology.StableCategory.AmbientGraphCarrierObstruction
