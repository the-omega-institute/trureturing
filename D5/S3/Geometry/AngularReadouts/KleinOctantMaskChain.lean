/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMaskChain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMaskChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Masked reader blocks compose at successive shifted root offsets with a common grid and one compatible signed chain. Pinning the four free rows at a prescribed rational root determines the entire rational block. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskReader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMaskChain
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantEndpointLifts KleinOctantFoldedChain KleinOctantFoldedInterval
open KleinOctantMaskReader KleinOctantFoldedGraph
def offset (w : ℕ) (i : ℕ) := 4^i*w
def point (p d y q : ℕ) (j : Fin 107) : ℚ := (data p d y q j:ℚ)/(3*p)
def block (p d y q : ℕ) (T : ℤ) : Block := fun j => (point p d y q j,signed T j)

theorem local_model {p d y q : ℕ} (margin : 4*d+4*q<p) (lt : y<d) (T : ℤ) :
    model (block p d y q T) := by
  have hp : 0<p := by omega
  have nz : (3*(p:ℚ))≠0 := by positivity
  obtain ⟨er,es⟩ := rows_ok p d y q T
  refine ⟨fun j => ?_,fun c => ?_,fun e h => ?_⟩
  · obtain ⟨pos,sup⟩ := support (p:=(p:ℤ)) (d:=(d:ℤ)) (y:=(y:ℤ)) (q:=(q:ℤ)) (by exact_mod_cast margin) (by exact_mod_cast lt)
      (Int.natCast_nonneg y) (Int.natCast_nonneg q) T j
    change 0≤(data p d y q j:ℚ)/_ ∧ ((data p d y q j:ℚ)/_=0 → _)
    exact ⟨div_nonneg (by exact_mod_cast pos) (by positivity),fun h =>
      sup (by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right nz)⟩
  · apply Prod.ext _ (es.1 c)
    change (data p d y q _:ℚ)/_+(data p d y q _:ℚ)/_+(data p d y q _:ℚ)/_=1
    rw [←add_div,←add_div,div_eq_one_iff_eq nz]
    exact_mod_cast er.1 c
  · apply Prod.ext _ (es.2 e h)
    change (data p d y q _:ℚ)/_=0
    rw [er.2 e h]; simp

theorem realize {m p w : ℕ} (y q : Fin (m+1) → ℕ)
    (margin : ∀ i, 4*offset w i.val+4*q i<p) (lt : ∀ i, y i<offset w i.val) :
    let f : Chain m := fun i => block p (offset w i.val) (y i) (q i) (iter (0:ℤ) i.val)
    fits f ∧ onGrid (3*p) f := by
  dsimp only
  have pg : 0<p := by have h := margin 0; omega
  have nz : (3*(p:ℚ))≠0 := by positivity
  refine ⟨⟨fun i => local_model (margin i) (lt i) _,?_,?_⟩,?_⟩
  · intro i
    let l := i.castSucc
    let r := i.succ
    have e : data p (offset w l.val) (y l) (q l) (slack 47)=p+4*(offset w l.val:ℤ) := readout _ _ _ _ 1
    have v : data p (offset w r.val) (y r) (q r) (coord 0 2)=2*p-(offset w r.val:ℤ) := readout _ _ _ _ 0
    apply Prod.ext
    · change (data _ _ _ _ _:ℚ)/_+(data _ _ _ _ _:ℚ)/_=1
      rw [←add_div,div_eq_one_iff_eq nz,e,v]
      simp only [l,r,Fin.val_castSucc,Fin.val_succ,offset,pow_succ]
      push_cast; ring
    · change signed _ _+signed _ _=1
      rw [(signed_ports _).2.1,(signed_ports _).1]
      change 4*iter (0:ℤ) i.val-1+(1-(4*iter 0 i.val-1))=1
      ring
  · let i := Fin.last m
    have e : data p (offset w i.val) (y i) (q i) (coord 0 2)=2*p-(offset w i.val:ℤ) := readout _ _ _ _ 0
    have v : data p (offset w i.val) (y i) (q i) (coord 4 2)=p-2*(offset w i.val:ℤ) := readout _ _ _ _ 2
    have h : 0<(tip (block p (offset w i.val) (y i) (q i) (iter (0:ℤ) i.val))).1 := by
      change 0<1-(data _ _ _ _ _:ℚ)/_-(data _ _ _ _ _:ℚ)/_
      rw [e,v]
      have hd : 0<offset w i.val := by have := lt i; omega
      apply lt_of_lt_of_eq (show 0<(3:ℚ)*offset w i.val/(3*p) by positivity)
      push_cast; field_simp; ring
    exact ⟨h.le,fun z => (h.ne' z).elim⟩
  · intro i j
    refine ⟨data p (offset w i.val) (y i) (q i) j,?_⟩
    change ((3*p:ℕ):ℚ)*((data _ _ _ _ _:ℚ)/(3*p))=_
    push_cast; field_simp

/-- Matching only the rational root suffices: the comparison block is built
at the actual signed root before applying the anchored-row uniqueness theorem. -/
theorem determined {p d y q : ℕ} (margin : 4*d+4*q<p) (lt : y<d) {f : Block} (hf : model f)
    (rootEq : (f (coord 0 2)).1=point p d y q (coord 0 2))
    (same : ∀ v, KleinOctantFoldedAnchors.free v → ∀ j, (f (coord v j)).1=point p d y q (coord v j)) :
    ∀ j, (f j).1=point p d y q j := by
  let T := 1-(f (coord 0 2)).2
  let g := block p d y q T
  have hg : model g := local_model margin lt T
  have ge : read f 0 2=read g 0 2 := by
    apply Prod.ext rootEq
    change (f (coord 0 2)).2=signed T (coord 0 2)
    rw [(signed_ports _).1]; dsimp [T]; omega
  have vertices (v j) : (f (coord v j)).1=(g (coord v j)).1 := by
    by_cases h : KleinOctantFoldedAnchors.free v
    · exact same v h j
    · exact congrArg (fun row : ColorSameLayerWire.Row => (row j).1)
        (KleinOctantFoldedAnchors.fixed_rows (forget hf) (forget hg) ge v h)
  intro j
  obtain ⟨k|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective j
  · obtain ⟨⟨v,c⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective k
    exact vertices v c
  · change (f (slack e)).1=(g (slack e)).1
    rw [edge_value hf,edge_value hg]
    change 1-(f _).1-(f _).1=1-(g _).1-(g _).1
    rw [vertices,vertices]


end D5.S3.Geometry.AngularReadouts.KleinOctantMaskChain
