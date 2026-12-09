/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFoldedSpectrum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFoldedSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The root mass fills exactly the rational open interval (1/4,1/2). The positive grid denominators of the fixed 83-row instance are exactly 3 and all integers at least 5. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedInterval

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFoldedSpectrum
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval ColorSameLayerWire
private def dataRows : Vertex → C → ℤ × ℤ :=
  ![![(0,0),(0,1),(1,-1)],![(0,1),(0,0),(1,-1)],![(1,-1),(0,0),(0,1)],
    ![(0,1),(0,1),(1,-2)],![(0,1),(0,1),(1,-2)],![(0,0),(1,-1),(0,1)],
    ![(0,0),(1,-1),(0,1)],![(0,0),(1,-1),(0,1)],![(0,1),(0,1),(1,-2)],
    ![(0,1),(0,1),(1,-2)],![(0,0),(1,-1),(0,1)],![(1,-1),(0,0),(0,1)]]
private def coeff := pack dataRows (fun e => ((1,0):ℤ × ℤ)-
  dataRows (forbid e).1 (forbid e).2.2-dataRows (forbid e).2.1 (forbid e).2.2)
private def eval (t : A) (b : ℤ × ℤ) : A := (b.1+b.2*t.1,b.1+b.2*t.2)
def lift (t : A) (i : Fin 107) := eval t (coeff i)
def witness (t : ℚ) := lift (t,0)

private theorem table :
    (∀ i, coeff i∈({(0,0),(0,1),(1,0),(1,-1),(1,-2),(-1,4)} : Finset (ℤ × ℤ))) ∧
    (∀ c, coeff (rows c 0)+coeff (rows c 1)+coeff (rows c 2)=(1,0)) ∧
    (∀ e ∈ marks, coeff (slack e)=0) ∧ coeff (coord 0 2)=(1,-1) := by decide +kernel

theorem lift_spec (t : A) (lo : 1/4<t.1) (hi : t.1<1/2) : model (lift t) ∧ mass (lift t)=t := by
  have linear (x y : ℤ × ℤ) : eval t (x+y)=eval t x+eval t y := by
    apply Prod.ext
    · change ((x.1+y.1:ℤ):ℚ)+((x.2+y.2:ℤ):ℚ)*t.1=_
      simp [eval]; ring
    · change (x.1+y.1)+(x.2+y.2)*t.2=(x.1+x.2*t.2)+(y.1+y.2*t.2); ring
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    have allowed := table.1 i
    simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
    have positive {x : A} (pos : 0<x.1) : good x := ⟨pos.le,fun eq => (pos.ne' eq).elim⟩
    rcases allowed with a|a|a|a|a|a
    · simp [lift,a,good,eval]
    all_goals apply positive
    all_goals simp [lift,a,eval]
    all_goals linarith
  · intro c
    unfold lift
    rw [←linear,←linear,table.2.1]
    simp [eval]
  · intro e he; simp [lift,table.2.2.1 e he,eval]
  · apply Prod.ext <;> simp [mass,lift,table.2.2.2,eval]

theorem lift_fst (x y : A) (h : x.1=y.1) (i : Fin 107) : (lift x i).1=(lift y i).1 := by
  simp [lift,eval,h]

theorem lift_grid (D : ℕ) (t : A) (ht : ColorSameLayerExpansion.grid D t) (i : Fin 107) :
    ColorSameLayerExpansion.grid D (lift t i) := by
  obtain ⟨k,hk⟩ := ht
  refine ⟨(D:ℤ)*(coeff i).1+(coeff i).2*k,?_⟩
  change (D:ℚ)*((coeff i).1+(coeff i).2*t.1)=_
  push_cast
  linear_combination ((coeff i).2:ℚ)*hk

theorem realizes (t : ℚ) (lo : 1/4<t) (hi : t<1/2) : model (witness t) ∧ (mass (witness t)).1=t :=
  ⟨(lift_spec (t,0) lo hi).1,congrArg Prod.fst (lift_spec (t,0) lo hi).2⟩

theorem range_iff (t : ℚ) : (∃ f, model f ∧ (mass f).1=t) ↔ 1/4<t ∧ t<1/2 := by
  constructor
  · rintro ⟨f,h,rfl⟩; exact interval h
  · rintro ⟨l,r⟩; exact ⟨_,realizes t l r⟩

theorem grid_iff (D : ℕ) (pos : D>0) : gridModel D ↔ ∃ k : ℤ, (D:ℤ)<4*k ∧ 2*k<D := by
  have d : (0:ℚ)<D := by exact_mod_cast pos
  constructor
  · rintro ⟨f,h,gr⟩
    obtain ⟨q,eq⟩ := gr (coord 0 2)
    refine ⟨(D:ℤ)-q,?_⟩
    have scaled : (D:ℚ)*(mass f).1=((D:ℤ)-q:ℤ) := by
      change (D:ℚ)*(1-(f (coord 0 2)).1)=_
      push_cast; linarith only [eq]
    obtain ⟨l,r⟩ := interval h
    have a := mul_lt_mul_of_pos_left l d
    have b := mul_lt_mul_of_pos_left r d
    rw [scaled] at a b
    constructor
    · exact_mod_cast (show (D:ℚ)<4*(((D:ℤ)-q:ℤ):ℚ) by linarith)
    · exact_mod_cast (show (2:ℚ)*(((D:ℤ)-q:ℤ):ℚ)<D by linarith)
  · rintro ⟨k,lo,hi⟩
    have a : (D:ℚ)<4*(k:ℚ) := by exact_mod_cast lo
    have b : (2:ℚ)*(k:ℚ)<D := by exact_mod_cast hi
    have lt0 : (1:ℚ)/4<k/D := (lt_div_iff₀ d).mpr (by linarith)
    have lt1 : (k:ℚ)/D<1/2 := (div_lt_iff₀ d).mpr (by linarith)
    refine ⟨_,(realizes _ lt0 lt1).1,?_⟩
    intro i; refine ⟨(D:ℤ)*(coeff i).1+k*(coeff i).2,?_⟩
    change (D:ℚ)*((coeff i).1+(coeff i).2*((k:ℚ)/D))=_
    push_cast; field_simp

theorem spectrum (D : ℕ) (pos : D>0) : gridModel D ↔ D=3 ∨ 5≤D := by
  rw [grid_iff D pos]
  constructor
  · rintro ⟨k,lo,hi⟩; omega
  · rintro (rfl|large)
    · exact ⟨1,by decide⟩
    · exact ⟨(D:ℤ)/4+1,by omega⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantFoldedSpectrum
