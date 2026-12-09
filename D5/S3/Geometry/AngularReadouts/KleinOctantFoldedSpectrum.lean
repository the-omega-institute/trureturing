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
private def eval (t : ℚ) (b : ℤ × ℤ) : A := (b.1+b.2*t,b.1)
def witness (t : ℚ) (i : Fin 107) := eval t (coeff i)

private theorem table :
    (∀ i, coeff i∈({(0,0),(0,1),(1,0),(1,-1),(1,-2),(-1,4)} : Finset (ℤ × ℤ))) ∧
    (∀ c, coeff (rows c 0)+coeff (rows c 1)+coeff (rows c 2)=(1,0)) ∧
    (∀ e ∈ marks, coeff (slack e)=0) ∧ coeff (coord 0 2)=(1,-1) := by decide +kernel

theorem realizes (t : ℚ) (lo : 1/4<t) (hi : t<1/2) : model (witness t) ∧ (mass (witness t)).1=t := by
  have linear (x y : ℤ × ℤ) : eval t (x+y)=eval t x+eval t y := by
    apply Prod.ext
    · change ((x.1+y.1:ℤ):ℚ)+((x.2+y.2:ℤ):ℚ)*t=_
      simp [eval]; ring
    · rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    have allowed := table.1 i
    simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
    rcases allowed with a|a|a|a|a|a <;> simp [witness,a,good,eval] <;> (try constructor) <;> linarith
  · intro c
    unfold witness
    rw [←linear,←linear,table.2.1]
    simp [eval]
  · intro e he; simp [witness,table.2.2.1 e he,eval]
  · simp [mass,witness,table.2.2.2,eval]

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
