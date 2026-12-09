/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The accepted synchronous words on a positive binary denominator are in bijection with all projected rational arrays on that grid. Filling the two extra coordinates introduces no multiplicity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousWeights
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantEndpointLifts KleinOctantSynchronousRows
open KleinOctantSynchronousWeights TernarySupportTransfer
variable {b m : ℕ}
abbrev Array (m : ℕ) := Fin (m+1) → Array107 ℚ
def on (D : ℕ) (a : Array m) := ∃ f : Chain m, fits f ∧ onGrid D f ∧ ∀ i j, (f i j).1=a i j
abbrev Grids (m D : ℕ) := {a : Array m // on D a}
def admissible (d : Fin b → Digit) (w : Word m b) := projects (phys d w) ∧ value d w=extend 1 (phys d w)

private theorem in_unit {a : Array m} (pr : projects a) (j : Cell m) : 0≤extend 1 a j ∧ extend 1 a j≤1 := by
  obtain ⟨lo,eqs,_,_⟩ := (KleinOctantSynchronousRows.exact a).1 pr
  refine ⟨lo j,?_⟩
  have upper (r : Row m) (k : Fin 3) : extend 1 a (lines r k)≤1 := by
    have e := eqs r
    have p := lo (lines r 0)
    have q := lo (lines r 1)
    have t := lo (lines r 2)
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> linarith only [e,p,q,t]
  rcases j with ⟨i,j⟩|(_|_)
  · have occ : ∀ j : Fin 107, ∃ r k, rows r k=j := by decide +kernel
    obtain ⟨r,k,eq⟩ := occ j
    simpa [lines,eq,physical] using upper (.inl (i,r)) k
  · exact zero_le_one
  · exact upper (.inr (.inr ())) 2

theorem integer_value {D : ℕ} {a : Array m} (ha : on D a) (j : Cell m) :
    ∃ t : ℕ, t≤D ∧ (t:ℚ)=D*extend 1 a j := by
  obtain ⟨f,hf,hg,eq⟩ := ha
  have pr : projects a := ⟨f,hf,eq⟩
  have raw (i k) : ∃ z : ℤ, (D:ℚ)*a i k=z := by rw [←eq]; exact hg i k
  have lift : ∃ z : ℤ, (D:ℚ)*extend 1 a j=z := by
    rcases j with ⟨i,k⟩|(_|_)
    · exact raw i k
    · exact ⟨0,by simp [extend]⟩
    · obtain ⟨u,hu⟩ := raw (Fin.last m) (coord 0 2)
      obtain ⟨v,hv⟩ := raw (Fin.last m) (coord 4 2)
      refine ⟨(D:ℤ)-u-v,?_⟩
      simp only [extend,mul_sub,mul_one,hu,hv,Int.cast_sub,Int.cast_natCast]
  obtain ⟨z,hz⟩ := lift
  obtain ⟨lo,hi⟩ := in_unit pr j
  have low : (0:ℚ)≤z := by rw [←hz]; positivity
  have high : (z:ℚ)≤D := by rw [←hz]; simpa using mul_le_mul_of_nonneg_left hi (D.cast_nonneg (α:=ℚ))
  have zl : 0≤z := by exact_mod_cast low
  have zh : z≤(D:ℤ) := by exact_mod_cast high
  exact ⟨z.toNat,by omega,by rw [hz,←Int.cast_natCast,Int.toNat_of_nonneg zl]⟩

theorem represented {d : Fin b → Digit} (hd : 0<readWord d) (a : Array m) (ha : on (readWord d) a) :
    ∃ w : Word m b, admissible d w ∧ phys d w=a := by
  choose t bound eq using integer_value ha
  choose x hx using fun j => (unique_word b (t j) ((bound j).trans_lt (KleinOctantClauseBits.bound d))).exists
  let w : Word m b := fun h j => x j h
  have he : value d w=extend 1 a := by
    funext j
    change ((readWord (x j):ℕ):ℚ)/(readWord d)=_
    rw [hx,eq]; field_simp
  have same : phys d w=a := by funext i j; exact congrFun he (physical i j)
  obtain ⟨f,hf,_,e⟩ := ha
  exact ⟨w,⟨same ▸ (show projects a from ⟨f,hf,e⟩),by rw [same,he]⟩,same⟩

theorem on_read {d : Fin b → Digit} (hd : 0<readWord d) {w : Word m b} (hw : admissible d w) :
    on (readWord d) (phys d w) := by
  obtain ⟨f,hf,eq⟩ := hw.1
  refine ⟨f,hf,fun i j => ⟨readWord (fun h => w h (physical i j)),?_⟩,eq⟩
  rw [eq]; unfold phys value; push_cast; field_simp

noncomputable def correspondence {d : Fin b → Digit} (hd : 0<readWord d) :
    {w : Word m b // admissible d w} ≃ Grids m (readWord d) :=
  Equiv.ofBijective (fun w => ⟨phys d w.val,on_read hd w.property⟩) ⟨
    fun w z h => Subtype.ext (faithful hd w.property.2 z.property.2 (congrArg Subtype.val h)),by
    intro a
    obtain ⟨w,ok,eq⟩ := represented hd a.val a.property
    exact ⟨⟨w,ok⟩,Subtype.ext eq⟩⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback
