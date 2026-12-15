import NativeHopfArcMetric
namespace NativeHopfQuotient
open NativeHopfQuadrature NativeHopfArcMetric Quaternion
noncomputable section

structure State where
  gate : Fin 64
  base : Quaternion ℝ
  unit : normSq base = 1
  phase : ℝ

def reading (s : State) := sample s.gate s.base s.phase
abbrev Image := Set.range reading
def project (s : State) : Image := ⟨reading s,s,rfl⟩

theorem onto : Function.Surjective project := by
  rintro ⟨_,s,rfl⟩
  exact ⟨s,rfl⟩

theorem equivalent (s t : State) :
    project s = project t ↔ ∃ k : ℤ, s.phase = t.phase + 256*k := by
  rw [Subtype.ext_iff]
  exact fibers _ _ _ _ s.unit t.unit _ _

def invariant {α : Type*} (F : State → α) :=
  ∀ (s t : State) (k : ℤ), s.phase = t.phase + 256*k → F s = F t

theorem universal {α : Type*} (F : State → α) :
    invariant F ↔ ∃! f : Image → α, ∀ s, f (project s) = F s := by
  constructor
  · intro h
    let pick := Function.surjInv onto
    have e (x : Image) : project (pick x) = x := Function.surjInv_eq onto x
    refine ⟨fun x => F (pick x),?_,?_⟩
    · intro s
      obtain ⟨k,hk⟩ := (equivalent _ _).mp (e (project s))
      exact h _ _ k hk
    · intro f hf
      funext x
      exact (congrArg f (e x)).symm.trans (hf (pick x))
  · rintro ⟨f,hf,_⟩ s t k hk
    rw [← hf s,← hf t,(equivalent s t).mpr ⟨k,hk⟩]

theorem circle (x y : ℝ) : (x,y) ∈ Set.range reading ↔ x^2+y^2 = 1 := by
  constructor
  · rintro ⟨s,e⟩
    unfold reading at e
    rw [coordinates _ _ s.unit] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [add_comm,Real.sin_sq_add_cos_sq]
  intro h
  have a : -1 ≤ x := by nlinarith [sq_nonneg y]
  have b : x ≤ 1 := by nlinarith [sq_nonneg y]
  have c := Real.sin_sq_add_cos_sq (Real.arccos x)
  rw [Real.cos_arccos a b] at c
  have build (t : ℝ) (u : Real.cos t = x) (v : Real.sin t = y) :
      (x,y) ∈ Set.range reading := by
    refine ⟨⟨0,1,map_one _,128*t/Real.pi⟩,?_⟩
    change sample 0 1 (128*t/Real.pi) = _
    rw [coordinates _ _ (map_one _),show Real.pi*(128*t/Real.pi)/128 = t by field_simp,u,v]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show Real.sin (Real.arccos x)^2 = y^2 by linarith) with e|e
  · exact build _ (Real.cos_arccos a b) e
  · exact build (-Real.arccos x) (by rw [Real.cos_neg,Real.cos_arccos a b])
      (by rw [Real.sin_neg,e,neg_neg])

#print axioms circle
#print axioms universal
end
end NativeHopfQuotient
