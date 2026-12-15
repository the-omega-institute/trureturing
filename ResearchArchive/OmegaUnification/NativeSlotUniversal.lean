import NativeSlotPlaneLimit
namespace NativeSlotUniversal
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotJoint
open NativeSlotSearch NativeSlotTwoBits NativeSlotPlane NativeSlotPlaneLimit NativeSlotArcExact
open NativeSlotSelector
noncomputable section

def witness : Fin 5 → W := ![[3],[6],[4],[2],[11]]
def label (i : Fin 5) := (view (state (witness i)),signBit (state (witness i)))

theorem distinct (i j : Fin 5) (e : evalQ (witness i) = evalQ (witness j) ∨
    evalQ (witness i) = -evalQ (witness j)) : i = j := by
  have h := (complete _ _).mpr e
  have a : direct (witness i) = direct (witness j) := h []
  simp only [direct,read,faithful.eq_iff] at a
  have b : image (evalQ (63 :: witness i)) = image (evalQ (63 :: witness j)) := h [63]
  have c : signBit (state (witness i)) = signBit (state (witness j)) := by
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,b]
  apply (by decide +kernel : ∀ i j : Fin 5, label i = label j → i = j) i j
  exact Prod.ext a c


def required (D : ℝ) (x : R) (w : W) :=
  d (direct w) (embed x) < 2/3 ∨
  ∃ t ∈ Set.Icc (0:ℝ) 1, d (direct w) (arc t) ≤ 2-Real.sqrt 2 ∧ d (arc t) (embed x) ≤ D

def validCode (D : ℝ) (enc : R → W → Bits) (dec : R → Bits → W) :=
  ∀ x w, required D x w →
    evalQ w = evalQ (dec x (enc x w)) ∨ evalQ w = -evalQ (dec x (enc x w))

theorem ambiguous (D : ℝ) (p : radius^2 < D) :
    ∃ x : R, ∀ i : Fin 5, required D x (witness i) := by
  obtain ⟨x,h,k,_⟩ := crossing D p
  refine ⟨x,fun i => ?_⟩
  have pos : direct (witness i) = (-1,0,0) ∨ direct (witness i) = (0,0,-1) ∨
      direct (witness i) = direct [11] := by
    have f : ∀ j : Fin 5, view (state (witness j)) = (-4,0,0) ∨
        view (state (witness j)) = (0,0,-4) ∨ view (state (witness j)) = (0,4,0) := by decide +kernel
    rw [poles.2,direct,NativeSlotOrbit.read]
    rcases f i with e|e|e <;> rw [e] <;> norm_num [scale]
  by_cases u : direct (witness i) = direct [11]
  · exact Or.inl (by rw [u]; exact k)
  refine Or.inr ⟨1-mid,⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩,?_,h.le⟩
  rw [points.2]
  rcases pos with e|e|e
  · rw [e]; simp only [d,c]; linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rw [e]; simp only [d,c]; linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · exact (u e).elim

theorem limit (D : ℝ) (enc : R → W → Bits) (dec : R → Bits → W)
    (h : validCode D enc dec) : D ≤ radius^2 := by
  by_contra! p
  obtain ⟨x,a⟩ := ambiguous D p
  apply impossible (fun i => enc x (witness i))
  intro i j e
  have f := h x _ (a i)
  have g := h x _ (a j)
  change enc x (witness i) = enc x (witness j) at e
  rw [e] at f
  apply distinct
  rcases f with f|f <;> rcases g with g|g <;> simp [f,g]

theorem optimal (D : ℝ) : (∃ enc dec, validCode D enc dec) ↔ D ≤ radius^2 := by
  constructor
  · rintro ⟨enc,dec,h⟩
    exact limit D enc dec h
  · intro p
    refine ⟨send2,recv2,?_⟩
    intro x w h
    rcases h with h|⟨t,ht,a,b⟩
    · exact NativeSlotPlane.retained x w h
    · exact NativeSlotPlaneLimit.arcSafe t ht w a x (b.trans p)

#print axioms distinct
#print axioms ambiguous
#print axioms limit
#print axioms optimal
end
end NativeSlotUniversal
