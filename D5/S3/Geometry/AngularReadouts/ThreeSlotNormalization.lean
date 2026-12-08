/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotNormalization
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scaling the first physical frame absorbs the rational lift factor without multiplying any directional variable. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionTape

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotNormalization
open IntervalTape IntervalSlotReader FreeSlotPrefixSum FreeSlotPolynomial SlotVisibleFrame MvPolynomial
open ThreeSlotDirectionTape ThreeSlotDirections ThreeSlotDirectionCopy
set_option autoImplicit false
variable {m : ℕ} {V R : Type*} [CommRing R] [Algebra ℚ R]

def scale {n : ℕ} (q : R) (σ : Fin n × Name → R) (p : Fin n × Name) :=
  (if p.1.val=0 then q else 1)*σ p

theorem scale_first {n : ℕ} (q : R) (σ : Fin (3*n) × Name → R) (ws : List Window) :
    aeval (scale q σ) (unrestricted (3*n) (compile n ws)) =
      (if n=0 then 1 else q) * aeval σ (unrestricted (3*n) (compile n ws)) := by
  classical
  rw [FreeSlotPrefixSum.polynomial,transfer,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ok
  all_goals try simp only [map_zero,mul_zero]
  all_goals simp only [map_prod,aeval_X,scale,Finset.prod_mul_distrib]
  all_goals first
    | subst n; simp
    | rename_i nonzero
      let j : Fin (3*n) := ⟨0,by omega⟩
      have atZero (i : Fin (3*n)) : i.val=0 ↔ i=j := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      simp only [atZero,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

def factor (m v : ℕ) : ℚ := 18^m * 3^(v-1)

def labels (q : ℚ) (x y : Fin m → R) :=
  scale (algebraMap ℚ R q) (ThreeSlotWeights.atFrame (weights (marks x y)))

theorem scaled [Fintype V] [DecidableEq V] (s : Fin (m+1) → V) (a : V → Fin (m+1))
    (rep : ∀ v, s (a v)=v) (q : ℚ) (x y : Fin m → R) :
    aeval (labels q x y) (unrestricted (3*(8*m)) (checks s a)) =
      algebraMap ℚ R ((if m=0 then 1 else q)*factor m (Fintype.card V)) *
      ∑ c : V → Fin 3, if c (s 0)=1 then ∏ i : Fin m, ternary (x i) (y i)
        (c (s i.castSucc)) (c (s i.succ)) else 0 := by
  unfold labels checks
  rw [scale_first]
  rw [← checks,ternary_evaluation _ _ rep,map_mul,factor,map_mul,map_pow,map_pow]
  have eighteen : algebraMap ℚ R 18=(18 : R) := map_ofNat _ _
  have three : algebraMap ℚ R 3=(3 : R) := map_ofNat _ _
  by_cases h : m=0 <;> simp [h,mul_assoc,eighteen,three]

theorem exact_walk [Fintype V] [DecidableEq V] (s : Fin (m+1) → V) (a : V → Fin (m+1))
    (rep : ∀ v, s (a v)=v) (x y : Fin m → R) :
    aeval (labels (factor m (Fintype.card V))⁻¹ x y) (unrestricted (3*(8*m)) (checks s a)) =
      ∑ c : V → Fin 3, if c (s 0)=1 then ∏ i : Fin m, ternary (x i) (y i)
        (c (s i.castSucc)) (c (s i.succ)) else 0 := by
  rw [scaled _ _ rep]
  have unit : (if m=0 then 1 else (factor m (Fintype.card V))⁻¹)*factor m (Fintype.card V)=1 := by
    split
    · rename_i h
      subst m
      have surj : Function.Surjective s := fun v => ⟨a v,rep v⟩
      have card := Fintype.card_le_of_surjective _ surj
      simp only [Fintype.card_fin] at card
      simp [factor,show Fintype.card V-1=0 by omega]
    · exact inv_mul_cancel₀ (by unfold factor; positivity)
  rw [unit,map_one,one_mul]

/-- Each physical label is a field constant or an individual source weight. -/
theorem ordinary (q : ℚ) (x y : Fin m → R) (p : Fin (3*(8*m)) × Name) :
    labels q x y p=0 ∨ labels q x y p=1 ∨ labels q x y p=algebraMap ℚ R q ∨
      ∃ i, labels q x y p=x i ∨ labels q x y p=y i := by
  obtain ⟨j,s⟩ := p
  let i : Fin m := ⟨j.val/3/8,by omega⟩
  by_cases keep : ThreeSlotColoring.keep s=true
  · by_cases zero : j.val=0
    · simp only [labels,scale,zero,ite_true,ThreeSlotWeights.atFrame,ThreeSlotWeights.assign,keep,
        weights,marks,mode,phases]
      simp only [Fin.ext_iff,Fin.val_zero,Nat.zero_div,Nat.zero_mod,ite_true]
      generalize ThreeSlotWeights.slotIndex s = k
      fin_cases k <;> simp
    · have phase (md : Option (R × R)) (h : md=none ∨ md=some (x i,y i)) (k l : Fin 3) :
          phases md k l=0 ∨ phases md k l=1 ∨ phases md k l=x i ∨ phases md k l=y i := by
        rcases h with rfl|rfl <;> fin_cases k <;> fin_cases l <;> simp [phases]
      have md : marks x y ⟨j.val/3,by omega⟩=none ∨ marks x y ⟨j.val/3,by omega⟩=some (x i,y i) := by
        unfold marks mode; split <;> simp_all [i]
      simp only [labels,scale,zero,ite_false,one_mul,ThreeSlotWeights.atFrame,ThreeSlotWeights.assign,
        keep,ite_true,weights]
      rcases phase _ md ⟨j.val%3,by omega⟩ (ThreeSlotWeights.slotIndex s) with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨i,Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i,Or.inr h⟩))
  · left; simp [labels,scale,ThreeSlotWeights.atFrame,ThreeSlotWeights.assign,keep]

end D5.S3.Geometry.AngularReadouts.ThreeSlotNormalization
