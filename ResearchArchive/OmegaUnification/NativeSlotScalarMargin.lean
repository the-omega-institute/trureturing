import NativeSlotScalarCode
namespace NativeSlotScalarMargin
open Real NativeSlotScalarCode NativeSlotEighteen NativeSlotProjectedCorner
open NativeSlotDirectional NativeSlotIsolatedHit Filter
noncomputable section

abbrev Index (B : ℝ) := Fin 18 → Fin (⌊exp B⌋₊ + 2)

theorem bounded (y h B : ℝ) (q : 0 ≤ h) (cap : y+17*h ≤ B) :
    ∃ m : Index B, readings y h = model (fun i => (m i).val) := by
  have r (i : Fin 18) : ∃ n : Fin (⌊exp B⌋₊ + 2),
      atom (y+i.val*h) = atom (log n.val) := by
    have a : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have b : y+i.val*h ≤ B := le_trans (by gcongr) cap
    have c := Nat.floor_mono (exp_le_exp.mpr b)
    by_cases e : exp (y+i.val*h) = (⌊exp (y+i.val*h)⌋₊ : ℝ)
    · refine ⟨⟨⌊exp (y+i.val*h)⌋₊,by omega⟩,?_⟩
      dsimp
      rw [← e,log_exp]
    refine ⟨⟨1,by omega⟩,?_⟩
    simp [atom,mass,e]
  choose m hm using r
  refine ⟨m,?_⟩
  funext j
  unfold readings scan model
  simp_rw [hm]

theorem localMargin : ∃ L : Vec →ₗ[ℝ] ℝ, ∀ B : ℝ, ∃ d : ℝ, 0 < d ∧
    ∀ y h z g t : ℝ, 0 ≤ h → y+17*h ≤ B → 0 ≤ g → z+17*g ≤ B →
    |L (readings y h)-t| ≤ d → |L (readings z g)-t| ≤ d →
    ∀ k : Fin 18, Hit y h k ↔ Hit z g k := by
  obtain ⟨L,hl⟩ := scalar
  refine ⟨L,fun B => ?_⟩
  let f (a : Index B) := L (model (fun i => (a i).val))
  let w (a : Index B × Index B) := if f a.1 = f a.2 then (1:ℝ) else |f a.1-f a.2|
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have p : 0 < w k := by
    unfold w
    split
    · norm_num
    next e => exact abs_pos.mpr (sub_ne_zero.mpr e)
  refine ⟨w k/3,by positivity,?_⟩
  intro y h z g t q a r b u v i
  have eq : L (readings y h) = L (readings z g) := by
    obtain ⟨m,hm⟩ := bounded y h B q a
    obtain ⟨n,hn⟩ := bounded z g B r b
    rw [hm] at u ⊢
    rw [hn] at v ⊢
    change |f m-t| ≤ _ at u
    change |f n-t| ≤ _ at v
    change f m = f n
    by_contra e
    have l := hk (m,n) (Finset.mem_univ _)
    change w k ≤ if f m = f n then 1 else |f m-f n| at l
    rw [ite_eq_right e] at l
    exact (not_lt_of_ge l) (abs_lt.mpr (by constructor <;> linarith [abs_le.mp u,abs_le.mp v]))
  rw [← support,← support,hl y h z g eq i]

theorem noGlobal (L : Vec →ₗ[ℝ] ℝ) (d : ℝ) (p : 0 < d) :
    ∃ y h z g : ℝ, 0 < y ∧ 0 < h ∧ 0 < z ∧ 0 < g ∧
    |L (readings y h)-L (readings z g)| < d ∧ Hit y h 0 ∧ ¬Hit z g 0 := by
  have a := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (vanishing L) d p).exists
  rw [Real.dist_eq] at hn
  let z := log 2/20
  have empty (i : Fin 18) : atom (z+i.val*z) = 0 := by
    have b : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have c : 1 < exp (z+i.val*z) := Real.one_lt_exp_iff.mpr (by unfold z; positivity)
    have e : exp (z+i.val*z) < 2 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)]
      unfold z
      nlinarith
    have f : ⌊exp (z+i.val*z)⌋₊ = 1 := (Nat.floor_eq_iff (exp_pos _).le).mpr (by rw [Nat.cast_one, one_add_one_eq_two]; exact ⟨c.le,e⟩)
    simp [atom,mass,f,c.ne']
  have zero : readings z z = 0 := by
    funext i
    simp [readings,scan,empty]
  refine ⟨((n:ℝ)+1)*log 2,log 2,z,z,by positivity,a,by unfold z; positivity,
    by unfold z; positivity,by rw [zero,map_zero]; exact hn,?_,?_⟩
  · rw [← support]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,dyadic]
    positivity
  · rw [← support,empty]
    simp

#print axioms localMargin
#print axioms noGlobal
end
end NativeSlotScalarMargin
