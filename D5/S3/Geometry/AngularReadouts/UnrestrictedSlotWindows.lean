/- GID: D5/S3/Geometry/AngularReadouts/UnrestrictedSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnrestrictedSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With all slots available, feasibility is consistency of modular endpoint differences, and every satisfiable system of length n accepts at least seven to the n distinct visible records. -/
import D5.S3.Geometry.AngularReadouts.SlotCompletion

namespace D5.S3.Geometry.AngularReadouts.UnrestrictedSlotWindows
open SlotCompletion IntervalSlotReader IntervalTape IntervalRayColoring
set_option autoImplicit false

private def representative (r : Fin 9) (t : Fin 7) : Gate := ⟨r.val+9*t.val,by omega⟩

private theorem residue_rep : ∀ r t, modNine (representative r t)=r := by decide
private theorem distinct : ∀ r, Function.Injective (fun t => slot (representative r t)) := by decide

/-- Each prescribed residue still has six different visible choices after one slot is marked. -/
theorem six_representatives (r : Fin 9) (marked : Slot) :
    ∃ f : Fin 6 → Gate, (∀ i, modNine (f i)=r ∧ slot (f i)≠marked) ∧
      Function.Injective (fun i => slot (f i)) := by
  classical
  let skip : Fin 7 := if h : ∃ t, slot (representative r t)=marked then h.choose else 0
  refine ⟨fun i => representative r (skip.succAbove i),fun i => ⟨residue_rep ..,?_⟩,
    (distinct r).comp skip.succAbove_right_injective⟩
  intro eq
  have h : ∃ t, slot (representative r t)=marked := ⟨_,eq⟩
  have skipped : slot (representative r skip)=marked := by simpa only [skip,dite_eq_left h] using h.choose_spec
  exact Fin.succAbove_ne skip i ((distinct r) (eq.trans skipped.symm))

private theorem acc (q : Fin 9) (g : Gate) : accumulate q g=q+modNine g := by
  rw [accumulate,show (64:Fin 9)=1 by decide,one_mul]

private def realize (p : ℕ → Fin 9) : ℕ → List Gate
  | 0 => []
  | k+1 => realize p k ++ [representative (p (k+1)-p k) 0]

private theorem real_len (p : ℕ → Fin 9) (k : ℕ) : (realize p k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [realize,ih]

private theorem real_prefix (p : ℕ → Fin 9) (h : p 0=1) (n i : ℕ) (hi : i≤n) :
    prefixValue (realize p n) i = p i := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact h.symm
  | succ k ih =>
    by_cases small : i≤k
    · have short : i≤(realize p k).length := by simpa only [real_len] using small
      simpa only [prefixValue,realize,List.take_append_of_le_length short] using ih i small
    · have eq : i=k+1 := by omega
      subst i
      have ex := ih k le_rfl
      unfold prefixValue at ex ⊢
      rw [List.take_of_length_le (real_len p k).le] at ex
      rw [List.take_of_length_le (real_len p (k+1)).le,realize,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ex,acc,residue_rep]
      abel

/-- Endpoint variables indexed from zero; the equations only access indices up to n. -/
theorem feasible_iff (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    (∃ gs : List Gate, gs.length=n ∧ tests gs ws) ↔
      ∃ p : ℕ → Fin 9, p 0=1 ∧ ∀ w ∈ ws, p w.last-p w.first=obs w.color-1 := by
  constructor
  · rintro ⟨gs,_,hs⟩
    refine ⟨prefixValue gs,rfl,fun w hw => ?_⟩
    have eq := hs w hw
    rw [slice,endpoint_difference gs _ _ (fit w hw).1] at eq
    rw [← eq]
    abel
  · rintro ⟨p,h,hs⟩
    refine ⟨realize p n,real_len _ _,fun w hw => ?_⟩
    rw [slice,endpoint_difference _ _ _ (fit w hw).1,real_prefix p h _ _ (fit w hw).2,
      real_prefix p h _ _ ((fit w hw).1.trans (fit w hw).2)]
    have eq := hs w hw
    calc
      _ = 1+(p w.last-p w.first) := by abel
      _ = _ := by rw [eq]; abel

private theorem fold_residues (gs : List Gate) (q : Fin 9) :
    gs.foldl accumulate q=(gs.map modNine).foldl (·+·) q := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons,List.map_cons,acc,ih]

theorem same_tests {gs hs : List Gate} (h : gs.map modNine=hs.map modNine) (ws : List Window) :
    tests gs ws ↔ tests hs ws := by
  unfold tests
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  simp only [slice,fold_residues,List.map_take,List.map_drop,h]

/-- One counts the visible slot histories once each, regardless of the number of completions. -/
noncomputable def histories (n : ℕ) (ws : List Window) : Finset (List Slot) := by
  classical
  exact (((Finset.univ : Finset (Fin n → Gate)).image List.ofFn).filter
    (fun gs => tests gs ws)).image (List.map slot)

theorem seven_power {n : ℕ} (a : Fin n → Gate) (ws : List Window) (ok : tests (List.ofFn a) ws) :
    7^n ≤ (histories n ws).card := by
  classical
  let gates (t : Fin n → Fin 7) := fun i => representative (modNine (a i)) (t i)
  let view (t : Fin n → Fin 7) := (List.ofFn (gates t)).map slot
  have inj : Function.Injective view := by
    intro t u eq
    have h : (fun i => slot (gates t i)) = (fun i => slot (gates u i)) :=
      List.ofFn_injective (by simpa only [view,List.map_ofFn,Function.comp_def] using eq)
    funext i
    exact distinct (modNine (a i)) (congrFun h i)
  have incl : Finset.univ.image view ⊆ histories n ws := by
    intro ss h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_image.mpr
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨gates t,Finset.mem_univ _,rfl⟩,?_⟩,rfl⟩
    apply (same_tests (gs:=List.ofFn a) (hs:=List.ofFn (gates t)) (ws:=ws) ?_).mp ok
    simp only [List.map_ofFn,Function.comp_def,gates,residue_rep]
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card incl

end D5.S3.Geometry.AngularReadouts.UnrestrictedSlotWindows
