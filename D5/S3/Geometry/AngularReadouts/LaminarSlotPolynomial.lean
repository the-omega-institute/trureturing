/- GID: D5/S3/Geometry/AngularReadouts/LaminarSlotPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LaminarSlotPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The laminar predicate selects distinct visible monomials, and weights of disjoint assignments compose by routing products between at most 512 residue-set states. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotWindows

namespace D5.S3.Geometry.AngularReadouts.LaminarSlotPolynomial
open IntervalSlotReader IntervalTape FreeSlotPolynomial PartialSlotFeasibility SlotCompletion
open UnrestrictedSlotWindows FreeSlotPrefixSum LaminarSlotWindows MvPolynomial
set_option autoImplicit false

private def slots {n : ℕ} (s : Fin n → Name) := List.ofFn (fun i => readName (s i))
def pinned {n : ℕ} (s : Fin n → Name) := Array.ofFn (fun i => some (s i))

private theorem back : ∀ s : Name, name (readName s)=s := by decide

private theorem distinct {n : ℕ} : Function.Injective (@slots n) := by
  intro a b eq
  funext i
  have h := congrFun (List.ofFn_injective eq) i
  simpa only [back] using congrArg name h

theorem pinned_feasible {n : ℕ} (s : Fin n → Name) (ws : List Window) :
    feasible (fun i : Fin (pinned s).size => (pinned s)[i]) ws ↔ feasible (fun i => some (s i)) ws := by
  have size : (pinned s).size=n := by simp [pinned]
  have get (i : Fin (pinned s).size) : (pinned s)[i] = some (s (i.cast size)) := by
    change (Array.ofFn (fun i => some (s i)))[i.val] = _
    rw [Array.getElem_ofFn]
    rfl
  constructor
  · rintro ⟨a,ha,hw⟩
    let f (i : Fin n) := a (i.cast size.symm)
    refine ⟨f,fun i => ?_,?_⟩
    · have backIndex : (i.cast size.symm).cast size=i := Fin.ext rfl
      simpa only [get,backIndex,f] using ha (i.cast size.symm)
    · have same : List.ofFn f=List.ofFn a := by
        apply List.ext_getElem; · simp [size]
        intro i hi hj; simp [f]
      simpa only [same] using hw
  · rintro ⟨a,ha,hw⟩
    let f (i : Fin (pinned s).size) := a (i.cast size)
    refine ⟨f,fun i => ?_,?_⟩
    · simpa only [get,f] using ha (i.cast size)
    · have same : List.ofFn f=List.ofFn a := by
        apply List.ext_getElem; · simp [size]
        intro i hi hj; simp [f]
      simpa only [same] using hw

private theorem accepted (n : ℕ) (ws : List Window) (test : (Fin n → Name) → Bool)
    (spec : ∀ s, test s=true ↔ feasible (fun i => some (s i)) ws) :
    histories n ws = ((Finset.univ : Finset (Fin n → Name)).filter
      (fun s => test s = true)).image slots := by
  classical
  ext ss
  simp only [histories,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,spec]
  constructor
  · rintro ⟨_,⟨⟨a,rfl⟩,hw⟩,rfl⟩
    refine ⟨fun i => name (slot (a i)),⟨a,fun i => (native (a i)).symm,hw⟩,?_⟩
    simp [slots,native,List.map_ofFn,Function.comp_def]
  · rintro ⟨s,⟨a,h,hw⟩,rfl⟩
    refine ⟨List.ofFn a,⟨⟨a,rfl⟩,hw⟩,?_⟩
    simp only [slots,List.map_ofFn]
    exact congrArg List.ofFn (funext h)

/-- Each feasible sequence of unordered names contributes its monomial exactly once. -/
theorem visible_of_test (n : ℕ) (ws : List Window) (test : (Fin n → Name) → Bool)
    (spec : ∀ s, test s=true ↔ feasible (fun i => some (s i)) ws) :
    unrestricted n ws = ∑ s : Fin n → Name,
      if test s then (∏ i, X (i,s i)) else 0 := by
  classical
  rw [unrestricted,accepted n ws test spec,Finset.sum_image (fun _ _ _ _ eq => distinct eq),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  simp only [slots,term_fn,back]

theorem visible (n : ℕ) (ws : List Window) (lam : Laminar ws) (fit : ∀ w ∈ ws, Fits n w) :
    unrestricted n ws = ∑ s : Fin n → Name,
      if accepts (pinned s) ws then (∏ i, X (i,s i)) else 0 :=
  visible_of_test n ws _ (fun s => by
    rw [correct,pinned_feasible]
    exact ⟨fun h => h.2.2,fun h => ⟨lam,by simpa [pinned] using fit,h⟩⟩)

abbrev State := Finset (Fin 9)
theorem state_count : Fintype.card State = 512 := by simp [State]

variable {A B R : Type*} [Fintype A] [Fintype B] [CommSemiring R]

variable {S : Type} [DecidableEq S] [Fintype S]

/-- The total weight of assignments whose full reachable set is exactly t. -/
def weight (key : A → S) (w : A → R) (t : S) : R :=
  ∑ a, if key a=t then w a else 0

theorem collect (k : A → S) (w : A → R) (f : S → R) :
    ∑ x, weight k w x * f x = ∑ a, w a * f (k a) := by
  classical
  simp only [weight,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Route a pair of child states once, including when several orientations realize the same total. -/
theorem combine (ka : A → S) (kb : B → S) (u : A → R) (v : B → R)
    (merge : S → S → S) (t : S) :
    weight (fun p : A × B => merge (ka p.1) (kb p.2)) (fun p => u p.1*v p.2) t =
    ∑ x : S, ∑ y : S,
      if merge x y=t then weight ka u x * weight kb v y else 0 := by
  classical
  let test (x y : S) : R := if merge x y=t then 1 else 0
  symm
  calc
    _ = ∑ x, weight ka u x * ∑ y, weight kb v y * test x y := by
      simp [test,Finset.mul_sum,mul_ite]
    _ = ∑ x, weight ka u x * ∑ b, v b * test x (kb b) := by simp_rw [collect]
    _ = ∑ a, u a * ∑ b, v b * test (ka a) (kb b) := collect ka u _
    _ = _ := by simp [weight,Fintype.sum_prod_type,Finset.mul_sum,test,mul_ite]

end D5.S3.Geometry.AngularReadouts.LaminarSlotPolynomial
