/- GID: D5/S3/Geometry/AngularReadouts/RootedStarCuts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RootedStarCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Root edges put visible cut words in bijection with Boolean vertex assignments, preserving the product of cut and uncut weights. -/
import D5.S3.Geometry.AngularReadouts.StarCutProjection

namespace D5.S3.Geometry.AngularReadouts.RootedStarCuts
open FreeSlotPolynomial FixedSlotColoring AlternatingStarColoring StarCutWords StarCutProjection
open MvPolynomial
set_option autoImplicit false
variable {V I R : Type}

private theorem records_iff (c : ℕ → Bool) (f : V → Bool) (es : List (V × V)) (t : ℕ) :
    records c f es t ↔ ∀ j : Fin es.length, (f es[j.val].1 != f es[j.val].2) = c (t + j.val) := by
  induction es generalizing t with
  | nil => simp [records]
  | cons e es ih =>
    rw [records,ih]
    constructor
    · rintro ⟨first,rest⟩ j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using first
      · simpa [Nat.add_assoc,Nat.add_comm 1] using rest k
    · intro h
      exact ⟨by simpa using h 0,fun j => by simpa [Nat.add_assoc,Nat.add_comm 1] using h j.succ⟩

def crossing (f : V → Bool) (e : V × V) := f e.1 != f e.2

def label (a : V → Bool) (v : Option V) : Bool := v.elim false a

private def vector (es : List (V × V)) (f : V → Bool) : Bits es :=
  fun j => crossing f es[j.val]

private theorem realized (es : List (V × V)) (b : Bits es) (f : V → Bool) :
    records (extend b) f es 0 ↔ vector es f = b := by
  rw [records_iff,funext_iff]
  simp [extend,vector,crossing]

/-- One reference edge per vertex suffices, including when other edges repeat. -/
theorem rooted_sum [Fintype V] [DecidableEq V] [CommSemiring R] [Algebra ℚ R]
    (es : List (Option V × Option V)) (refs : ∀ v : V, (none,some v) ∈ es)
    (w : Fin es.length → Bool → R) :
    aeval (assignment es w) (unrestricted _ (compile threeSlot (spokes es))) =
      ∑ a : V → Bool, ∏ j : Fin es.length, w j (crossing (label a) es[j.val]) := by
  classical
  let enc (a : V → Bool) := vector es (label a)
  have inj : Function.Injective enc := by
    intro a b eq
    funext v
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (refs v)
    have val := congrFun eq ⟨j,hj⟩
    simpa [enc,vector,crossing,h,label] using val
  have norm (f : Option V → Bool) :
      enc (fun v => f none != f (some v)) = vector es f := by
    funext j
    have flip : ∀ p q r : Bool, ((p != q) != (p != r)) = (q != r) := by decide
    have atVertex (v : Option V) : label (fun z => f none != f (some z)) v = (f none != f v) := by
      cases v <;> simp [label]
    exact (by simp [enc,vector,crossing,atVertex,flip])
  let term (b : Bits es) : R :=
    if ∃ f : Option V → Bool, records (extend b) f es 0 then ∏ j, w j (b j) else 0
  have off (b : Bits es) (_ : b ∈ Finset.univ) (out : b ∉ Finset.univ.image enc) : term b = 0 := by
    have bad : ¬ ∃ f : Option V → Bool, records (extend b) f es 0 := by
      rintro ⟨f,h⟩
      exact out (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(norm f).trans ((realized ..).mp h)⟩)
    simp [term,bad]
  rw [cut_sum]
  trans ∑ b : Bits es, term b
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : ∃ f : Option V → Bool, records (extend b) f es 0 <;> simp [term,h]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image enc)) off,
    Finset.sum_image (fun _ _ _ _ h => inj h)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have ok : ∃ f : Option V → Bool, records (extend (enc a)) f es 0 :=
    ⟨label a,(realized ..).mpr rfl⟩
  simp [term,ok,enc,vector]

/-- An explicit order turns the indexed edges into the input of the six-frame compiler. -/
def ordered {m : ℕ} (q : Fin m ≃ I) (ends : I → Option V × Option V) := List.ofFn (ends ∘ q)

def indexOf {m : ℕ} (q : Fin m ≃ I) (ends : I → Option V × Option V) :
    Fin (ordered q ends).length ≃ I := (finCongr List.length_ofFn).trans q

theorem indexed_sum [Fintype V] [DecidableEq V] [Fintype I] [CommSemiring R] [Algebra ℚ R]
    {m : ℕ} (q : Fin m ≃ I) (ends : I → Option V × Option V)
    (refs : ∀ v : V, ∃ i, ends i = (none,some v)) (w : I → Bool → R) :
    let es := ordered q ends
    aeval (assignment es (w ∘ indexOf q ends)) (unrestricted _ (compile threeSlot (spokes es))) =
      ∑ a : V → Bool, ∏ i, w i (crossing (label a) (ends i)) := by
  dsimp only
  have mem (v : V) : (none,some v) ∈ ordered q ends := by
    obtain ⟨i,h⟩ := refs v
    exact List.mem_ofFn.mpr ⟨q.symm i,by simpa using h⟩
  rw [rooted_sum _ mem]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  apply Fintype.prod_equiv (indexOf q ends)
  intro j
  simp [ordered,indexOf,Function.comp_apply]
  rfl

end D5.S3.Geometry.AngularReadouts.RootedStarCuts
