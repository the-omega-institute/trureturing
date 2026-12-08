/- GID: D5/S3/Geometry/AngularReadouts/BicliqueGapProfiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueGapProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal rows of the right-residue compatibility table give an executable dictionary with the least possible number of labels among exact pointwise factorizations. -/
import D5.S3.Geometry.AngularReadouts.BicliqueSupportWindows

namespace D5.S3.Geometry.AngularReadouts.BicliqueGapProfiles
open BicliqueSupportWindows GapStarEdges
set_option autoImplicit false
variable {m n k : ℕ}
abbrev Profile (n : ℕ) := Vector (Vector Bool 9) n

def profile (g : Labels m n) (i : Fin m) (x : Fin 9) : Profile n :=
  Vector.ofFn (fun j => Vector.ofFn (fun y => decide (permits (g i j) x y)))

def dictionary (p : Fin m → Fin 9 → Profile n) :=
  ((List.finRange m).flatMap (fun i => (List.finRange 9).map (p i))).dedup

private theorem member (p : Fin m → Fin 9 → Profile n) (r : Profile n) :
    r ∈ dictionary p ↔ ∃ i x, p i x = r := by simp [dictionary]

def label (p : Fin m → Fin 9 → Profile n) (i : Fin m) (x : Fin 9) : Fin (dictionary p).length :=
  ⟨(dictionary p).idxOf (p i x),List.idxOf_lt_length_iff.mpr ((member ..).mpr ⟨i,x,rfl⟩)⟩

structure Encoding (m n : ℕ) where
  size : ℕ
  tags : Vector (Vector (Fin size) 9) m
  profiles : Vector (Profile n) size

def encode (g : Labels m n) : Encoding m n :=
  let input := Vector.ofFn (fun i => Vector.ofFn (profile g i))
  let p (i : Fin m) (x : Fin 9) := input[i.val][x.val]
  let keys := dictionary p
  let tags := Vector.ofFn (fun i => Vector.ofFn (fun x =>
    (⟨keys.idxOf (p i x),(label p i x).isLt⟩ : Fin keys.length)))
  ⟨keys.length,tags,keys.toArray.toVector⟩

def Encoding.tag (e : Encoding m n) (i : Fin m) (x : Fin 9) := e.tags[i.val][x.val]
def Encoding.ok (e : Encoding m n) (t : Fin e.size) (j : Fin n) (y : Fin 9) := e.profiles[t.val][j.val][y.val]

theorem encode_factors (g : Labels m n) : Factors g (encode g).tag (encode g).ok := by
  intro i x j y
  simp [Encoding.tag,Encoding.ok,encode,profile]

private theorem equal_profiles (g : Labels m n) (tag : Fin m → Fin 9 → Fin k)
    (ok : Fin k → Fin n → Fin 9 → Bool) (fact : Factors g tag ok)
    (i l : Fin m) (x z : Fin 9) (eq : tag i x=tag l z) : profile g i x=profile g l z := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro y hy
  simp only [profile,Vector.getElem_ofFn]
  have h := (fact i x ⟨j,hj⟩ ⟨y,hy⟩).symm
  rw [eq] at h
  simp only [propext (h.trans (fact l z _ _))]

/-- Minimal among encodings that determine every single right-residue compatibility query. -/
theorem least (g : Labels m n) (tag : Fin m → Fin 9 → Fin k) (ok : Fin k → Fin n → Fin 9 → Bool)
    (fact : Factors g tag ok) : (encode g).size ≤ k := by
  classical
  let p := profile g
  let keys := dictionary p
  have covered (t : Fin keys.length) : ∃ i x, p i x = keys[t.val] :=
    (member p _).mp (List.getElem_mem t.isLt)
  choose i x rep using covered
  have injective : Function.Injective (fun t => tag (i t) (x t)) := by
    intro t u h
    apply Fin.ext
    have unique : keys.Nodup := List.nodup_dedup _
    apply (unique.getElem_inj (hi:=t.isLt) (hj:=u.isLt)).mp
    exact (rep t).symm.trans ((equal_profiles g tag ok fact _ _ _ _ h).trans (rep u))
  have bound := Fintype.card_le_of_injective _ injective
  simpa [encode,p,keys] using bound

def compute {R : Type} [CommSemiring R] (g : Labels m n) (w : Fin m → Fin 9 → R) (v : Fin n → Fin 9 → R) :=
  let e := encode g
  BicliqueSupportSum.compute e.tag e.ok w v

open scoped Classical in
theorem native {R : Type} [CommSemiring R] (g : Labels m n) (w : Fin m → Fin 9 → R) (v : Fin n → Fin 9 → R) :
    compute g w v = ∑ c : StarQuotientWeights.Original (windows g),
      (∏ i, w i (c.val (.inl i))) * ∏ j, v j (c.val (.inr j)) :=
  BicliqueSupportWindows.native g _ _ (encode_factors g) w v

open StarQuotientWeights UnitBicliqueWindows

open scoped Classical in
theorem by_columns {R : Type} [CommSemiring R] (g : Labels m n) (w : Fin m → Fin 9 → R) (v : Fin n → Fin 9 → R) :
    (∑ c : Original (windows g), (∏ i, w i (c.val (.inl i))) * ∏ j, v j (c.val (.inr j))) =
    ∑ p : Fin m → Fin 9, (∏ i, w i (p i)) * ∏ j, ∑ y : Fin 9, if ∀ i, permits (g i j) (p i) y then v j y else 0 := by
  let e := BicliqueGapProfiles.encode g
  have fact : ∀ i x j y, e.ok (e.tag i x) j y=true ↔ permits (g i j) x y := BicliqueGapProfiles.encode_factors g
  rw [← BicliqueSupportWindows.native g e.tag e.ok fact,BicliqueSupportSum.weighted]
  simp only [fact,Fintype.prod_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b _
  exact if_congr forall_comm rfl rfl

end D5.S3.Geometry.AngularReadouts.BicliqueGapProfiles
