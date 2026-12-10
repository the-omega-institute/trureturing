/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATConvergentScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATConvergentScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute every continued-fraction numerator and denominator in a single forward scan of the Euclidean quotients. Bound the number and the magnitudes of all candidates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATEuclideanQuotients

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentScan
open KleinOctantSATEuclideanQuotients (digits weight)
set_option autoImplicit false

abbrev Pair := ℕ × ℕ
private def liftPair (h : ℕ) (v : Pair) : Pair := (h*v.1+v.2,v.1)
private def prefixPairs : List ℕ → List Pair
  | [] => []
  | h::t => (h,1) :: (prefixPairs t).map (liftPair h)

private structure Frame where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

private def Frame.apply (f : Frame) (v : Pair) : Pair :=
  (f.p*v.1+f.p'*v.2,f.q*v.1+f.q'*v.2)

private def scan (f : Frame) : List ℕ → List Pair
  | [] => []
  | h::t =>
    let p := f.p*h+f.p'
    let q := f.q*h+f.q'
    (p,q)::scan ⟨p,f.p,q,f.q⟩ t

private theorem scan_eq (ds : List ℕ) (f : Frame) :
    scan f ds=(prefixPairs ds).map f.apply := by
  induction ds generalizing f with
  | nil => rfl
  | cons h t ih =>
    simp only [scan,prefixPairs,List.map_cons,List.map_map,ih,Frame.apply,mul_one]
    congr 1
    apply List.map_congr_left
    intro v _
    dsimp [Frame.apply,liftPair]
    congr 1 <;> ring

def candidates (a b : ℕ) : List Pair := scan ⟨1,0,0,1⟩ (digits a b)

private theorem from_prefix (a b : ℕ) : candidates a b=prefixPairs (digits a b) := by
  rw [candidates,scan_eq]
  have idFrame : (Frame.mk 1 0 0 1).apply=id := by funext v; simp [Frame.apply]
  rw [idFrame,List.map_id]

private theorem prefix_length (ds : List ℕ) : (prefixPairs ds).length=ds.length := by
  induction ds <;> simp [prefixPairs, *]

theorem count (a b : ℕ) : (candidates a b).length≤2*b.size := by
  rw [from_prefix,prefix_length]
  exact KleinOctantSATEuclideanQuotients.length_bound a b

private theorem prefix_bound {ds : List ℕ} {v : Pair} (hv : v∈prefixPairs ds) :
    v.1≤weight ds ∧ v.2≤weight ds := by
  induction ds generalizing v with
  | nil => simp [prefixPairs] at hv
  | cons h ds ih =>
    have hw := KleinOctantSATEuclideanQuotients.weight_pos ds
    change _≤(h+1)*weight ds ∧ _≤(h+1)*weight ds
    rcases List.mem_cons.mp hv with rfl | rest
    · dsimp
      constructor <;> nlinarith [Nat.mul_le_mul_left h hw]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
      obtain ⟨hp,hq⟩ := ih hu
      dsimp [liftPair]
      constructor <;> nlinarith [Nat.mul_le_mul_left h hp]

theorem magnitude {a b : ℕ} {v : Pair} (hv : v∈candidates a b) :
    v.1≤2^(digits a b).length*(a+b+1) ∧ v.2≤2^(digits a b).length*(a+b+1) := by
  rw [from_prefix] at hv
  obtain ⟨hp,hq⟩ := prefix_bound hv
  have hh := KleinOctantSATEuclideanQuotients.product_bound a b
  exact ⟨hp.trans hh,hq.trans hh⟩

theorem first_mem {a b : ℕ} (hb : 0<b) : (a/b,1)∈candidates a b := by
  rw [from_prefix,digits,dite_eq_right hb.ne']
  exact List.mem_cons_self

theorem lift_mem {a b : ℕ} (hb : 0<b) {v : Pair} (hv : v∈candidates b (a%b)) :
    (a/b*v.1+v.2,v.1)∈candidates a b := by
  rw [from_prefix] at hv ⊢
  rw [digits,dite_eq_right hb.ne']
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentScan
