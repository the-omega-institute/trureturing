/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFiniteRoots
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFiniteRoots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The projected grid witnesses of the folded chain admit a bounded initial signed root. Its bound is independent of every denominator and of the number of blocks. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSupportPeriod

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFiniteRoots
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantEndpointLifts KleinOctantFoldedChain
open KleinOctantSupportPeriod KleinOctantFoldedInterval ColorSameLayerWire

def zeros (a : Array107 ℚ) : Mask := Finset.univ.filter (fun j => a j=0)

theorem local_iff {a : Array107 ℚ} (pos : ∀ j, 0≤a j) (ea : equations 1 a) (T : ℤ) :
    fiber (zeros a) T ↔ ∃ z, compatible a z ∧ root 1 z=T := by
  constructor
  · rintro ⟨z,ez,hz,t⟩
    refine ⟨z,⟨fun j => ⟨pos j,fun h => hz j (by simpa [zeros] using h)⟩,
      fun c => Prod.ext (ea.1 c) (ez.1 c),fun e he => Prod.ext (ea.2 e he) (ez.2 e he)⟩,t⟩
  · rintro ⟨z,ok,t⟩
    exact ⟨z,⟨fun c => congrArg Prod.snd (ok.2.1 c),fun e he => congrArg Prod.snd (ok.2.2 e he)⟩,
      fun j hj => (ok.1 j).2 (by simpa [zeros] using hj),t⟩

private theorem iter_shift (x h : ℤ) (i : ℕ) : iter (x+h) i=iter x i+4^i*h := by
  induction i with
  | zero => simp [iter]
  | succ i ih => rw [iter,iter,ih,pow_succ]; ring

private theorem iter_snd (x : A) (i : ℕ) : (iter x i).2=iter x.2 i := by
  induction i with
  | zero => rfl
  | succ i ih => change 4*(iter x i).2-1=4*iter x.2 i-1; rw [ih]

def on_grid (D : ℕ) (a : Array107 ℚ) := ∀ j, ∃ u : ℤ, (D:ℚ)*a j=u

private theorem positive_period {a : Array107 ℚ} {D : ℕ} (hd : 0<D) (gr : on_grid D a)
    (eqs : equations 1 a) (lo : 0<root 1 a) (hi : root 1 a<1) :
    ∃ p, 0<p ∧ periodic (zeros a) p := by
  choose u hu using gr
  have d : (0:ℚ)<D := by exact_mod_cast hd
  have scaled : ((root (D:ℤ) u:ℤ):ℚ)=(D:ℚ)*root 1 a := by
    unfold root; push_cast; rw [←hu]; ring
  apply grid_period (D:=(D:ℤ)) (u:=u)
  · constructor
    · intro c
      exact_mod_cast (show (u (rows c 0):ℚ)+u (rows c 1)+u (rows c 2)=D by
        rw [←hu,←hu,←hu,←mul_add,←mul_add,eqs.1 c,mul_one])
    · intro e he
      exact_mod_cast (show (u (slack e):ℚ)=0 by rw [←hu,eqs.2 e he,mul_zero])
  · intro j hj
    have hz : a j=0 := by simpa [zeros] using hj
    exact_mod_cast (show (u j:ℚ)=0 by rw [←hu,hz,mul_zero])
  · intro t ht
    have h : ((root (D:ℤ) u:ℤ):ℚ)=(D:ℚ)*(t:ℚ) := by exact_mod_cast ht
    rw [scaled] at h
    have same := mul_left_cancel₀ d.ne' h
    rw [same] at lo hi
    have l : 0<t := by exact_mod_cast lo
    have r : t<1 := by exact_mod_cast hi
    omega

/-- Test one residue simultaneously in all blocks. An accepting residue is
an existential certificate and contributes no multiplicity. -/
theorem bounded_projection : ∃ M : ℕ, 0<M ∧ ∀ {m D : ℕ} (a : Fin (m+1) → Array107 ℚ),
    0<D → (∀ i, on_grid D (a i)) → (∀ i j, 0≤a i j) → (∀ i, equations 1 (a i)) →
    (∀ i, 0<root 1 (a i) ∧ root 1 (a i)<1) →
    (∀ i : Fin m, a i.castSucc (slack 47)+a i.succ (coord 0 2)=1) →
    0<1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2) →
    (projects a ↔ ∃ t : Fin M, ∀ i, fiber (zeros (a i)) (iter (t.val:ℤ) i.val)) := by
  obtain ⟨M,hM,common⟩ := uniform_period
  refine ⟨M,hM,?_⟩
  intro m D a hd grid pos eqs range glue last
  constructor
  · rintro ⟨f,hf,ha⟩
    let T := (mass (f 0)).2
    have orig (i) : fiber (zeros (a i)) (iter T i.val) := by
      apply (local_iff (pos i) (eqs i) _).2
      refine ⟨fun j => (f i j).2,?_,?_⟩
      · have ident : (fun j => (a i j,(f i j).2))=f i := by funext j; rw [←ha]
        simpa only [compatible,ident] using hf.1 i
      · exact (congrArg Prod.snd (roots hf i)).trans (iter_snd _ _)
    have Mpos : (0:ℤ)<M := by exact_mod_cast hM
    let r := T%(M:ℤ)
    have hr : 0≤r := Int.emod_nonneg _ Mpos.ne'
    have cap : r<(M:ℤ) := Int.emod_lt_of_pos _ Mpos
    have cast : (r.toNat:ℤ)=r := Int.toNat_of_nonneg hr
    refine ⟨⟨r.toNat,by omega⟩,fun i => ?_⟩
    change fiber _ (iter (r.toNat:ℤ) i.val)
    rw [cast]
    have shift : r=T+(-(T/(M:ℤ)))*(M:ℤ) := by
      have := Int.emod_add_ediv_mul T (M:ℤ)
      dsimp [r]; rw [neg_mul]; omega
    rw [shift,iter_shift,←mul_assoc]
    exact common _ (positive_period hd (grid i) (eqs i) (range i).1 (range i).2) _ _ (orig i)
  · rintro ⟨t,ht⟩
    obtain ⟨f,h,read,_⟩ := glue_lifts a (t.val:ℤ)
      (fun i => (local_iff (pos i) (eqs i) _).1 (ht i)) glue last
    exact ⟨f,h,read⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantFiniteRoots
