/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityChain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit chain carries four independently selectable lowest-column carries at each block with one common signed witness and unchanged root, on every sufficiently large multiple-of-twelve grid. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityProfiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityChain
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantFoldedInterval KleinOctantEndpointLifts
open KleinOctantParityProfiles
abbrev Label (m : ℕ) := Fin (m+1) → Choice
def alpha (G i : ℕ) : ℤ := G-2*(4:ℤ)^i
def beta (i : ℕ) : ℤ := 3*(4:ℤ)^i
def data {m : ℕ} (G : ℕ) (s : Label m) (i : Fin (m+1)) := num (alpha G i.val) (beta i.val) (s i)
def scaled {m : ℕ} (G : ℕ) (u : Fin (m+1) → Array107 ℤ) (i : Fin (m+1)) (j : Fin 107) : ℚ :=
  (u i j:ℚ)/(12*G)
def array {m : ℕ} (G : ℕ) (s : Label m) := scaled G (data G s)

private theorem degree (G i : ℕ) : 4*(3*alpha G i+2*beta i)=12*G := by
  unfold alpha beta; ring

theorem vertex_sum {m : ℕ} (G : ℕ) (s : Label m) (i : Fin (m+1)) (v : Vertex) :
    data G s i (coord v 0)+data G s i (coord v 1)+data G s i (coord v 2)=12*G := by
  have eq := (rows_ok (alpha G i.val) (beta i.val) 0 (s i)).1.1 (vertexRow v)
  simpa [data,rows,vertexRow,degree] using eq

theorem realize {m G : ℕ} (size : 2*(4:ℤ)^m<G) (s : Label m) :
    ∃ f : Chain m, fits f ∧ onGrid (12*G) f ∧
      (∀ i j, (f i j).1=array G s i j) ∧ (12*(G:ℚ))*(mass (f 0)).1=4*(G:ℚ)+4 := by
  have pg : 0<G := by
    have p : (0:ℤ)<4^m := by positivity
    omega
  have nz : (12*(G:ℚ))≠0 := by positivity
  let T (i : Fin (m+1)) := iter (0:ℤ) i.val
  let f : Chain m := fun i j => (array G s i j,signed (T i) j)
  have block (i : Fin (m+1)) : model (f i) := by
    have cap : (4:ℤ)^i.val≤4^m := pow_le_pow_right₀ (by decide) (by omega)
    have ha : 0<alpha G i.val := by unfold alpha; omega
    have hb : 0<beta i.val := by unfold beta; positivity
    obtain ⟨eqs,es⟩ := rows_ok (alpha G i.val) (beta i.val) (T i) (s i)
    rw [degree] at eqs
    refine ⟨?_,?_,?_⟩
    · intro j
      obtain ⟨pos,sup⟩ := supports_signed ha hb (s i) (T i) j
      change 0≤(data G s i j:ℚ)/(12*G) ∧ ((data G s i j:ℚ)/(12*G)=0 → _)
      exact ⟨div_nonneg (by exact_mod_cast pos) (by positivity),fun h => sup (by
        exact_mod_cast ((div_eq_zero_iff.mp h).resolve_right nz))⟩
    · intro c
      apply Prod.ext _ (es.1 c)
      change (num _ _ _ _:ℚ)/_+(num _ _ _ _:ℚ)/_+(num _ _ _ _:ℚ)/_=1
      rw [←add_div,←add_div,div_eq_one_iff_eq nz]
      exact_mod_cast eqs.1 c
    · intro e he
      apply Prod.ext _ (es.2 e he)
      change (num _ _ _ _:ℚ)/_=0
      rw [eqs.2 e he]; simp
  refine ⟨f,⟨block,?_,?_⟩,?_,fun _ _ => rfl,?_⟩
  · intro i
    obtain ⟨_,l,_,_,ls,_⟩ := KleinOctantParityProfiles.ports (alpha G i.val) (beta i.val) (T i.castSucc) (s i.castSucc)
    obtain ⟨r,_,_,rs,_,_⟩ := KleinOctantParityProfiles.ports (alpha G i.succ.val) (beta i.succ.val) (T i.succ) (s i.succ)
    apply Prod.ext
    · change (num _ _ _ _:ℚ)/_+(num _ _ _ _:ℚ)/_=1
      rw [←add_div,div_eq_one_iff_eq nz,Fin.val_castSucc,l,r]
      push_cast
      simp only [alpha,beta,Fin.val_succ,pow_succ]
      push_cast; ring
    · change signed _ _+signed _ _=1
      rw [ls,rs]; change 4*iter (0:ℤ) i.val-1+(1-(4*iter 0 i.val-1))=1; ring
  · let i := Fin.last m
    have e := KleinOctantParityProfiles.ports (alpha G i.val) (beta i.val) (T i) (s i)
    have h : 0<(tip (f i)).1 := by
      change 0<1-(num _ _ _ _:ℚ)/_-(num _ _ _ _:ℚ)/_
      rw [e.1,e.2.2.1]
      apply (lt_of_lt_of_eq (show 0<(12:ℚ)*4^m/(12*G) by positivity))
      field_simp
      simp only [alpha,beta,i,Fin.val_last]
      push_cast; ring
    exact ⟨h.le,fun z => (h.ne' z).elim⟩
  · intro i j
    refine ⟨data G s i j,?_⟩
    change ((12*G:ℕ):ℚ)*((data G s i j:ℚ)/(12*G))=_
    push_cast; field_simp
  · have e := (KleinOctantParityProfiles.ports (alpha G 0) (beta 0) (T 0) (s 0)).1
    change _*(1-(num (alpha G 0) (beta 0) (s 0) _:ℚ)/_)=_
    rw [e]
    simp only [alpha,beta,pow_zero,mul_one]
    push_cast; field_simp; ring


end D5.S3.Geometry.AngularReadouts.KleinOctantParityChain
