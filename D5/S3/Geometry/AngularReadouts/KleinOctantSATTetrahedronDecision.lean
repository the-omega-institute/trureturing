/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A division-free signed-integer checker for six binary numerator-denominator pairs decides exact real realizability, rejecting zero denominators. All three comparisons use fixed-degree integer expressions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGram

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronDecision
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronGram

def check (L : Lengths ℤ) : Bool :=
  decide (0≤first (doubled L)) && decide (0 ≤ second (doubled L)) && decide (0≤third (doubled L))

theorem check_iff (L : Lengths ℤ) : check L=true ↔ ∃ D : Spokes ℝ, squared D=fun k => (L k:ℝ) := by
  rw [real_iff]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,admissible]
  simp [first,second,third,doubled] at *
  constructor <;> intro h
  · obtain ⟨⟨a,b⟩,c⟩ := h
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩
  · obtain ⟨a,b,c⟩ := h
    exact ⟨⟨by exact_mod_cast a,by exact_mod_cast b⟩,by exact_mod_cast c⟩

def denominator (d : Fin 6 → ℕ) : ℤ := ∏ k, (d k:ℤ)
def numerator (n : Lengths ℤ) (d : Fin 6 → ℕ) (k : Fin 6) : ℤ := n k * ∏ j ∈ Finset.univ.erase k, (d j:ℤ)

def accepts (n : Lengths ℤ) (d : Fin 6 → ℕ) : Bool :=
  decide (∀ k, 0<d k) && check (numerator n d)

theorem clear (n : Lengths ℤ) (d : Fin 6 → ℕ) (hd : ∀ k, 0<d k) (k : Fin 6) :
    (numerator n d k:ℝ)=(denominator d:ℝ)*((n k:ℝ)/(d k:ℝ)) := by
  have eq : (d k:ℤ)*(∏ j ∈ Finset.univ.erase k, (d j:ℤ))=denominator d :=
    Finset.mul_prod_erase _ (fun j => (d j:ℤ)) (Finset.mem_univ k)
  rw [←eq,numerator]
  push_cast
  field_simp [(Nat.cast_pos (α:=ℝ)).2 (hd k) |>.ne']

private theorem dilate (D : Spokes ℝ) (r : ℝ) :
    squared (fun i k => r*D i k)=fun k => r^2*squared D k := by
  funext k
  fin_cases k <;> simp [squared,KleinOctantSATCoordinateClearing.pair,Fin.sum_univ_three] <;> ring

theorem positive_scale (L : Lengths ℝ) {s : ℝ} (hs : 0<s) :
    (∃ D : Spokes ℝ, squared D=fun k => s*L k) ↔ ∃ D : Spokes ℝ, squared D=L := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨_,(dilate D (Real.sqrt s⁻¹)).trans ?_⟩
    rw [Real.sq_sqrt (inv_pos.mpr hs).le,h]
    funext k
    simp [hs.ne']
  · rintro ⟨D,rfl⟩
    exact ⟨_,by rw [←Real.sq_sqrt hs.le]; exact dilate D _⟩

theorem accepts_iff (n : Lengths ℤ) (d : Fin 6 → ℕ) :
    accepts n d=true ↔ (∀ k, 0<d k) ∧ ∃ D : Spokes ℝ, squared D=fun k => (n k:ℝ)/(d k:ℝ) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,check_iff]
  apply and_congr_right
  intro hd
  have pos : 0<denominator d := Finset.prod_pos (fun j _ => Int.natCast_pos.mpr (hd j))
  simp_rw [clear n d hd]
  exact positive_scale _ (by exact_mod_cast pos)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronDecision
