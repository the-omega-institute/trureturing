/- GID: D5/S3/Geometry/AngularReadouts/TetrahedralFanWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TetrahedralFanWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consecutive unimodular tetrahedra tile a Euclidean tetrahedron, and summing their boundary face labels realizes all mod-nine windows on a common triangulation. -/
import D5.S3.Geometry.AngularReadouts.PrefixWindowCochain
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.AngularReadouts.TetrahedralFanWindows
open PrefixWindowCochain FreeSlotPrefixSum IntervalSlotReader IntervalTape SlotCompletion
set_option autoImplicit false

/-- Four barycentric weights for A=(0,0,0), B=(0,0,1), vᵤ=(1,u,0), vᵥ=(1,v,0). -/
def tetra (u v : ℕ) (x y z : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a+b+c+d=1 ∧
    x=c+d ∧ y=u*c+v*d ∧ z=b

private def sector (u v : ℕ) (x y z : ℝ) : Prop :=
  0≤x ∧ 0≤z ∧ x+z≤1 ∧ (u:ℝ)*x≤y ∧ y≤(v:ℝ)*x

private theorem barycentric {u v : ℕ} (h : u<v) (x y z : ℝ) :
    tetra u v x y z ↔ sector u v x y z := by
  have uv : (u:ℝ)<v := by exact_mod_cast h
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,sum,rfl,rfl,rfl⟩
    exact ⟨add_nonneg hc hd,hb,by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr uv.le) hd],
      by nlinarith [mul_nonneg (sub_nonneg.mpr uv.le) hc]⟩
  · rintro ⟨hx,hz,cap,lo,hi⟩
    let d := (y-u*x)/(v-u)
    have pos : 0<(v:ℝ)-u := sub_pos.mpr uv
    have hd : 0≤d := div_nonneg (sub_nonneg.mpr lo) pos.le
    have dx : d≤x := (div_le_iff₀ pos).mpr (by nlinarith)
    have val : d*(v-u)=y-u*x := div_mul_cancel₀ _ pos.ne'
    exact ⟨1-x-z,z,x-d,d,by linarith,hz,sub_nonneg.mpr dx,hd,by ring,by ring,by nlinarith,rfl⟩

/-- A consecutive interval of cells fills precisely the large tetrahedron.
    Setting z to zero gives the corresponding boundary triangle. -/
theorem tiling (a k : ℕ) (x y z : ℝ) :
    tetra a (a+k+1) x y z ↔ ∃ i : ℕ, a ≤ i ∧ i < a+k+1 ∧ tetra i (i+1) x y z := by
  simp_rw [barycentric (by omega : a<a+k+1),barycentric (Nat.lt_succ_self _)]
  constructor
  · induction k with
    | zero => exact fun ht => ⟨a,by omega,by omega,by simpa using ht⟩
    | succ k ih =>
      rintro ⟨hx,hz,cap,lo,hi⟩
      by_cases left : y≤((a+k+1:ℕ):ℝ)*x
      · obtain ⟨i,ai,ik,ht⟩ := ih ⟨hx,hz,cap,lo,left⟩
        exact ⟨i,ai,by omega,ht⟩
      · exact ⟨a+k+1,by omega,by omega,hx,hz,cap,(not_le.mp left).le,hi⟩
  · rintro ⟨i,ai,ik,hx,hz,cap,lo,hi⟩
    have lb : (a:ℝ) ≤ i := by exact_mod_cast ai
    have ub : ((i+1:ℕ):ℝ)≤((a+k+1:ℕ):ℝ) := by exact_mod_cast ik
    exact ⟨hx,hz,cap,(mul_le_mul_of_nonneg_right lb hx).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right ub hx)⟩

/-- Adjacent cells intersect on their common face; cells separated by at
    least one other cell intersect only on the common edge AB. -/
theorem meeting {i j : ℕ} (ij : i<j) {x y z : ℝ}
    (hi : tetra i (i+1) x y z) (hj : tetra j (j+1) x y z) :
    (x=0 ∧ y=0) ∨ (j=i+1 ∧ y=(j:ℝ)*x) := by
  obtain ⟨hx,_,_,low,upper⟩ := (barycentric (Nat.lt_succ_self _) ..).mp hi
  obtain ⟨_,_,_,lower,_⟩ := (barycentric (Nat.lt_succ_self _) ..).mp hj
  by_cases zero : x=0
  · exact Or.inl ⟨zero,by subst x; simp_all; linarith⟩
  · right
    have same : j=i+1 := by
      by_contra far
      have gap : ((i+1:ℕ):ℝ)<j := by exact_mod_cast (show i+1<j by omega)
      exact (not_lt_of_ge (lower.trans upper)) (mul_lt_mul_of_pos_right gap (lt_of_le_of_ne hx (Ne.symm zero)))
    exact ⟨same,le_antisymm (by simpa [← same] using upper) lower⟩

variable {n : ℕ}
abbrev Faces (n : ℕ) := Omega.SimplicialCoboundary.C2 (Vertex n) (Fin 9)

/-- Sum the oriented side faces of consecutive actual cells. -/
def strip (f : Faces n) (l : ℕ) : ℕ → Fin 9
  | 0 => 0
  | k+1 => strip f l k + sideRead f (cut n (l+k)) (cut n (l+k+1))

theorem strip_value (f : Faces n) (flat : ∀ i : Fin n, flatCell f i.castSucc i.succ)
    (l k : ℕ) (bound : l+k≤n) :
    strip f l k=prefixRead f (cut n (l+k))-prefixRead f (cut n l) := by
  induction k with
  | zero => simp [strip]
  | succ k ih =>
    let i : Fin n := ⟨l+k,by omega⟩
    have left : cut n (l+k)=i.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have right : cut n (l+k+1)=i.succ := Fin.ext (Nat.min_eq_left bound)
    simp only [← Nat.add_assoc l k 1]
    rw [strip,ih (by omega),left,right,flat_difference _ _ _ (flat i)]
    abel

def readsFan (f : Faces n) (a : Fin n → Gate) (ws : List Window) : Prop :=
  prefixRead f 0=1 ∧
  (∀ i : Fin n, flatCell f i.castSucc i.succ ∧ sideRead f i.castSucc i.succ=modNine (a i)) ∧
  ∀ w ∈ ws, 1 + strip f (min w.first n) (min (max w.last w.first) n - min w.first n)
    = IntervalRayColoring.obs w.color

private theorem surface (f : Faces n) (flat : ∀ i : Fin n, flatCell f i.castSucc i.succ) (w : Window) :
    (1 + strip f (min w.first n) (min (max w.last w.first) n - min w.first n)
      = IntervalRayColoring.obs w.color) ↔ endpoint (prefixRead f) w := by
  have le : min w.first n ≤ min (max w.last w.first) n := min_le_min_right _ (le_max_right ..)
  rw [strip_value f flat _ _ (by omega),Nat.add_sub_of_le le]
  simp [endpoint,cut,add_assoc,sub_eq_add_neg]

theorem fan_witness (a : Fin n → Gate) (ws : List Window) :
    readsFan (marking (trace a)) a ws ↔ tests (List.ofFn a) ws := by
  have all := canonical_flat (trace a)
  have spine : prefixRead (marking (trace a)) = trace a := funext (prefix_eq _)
  have localData := (canonical_reads a []).mpr (by intro _ h; cases h)
  rw [← checked,readsFan]
  simp only [localData.1,localData.2.1,implies_true,true_and,surface _ (fun i => all i.castSucc i.succ),spine]

/-- Extra edge or face labels cannot make a rejected gate record feasible. -/
theorem fan_recover (f : Faces n) (a : Fin n → Gate) (ws : List Window) (ok : readsFan f a ws) :
    prefixRead f = trace a ∧ tests (List.ofFn a) ws := by
  obtain ⟨root,steps,wins⟩ := ok
  have flat := fun i => (steps i).1
  have spine : prefixRead f = trace a := (fixed_path a _).mp ⟨root,fun i =>
    (advance ..).mpr ((flat_difference f _ _ (flat i)).symm.trans (steps i).2)⟩
  refine ⟨spine,(checked ..).mp (fun w hw => ?_)⟩
  rw [← spine]
  exact (surface f flat w).mp (wins w hw)

theorem fan_exists (a : Fin n → Gate) (ws : List Window) :
    (∃ f, readsFan f a ws) ↔ tests (List.ofFn a) ws :=
  ⟨fun ⟨f,h⟩ => (fan_recover f a ws h).2,fun h => ⟨_,(fan_witness a ws).mpr h⟩⟩

open scoped Classical in
theorem fan_polynomial (m : ℕ) (ws : List Window) :
    FreeSlotPolynomial.unrestricted (3*m) (SlotVisibleFrame.compile m ws) =
      ∑ a : Fin (3*m) → Gate,
        (if readsFan (marking (trace a)) a (SlotVisibleFrame.compile m ws) then
          ∏ i, MvPolynomial.X (R:=ℚ) (i,FreeSlotPolynomial.name (slot (a i))) else 0) := by
  classical
  rw [guarded_polynomial]
  simp_rw [fan_witness,canonical_reads]

/-- For interleaved endpoints, the two boundary patches share a point in
    both relative interiors, even though their endpoint pairs are distinct. -/
theorem crossing_interiors {a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ a*x < y ∧ y < c*x ∧ b*x < y ∧ y < d*x := by
  have h₁ : (a:ℝ) < b := by exact_mod_cast ab
  have h₂ : (b:ℝ) < c := by exact_mod_cast bc
  have h₃ : (c:ℝ) < d := by exact_mod_cast cd
  exact ⟨1/2,(b+c)/4,by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith⟩

end D5.S3.Geometry.AngularReadouts.TetrahedralFanWindows
