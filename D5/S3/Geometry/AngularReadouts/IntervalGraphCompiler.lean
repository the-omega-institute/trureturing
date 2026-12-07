/- GID: D5/S3/Geometry/AngularReadouts/IntervalGraphCompiler
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalGraphCompiler
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit graph-to-window compiler has exactly two records per vertex and edge for each proper coloring, and none for an improper coloring. -/
import D5.S3.Geometry.AngularReadouts.IntervalFiber

namespace D5.S3.Geometry.AngularReadouts.IntervalGraphCompiler
open IntervalFiber IntervalTape IntervalRecordCount IntervalRayColoring
set_option autoImplicit false

def mark (i : ℕ) := 6*i+6
def vertices : ℕ → List Window
  | 0 => []
  | i+1 => vertices i ++ bridge (6*i)

def pins (c : ℕ → Fin 3) : ℕ → List Pin
  | 0 => []
  | i+1 => pins c i ++ [(mark i,c i)]

private theorem pin_mem (c : ℕ → Fin 3) {i n : ℕ} (h : i < n) :
    (mark i,c i) ∈ pins c n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · simp [pins,he]
    · exact List.mem_append_left _ (ih (by omega))

def vertexEnd (c : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => 0
  | i+1 => c i

private theorem vertex_fiber (c : ℕ → Fin 3) (n : ℕ) :
    Nonempty (Fiber (6*n) (vertices n) (pins c n) (vertexEnd c n) (2^n)) := by
  induction n with
  | zero => exact ⟨start⟩
  | succ i ih =>
    obtain ⟨f⟩ := ih
    simpa only [Nat.mul_succ,pow_succ,vertices,pins,vertexEnd,mark] using vertex f (c i)

abbrev Edge (n : ℕ) := Fin n × Fin n

def length {n : ℕ} (es : List (Edge n)) := 6*n+7*es.length

/-- Emit edges in reverse list order, so adding a head appends four windows. -/
def compile {n : ℕ} : List (Edge n) → List Window
  | [] => vertices n
  | e::es => compile es ++ edgeChecks (length es) (mark e.1) (mark e.2) 0

def finish {n : ℕ} (c : ℕ → Fin 3) : List (Edge n) → Fin 3
  | [] => vertexEnd c n
  | e::_ => c e.2 + 2

def proper {n : ℕ} (c : ℕ → Fin 3) (es : List (Edge n)) :=
  ∀ e ∈ es, c e.1 ≠ c e.2

instance {n : ℕ} (c : ℕ → Fin 3) (es : List (Edge n)) : Decidable (proper c es) :=
  inferInstanceAs (Decidable (∀ e ∈ es, c e.1 ≠ c e.2))

theorem compiled_fiber {n : ℕ} (c : ℕ → Fin 3) (es : List (Edge n)) :
    Nonempty (Fiber (length es) (compile es) (pins c n) (finish c es)
      (if proper c es then 2^(n+es.length) else 0)) := by
  induction es with
  | nil => simpa [length,compile,finish,proper] using vertex_fiber c n
  | cons e es ih =>
    obtain ⟨f⟩ := ih
    have h := edge f (pin_mem c e.1.isLt) (pin_mem c e.2.isLt) 0
    have diff : c e.2 - c e.1 = 0 ↔ c e.1 = c e.2 := by
      rw [sub_eq_zero]; exact eq_comm
    have hp : proper c (e::es) ↔ c e.1 ≠ c e.2 ∧ proper c es := by simp [proper]
    have slots : length (e::es) = length es + 7 := by simp [length,Nat.mul_succ,Nat.add_assoc]
    have exp : n+(e::es).length = (n+es.length)+1 := by simp [Nat.add_assoc]
    have multiplicity :
        (if proper c es then 2^(n+es.length) else 0) *
          (2 * (if c e.2 - c e.1 = 0 then 0 else 1)) =
        (if proper c (e::es) then 2^(n+(e::es).length) else 0) := by
      simp only [hp,exp,pow_succ,diff]
      by_cases ok : proper c es <;> by_cases same : c e.1 = c e.2 <;> simp [ok,same]
    rw [slots,← multiplicity]
    simpa only [compile,finish,sub_zero] using h

theorem window_count {n : ℕ} (es : List (Edge n)) : (compile es).length=2*n+4*es.length := by
  have v (k : ℕ) : (vertices k).length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [vertices,bridge,ih,Nat.mul_succ]
  induction es with
  | nil => simp [compile,v]
  | cons e es ih => simp [compile,edgeChecks,bridge,ih,Nat.mul_succ,Nat.add_assoc]

private theorem agrees_iff (xs : List Bool) (c : ℕ → Fin 3) (n : ℕ) :
    agrees (pins c n) xs ↔ ∀ i < n, pref xs (mark i)=c i := by
  induction n with
  | zero => simp [agrees,pins]
  | succ n ih =>
    constructor
    · intro h i hi
      exact h _ (pin_mem c hi)
    · intro h p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact ih.mpr (fun i hi => h i (by omega)) p hp
      · obtain rfl := List.mem_singleton.mp hp
        exact h n (by omega)

/-- The members are the actual Boolean lists passing all compiled windows,
    with vertex colors read directly at their six-frame boundaries. -/
theorem record_count {n : ℕ} (c : ℕ → Fin 3) (es : List (Edge n)) :
    ∃ tapes : Finset (List Bool),
      (∀ xs, xs ∈ tapes ↔ xs.length=length es ∧ passes (compile es) xs ∧
        ∀ i < n, pref xs (mark i)=c i) ∧
      tapes.card = if proper c es then 2^(n+es.length) else 0 := by
  obtain ⟨f⟩ := compiled_fiber c es
  exact ⟨f.tapes,fun xs => (f.exact_mem xs).trans (by rw [agrees_iff]),f.exact_card⟩

abbrev Coloring (n : ℕ) := Fin n → Fin 3

def decode {n : ℕ} (xs : List Bool) : Coloring n := fun i => pref xs (mark i)

private def extend {n : ℕ} (c : Coloring n) (i : ℕ) : Fin 3 :=
  if h : i < n then c ⟨i,h⟩ else 0

def Proper {n : ℕ} (c : Coloring n) (es : List (Edge n)) :=
  ∀ e ∈ es, c e.1 ≠ c e.2

instance {n : ℕ} (c : Coloring n) (es : List (Edge n)) : Decidable (Proper c es) :=
  inferInstanceAs (Decidable (∀ e ∈ es, c e.1 ≠ c e.2))

private theorem proper_extend {n : ℕ} (c : Coloring n) (es : List (Edge n)) :
    proper (extend c) es ↔ Proper c es := by simp [proper,Proper,extend]

/-- Enumerate all accepted fixed-length Boolean records. -/
noncomputable def accepted {n : ℕ} (es : List (Edge n)) : Finset (List Bool) := by
  classical
  exact ((Finset.univ : Finset (Fin (length es) → Bool)).image List.ofFn).filter (passes (compile es))

theorem mem_accepted {n : ℕ} (es : List (Edge n)) (xs : List Bool) :
    xs ∈ accepted es ↔ xs.length=length es ∧ passes (compile es) xs := by
  classical
  simp only [accepted,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,rfl⟩
    simp
  · intro h
    obtain ⟨v,hv⟩ := represent h
    exact ⟨v,hv.symm⟩

/-- Summing the disjoint fibers counts each physical record once. -/
theorem total_count {n : ℕ} (es : List (Edge n)) :
    (accepted es).card =
      ((Finset.univ : Finset (Coloring n)).filter (fun c => Proper c es)).card * 2^(n+es.length) := by
  classical
  have eq_card (c : Coloring n) :
      ((accepted es).filter (fun xs => decode xs=c)).card =
        if Proper c es then 2^(n+es.length) else 0 := by
    obtain ⟨ts,hm,hc⟩ := record_count (extend c) es
    have same : ((accepted es).filter (fun xs => decode xs=c)) = ts := by
      ext xs
      rw [Finset.mem_filter,mem_accepted,hm,and_assoc]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      constructor
      · intro h i hi
        simpa [decode,extend,hi] using congrFun h ⟨i,hi⟩
      · intro h
        funext i
        simpa [decode,extend] using h i i.isLt
    rw [same,hc]
    simp only [proper_extend]
  calc
    _ = ∑ c : Coloring n, ((accepted es).filter (fun xs => decode xs=c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ c : Coloring n, (if Proper c es then 2^(n+es.length) else 0) :=
      Finset.sum_congr rfl (fun c _ => eq_card c)
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- A graph is 3-colorable exactly when the compiled windows admit a record. -/
theorem feasible_iff {n : ℕ} (es : List (Edge n)) :
    (∃ xs, xs.length=length es ∧ passes (compile es) xs) ↔ ∃ c : Coloring n, Proper c es := by
  classical
  have recorded : (∃ xs, xs.length=length es ∧ passes (compile es) xs) ↔
      0 < (accepted es).card := by
    simp only [Finset.card_pos,Finset.Nonempty,mem_accepted]
  rw [recorded,total_count,Nat.mul_pos_iff_of_pos_right (by positivity),Finset.card_pos]
  simp [Finset.Nonempty]

end D5.S3.Geometry.AngularReadouts.IntervalGraphCompiler
