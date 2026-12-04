/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseGenerators
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseParameters

namespace Rozman

private def involutiveAut {n : ℕ} {a s : ZMod n}
    (f : Vertex n → Vertex n) (hf : Function.Involutive f)
    (hp : ∀ x i, ∃ j, f (port a s x i) = port a s (f x) j) : Aut (rose a s) := by
  let e : Equiv.Perm (Vertex n) := ⟨f, f, hf, hf⟩
  exact ⟨e, portAction e hp hp⟩

def reflectionMap {n : ℕ} (a : ZMod n) (x : Vertex n) : Vertex n :=
  (x.1, if x.1 then -a - x.2 else -x.2)

def reflection {n : ℕ} (a s : ZMod n) : Aut (rose a s) :=
  involutiveAut (reflectionMap a)
    (by rintro ⟨d, i⟩; cases d <;> simp [reflectionMap])
    (by
      rintro ⟨d, x⟩ i
      cases d <;> fin_cases i
      · exact ⟨1, by simp [reflectionMap, port]; ring⟩
      · exact ⟨0, by simp [reflectionMap, port]; ring⟩
      · exact ⟨3, by simp [reflectionMap, port]; ring⟩
      · exact ⟨2, by simp [reflectionMap, port]; ring⟩
      · exact ⟨1, by simp [reflectionMap, port]; ring⟩
      · exact ⟨0, by simp [reflectionMap, port]; ring⟩
      · exact ⟨3, by simp [reflectionMap, port]; ring⟩
      · exact ⟨2, by simp [reflectionMap, port]; ring⟩)

@[simp] theorem reflection_apply {n : ℕ} (a s : ZMod n) (x : Vertex n) :
    (reflection a s).val x = reflectionMap a x := rfl

def exchangeMap {n : ℕ} (s : ZMod n) (x : Vertex n) : Vertex n := (!x.1, -s * x.2)

def exchange {n : ℕ} (a s : ZMod n) (hs : s * s = 1) (ha : s * a = a) : Aut (rose a s) :=
  involutiveAut (exchangeMap s)
    (by
      rintro ⟨d, i⟩
      simp [exchangeMap]
      linear_combination i * hs)
    (by
      rintro ⟨d, x⟩ i
      cases d <;> fin_cases i
      · exact ⟨1, by simp [exchangeMap, port]; ring⟩
      · exact ⟨0, by simp [exchangeMap, port]; ring⟩
      · exact ⟨2, by simp [exchangeMap, port]⟩
      · exact ⟨3, by simp [exchangeMap, port]; linear_combination ha⟩
      · exact ⟨1, by simp [exchangeMap, port]; linear_combination -hs⟩
      · exact ⟨0, by simp [exchangeMap, port]; linear_combination hs⟩
      · exact ⟨2, by simp [exchangeMap, port]⟩
      · exact ⟨3, by simp [exchangeMap, port]; linear_combination -ha⟩)

@[simp] theorem exchange_apply {n : ℕ} (a s : ZMod n) (hs : s * s = 1) (ha : s * a = a)
    (x : Vertex n) : (exchange a s hs ha).val x = exchangeMap s x := rfl

def index3 {n : ℕ} (h : 3 ∣ n) : ZMod n →+* ZMod 3 :=
  ZMod.castHom h _

/-- Wilson's `σ` after simultaneous index inversion. -/
def sigmaMap {n : ℕ} (h : 3 ∣ n) (q : ZMod n) (x : Vertex n) : Vertex n :=
  let i := x.2
  let r := index3 h i
  if x.1 then
    if r = 0 then (false, i - 1)
    else if r = 2 then (false, i - q - 1)
    else (true, i - 2*q)
  else
    if r = 0 then (false, i)
    else if r = 2 then (true, i + 1)
    else (true, i + q + 1)

private theorem zmod3_steps :
    (-1 : ZMod 3) = 2 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 ∧
    (0 : ZMod 3) - 2 = 1 ∧ (1 : ZMod 3) - 2 = 2 ∧ (2 : ZMod 3) - 1 = 1 ∧
    (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 2 = 1 ∧
    (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 0 ∧
    (1 : ZMod 3) ≠ 0 := by decide

private theorem sigma_involutive {n : ℕ} (h : 3 ∣ n) (q : ZMod n)
    (hq : index3 h q = 0) (h4 : 4*q = 0) : Function.Involutive (sigmaMap h q) := by
  rintro ⟨d, i⟩
  have hr : index3 h i = 0 ∨ index3 h i = 1 ∨ index3 h i = 2 :=
    (by decide : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2) _
  rcases zmod3_steps with ⟨h1,h2,h3,h4',h5,h6,h7,h8,h9,h10,h11,h12⟩
  rcases hr with hr | hr | hr <;> cases d <;>
    simp [sigmaMap, map_add, map_sub, map_mul, hq, hr, h1,h2,h3,h4',h5,h6,h7,h8,h9,h10,h11,h12] <;>
    solve | ring | linear_combination -h4

private def sigmaPortIndex (d : Bool) (r : ZMod 3) : Fin 4 → Fin 4 :=
  if d then
    if r = 0 then ![3, 1, 0, 2]
    else if r = 2 then ![0, 2, 3, 1]
    else ![2, 3, 0, 1]
  else
    if r = 0 then ![3, 2, 1, 0]
    else if r = 2 then ![2, 1, 3, 0]
    else ![0, 3, 1, 2]

def sigma {n : ℕ} (h : 3 ∣ n) (q : ZMod n) (hq : index3 h q = 0) (h4 : 4*q = 0) :
    Aut (rose (-q-2) (1-q)) :=
  involutiveAut (sigmaMap h q) (sigma_involutive h q hq h4)
    (by
      rintro ⟨d, i⟩ j
      have hr : index3 h i = 0 ∨ index3 h i = 1 ∨ index3 h i = 2 :=
        (by decide : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2) _
      rcases zmod3_steps with ⟨h1,h2,h3,h4',h5,h6,h7,h8,h9,h10,h11,h12⟩
      refine ⟨sigmaPortIndex d (index3 h i) j, ?_⟩
      rcases hr with hr | hr | hr <;> cases d <;> fin_cases j <;>
        simp [port, sigmaMap, sigmaPortIndex, map_add, map_sub, map_neg, map_ofNat,
          hq, hr, h1,h2,h3,h4',h5,h6,h7,h8,h9,h10,h11,h12] <;>
        first | (ring; done) | linear_combination h4 | linear_combination -h4)

@[simp] theorem sigma_apply {n : ℕ} (h : 3 ∣ n) (q : ZMod n) (hq : index3 h q = 0)
    (h4 : 4*q = 0) (x : Vertex n) : (sigma h q hq h4).val x = sigmaMap h q x := rfl

end Rozman
