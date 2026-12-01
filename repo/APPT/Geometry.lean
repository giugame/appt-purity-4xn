import APPT.Support
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace APPT
abbrev V := Fin 20 → ℝ
abbrev Z := Fin 16 → ℝ
def first {K : Type} (x : Fin 20 → K) (i : Fin 16) := x ⟨i.val, by omega⟩
def L0 {K : Type} [Ring K] (z : Fin 16 → K) : K := (-1) * z 0 + (-1) * z 1 + (-1) * z 2 + (-1) * z 3 + (-1) * z 4 + (-1) * z 5 + (-1) * z 6 + (-1) * z 7 + (-1) * z 8 + (-1) * z 9 + (-1) * z 10 + (-1) * z 11 + (-1) * z 12 + (1) * z 14 + (2) * z 15
def L1 {K : Type} [Ring K] (z : Fin 16 → K) : K := (-1) * z 0 + (-2) * z 1 + (-3) * z 2 + (-4) * z 3 + (-5) * z 4 + (-6) * z 5 + (-5) * z 6 + (-4) * z 7 + (-3) * z 8 + (-2) * z 9 + (-1) * z 10 + (1) * z 12 + (2) * z 13 + (3) * z 14 + (4) * z 15
def L2 {K : Type} [Ring K] (z : Fin 16 → K) : K := (-81) * z 0 + (-99) * z 1 + (-117) * z 2 + (-117) * z 3 + (-117) * z 4 + (-117) * z 5 + (-117) * z 6 + (-117) * z 7 + (-117) * z 8 + (-117) * z 9 + (-113) * z 10 + (-95) * z 11 + (-77) * z 12 + (4) * z 13 + (85) * z 14 + (166) * z 15
def L3 {K : Type} [Ring K] (z : Fin 16 → K) : K := (-99) * z 0 + (-165) * z 1 + (-219) * z 2 + (-230) * z 3 + (-239) * z 4 + (-245) * z 5 + (-244) * z 6 + (-238) * z 7 + (-229) * z 8 + (-218) * z 9 + (-182) * z 10 + (-128) * z 11 + (-62) * z 12 + (19) * z 13 + (118) * z 14 + (239) * z 15
def Kernel {K : Type} [Ring K] (x : Fin 20 → K) : Prop := x 16 = L0 (first x) ∧ x 17 = L1 (first x) ∧ x 18 = L2 (first x) ∧ x 19 = L3 (first x)
def ray (j : Fin 225) (i : Fin 20) : ℝ := entry j i
def iray (j : Fin 225) (i : Fin 20) : ℤ := entry j i
instance (j : Fin 225) : Decidable (Kernel (iray j)) := by unfold Kernel; infer_instance
theorem tables_valid : ∀ j : Fin 225, Kernel (iray j) := by decide
theorem ray_valid (j : Fin 225) : Kernel (ray j) := by
  have h := tables_valid j
  unfold Kernel at *
  simp only [L0,L1,L2,L3,first,iray] at h
  simp only [L0,L1,L2,L3,first,ray]
  exact_mod_cast h
theorem ray_nonempty : ∀ j : Fin 225, ∃ i : Fin 20, 0 < entry j i := by decide
theorem subtract_closed {x : V} (hx : Kernel x) (j : Fin 225) (t : ℝ) :
    Kernel (fun i => x i - t * ray j i) := by
  rcases hx with ⟨a,b,c,d⟩
  rcases ray_valid j with ⟨e,f,g,h⟩
  refine ⟨?_,?_,?_,?_⟩
  · change x 16 - t * ray j 16 = _
    rw [a,e]
    simp only [L0,first]; ring
  · change x 17 - t * ray j 17 = _
    rw [b,f]
    simp only [L1,first]; ring
  · change x 18 - t * ray j 18 = _
    rw [c,g]
    simp only [L2,first]; ring
  · change x 19 - t * ray j 19 = _
    rw [d,h]
    simp only [L3,first]; ring
def extend (z : Z) (i : Fin 20) : ℝ :=
  if h : i.val < 16 then z ⟨i.val,h⟩ else if i=16 then L0 z else if i=17 then L1 z else if i=18 then L2 z else L3 z
theorem restrict_extend (z : Z) : first (extend z) = z := by
  funext i; simp [first,extend,i.isLt]
theorem extend_valid (z : Z) : Kernel (extend z) := by
  unfold Kernel; rw [restrict_extend]; exact ⟨rfl,rfl,rfl,rfl⟩
theorem feasible_hits (x : V) (hx : Kernel x) (hn : ∀ i, 0 ≤ x i)
    (hp : 0 < x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19) : Hits (fun i => 0 < x i) := by
  rcases hx with ⟨a,b,c,d⟩
  change x 16 = (-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7 + (-1) * x 8 + (-1) * x 9 + (-1) * x 10 + (-1) * x 11 + (-1) * x 12 + (1) * x 14 + (2) * x 15 at a
  change x 17 = (-1) * x 0 + (-2) * x 1 + (-3) * x 2 + (-4) * x 3 + (-5) * x 4 + (-6) * x 5 + (-5) * x 6 + (-4) * x 7 + (-3) * x 8 + (-2) * x 9 + (-1) * x 10 + (1) * x 12 + (2) * x 13 + (3) * x 14 + (4) * x 15 at b
  change x 18 = (-81) * x 0 + (-99) * x 1 + (-117) * x 2 + (-117) * x 3 + (-117) * x 4 + (-117) * x 5 + (-117) * x 6 + (-117) * x 7 + (-117) * x 8 + (-117) * x 9 + (-113) * x 10 + (-95) * x 11 + (-77) * x 12 + (4) * x 13 + (85) * x 14 + (166) * x 15 at c
  change x 19 = (-99) * x 0 + (-165) * x 1 + (-219) * x 2 + (-230) * x 3 + (-239) * x 4 + (-245) * x 5 + (-244) * x 6 + (-238) * x 7 + (-229) * x 8 + (-218) * x 9 + (-182) * x 10 + (-128) * x 11 + (-62) * x 12 + (19) * x 13 + (118) * x 14 + (239) * x 15 at d
  constructor
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h15,h17⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h15,h17]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h16,h17⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h16,h17]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h17,h18⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h17,h18]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h16,h19⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h16,h19]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h13,h14,h15⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h13,h14,h15]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h14,h15,h18⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h14,h15,h18]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h14,h15,h19⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h14,h15,h19]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h0,h12,h13,h16⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h0,h12,h13,h16]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h0,h11,h12,h13,h18⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h0,h11,h12,h13,h18]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h3,h4,h5,h6,h7,h17⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h3,h4,h5,h6,h7,h17]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h19⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h19]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h0,h1,h2,h8,h9,h10,h11,h12,h13,h14,h19⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h0,h1,h2,h8,h9,h10,h11,h12,h13,h14,h19]
  · apply Classical.byContradiction; intro bad
    push_neg at bad
    rcases bad with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h18⟩
    linarith only [hp,a,b,c,d,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h18]
theorem positive_mass (x : V) (hn : ∀ i, 0 ≤ x i) (hz : x ≠ 0) :
    0 < x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 := by
  by_contra! h; apply hz; funext i; change x i = 0
  fin_cases i
  · change x 0 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 1 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 2 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 3 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 4 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 5 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 6 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 7 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 8 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 9 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 10 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 11 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 12 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 13 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 14 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 15 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 16 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 17 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 18 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
  · change x 19 = 0; linarith only [h,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19]
end APPT
