import APPT.Complete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace APPT
open scoped BigOperators

/-- A full gap vector is encoded by its compressed vector and the entries
of its middle block. Their sum must equal compressed coordinate 5. -/
abbrev Expanded (p : Nat) := Z × (Fin (p+1) → ℝ)
def atSlot {p : Nat} (i : Fin (p+1)) (z : Z) : Expanded p :=
  (z,fun k => if k=i then z 5 else 0)
inductive LiftHull (p : Nat) : Expanded p → Prop
  | zero : LiftHull p 0
  | gen (i : Fin (p+1)) (j : Fin 225) : LiftHull p (atSlot i (first (ray j)))
  | add {x y} : LiftHull p x → LiftHull p y → LiftHull p (x+y)
  | scale {x} (t : ℝ) : 0≤t → LiftHull p x → LiftHull p (t • x)

private theorem vertexwise {p} (i : Fin (p+1)) {z : Z}
    (h : Hull (fun j => first (ray j)) z) : LiftHull p (atSlot i z) := by
  induction h with
  | zero =>
    have hz : atSlot i (0:Z)=0 := by ext k <;> simp [atSlot]
    rw [hz]; exact .zero
  | @addRay y hy j t ht ih =>
    have h := LiftHull.add ih (LiftHull.scale t ht (.gen i j))
    convert h using 1
    apply Prod.ext
    · rfl
    · funext k; by_cases e : k=i <;> simp [atSlot,e,smul_eq_mul]

private theorem sum_in {p} (s : Finset (Fin (p+1))) (f : Fin (p+1) → Expanded p)
    (h : ∀ i, LiftHull p (f i)) : LiftHull p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LiftHull.zero (p:=p))
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact .add (h k) ih

theorem expanded_complete {p : Nat} (z : Z) (m : Fin (p+1) → ℝ)
    (hz : ∀ i, 0≤z i) (hm : ∀ i, 0≤m i) (total : ∑ i, m i=z 5)
    (a : 0≤L0 z) (b : 0≤L1 z) (c : 0≤L2 z) (d : 0≤L3 z) : LiftHull p (z,m) := by
  classical
  have h := cone_complete z hz a b c d
  by_cases zero : z 5=0
  · have each (i) : m i=0 := by
      have le := Finset.single_le_sum (s:=Finset.univ) (fun j _ => hm j) (Finset.mem_univ i)
      exact le_antisymm (by linarith) (hm i)
    have eq : (z,m)=atSlot (0 : Fin (p+1)) z := by
      apply Prod.ext
      · rfl
      · funext i; simp [atSlot,each,zero]
    rw [eq]; exact vertexwise _ h
  · let w := fun i => m i / z 5
    have sumw : ∑ i,w i=1 := by
      simp only [w,div_eq_mul_inv,← Finset.sum_mul,total,mul_inv_cancel₀ zero]
    let f := fun i => w i • atSlot i z
    have H := sum_in Finset.univ f (fun i =>
      LiftHull.scale (w i) (div_nonneg (hm i) (hz 5)) (vertexwise i h))
    have eq : (∑ i, f i)=(z,m) := by
      apply Prod.ext
      · funext k
        change (∑ i, f i).1 k=z k
        simp [f,atSlot,Prod.fst_sum,Finset.sum_apply,smul_eq_mul,← Finset.sum_mul,sumw]
      · funext k
        change (∑ i, f i).2 k=m k
        simp [f,atSlot,Prod.snd_sum,Finset.sum_apply,smul_eq_mul,mul_ite,w,zero]
    rwa [eq] at H
end APPT
