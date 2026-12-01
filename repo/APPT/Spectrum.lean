import APPT.Bounds
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace APPT
def weights16 (j : Fin 225) : List Int :=
  let gaps := ((rows[j.val]!).toList.take 16).map Int.ofNat
  (List.range 16).map fun i => (gaps.drop i).sum

/-- The actual ordered unnormalized lifted spectrum: insert the high and
low blocks at the position of the repeated gap column. -/
def weights (j : Fin 225) (n k : Nat) : List Int :=
  let a := weights16 j
  let s := stat j
  a.take 6 ++ List.replicate k (s.lo+s.g) ++
    List.replicate (4*n-16-k) s.lo ++ a.drop 6

private theorem sum16 (j) : (weights16 j).sum=(stat j).T := by
  rw [stats_from_same_rays]; rfl
private theorem squares16 (j) : ((weights16 j).map fun w => w*w).sum=(stat j).E := by
  rw [stats_from_same_rays]; rfl

theorem lift_length (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k≤4*n-16) :
    (weights j n k).length=4*n := by
  simp [weights,weights16]
  omega

theorem lift_trace (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k≤4*n-16) :
    (weights j n k).sum=total (stat j) n k := by
  have hh := sum16 j
  rw [← List.take_append_drop 6 (weights16 j),List.sum_append] at hh
  have hc : ((4*n-16-k : Nat) : Int)=4*(n:Int)-16-(k:Int) := by omega
  simp only [weights,List.sum_append,List.sum_replicate,nsmul_eq_mul,hc,total]
  linarith only [hh]

theorem lift_energy (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k≤4*n-16) :
    ((weights j n k).map fun w => w*w).sum=energy (stat j) n k := by
  have hh := squares16 j
  rw [← List.take_append_drop 6 (weights16 j),List.map_append,List.sum_append] at hh
  have hc : ((4*n-16-k : Nat) : Int)=4*(n:Int)-16-(k:Int) := by omega
  simp only [weights,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    nsmul_eq_mul,hc,energy]
  nlinarith only [hh]

theorem physical_positions (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    k≤4*n-16 := by
  unfold lifts at hk; split at hk <;> omega

def num (n : Nat) : Int := if n≤13 then 4*(n:Int)+8 else cn n (n%2==1)
def den (n : Nat) : Int := if n≤13 then (4*(n:Int)+2)^2 else cd n (n%2==1)

/-- Cross-multiplied purity inequality and equality case for the explicit
list of 4n spectral entries, uniformly for arbitrary integer dimensions. -/
theorem spectrum_bound (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    let w := weights j n k
    let defect := num n*w.sum^2-den n*(w.map fun x => x*x).sum
    0≤defect ∧ (defect=0 ↔ isWinner j n k=true) := by
  dsimp only
  rw [lift_trace j n k hn (physical_positions j n k hn hk),
      lift_energy j n k hn (physical_positions j n k hn hk)]
  exact every_vertex j n k hn hk

end APPT
