import APPT.Stats

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace APPT

/-- Moving the sixth gap inserts k high and 4n-16-k low entries. -/
def total (s : Stat) (n k : Int) := s.T + (4*n-16)*s.lo + k*s.g
def energy (s : Stat) (n k : Int) :=
  s.E + (4*n-16)*s.lo^2 + k*s.g*(2*s.lo+s.g)
def cn (n : Int) (odd : Bool) := if odd then 4*(15*n+2) else 4
def cd (n : Int) (odd : Bool) := if odd then (15*n+1)^2 else 15*n
def finiteMargin (j : Fin 225) (n k : Nat) : Int :=
  let s := stat j
  let p := if n≤13 then 4*(n:Int)+8 else cn n (n%2==1)
  let q := if n≤13 then (4*(n:Int)+2)^2 else cd n (n%2==1)
  p*(total s n k)^2-q*energy s n k
def isWinner (j : Fin 225) (n k : Nat) :=
  if n≤13 then j.val==177 else j.val==87 && 6+k==(3*n+1)/2
def lifts (j : Fin 225) (n : Nat) :=
  if (stat j).g=0 then 1 else 4*n-16+1

def finiteCheck (j : Fin 225) (q : Fin 12) (k : Fin (lifts j (4+q.val))) : Bool :=
  let n := 4+q.val
  let m := finiteMargin j n k.val
  if isWinner j n k.val then m==0 else decide (0<m)

theorem all_finite : ∀ j q k, finiteCheck j q k = true := by decide

theorem finite_strict (j : Fin 225) (q : Fin 12) (k : Fin (lifts j (4+q.val)))
    (h : isWinner j (4+q.val) k.val = false) : 0 < finiteMargin j (4+q.val) k.val := by
  simpa [finiteCheck,h] using all_finite j q k

theorem finite_attained (j : Fin 225) (q : Fin 12) (k : Fin (lifts j (4+q.val)))
    (h : isWinner j (4+q.val) k.val = true) : finiteMargin j (4+q.val) k.val = 0 := by
  simpa [finiteCheck,h] using all_finite j q k

end APPT
