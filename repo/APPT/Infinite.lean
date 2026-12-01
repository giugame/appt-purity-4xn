import APPT.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace APPT

def dimension (odd : Bool) (u : Int) := (if odd then 17 else 16) + 2*u
def poly (s : Stat) (odd : Bool) (u : Int) : Int :=
  let n := dimension odd u
  let R := 2*s.lo+s.g
  let K := R*total s n 0-energy s n 0
  if s.g=0 then cn n odd*(total s n 0)^2-cd n odd*energy s n 0
  else 4*cn n odd*K-cd n odd*R^2

def delta1 (f : Int → Int) := f 1-f 0
def delta2 (f : Int → Int) := f 2-2*f 1+f 0
def delta3 (f : Int → Int) := f 3-3*f 2+3*f 1-f 0
def signs (f : Int → Int) : Bool :=
  decide (0<f 0 ∧ 0≤delta1 f ∧ 0≤delta2 f ∧ 0≤delta3 f)
theorem all_signs : ∀ (j : Fin 225) (o : Bool), j≠87 → signs (poly (stat j) o)=true := by decide

theorem interpolation (s : Stat) (o : Bool) (u : Int) :
    let f := poly s o
    6*f u = 6*f 0+6*u*delta1 f+3*u*(u-1)*delta2 f+u*(u-1)*(u-2)*delta3 f := by
  dsimp only
  cases o <;> by_cases h : s.g=0 <;>
    simp [delta1,delta2,delta3,poly,cn,cd,dimension,total,energy,h] <;> ring

theorem poly_positive (j : Fin 225) (o : Bool) (hj : j≠87) (u : Int) (hu : 0≤u) :
    0 < poly (stat j) o u := by
  let f := poly (stat j) o
  obtain ⟨h0,h1,h2,h3⟩ : 0<f 0 ∧ 0≤delta1 f ∧ 0≤delta2 f ∧ 0≤delta3 f := by
    simpa [signs,f] using all_signs j o hj
  have he := interpolation (stat j) o u
  change 6*f u = _ at he
  change 0<f u
  by_cases a : u=0
  · simpa [a] using h0
  by_cases b : u=1
  · subst u; simp at he; linarith
  have ha : 0≤u-1 := by omega
  have hb : 0≤u-2 := by omega
  have p1 : 0≤6*u*delta1 f := by positivity
  have p2 : 0≤3*u*(u-1)*delta2 f := by positivity
  have p3 : 0≤u*(u-1)*(u-2)*delta3 f := by positivity
  linarith

theorem infinite_strict (j : Fin 225) (hj : j≠87) (o : Bool) (u k : Int) (hu : 0≤u) :
    let n := dimension o u
    cn n o*(total (stat j) n k)^2 > cd n o*energy (stat j) n k := by
  let s := stat j
  let n := dimension o u
  let R := 2*s.lo+s.g
  let K := R*total s n 0-energy s n 0
  have hp := poly_positive j o hj u hu
  have hn : 0<n := by cases o <;> dsimp [n,dimension] <;> omega
  have hN : 0<cn n o := by cases o <;> simp [cn] <;> omega
  have hD : 0<cd n o := by cases o <;> simp [cd] <;> positivity
  change cn n o*(total s n k)^2 > cd n o*energy s n k
  by_cases g : s.g=0
  · change 0 < (if s.g=0 then _ else _) at hp
    simpa [g,total,energy,n,gt_iff_lt,sub_pos] using hp
  have bound : 0<4*cn n o*K-cd n o*R^2 := by simpa [poly,s,n,R,K,g] using hp
  have hK : 0<K := by
    by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*cn n o by positivity) e
    have := mul_nonneg hD.le (sq_nonneg R)
    nlinarith
  have identity : energy s n k=R*total s n k-K := by
    dsimp [K,R,total,energy]; ring
  have ht : 0 < total s n k ∨ total s n k ≤ 0 := lt_or_ge _ _
  by_cases zero : total s n k=0
  · rw [identity,zero]; simp; exact mul_pos hD hK
  have sqp : 0 < (total s n k)^2 := sq_pos_of_ne_zero zero
  have weighted := mul_pos bound sqp
  have sq := mul_nonneg hD.le (sq_nonneg (R*total s n k-2*K))
  rw [identity]
  by_contra! neg
  have bad := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*K by positivity)
    (sub_nonpos.mpr neg)
  nlinarith only [weighted,sq,bad]

/-- Central lift with h large entries. The parity identities give strict
inequality for every other integer block size. -/
theorem central_optimum (o : Bool) (b h : Int) (hb : 0≤b) :
    let n := 2*b + (if o then 1 else 0)
    let t := 3*b + (if o then 2 else 0)
    let gap := cn n o*(12*n+2*h)^2-cd n o*(36*n+16*h)
    0≤gap ∧ (gap=0 ↔ h=t) := by
  cases o
  · dsimp [cn,cd]
    have eq : 4*(12*(2*b)+2*h)^2-15*(2*b)*(36*(2*b)+16*h)=(4*h-12*b)^2 := by ring
    simp only [Int.add_zero] at *
    rw [eq]
    constructor
    · exact sq_nonneg _
    · constructor <;> intro he <;> nlinarith [sq_nonneg (4*h-12*b)]
  · dsimp [cn,cd]
    let x := h-(3*b+2)
    have eq : 4*(15*(2*b+1)+2)*(12*(2*b+1)+2*h)^2 -
        (15*(2*b+1)+1)^2*(36*(2*b+1)+16*h) =
        16*((15*(2*b+1)+1)*(x*(x+1))+x^2) := by dsimp [x]; ring
    rw [eq]
    have hprod : 0≤x*(x+1) := by
      by_cases hx : 0≤x
      · exact mul_nonneg hx (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hp := mul_nonneg (show 0≤15*(2*b+1)+1 by omega) hprod
    have hx2 := sq_nonneg x
    constructor
    · linarith
    · constructor
      · intro hz
        have : x^2=0 := by linarith
        have : x=0 := by nlinarith
        dsimp [x] at this; omega
      · intro h; have : x=0 := by dsimp [x]; omega
        simp [this]

end APPT
