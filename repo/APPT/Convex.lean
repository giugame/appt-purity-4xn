import APPT.Normalized
import Mathlib.Data.Real.Basic

noncomputable section
namespace APPT
set_option maxRecDepth 10000

/-- Real ordered spectra are represented by their entries, padded with zeros. -/
def sqMass : Nat → (Nat → ℝ) → ℝ
  | 0, _ => 0
  | d+1, x => x 0^2 + sqMass d (fun i => x (i+1))
def point (w : List Int) (s : ℝ) (i : Nat) : ℝ := ((w[i]?.getD 0 : Int) : ℝ)*s
def normalized (j : Fin 225) (n k : Nat) : Nat → ℝ :=
  let w := weights j n k
  point w (w.sum : ℝ)⁻¹
def P (n : Nat) : ℝ := (num n : ℝ)/(den n : ℝ)
def bestState (n : Nat) : Nat → ℝ :=
  if n≤13 then normalized 177 n 0 else normalized 87 n ((3*n+1)/2-6)

private theorem mass_list (w : List Int) (s : ℝ) :
    sqMass w.length (point w s) = (((w.map fun x => x*x).sum : Int) : ℝ)*s^2 := by
  induction w with
  | nil => simp [sqMass]
  | cons a w ih =>
    simp only [List.length_cons,sqMass]
    change ((a:ℝ)*s)^2+sqMass w.length (point w s)=_
    rw [ih]
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    ring

private theorem vertex_real (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    sqMass (4*n) (normalized j n k) ≤ P n ∧
    (sqMass (4*n) (normalized j n k) = P n ↔ isWinner j n k=true) := by
  let w := weights j n k
  have hl : w.length=4*n := lift_length j n k hn (physical_positions j n k hn hk)
  have H := spectrum_bound j n k hn hk
  change 0≤num n*w.sum^2-den n*(w.map fun x => x*x).sum ∧ (_ ↔ _) at H
  have F : sqMass (4*n) (normalized j n k) =
      (((w.map fun x => x*x).sum : Int) : ℝ)/(w.sum : ℝ)^2 := by
    change sqMass (4*n) (point w _) = _
    rw [← hl,mass_list,div_eq_mul_inv,inv_pow]
  rw [F]; unfold P
  have ht : (0:ℝ)<w.sum := by exact_mod_cast positive_trace j n k hn hk
  have hd : (0:ℝ)<den n := by exact_mod_cast positive_den n hn
  rw [div_le_div_iff₀ (sq_pos_of_pos ht) hd,div_eq_div_iff (sq_pos_of_pos ht).ne' hd.ne']
  constructor
  · exact_mod_cast (show (w.map fun x => x*x).sum * den n ≤ num n * w.sum^2 by linarith only [H.1])
  · rw [← H.2,sub_eq_zero]
    constructor <;> intro eq
    · have e : (w.map fun x => x*x).sum * den n = num n * w.sum^2 := by exact_mod_cast eq
      linarith only [e]
    · exact_mod_cast (show (w.map fun x => x*x).sum * den n = num n * w.sum^2 by linarith only [eq])

private theorem jensen (d : Nat) (x y : Nat → ℝ) (a : ℝ) (h0 : 0<a) (h1 : a<1) :
    sqMass d (fun i => a*x i+(1-a)*y i) ≤ a*sqMass d x+(1-a)*sqMass d y := by
  induction d generalizing x y with
  | zero => simp [sqMass]
  | succ d ih =>
    have tail := ih (fun i => x (i+1)) (fun i => y (i+1))
    have sq := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1.le)) (sq_nonneg (x 0-y 0))
    simp only [sqMass]
    nlinarith only [sq,tail]

/-- Finite convex hull of the normalized lifted generators. Mixing with
weight zero or one recovers an existing point. -/
inductive VertexPolytope (n : Nat) : (Nat → ℝ) → Prop
  | vertex (j : Fin 225) (k : Nat) (hk : k<lifts j n) : VertexPolytope n (normalized j n k)
  | mix {x y} : VertexPolytope n x → VertexPolytope n y →
      (a : ℝ) → 0<a → a<1 → VertexPolytope n (fun i => a*x i+(1-a)*y i)

private theorem winner_state (j : Fin 225) (n k : Nat) (hk : k<lifts j n)
    (hw : isWinner j n k=true) : normalized j n k=bestState n := by
  by_cases small : n≤13
  · have hj : j=177 := by apply Fin.ext; simpa [isWinner,small] using hw
    subst j
    have g : (stat 177).g=0 := by decide
    simp [lifts,g] at hk
    have : k=0 := by omega
    simp [bestState,small,this]
  · simp [isWinner,small] at hw
    have hj : j=87 := Fin.ext hw.1
    have eq : k=(3*n+1)/2-6 := by omega
    simp [bestState,small,hj,eq]

theorem polytope_bound (n : Nat) (hn : 4≤n) {x} (hx : VertexPolytope n x) :
    sqMass (4*n) x ≤ P n ∧ (sqMass (4*n) x=P n → x=bestState n) := by
  induction hx with
  | vertex j k hk =>
    have h := vertex_real j n k hn hk
    exact ⟨h.1,fun eq => winner_state j n k hk (h.2.mp eq)⟩
  | @mix x y _ _ a h0 h1 ix iy =>
    have J := jensen (4*n) x y a h0 h1
    have A := mul_nonneg h0.le (sub_nonneg.mpr ix.1)
    have B := mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr iy.1)
    constructor
    · nlinarith only [J,A,B]
    · intro eq
      have ax : sqMass (4*n) x=P n := by
        by_contra! ne
        have := mul_pos h0 (sub_pos.mpr (lt_of_le_of_ne ix.1 ne))
        nlinarith only [J,eq,B,this]
      have ay : sqMass (4*n) y=P n := by
        by_contra! ne
        have := mul_pos (sub_pos.mpr h1) (sub_pos.mpr (lt_of_le_of_ne iy.1 ne))
        nlinarith only [J,eq,A,this]
      rw [ix.2 ax,iy.2 ay]
      funext i; ring

theorem polytope_attained (n : Nat) (hn : 4≤n) :
    VertexPolytope n (bestState n) ∧ sqMass (4*n) (bestState n)=P n := by
  by_cases small : n≤13
  · have g : (stat 177).g=0 := by decide
    have hk : 0<lifts 177 n := by simp [lifts,g]
    simp only [bestState,if_pos small]
    exact ⟨.vertex _ _ hk,(vertex_real _ _ _ hn hk).2.mpr (by simp [isWinner,small]; rfl)⟩
  · let k := (3*n+1)/2-6
    have hk : k<lifts 87 n := by
      simp [lifts,central_stat]; dsimp [k]; omega
    simp only [bestState,if_neg small]
    refine ⟨.vertex _ _ hk,(vertex_real _ _ _ hn hk).2.mpr ?_⟩
    simp [isWinner,small,k]; omega

end APPT
