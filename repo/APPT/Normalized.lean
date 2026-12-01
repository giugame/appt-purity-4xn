import APPT.Spectrum

namespace APPT
set_option maxRecDepth 10000
private theorem positive_stats : ∀ j : Fin 225,
    0 < (stat j).T ∧ 0 ≤ (stat j).lo ∧ 0 ≤ (stat j).g := by decide

theorem positive_trace (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    0 < (weights j n k).sum := by
  rw [lift_trace j n k hn (physical_positions j n k hn hk)]
  obtain ⟨a,b,c⟩ := positive_stats j
  unfold total
  have hn' : 0≤4*(n:Int)-16 := by omega
  have hk' : 0≤(k:Int) := by omega
  linarith [mul_nonneg hn' b,mul_nonneg hk' c]

theorem positive_den (n : Nat) (hn : 4≤n) : 0 < den n := by
  unfold den cd
  split
  · positivity
  · split <;> have : 0<(n:Int) := by omega
    all_goals positivity

/-- Exact normalized rational purity, including uniqueness of the winner. -/
theorem normalized_purity (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    let w := weights j n k
    let F := (((w.map fun x => x*x).sum : Int) : ℚ)/(w.sum : ℚ)^2
    let P := (num n : ℚ)/(den n : ℚ)
    F≤P ∧ (F=P ↔ isWinner j n k=true) := by
  let w := weights j n k
  let E := (w.map fun x => x*x).sum
  let T := w.sum
  have ht : 0<(T:ℚ) := by exact_mod_cast positive_trace j n k hn hk
  have hd : 0<(den n:ℚ) := by exact_mod_cast positive_den n hn
  have bounds := spectrum_bound j n k hn hk
  change 0≤num n*T^2-den n*E ∧ (_ ↔ _) at bounds
  change (E:ℚ)/(T:ℚ)^2≤(num n:ℚ)/(den n:ℚ) ∧ (_ ↔ _)
  rw [div_le_div_iff₀ (sq_pos_of_pos ht) hd,div_eq_div_iff (sq_pos_of_pos ht).ne' hd.ne']
  constructor
  · exact_mod_cast (show E*den n≤num n*T^2 by linarith only [bounds.1])
  · rw [← bounds.2,sub_eq_zero]
    constructor <;> intro h
    · have e : E*den n=num n*T^2 := by exact_mod_cast h
      linarith only [e]
    · exact_mod_cast (show E*den n=num n*T^2 by linarith only [h])
end APPT
