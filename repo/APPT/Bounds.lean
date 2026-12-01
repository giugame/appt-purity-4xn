import APPT.Infinite

namespace APPT
set_option maxRecDepth 10000

theorem central_stat : stat 87 = ⟨60,240,2,3⟩ := by decide

/-- The zero and strict cases for every unbounded parity and every lift. -/
theorem tail_bound (j : Fin 225) (o : Bool) (u k : Int) (hu : 0≤u) :
    let n := dimension o u
    let M := cn n o*(total (stat j) n k)^2 - cd n o*energy (stat j) n k
    0≤M ∧ (M=0 ↔ j=87 ∧ 6+k=3*(8+u)+(if o then 2 else 0)) := by
  dsimp only
  by_cases h : j=87
  · subst j
    rw [central_stat]
    have hd : dimension o u = 2*(8+u)+(if o then 1 else 0) := by
      cases o <;> dsimp [dimension] <;> omega
    have ht : total ⟨60,240,2,3⟩ (dimension o u) k = 12*(dimension o u)+2*(6+k) := by
      dsimp [total]; ring
    have he : energy ⟨60,240,2,3⟩ (dimension o u) k = 36*(dimension o u)+16*(6+k) := by
      dsimp [energy]; ring
    rw [ht,he,hd]
    simpa using central_optimum o (8+u) (6+k) (by omega)
  · have H := infinite_strict j h o u k hu
    dsimp only at H
    exact ⟨by linarith, ⟨fun he => by linarith,fun p => (h p.1).elim⟩⟩

/-- Single public vertex comparison. The same margin and winner predicate
are used on both sides of the cutoff. All block positions are integers. -/
theorem every_vertex (j : Fin 225) (n k : Nat) (hn : 4≤n) (hk : k<lifts j n) :
    0≤finiteMargin j n k ∧ (finiteMargin j n k=0 ↔ isWinner j n k=true) := by
  by_cases small : n<16
  · let q : Fin 12 := ⟨n-4,by omega⟩
    have eq : 4+q.val=n := by dsimp [q]; omega
    have eq' := all_finite j q ⟨k,eq.symm ▸ hk⟩
    simp only [finiteCheck,eq] at eq'
    cases w : isWinner j n k <;> simp [w] at eq' ⊢ <;> omega
  · have big : ¬ n≤13 := by omega
    have idx : j=87 ↔ j.val=87 := ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩
    let v := (n-16)/2
    have nonneg : 0≤(v:Int) := Nat.cast_nonneg _
    by_cases odd : n%2=1
    · have nd : dimension true (v:Int)=(n:Int) := by dsimp [dimension,v]; omega
      have H := tail_bound j true v k nonneg
      dsimp only at H
      rw [nd] at H
      simp [finiteMargin,isWinner,big,odd] at H ⊢
      rw [idx] at H
      constructor
      · exact H.1
      · rw [H.2]; constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,?_⟩ <;> dsimp [v] at * <;> omega
    · have nd : dimension false (v:Int)=(n:Int) := by dsimp [dimension,v]; omega
      have even : n%2=0 := by omega
      have H := tail_bound j false v k nonneg
      dsimp only at H
      rw [nd] at H
      simp [finiteMargin,isWinner,big,even] at H ⊢
      rw [idx] at H
      constructor
      · exact H.1
      · rw [H.2]; constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,?_⟩ <;> dsimp [v] at * <;> omega

end APPT
