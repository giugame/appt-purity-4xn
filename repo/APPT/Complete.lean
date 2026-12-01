import APPT.Geometry

namespace APPT
set_option maxRecDepth 10000

/-- Finite conic combinations, constructed by adding one nonnegative multiple. -/
inductive Hull {d : Nat} (R : Fin 225 → Fin d → ℝ) : (Fin d → ℝ) → Prop
  | zero : Hull R 0
  | addRay {y} : Hull R y → (j : Fin 225) → (t : ℝ) → 0 ≤ t →
      Hull R (fun i => y i + t * R j i)

noncomputable def posSet (x : V) : Finset (Fin 20) :=
  Finset.univ.filter (fun i => 0 < x i)

theorem augmented_complete (x : V) (hn : ∀ i, 0 ≤ x i)
    (hk : Kernel x) : Hull ray x := by
  classical
  by_cases hz : x = 0
  · rw [hz]; exact Hull.zero
  obtain ⟨j,hs⟩ := support_cover (feasible_hits x hk hn (positive_mass x hn hz))
  let S := posSet (ray j)
  have S_mem (i) : i ∈ S ↔ 0 < ray j i := by simp [S,posSet]
  obtain ⟨u,hu⟩ := ray_nonempty j
  have hr (i) : 0 ≤ ray j i := Nat.cast_nonneg _
  have hex : S.Nonempty := ⟨u,(S_mem u).mpr (Nat.cast_pos.mpr hu)⟩
  obtain ⟨k,hkS,hmin⟩ := Finset.exists_min_image S (fun i => x i / ray j i) hex
  have hpos := (S_mem k).mp hkS
  let t := x k / ray j k
  have ht : 0 ≤ t := div_nonneg (hn k) hpos.le
  let y : V := fun i => x i - t * ray j i
  have hy (i) : 0 ≤ y i := by
    by_cases h : 0 < ray j i
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (hmin i ((S_mem i).mpr h)))
    · have he := le_antisymm (le_of_not_gt h) (hr i)
      simpa [y,he] using hn i
  have hdrop : posSet y ⊂ posSet x := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro i hi
      have hi' : 0 < y i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le hi'
        (sub_le_self _ (mul_nonneg ht (hr i)))⟩
    · intro eqs
      have hxp : 0 < x k := hs k (by
        intro h; simp [ray,h] at hpos)
      have hky : k ∈ posSet y := eqs ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxp⟩ : k ∈ posSet x)
      have hh := (Finset.mem_filter.mp hky).2
      simp [y,t,div_mul_cancel₀ _ hpos.ne'] at hh
  have subproof := augmented_complete y hy (subtract_closed hk j t)
  have reconstruct := Hull.addRay subproof j t ht
  convert reconstruct using 1
  funext i
  dsimp [y]
  ring
termination_by (posSet x).card
decreasing_by exact Finset.card_lt_card hdrop

theorem restrict_hull {x : V} (h : Hull ray x) :
    Hull (fun j => first (ray j)) (first x) := by
  induction h with
  | zero => exact Hull.zero
  | addRay _ j t ht ih => exact Hull.addRay ih j t ht

/-- Every real nonnegative gap vector satisfying the four cuts belongs
to the conic hull of the same 225 integer rows used in the purity proofs. -/
theorem cone_complete (z : Z) (hn : ∀ i, 0 ≤ z i)
    (a : 0 ≤ L0 z) (b : 0 ≤ L1 z) (c : 0 ≤ L2 z) (d : 0 ≤ L3 z) :
    Hull (fun j => first (ray j)) z := by
  have he : ∀ i, 0 ≤ extend z i := by
    intro i
    unfold extend
    split
    · apply hn
    · split <;> first | assumption | (split <;> first | assumption | (split <;> assumption))
  simpa only [restrict_extend] using
    restrict_hull (augmented_complete (extend z) he (extend_valid z))

end APPT
