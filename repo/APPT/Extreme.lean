import APPT.Complete
import APPT.Primitive

namespace APPT
private theorem hull_nn {x : V} (h : Hull ray x) (i : Fin 20) : 0≤x i := by
  induction h with
  | zero => exact le_refl _
  | addRay hy j t ht ih => exact add_nonneg ih (mul_nonneg ht (Nat.cast_nonneg _))

private theorem face_is_ray (j : Fin 225) {x : V} (H : Hull ray x)
    (face : ∀ i, entry j i=0 → x i=0) :
    ∃ c : ℝ, 0≤c ∧ ∀ i, x i=c*ray j i := by
  induction H with
  | zero => exact ⟨0,le_refl _,fun i => (zero_mul _).symm⟩
  | @addRay y hy k t ht ih =>
    have fy (i) (hi : entry j i=0) : y i=0 := by
      have h := face i hi
      have p := hull_nn hy i
      have q := mul_nonneg ht (show 0≤ray k i from Nat.cast_nonneg _)
      dsimp only at h; linarith
    obtain ⟨c,hc,eq⟩ := ih fy
    by_cases t0 : t=0
    · exact ⟨c,hc,fun i => by simp [t0,eq i]⟩
    have same : k=j := by
      by_contra different
      obtain ⟨i,hk,hj⟩ := separate_support k j different
      have pos : 0<t*ray k i := mul_pos (lt_of_le_of_ne ht (Ne.symm t0)) (Nat.cast_pos.mpr hk)
      have h := face i hj
      dsimp only at h
      linarith [hull_nn hy i]
    subst k
    exact ⟨c+t,add_nonneg hc ht,fun i => by
      change y i + t*ray j i = _
      rw [eq i]; ring⟩

/-- An augmented listed ray is extreme: in any feasible splitting, each
summand is on that same ray. The slack extension is linear and injective. -/
theorem ray_extreme (j : Fin 225) (x y : V) (hx : Kernel x) (hy : Kernel y)
    (xn : ∀ i, 0≤x i) (yn : ∀ i, 0≤y i)
    (hs : ∀ i, x i+y i=ray j i) :
    (∃ c : ℝ, 0≤c ∧ ∀ i, x i=c*ray j i) ∧
    (∃ c : ℝ, 0≤c ∧ ∀ i, y i=c*ray j i) := by
  have vanish (i) (hi : entry j i=0) : x i=0 ∧ y i=0 := by
    have h := hs i
    simp [ray,hi] at h
    constructor <;> linarith [xn i,yn i]
  exact ⟨face_is_ray j (augmented_complete x xn hx) (fun i hi => (vanish i hi).1),
         face_is_ray j (augmented_complete y yn hy) (fun i hi => (vanish i hi).2)⟩
end APPT
