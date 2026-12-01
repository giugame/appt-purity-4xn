import APPT.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace APPT
structure Hits (P : Fin 20 → Prop) : Prop where
  h0 : P 15 ∨ P 17
  h1 : P 16 ∨ P 17
  h2 : P 17 ∨ P 18
  h3 : P 16 ∨ P 19
  h4 : P 13 ∨ P 14 ∨ P 15
  h5 : P 14 ∨ P 15 ∨ P 18
  h6 : P 14 ∨ P 15 ∨ P 19
  h7 : P 0 ∨ P 12 ∨ P 13 ∨ P 16
  h8 : P 0 ∨ P 11 ∨ P 12 ∨ P 13 ∨ P 18
  h9 : P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7 ∨ P 17
  h10 : P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7 ∨ P 8 ∨ P 9 ∨ P 10 ∨ P 19
  h11 : P 0 ∨ P 1 ∨ P 2 ∨ P 8 ∨ P 9 ∨ P 10 ∨ P 11 ∨ P 12 ∨ P 13 ∨ P 14 ∨ P 19
  h12 : P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7 ∨ P 8 ∨ P 9 ∨ P 10 ∨ P 11 ∨ P 18
def Covered (P : Fin 20 → Prop) := ∃ j : Fin 225, ∀ i, entry j i ≠ 0 → P i
private theorem leaf0 {P : Fin 20 → Prop} (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨0, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 0 i ≠ 0 → i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf1 {P : Fin 20 → Prop} (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨1, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 1 i ≠ 0 → i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf2 {P : Fin 20 → Prop} (p13 : P 13) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨2, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 2 i ≠ 0 → i = 13 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl <;> assumption
private theorem leaf3 {P : Fin 20 → Prop} (p12 : P 12) (p14 : P 14) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨3, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 3 i ≠ 0 → i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf4 {P : Fin 20 → Prop} (p12 : P 12) (p15 : P 15) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨4, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 4 i ≠ 0 → i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf5 {P : Fin 20 → Prop} (p11 : P 11) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨5, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 5 i ≠ 0 → i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf6 {P : Fin 20 → Prop} (p11 : P 11) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨6, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 6 i ≠ 0 → i = 11 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf7 {P : Fin 20 → Prop} (p11 : P 11) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨7, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 7 i ≠ 0 → i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf8 {P : Fin 20 → Prop} (p11 : P 11) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨8, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 8 i ≠ 0 → i = 11 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf9 {P : Fin 20 → Prop} (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨9, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 9 i ≠ 0 → i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf10 {P : Fin 20 → Prop} (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨10, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 10 i ≠ 0 → i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf11 {P : Fin 20 → Prop} (p10 : P 10) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨11, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 11 i ≠ 0 → i = 10 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf12 {P : Fin 20 → Prop} (p10 : P 10) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨12, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 12 i ≠ 0 → i = 10 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf13 {P : Fin 20 → Prop} (p10 : P 10) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨13, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 13 i ≠ 0 → i = 10 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf14 {P : Fin 20 → Prop} (p10 : P 10) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨14, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 14 i ≠ 0 → i = 10 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf15 {P : Fin 20 → Prop} (p10 : P 10) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨15, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 15 i ≠ 0 → i = 10 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf16 {P : Fin 20 → Prop} (p10 : P 10) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨16, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 16 i ≠ 0 → i = 10 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf17 {P : Fin 20 → Prop} (p10 : P 10) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨17, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 17 i ≠ 0 → i = 10 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf18 {P : Fin 20 → Prop} (p10 : P 10) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨18, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 18 i ≠ 0 → i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf19 {P : Fin 20 → Prop} (p10 : P 10) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨19, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 19 i ≠ 0 → i = 10 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf20 {P : Fin 20 → Prop} (p10 : P 10) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨20, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 20 i ≠ 0 → i = 10 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf21 {P : Fin 20 → Prop} (p10 : P 10) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨21, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 21 i ≠ 0 → i = 10 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf22 {P : Fin 20 → Prop} (p10 : P 10) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨22, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 22 i ≠ 0 → i = 10 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf23 {P : Fin 20 → Prop} (p9 : P 9) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨23, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 23 i ≠ 0 → i = 9 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf24 {P : Fin 20 → Prop} (p9 : P 9) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨24, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 24 i ≠ 0 → i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf25 {P : Fin 20 → Prop} (p9 : P 9) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨25, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 25 i ≠ 0 → i = 9 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf26 {P : Fin 20 → Prop} (p9 : P 9) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨26, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 26 i ≠ 0 → i = 9 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf27 {P : Fin 20 → Prop} (p9 : P 9) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨27, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 27 i ≠ 0 → i = 9 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf28 {P : Fin 20 → Prop} (p9 : P 9) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨28, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 28 i ≠ 0 → i = 9 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf29 {P : Fin 20 → Prop} (p9 : P 9) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨29, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 29 i ≠ 0 → i = 9 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf30 {P : Fin 20 → Prop} (p9 : P 9) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨30, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 30 i ≠ 0 → i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf31 {P : Fin 20 → Prop} (p9 : P 9) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨31, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 31 i ≠ 0 → i = 9 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf32 {P : Fin 20 → Prop} (p9 : P 9) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨32, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 32 i ≠ 0 → i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf33 {P : Fin 20 → Prop} (p9 : P 9) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨33, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 33 i ≠ 0 → i = 9 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf34 {P : Fin 20 → Prop} (p9 : P 9) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨34, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 34 i ≠ 0 → i = 9 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf35 {P : Fin 20 → Prop} (p8 : P 8) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨35, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 35 i ≠ 0 → i = 8 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf36 {P : Fin 20 → Prop} (p8 : P 8) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨36, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 36 i ≠ 0 → i = 8 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf37 {P : Fin 20 → Prop} (p8 : P 8) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨37, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 37 i ≠ 0 → i = 8 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf38 {P : Fin 20 → Prop} (p8 : P 8) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨38, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 38 i ≠ 0 → i = 8 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf39 {P : Fin 20 → Prop} (p8 : P 8) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨39, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 39 i ≠ 0 → i = 8 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf40 {P : Fin 20 → Prop} (p8 : P 8) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨40, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 40 i ≠ 0 → i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf41 {P : Fin 20 → Prop} (p8 : P 8) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨41, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 41 i ≠ 0 → i = 8 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf42 {P : Fin 20 → Prop} (p8 : P 8) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨42, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 42 i ≠ 0 → i = 8 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf43 {P : Fin 20 → Prop} (p8 : P 8) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨43, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 43 i ≠ 0 → i = 8 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf44 {P : Fin 20 → Prop} (p8 : P 8) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨44, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 44 i ≠ 0 → i = 8 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf45 {P : Fin 20 → Prop} (p8 : P 8) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨45, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 45 i ≠ 0 → i = 8 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf46 {P : Fin 20 → Prop} (p8 : P 8) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨46, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 46 i ≠ 0 → i = 8 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf47 {P : Fin 20 → Prop} (p7 : P 7) (p15 : P 15) (p16 : P 16) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨47, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 47 i ≠ 0 → i = 7 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf48 {P : Fin 20 → Prop} (p7 : P 7) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨48, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 48 i ≠ 0 → i = 7 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf49 {P : Fin 20 → Prop} (p7 : P 7) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨49, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 49 i ≠ 0 → i = 7 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf50 {P : Fin 20 → Prop} (p7 : P 7) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨50, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 50 i ≠ 0 → i = 7 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf51 {P : Fin 20 → Prop} (p7 : P 7) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨51, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 51 i ≠ 0 → i = 7 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf52 {P : Fin 20 → Prop} (p7 : P 7) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨52, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 52 i ≠ 0 → i = 7 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf53 {P : Fin 20 → Prop} (p7 : P 7) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨53, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 53 i ≠ 0 → i = 7 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf54 {P : Fin 20 → Prop} (p7 : P 7) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨54, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 54 i ≠ 0 → i = 7 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf55 {P : Fin 20 → Prop} (p7 : P 7) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨55, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 55 i ≠ 0 → i = 7 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf56 {P : Fin 20 → Prop} (p7 : P 7) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨56, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 56 i ≠ 0 → i = 7 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf57 {P : Fin 20 → Prop} (p7 : P 7) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨57, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 57 i ≠ 0 → i = 7 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf58 {P : Fin 20 → Prop} (p7 : P 7) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨58, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 58 i ≠ 0 → i = 7 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf59 {P : Fin 20 → Prop} (p7 : P 7) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨59, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 59 i ≠ 0 → i = 7 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf60 {P : Fin 20 → Prop} (p7 : P 7) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨60, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 60 i ≠ 0 → i = 7 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf61 {P : Fin 20 → Prop} (p7 : P 7) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨61, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 61 i ≠ 0 → i = 7 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf62 {P : Fin 20 → Prop} (p7 : P 7) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨62, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 62 i ≠ 0 → i = 7 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf63 {P : Fin 20 → Prop} (p7 : P 7) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨63, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 63 i ≠ 0 → i = 7 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf64 {P : Fin 20 → Prop} (p7 : P 7) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨64, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 64 i ≠ 0 → i = 7 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf65 {P : Fin 20 → Prop} (p7 : P 7) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨65, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 65 i ≠ 0 → i = 7 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf66 {P : Fin 20 → Prop} (p6 : P 6) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨66, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 66 i ≠ 0 → i = 6 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf67 {P : Fin 20 → Prop} (p6 : P 6) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨67, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 67 i ≠ 0 → i = 6 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf68 {P : Fin 20 → Prop} (p6 : P 6) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨68, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 68 i ≠ 0 → i = 6 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf69 {P : Fin 20 → Prop} (p6 : P 6) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨69, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 69 i ≠ 0 → i = 6 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf70 {P : Fin 20 → Prop} (p6 : P 6) (p15 : P 15) (p16 : P 16) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨70, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 70 i ≠ 0 → i = 6 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf71 {P : Fin 20 → Prop} (p6 : P 6) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨71, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 71 i ≠ 0 → i = 6 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf72 {P : Fin 20 → Prop} (p6 : P 6) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨72, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 72 i ≠ 0 → i = 6 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf73 {P : Fin 20 → Prop} (p6 : P 6) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨73, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 73 i ≠ 0 → i = 6 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf74 {P : Fin 20 → Prop} (p6 : P 6) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨74, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 74 i ≠ 0 → i = 6 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf75 {P : Fin 20 → Prop} (p6 : P 6) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨75, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 75 i ≠ 0 → i = 6 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf76 {P : Fin 20 → Prop} (p6 : P 6) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨76, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 76 i ≠ 0 → i = 6 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf77 {P : Fin 20 → Prop} (p6 : P 6) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨77, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 77 i ≠ 0 → i = 6 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf78 {P : Fin 20 → Prop} (p6 : P 6) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨78, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 78 i ≠ 0 → i = 6 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf79 {P : Fin 20 → Prop} (p6 : P 6) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨79, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 79 i ≠ 0 → i = 6 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf80 {P : Fin 20 → Prop} (p6 : P 6) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨80, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 80 i ≠ 0 → i = 6 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf81 {P : Fin 20 → Prop} (p6 : P 6) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨81, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 81 i ≠ 0 → i = 6 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf82 {P : Fin 20 → Prop} (p6 : P 6) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨82, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 82 i ≠ 0 → i = 6 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf83 {P : Fin 20 → Prop} (p6 : P 6) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨83, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 83 i ≠ 0 → i = 6 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf84 {P : Fin 20 → Prop} (p6 : P 6) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨84, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 84 i ≠ 0 → i = 6 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf85 {P : Fin 20 → Prop} (p5 : P 5) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨85, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 85 i ≠ 0 → i = 5 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf86 {P : Fin 20 → Prop} (p5 : P 5) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨86, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 86 i ≠ 0 → i = 5 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf87 {P : Fin 20 → Prop} (p5 : P 5) (p15 : P 15) (p16 : P 16) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨87, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 87 i ≠ 0 → i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf88 {P : Fin 20 → Prop} (p5 : P 5) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨88, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 88 i ≠ 0 → i = 5 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf89 {P : Fin 20 → Prop} (p5 : P 5) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨89, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 89 i ≠ 0 → i = 5 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf90 {P : Fin 20 → Prop} (p5 : P 5) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨90, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 90 i ≠ 0 → i = 5 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf91 {P : Fin 20 → Prop} (p5 : P 5) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨91, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 91 i ≠ 0 → i = 5 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf92 {P : Fin 20 → Prop} (p5 : P 5) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨92, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 92 i ≠ 0 → i = 5 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf93 {P : Fin 20 → Prop} (p5 : P 5) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨93, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 93 i ≠ 0 → i = 5 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf94 {P : Fin 20 → Prop} (p5 : P 5) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨94, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 94 i ≠ 0 → i = 5 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf95 {P : Fin 20 → Prop} (p5 : P 5) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨95, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 95 i ≠ 0 → i = 5 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf96 {P : Fin 20 → Prop} (p5 : P 5) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨96, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 96 i ≠ 0 → i = 5 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf97 {P : Fin 20 → Prop} (p5 : P 5) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨97, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 97 i ≠ 0 → i = 5 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf98 {P : Fin 20 → Prop} (p5 : P 5) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨98, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 98 i ≠ 0 → i = 5 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf99 {P : Fin 20 → Prop} (p5 : P 5) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨99, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 99 i ≠ 0 → i = 5 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf100 {P : Fin 20 → Prop} (p5 : P 5) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨100, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 100 i ≠ 0 → i = 5 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf101 {P : Fin 20 → Prop} (p5 : P 5) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨101, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 101 i ≠ 0 → i = 5 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf102 {P : Fin 20 → Prop} (p5 : P 5) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨102, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 102 i ≠ 0 → i = 5 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf103 {P : Fin 20 → Prop} (p5 : P 5) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨103, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 103 i ≠ 0 → i = 5 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf104 {P : Fin 20 → Prop} (p4 : P 4) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨104, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 104 i ≠ 0 → i = 4 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf105 {P : Fin 20 → Prop} (p4 : P 4) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨105, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 105 i ≠ 0 → i = 4 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf106 {P : Fin 20 → Prop} (p4 : P 4) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨106, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 106 i ≠ 0 → i = 4 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf107 {P : Fin 20 → Prop} (p4 : P 4) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨107, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 107 i ≠ 0 → i = 4 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf108 {P : Fin 20 → Prop} (p4 : P 4) (p15 : P 15) (p16 : P 16) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨108, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 108 i ≠ 0 → i = 4 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf109 {P : Fin 20 → Prop} (p4 : P 4) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨109, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 109 i ≠ 0 → i = 4 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf110 {P : Fin 20 → Prop} (p4 : P 4) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨110, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 110 i ≠ 0 → i = 4 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf111 {P : Fin 20 → Prop} (p4 : P 4) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨111, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 111 i ≠ 0 → i = 4 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf112 {P : Fin 20 → Prop} (p4 : P 4) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨112, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 112 i ≠ 0 → i = 4 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf113 {P : Fin 20 → Prop} (p4 : P 4) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨113, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 113 i ≠ 0 → i = 4 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf114 {P : Fin 20 → Prop} (p4 : P 4) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨114, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 114 i ≠ 0 → i = 4 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf115 {P : Fin 20 → Prop} (p4 : P 4) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨115, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 115 i ≠ 0 → i = 4 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf116 {P : Fin 20 → Prop} (p4 : P 4) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨116, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 116 i ≠ 0 → i = 4 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf117 {P : Fin 20 → Prop} (p4 : P 4) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨117, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 117 i ≠ 0 → i = 4 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf118 {P : Fin 20 → Prop} (p4 : P 4) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨118, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 118 i ≠ 0 → i = 4 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf119 {P : Fin 20 → Prop} (p4 : P 4) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨119, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 119 i ≠ 0 → i = 4 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf120 {P : Fin 20 → Prop} (p4 : P 4) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨120, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 120 i ≠ 0 → i = 4 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf121 {P : Fin 20 → Prop} (p4 : P 4) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨121, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 121 i ≠ 0 → i = 4 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf122 {P : Fin 20 → Prop} (p4 : P 4) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨122, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 122 i ≠ 0 → i = 4 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf123 {P : Fin 20 → Prop} (p3 : P 3) (p15 : P 15) (p16 : P 16) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨123, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 123 i ≠ 0 → i = 3 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf124 {P : Fin 20 → Prop} (p3 : P 3) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨124, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 124 i ≠ 0 → i = 3 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf125 {P : Fin 20 → Prop} (p3 : P 3) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨125, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 125 i ≠ 0 → i = 3 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf126 {P : Fin 20 → Prop} (p3 : P 3) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨126, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 126 i ≠ 0 → i = 3 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf127 {P : Fin 20 → Prop} (p3 : P 3) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨127, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 127 i ≠ 0 → i = 3 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf128 {P : Fin 20 → Prop} (p3 : P 3) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨128, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 128 i ≠ 0 → i = 3 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf129 {P : Fin 20 → Prop} (p3 : P 3) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨129, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 129 i ≠ 0 → i = 3 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf130 {P : Fin 20 → Prop} (p3 : P 3) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨130, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 130 i ≠ 0 → i = 3 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf131 {P : Fin 20 → Prop} (p3 : P 3) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨131, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 131 i ≠ 0 → i = 3 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf132 {P : Fin 20 → Prop} (p3 : P 3) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨132, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 132 i ≠ 0 → i = 3 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf133 {P : Fin 20 → Prop} (p3 : P 3) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨133, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 133 i ≠ 0 → i = 3 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf134 {P : Fin 20 → Prop} (p3 : P 3) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨134, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 134 i ≠ 0 → i = 3 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf135 {P : Fin 20 → Prop} (p3 : P 3) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨135, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 135 i ≠ 0 → i = 3 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf136 {P : Fin 20 → Prop} (p3 : P 3) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨136, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 136 i ≠ 0 → i = 3 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf137 {P : Fin 20 → Prop} (p3 : P 3) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨137, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 137 i ≠ 0 → i = 3 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf138 {P : Fin 20 → Prop} (p3 : P 3) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨138, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 138 i ≠ 0 → i = 3 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf139 {P : Fin 20 → Prop} (p3 : P 3) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨139, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 139 i ≠ 0 → i = 3 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf140 {P : Fin 20 → Prop} (p3 : P 3) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨140, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 140 i ≠ 0 → i = 3 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf141 {P : Fin 20 → Prop} (p3 : P 3) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨141, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 141 i ≠ 0 → i = 3 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf142 {P : Fin 20 → Prop} (p2 : P 2) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨142, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 142 i ≠ 0 → i = 2 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf143 {P : Fin 20 → Prop} (p2 : P 2) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨143, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 143 i ≠ 0 → i = 2 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf144 {P : Fin 20 → Prop} (p2 : P 2) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨144, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 144 i ≠ 0 → i = 2 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf145 {P : Fin 20 → Prop} (p2 : P 2) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨145, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 145 i ≠ 0 → i = 2 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf146 {P : Fin 20 → Prop} (p2 : P 2) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨146, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 146 i ≠ 0 → i = 2 ∨ i = 7 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf147 {P : Fin 20 → Prop} (p2 : P 2) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨147, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 147 i ≠ 0 → i = 2 ∨ i = 3 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf148 {P : Fin 20 → Prop} (p2 : P 2) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨148, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 148 i ≠ 0 → i = 2 ∨ i = 6 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf149 {P : Fin 20 → Prop} (p2 : P 2) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨149, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 149 i ≠ 0 → i = 2 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf150 {P : Fin 20 → Prop} (p2 : P 2) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨150, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 150 i ≠ 0 → i = 2 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf151 {P : Fin 20 → Prop} (p2 : P 2) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨151, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 151 i ≠ 0 → i = 2 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf152 {P : Fin 20 → Prop} (p2 : P 2) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨152, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 152 i ≠ 0 → i = 2 ∨ i = 4 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf153 {P : Fin 20 → Prop} (p2 : P 2) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨153, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 153 i ≠ 0 → i = 2 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf154 {P : Fin 20 → Prop} (p2 : P 2) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨154, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 154 i ≠ 0 → i = 2 ∨ i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf155 {P : Fin 20 → Prop} (p2 : P 2) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨155, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 155 i ≠ 0 → i = 2 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf156 {P : Fin 20 → Prop} (p2 : P 2) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨156, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 156 i ≠ 0 → i = 2 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf157 {P : Fin 20 → Prop} (p2 : P 2) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨157, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 157 i ≠ 0 → i = 2 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf158 {P : Fin 20 → Prop} (p2 : P 2) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨158, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 158 i ≠ 0 → i = 2 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf159 {P : Fin 20 → Prop} (p1 : P 1) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨159, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 159 i ≠ 0 → i = 1 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf160 {P : Fin 20 → Prop} (p1 : P 1) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨160, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 160 i ≠ 0 → i = 1 ∨ i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf161 {P : Fin 20 → Prop} (p1 : P 1) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨161, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 161 i ≠ 0 → i = 1 ∨ i = 7 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf162 {P : Fin 20 → Prop} (p1 : P 1) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨162, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 162 i ≠ 0 → i = 1 ∨ i = 12 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf163 {P : Fin 20 → Prop} (p1 : P 1) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨163, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 163 i ≠ 0 → i = 1 ∨ i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf164 {P : Fin 20 → Prop} (p1 : P 1) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨164, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 164 i ≠ 0 → i = 1 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf165 {P : Fin 20 → Prop} (p1 : P 1) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨165, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 165 i ≠ 0 → i = 1 ∨ i = 3 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf166 {P : Fin 20 → Prop} (p1 : P 1) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨166, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 166 i ≠ 0 → i = 1 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf167 {P : Fin 20 → Prop} (p1 : P 1) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨167, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 167 i ≠ 0 → i = 1 ∨ i = 6 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf168 {P : Fin 20 → Prop} (p1 : P 1) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨168, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 168 i ≠ 0 → i = 1 ∨ i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf169 {P : Fin 20 → Prop} (p1 : P 1) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  refine ⟨169, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 169 i ≠ 0 → i = 1 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf170 {P : Fin 20 → Prop} (p1 : P 1) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨170, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 170 i ≠ 0 → i = 1 ∨ i = 4 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf171 {P : Fin 20 → Prop} (p1 : P 1) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨171, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 171 i ≠ 0 → i = 1 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf172 {P : Fin 20 → Prop} (p1 : P 1) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨172, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 172 i ≠ 0 → i = 1 ∨ i = 12 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf173 {P : Fin 20 → Prop} (p1 : P 1) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨173, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 173 i ≠ 0 → i = 1 ∨ i = 11 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf174 {P : Fin 20 → Prop} (p1 : P 1) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨174, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 174 i ≠ 0 → i = 1 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf175 {P : Fin 20 → Prop} (p1 : P 1) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨175, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 175 i ≠ 0 → i = 1 ∨ i = 12 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf176 {P : Fin 20 → Prop} (p0 : P 0) (p14 : P 14) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨176, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 176 i ≠ 0 → i = 0 ∨ i = 14 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf177 {P : Fin 20 → Prop} (p0 : P 0) (p15 : P 15) (p17 : P 17) (p18 : P 18) (p19 : P 19) : Covered P := by
  refine ⟨177, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 177 i ≠ 0 → i = 0 ∨ i = 15 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf178 {P : Fin 20 → Prop} (p0 : P 0) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨178, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 178 i ≠ 0 → i = 0 ∨ i = 7 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf179 {P : Fin 20 → Prop} (p0 : P 0) (p11 : P 11) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨179, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 179 i ≠ 0 → i = 0 ∨ i = 11 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf180 {P : Fin 20 → Prop} (p0 : P 0) (p10 : P 10) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨180, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 180 i ≠ 0 → i = 0 ∨ i = 10 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf181 {P : Fin 20 → Prop} (p0 : P 0) (p1 : P 1) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨181, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 181 i ≠ 0 → i = 0 ∨ i = 1 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf182 {P : Fin 20 → Prop} (p0 : P 0) (p9 : P 9) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨182, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 182 i ≠ 0 → i = 0 ∨ i = 9 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf183 {P : Fin 20 → Prop} (p0 : P 0) (p8 : P 8) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨183, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 183 i ≠ 0 → i = 0 ∨ i = 8 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf184 {P : Fin 20 → Prop} (p0 : P 0) (p7 : P 7) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨184, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 184 i ≠ 0 → i = 0 ∨ i = 7 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf185 {P : Fin 20 → Prop} (p0 : P 0) (p6 : P 6) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨185, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 185 i ≠ 0 → i = 0 ∨ i = 6 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf186 {P : Fin 20 → Prop} (p0 : P 0) (p5 : P 5) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨186, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 186 i ≠ 0 → i = 0 ∨ i = 5 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf187 {P : Fin 20 → Prop} (p0 : P 0) (p4 : P 4) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨187, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 187 i ≠ 0 → i = 0 ∨ i = 4 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf188 {P : Fin 20 → Prop} (p0 : P 0) (p3 : P 3) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨188, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 188 i ≠ 0 → i = 0 ∨ i = 3 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf189 {P : Fin 20 → Prop} (p0 : P 0) (p2 : P 2) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨189, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 189 i ≠ 0 → i = 0 ∨ i = 2 ∨ i = 14 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf190 {P : Fin 20 → Prop} (p0 : P 0) (p11 : P 11) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨190, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 190 i ≠ 0 → i = 0 ∨ i = 11 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf191 {P : Fin 20 → Prop} (p0 : P 0) (p10 : P 10) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨191, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 191 i ≠ 0 → i = 0 ∨ i = 10 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf192 {P : Fin 20 → Prop} (p0 : P 0) (p1 : P 1) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨192, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 192 i ≠ 0 → i = 0 ∨ i = 1 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf193 {P : Fin 20 → Prop} (p0 : P 0) (p9 : P 9) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨193, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 193 i ≠ 0 → i = 0 ∨ i = 9 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf194 {P : Fin 20 → Prop} (p0 : P 0) (p8 : P 8) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨194, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 194 i ≠ 0 → i = 0 ∨ i = 8 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf195 {P : Fin 20 → Prop} (p0 : P 0) (p7 : P 7) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨195, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 195 i ≠ 0 → i = 0 ∨ i = 7 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf196 {P : Fin 20 → Prop} (p0 : P 0) (p6 : P 6) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨196, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 196 i ≠ 0 → i = 0 ∨ i = 6 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf197 {P : Fin 20 → Prop} (p0 : P 0) (p5 : P 5) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨197, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 197 i ≠ 0 → i = 0 ∨ i = 5 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf198 {P : Fin 20 → Prop} (p0 : P 0) (p4 : P 4) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨198, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 198 i ≠ 0 → i = 0 ∨ i = 4 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf199 {P : Fin 20 → Prop} (p0 : P 0) (p3 : P 3) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨199, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 199 i ≠ 0 → i = 0 ∨ i = 3 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf200 {P : Fin 20 → Prop} (p0 : P 0) (p2 : P 2) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  refine ⟨200, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 200 i ≠ 0 → i = 0 ∨ i = 2 ∨ i = 15 ∨ i = 17 ∨ i = 19 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf201 {P : Fin 20 → Prop} (p0 : P 0) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨201, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 201 i ≠ 0 → i = 0 ∨ i = 3 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf202 {P : Fin 20 → Prop} (p0 : P 0) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨202, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 202 i ≠ 0 → i = 0 ∨ i = 6 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf203 {P : Fin 20 → Prop} (p0 : P 0) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨203, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 203 i ≠ 0 → i = 0 ∨ i = 4 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf204 {P : Fin 20 → Prop} (p0 : P 0) (p9 : P 9) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨204, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 204 i ≠ 0 → i = 0 ∨ i = 9 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf205 {P : Fin 20 → Prop} (p0 : P 0) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  refine ⟨205, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 205 i ≠ 0 → i = 0 ∨ i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 18 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf206 {P : Fin 20 → Prop} (p0 : P 0) (p10 : P 10) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨206, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 206 i ≠ 0 → i = 0 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf207 {P : Fin 20 → Prop} (p0 : P 0) (p10 : P 10) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨207, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 207 i ≠ 0 → i = 0 ∨ i = 10 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf208 {P : Fin 20 → Prop} (p0 : P 0) (p1 : P 1) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨208, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 208 i ≠ 0 → i = 0 ∨ i = 1 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf209 {P : Fin 20 → Prop} (p0 : P 0) (p1 : P 1) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨209, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 209 i ≠ 0 → i = 0 ∨ i = 1 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf210 {P : Fin 20 → Prop} (p0 : P 0) (p2 : P 2) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨210, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 210 i ≠ 0 → i = 0 ∨ i = 2 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf211 {P : Fin 20 → Prop} (p0 : P 0) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨211, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 211 i ≠ 0 → i = 0 ∨ i = 7 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf212 {P : Fin 20 → Prop} (p0 : P 0) (p2 : P 2) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨212, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 212 i ≠ 0 → i = 0 ∨ i = 2 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf213 {P : Fin 20 → Prop} (p0 : P 0) (p9 : P 9) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨213, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 213 i ≠ 0 → i = 0 ∨ i = 9 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf214 {P : Fin 20 → Prop} (p0 : P 0) (p8 : P 8) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨214, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 214 i ≠ 0 → i = 0 ∨ i = 8 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf215 {P : Fin 20 → Prop} (p0 : P 0) (p3 : P 3) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨215, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 215 i ≠ 0 → i = 0 ∨ i = 3 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf216 {P : Fin 20 → Prop} (p0 : P 0) (p7 : P 7) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨216, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 216 i ≠ 0 → i = 0 ∨ i = 7 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf217 {P : Fin 20 → Prop} (p0 : P 0) (p4 : P 4) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨217, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 217 i ≠ 0 → i = 0 ∨ i = 4 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf218 {P : Fin 20 → Prop} (p0 : P 0) (p6 : P 6) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨218, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 218 i ≠ 0 → i = 0 ∨ i = 6 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf219 {P : Fin 20 → Prop} (p0 : P 0) (p5 : P 5) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨219, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 219 i ≠ 0 → i = 0 ∨ i = 5 ∨ i = 14 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf220 {P : Fin 20 → Prop} (p0 : P 0) (p8 : P 8) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨220, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 220 i ≠ 0 → i = 0 ∨ i = 8 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf221 {P : Fin 20 → Prop} (p0 : P 0) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨221, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 221 i ≠ 0 → i = 0 ∨ i = 3 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf222 {P : Fin 20 → Prop} (p0 : P 0) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨222, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 222 i ≠ 0 → i = 0 ∨ i = 4 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf223 {P : Fin 20 → Prop} (p0 : P 0) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨223, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 223 i ≠ 0 → i = 0 ∨ i = 6 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem leaf224 {P : Fin 20 → Prop} (p0 : P 0) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  refine ⟨224, fun i hi => ?_⟩
  have h : ∀ i : Fin 20, entry 224 i ≠ 0 → i = 0 ∨ i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl <;> assumption
private theorem node753665 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf192 p0 p1 p15 p17 p19
  · exact leaf200 p0 p2 p15 p17 p19
  · exact leaf199 p0 p3 p15 p17 p19
  · exact leaf198 p0 p4 p15 p17 p19
  · exact leaf197 p0 p5 p15 p17 p19
  · exact leaf196 p0 p6 p15 p17 p19
  · exact leaf195 p0 p7 p15 p17 p19
  · exact leaf194 p0 p8 p15 p17 p19
  · exact leaf193 p0 p9 p15 p17 p19
  · exact leaf191 p0 p10 p15 p17 p19
  · exact leaf10 p11 p15 p16 p17 p19
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node229377 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf209 p0 p1 p15 p16 p17
  · exact leaf212 p0 p2 p15 p16 p17
  · exact leaf221 p0 p3 p15 p16 p17
  · exact leaf222 p0 p4 p15 p16 p17
  · exact leaf224 p0 p5 p15 p16 p17
  · exact leaf223 p0 p6 p15 p16 p17
  · exact leaf211 p0 p7 p15 p16 p17
  · exact leaf220 p0 p8 p15 p16 p17
  · exact leaf204 p0 p9 p15 p16 p17
  · exact leaf206 p0 p10 p15 p16 p17
  · exact node753665 H p0 p15 p16 p17 p19
private theorem node231424 {P : Fin 20 → Prop} (H : Hits P) (p11 : P 11) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf173 p1 p11 p15 p16 p17
  · exact leaf156 p2 p11 p15 p16 p17
  · exact leaf139 p3 p11 p15 p16 p17
  · exact leaf120 p4 p11 p15 p16 p17
  · exact leaf100 p5 p11 p15 p16 p17
  · exact leaf81 p6 p11 p15 p16 p17
  · exact leaf63 p7 p11 p15 p16 p17
  · exact leaf43 p8 p11 p15 p16 p17
  · exact leaf27 p9 p11 p15 p16 p17
  · exact leaf20 p10 p11 p15 p16 p17
  · exact leaf10 p11 p15 p16 p17 p19
private theorem node757760 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf163 p1 p12 p15 p17 p19
  · exact leaf145 p2 p12 p15 p17 p19
  · exact leaf127 p3 p12 p15 p17 p19
  · exact leaf107 p4 p12 p15 p17 p19
  · exact leaf89 p5 p12 p15 p17 p19
  · exact leaf69 p6 p12 p15 p17 p19
  · exact leaf51 p7 p12 p15 p17 p19
  · exact leaf38 p8 p12 p15 p17 p19
  · exact leaf26 p9 p12 p15 p17 p19
  · exact leaf12 p10 p12 p15 p17 p19
  · exact leaf7 p11 p12 p15 p17 p19
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node233472 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf175 p1 p12 p15 p16 p17
  · exact leaf158 p2 p12 p15 p16 p17
  · exact leaf141 p3 p12 p15 p16 p17
  · exact leaf122 p4 p12 p15 p16 p17
  · exact leaf103 p5 p12 p15 p16 p17
  · exact leaf84 p6 p12 p15 p16 p17
  · exact leaf65 p7 p12 p15 p16 p17
  · exact leaf46 p8 p12 p15 p16 p17
  · exact leaf34 p9 p12 p15 p16 p17
  · exact leaf22 p10 p12 p15 p16 p17
  · exact node757760 H p12 p15 p16 p17 p19
private theorem node761856 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf160 p1 p13 p15 p17 p19
  · exact leaf144 p2 p13 p15 p17 p19
  · exact leaf126 p3 p13 p15 p17 p19
  · exact leaf106 p4 p13 p15 p17 p19
  · exact leaf88 p5 p13 p15 p17 p19
  · exact leaf68 p6 p13 p15 p17 p19
  · exact leaf50 p7 p13 p15 p17 p19
  · exact leaf37 p8 p13 p15 p17 p19
  · exact leaf25 p9 p13 p15 p17 p19
  · exact leaf13 p10 p13 p15 p17 p19
  · exact leaf6 p11 p13 p15 p17 p19
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node237568 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf174 p1 p13 p15 p16 p17
  · exact leaf157 p2 p13 p15 p16 p17
  · exact leaf140 p3 p13 p15 p16 p17
  · exact leaf112 p4 p13 p15 p16 p17
  · exact leaf101 p5 p13 p15 p16 p17
  · exact leaf83 p6 p13 p15 p16 p17
  · exact leaf64 p7 p13 p15 p16 p17
  · exact leaf44 p8 p13 p15 p16 p17
  · exact leaf31 p9 p13 p15 p16 p17
  · exact leaf21 p10 p13 p15 p16 p17
  · exact node761856 H p13 p15 p16 p17 p19
private theorem node491528 {P : Fin 20 → Prop} (H : Hits P) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf201 p0 p3 p15 p16 p18
  · exact leaf165 p1 p3 p15 p16 p18
  · exact leaf147 p2 p3 p15 p16 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf130 p3 p11 p15 p16 p18
  · exact leaf137 p3 p12 p15 p16 p18
  · exact leaf129 p3 p13 p15 p16 p18
  · exact leaf128 p3 p14 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node491536 {P : Fin 20 → Prop} (H : Hits P) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf203 p0 p4 p15 p16 p18
  · exact leaf169 p1 p15 p16 p17 p18
  · exact leaf151 p2 p15 p16 p17 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf118 p4 p11 p15 p16 p18
  · exact leaf116 p4 p12 p15 p16 p18
  · exact leaf112 p4 p13 p15 p16 p17
  · exact leaf109 p4 p14 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node491552 {P : Fin 20 → Prop} (H : Hits P) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf205 p0 p5 p15 p16 p18
  · exact leaf168 p1 p5 p15 p16 p18
  · exact leaf151 p2 p15 p16 p17 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf95 p5 p11 p15 p16 p18
  · exact leaf97 p5 p12 p15 p16 p18
  · exact leaf93 p5 p13 p15 p16 p18
  · exact leaf90 p5 p14 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node491584 {P : Fin 20 → Prop} (H : Hits P) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf202 p0 p6 p15 p16 p18
  · exact leaf167 p1 p6 p15 p16 p18
  · exact leaf148 p2 p6 p15 p16 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf79 p6 p11 p15 p16 p18
  · exact leaf78 p6 p12 p15 p16 p18
  · exact leaf72 p6 p13 p15 p16 p18
  · exact leaf71 p6 p14 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node491648 {P : Fin 20 → Prop} (H : Hits P) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf178 p0 p7 p15 p16 p18
  · exact leaf161 p1 p7 p15 p16 p18
  · exact leaf146 p2 p7 p15 p16 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf54 p7 p11 p15 p16 p18
  · exact leaf60 p7 p12 p15 p16 p18
  · exact leaf57 p7 p13 p15 p16 p18
  · exact leaf53 p7 p14 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node491520 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf169 p1 p15 p16 p17 p18
  · exact leaf151 p2 p15 p16 p17 p18
  · exact node491528 H p3 p15 p16 p17 p18
  · exact node491536 H p4 p15 p16 p17 p18
  · exact node491552 H p5 p15 p16 p17 p18
  · exact node491584 H p6 p15 p16 p17 p18
  · exact node491648 H p7 p15 p16 p17 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node229376 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h8 with p0 | p11 | p12 | p13 | p18
  · exact node229377 H p0 p15 p16 p17
  · exact node231424 H p11 p15 p16 p17
  · exact node233472 H p12 p15 p16 p17
  · exact node237568 H p13 p15 p16 p17
  · exact node491520 H p15 p16 p17 p18
private theorem node360456 {P : Fin 20 → Prop} (H : Hits P) (p3 : P 3) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf201 p0 p3 p15 p16 p18
  · exact leaf165 p1 p3 p15 p16 p18
  · exact leaf147 p2 p3 p15 p16 p18
  · exact leaf134 p3 p8 p15 p16 p18
  · exact leaf133 p3 p9 p15 p16 p18
  · exact leaf131 p3 p10 p15 p16 p18
  · exact leaf130 p3 p11 p15 p16 p18
  · exact leaf137 p3 p12 p15 p16 p18
  · exact leaf129 p3 p13 p15 p16 p18
  · exact leaf135 p3 p14 p15 p16 p18
  · exact leaf123 p3 p15 p16 p18 p19
private theorem node360464 {P : Fin 20 → Prop} (H : Hits P) (p4 : P 4) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf203 p0 p4 p15 p16 p18
  · exact leaf170 p1 p4 p15 p16 p18
  · exact leaf152 p2 p4 p15 p16 p18
  · exact leaf110 p4 p8 p15 p16 p18
  · exact leaf114 p4 p9 p15 p16 p18
  · exact leaf117 p4 p10 p15 p16 p18
  · exact leaf118 p4 p11 p15 p16 p18
  · exact leaf116 p4 p12 p15 p16 p18
  · exact leaf115 p4 p13 p15 p16 p18
  · exact leaf111 p4 p14 p15 p16 p18
  · exact leaf108 p4 p15 p16 p18 p19
private theorem node360480 {P : Fin 20 → Prop} (H : Hits P) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf205 p0 p5 p15 p16 p18
  · exact leaf168 p1 p5 p15 p16 p18
  · exact leaf154 p2 p5 p15 p16 p18
  · exact leaf92 p5 p8 p15 p16 p18
  · exact leaf91 p5 p9 p15 p16 p18
  · exact leaf98 p5 p10 p15 p16 p18
  · exact leaf95 p5 p11 p15 p16 p18
  · exact leaf97 p5 p12 p15 p16 p18
  · exact leaf93 p5 p13 p15 p16 p18
  · exact leaf94 p5 p14 p15 p16 p18
  · exact leaf87 p5 p15 p16 p18 p19
private theorem node360512 {P : Fin 20 → Prop} (H : Hits P) (p6 : P 6) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf202 p0 p6 p15 p16 p18
  · exact leaf167 p1 p6 p15 p16 p18
  · exact leaf148 p2 p6 p15 p16 p18
  · exact leaf75 p6 p8 p15 p16 p18
  · exact leaf77 p6 p9 p15 p16 p18
  · exact leaf73 p6 p10 p15 p16 p18
  · exact leaf79 p6 p11 p15 p16 p18
  · exact leaf78 p6 p12 p15 p16 p18
  · exact leaf72 p6 p13 p15 p16 p18
  · exact leaf76 p6 p14 p15 p16 p18
  · exact leaf70 p6 p15 p16 p18 p19
private theorem node360576 {P : Fin 20 → Prop} (H : Hits P) (p7 : P 7) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h11 with p0 | p1 | p2 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p19
  · exact leaf178 p0 p7 p15 p16 p18
  · exact leaf161 p1 p7 p15 p16 p18
  · exact leaf146 p2 p7 p15 p16 p18
  · exact leaf56 p7 p8 p15 p16 p18
  · exact leaf55 p7 p9 p15 p16 p18
  · exact leaf61 p7 p10 p15 p16 p18
  · exact leaf54 p7 p11 p15 p16 p18
  · exact leaf60 p7 p12 p15 p16 p18
  · exact leaf57 p7 p13 p15 p16 p18
  · exact leaf58 p7 p14 p15 p16 p18
  · exact leaf47 p7 p15 p16 p18 p19
private theorem node360448 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p16 : P 16) (p18 : P 18) : Covered P := by
  rcases H.h9 with p3 | p4 | p5 | p6 | p7 | p17
  · exact node360456 H p3 p15 p16 p18
  · exact node360464 H p4 p15 p16 p18
  · exact node360480 H p5 p15 p16 p18
  · exact node360512 H p6 p15 p16 p18
  · exact node360576 H p7 p15 p16 p18
  · exact node491520 H p15 p16 p17 p18
private theorem node98304 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p16 : P 16) : Covered P := by
  rcases H.h2 with p17 | p18
  · exact node229376 H p15 p16 p17
  · exact node360448 H p15 p16 p18
private theorem node688129 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf192 p0 p1 p15 p17 p19
  · exact leaf200 p0 p2 p15 p17 p19
  · exact leaf199 p0 p3 p15 p17 p19
  · exact leaf198 p0 p4 p15 p17 p19
  · exact leaf197 p0 p5 p15 p17 p19
  · exact leaf196 p0 p6 p15 p17 p19
  · exact leaf195 p0 p7 p15 p17 p19
  · exact leaf194 p0 p8 p15 p17 p19
  · exact leaf193 p0 p9 p15 p17 p19
  · exact leaf191 p0 p10 p15 p17 p19
  · exact leaf190 p0 p11 p15 p17 p19
  · exact leaf177 p0 p15 p17 p18 p19
private theorem node692224 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf163 p1 p12 p15 p17 p19
  · exact leaf145 p2 p12 p15 p17 p19
  · exact leaf127 p3 p12 p15 p17 p19
  · exact leaf107 p4 p12 p15 p17 p19
  · exact leaf89 p5 p12 p15 p17 p19
  · exact leaf69 p6 p12 p15 p17 p19
  · exact leaf51 p7 p12 p15 p17 p19
  · exact leaf38 p8 p12 p15 p17 p19
  · exact leaf26 p9 p12 p15 p17 p19
  · exact leaf12 p10 p12 p15 p17 p19
  · exact leaf7 p11 p12 p15 p17 p19
  · exact leaf4 p12 p15 p17 p18 p19
private theorem node696320 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf160 p1 p13 p15 p17 p19
  · exact leaf144 p2 p13 p15 p17 p19
  · exact leaf126 p3 p13 p15 p17 p19
  · exact leaf106 p4 p13 p15 p17 p19
  · exact leaf88 p5 p13 p15 p17 p19
  · exact leaf68 p6 p13 p15 p17 p19
  · exact leaf50 p7 p13 p15 p17 p19
  · exact leaf37 p8 p13 p15 p17 p19
  · exact leaf25 p9 p13 p15 p17 p19
  · exact leaf13 p10 p13 p15 p17 p19
  · exact leaf6 p11 p13 p15 p17 p19
  · exact leaf2 p13 p17 p18 p19
private theorem node753664 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h8 with p0 | p11 | p12 | p13 | p18
  · exact node753665 H p0 p15 p16 p17 p19
  · exact leaf10 p11 p15 p16 p17 p19
  · exact node757760 H p12 p15 p16 p17 p19
  · exact node761856 H p13 p15 p16 p17 p19
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node688128 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h7 with p0 | p12 | p13 | p16
  · exact node688129 H p0 p15 p17 p19
  · exact node692224 H p12 p15 p17 p19
  · exact node696320 H p13 p15 p17 p19
  · exact node753664 H p15 p16 p17 p19
private theorem node163840 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) (p17 : P 17) : Covered P := by
  rcases H.h3 with p16 | p19
  · exact node229376 H p15 p16 p17
  · exact node688128 H p15 p17 p19
private theorem node32768 {P : Fin 20 → Prop} (H : Hits P) (p15 : P 15) : Covered P := by
  rcases H.h1 with p16 | p17
  · exact node98304 H p15 p16
  · exact node163840 H p15 p17
private theorem node745472 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf159 p1 p13 p14 p17 p19
  · exact leaf142 p2 p13 p14 p17 p19
  · exact leaf124 p3 p13 p14 p17 p19
  · exact leaf104 p4 p13 p14 p17 p19
  · exact leaf85 p5 p13 p14 p17 p19
  · exact leaf66 p6 p13 p14 p17 p19
  · exact leaf48 p7 p13 p14 p17 p19
  · exact leaf35 p8 p13 p14 p17 p19
  · exact leaf23 p9 p13 p14 p17 p19
  · exact leaf11 p10 p13 p14 p17 p19
  · exact leaf5 p11 p13 p14 p17 p19
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node221184 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf171 p1 p13 p14 p16 p17
  · exact leaf153 p2 p13 p14 p16 p17
  · exact leaf138 p3 p13 p14 p16 p17
  · exact leaf119 p4 p13 p14 p16 p17
  · exact leaf99 p5 p13 p14 p16 p17
  · exact leaf80 p6 p13 p14 p16 p17
  · exact leaf62 p7 p13 p14 p16 p17
  · exact leaf42 p8 p13 p14 p16 p17
  · exact leaf33 p9 p13 p14 p16 p17
  · exact leaf19 p10 p13 p14 p16 p17
  · exact node745472 H p13 p14 p16 p17 p19
private theorem node483328 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf166 p1 p14 p16 p17 p18
  · exact leaf150 p2 p14 p16 p17 p18
  · exact leaf128 p3 p14 p16 p17 p18
  · exact leaf109 p4 p14 p16 p17 p18
  · exact leaf90 p5 p14 p16 p17 p18
  · exact leaf71 p6 p14 p16 p17 p18
  · exact leaf53 p7 p14 p16 p17 p18
  · exact leaf39 p8 p14 p16 p17 p18
  · exact leaf28 p9 p14 p16 p17 p18
  · exact leaf16 p10 p14 p16 p17 p18
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node499712 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p15 : P 15) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf169 p1 p15 p16 p17 p18
  · exact leaf151 p2 p15 p16 p17 p18
  · exact leaf129 p3 p13 p15 p16 p18
  · exact leaf112 p4 p13 p15 p16 p17
  · exact leaf93 p5 p13 p15 p16 p18
  · exact leaf72 p6 p13 p15 p16 p18
  · exact leaf57 p7 p13 p15 p16 p18
  · exact leaf40 p8 p15 p16 p17 p18
  · exact leaf30 p9 p15 p16 p17 p18
  · exact leaf18 p10 p15 p16 p17 p18
  · exact leaf0 p15 p16 p17 p18 p19
private theorem node466944 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h6 with p14 | p15 | p19
  · exact node483328 H p13 p14 p16 p17 p18
  · exact node499712 H p13 p15 p16 p17 p18
  · exact leaf2 p13 p17 p18 p19
private theorem node204800 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h5 with p14 | p15 | p18
  · exact node221184 H p13 p14 p16 p17
  · exact node237568 H p13 p15 p16 p17
  · exact node466944 H p13 p16 p17 p18
private theorem node737281 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf181 p0 p1 p14 p17 p19
  · exact leaf189 p0 p2 p14 p17 p19
  · exact leaf188 p0 p3 p14 p17 p19
  · exact leaf187 p0 p4 p14 p17 p19
  · exact leaf186 p0 p5 p14 p17 p19
  · exact leaf185 p0 p6 p14 p17 p19
  · exact leaf184 p0 p7 p14 p17 p19
  · exact leaf183 p0 p8 p14 p17 p19
  · exact leaf182 p0 p9 p14 p17 p19
  · exact leaf180 p0 p10 p14 p17 p19
  · exact leaf9 p11 p14 p16 p17 p19
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node212993 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf208 p0 p1 p14 p16 p17
  · exact leaf210 p0 p2 p14 p16 p17
  · exact leaf215 p0 p3 p14 p16 p17
  · exact leaf217 p0 p4 p14 p16 p17
  · exact leaf219 p0 p5 p14 p16 p17
  · exact leaf218 p0 p6 p14 p16 p17
  · exact leaf216 p0 p7 p14 p16 p17
  · exact leaf214 p0 p8 p14 p16 p17
  · exact leaf213 p0 p9 p14 p16 p17
  · exact leaf207 p0 p10 p14 p16 p17
  · exact node737281 H p0 p14 p16 p17 p19
private theorem node215040 {P : Fin 20 → Prop} (H : Hits P) (p11 : P 11) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf164 p1 p11 p14 p16 p17
  · exact leaf149 p2 p11 p14 p16 p17
  · exact leaf132 p3 p11 p14 p16 p17
  · exact leaf113 p4 p11 p14 p16 p17
  · exact leaf96 p5 p11 p14 p16 p17
  · exact leaf74 p6 p11 p14 p16 p17
  · exact leaf52 p7 p11 p14 p16 p17
  · exact leaf41 p8 p11 p14 p16 p17
  · exact leaf29 p9 p11 p14 p16 p17
  · exact leaf15 p10 p11 p14 p16 p17
  · exact leaf9 p11 p14 p16 p17 p19
private theorem node741376 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf162 p1 p12 p14 p17 p19
  · exact leaf143 p2 p12 p14 p17 p19
  · exact leaf125 p3 p12 p14 p17 p19
  · exact leaf105 p4 p12 p14 p17 p19
  · exact leaf86 p5 p12 p14 p17 p19
  · exact leaf67 p6 p12 p14 p17 p19
  · exact leaf49 p7 p12 p14 p17 p19
  · exact leaf36 p8 p12 p14 p17 p19
  · exact leaf24 p9 p12 p14 p17 p19
  · exact leaf14 p10 p12 p14 p17 p19
  · exact leaf8 p11 p12 p14 p17 p19
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node217088 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf172 p1 p12 p14 p16 p17
  · exact leaf155 p2 p12 p14 p16 p17
  · exact leaf136 p3 p12 p14 p16 p17
  · exact leaf121 p4 p12 p14 p16 p17
  · exact leaf102 p5 p12 p14 p16 p17
  · exact leaf82 p6 p12 p14 p16 p17
  · exact leaf59 p7 p12 p14 p16 p17
  · exact leaf45 p8 p12 p14 p16 p17
  · exact leaf32 p9 p12 p14 p16 p17
  · exact leaf17 p10 p12 p14 p16 p17
  · exact node741376 H p12 p14 p16 p17 p19
private theorem node475136 {P : Fin 20 → Prop} (H : Hits P) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p18 : P 18) : Covered P := by
  rcases H.h10 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p19
  · exact leaf166 p1 p14 p16 p17 p18
  · exact leaf150 p2 p14 p16 p17 p18
  · exact leaf128 p3 p14 p16 p17 p18
  · exact leaf109 p4 p14 p16 p17 p18
  · exact leaf90 p5 p14 p16 p17 p18
  · exact leaf71 p6 p14 p16 p17 p18
  · exact leaf53 p7 p14 p16 p17 p18
  · exact leaf39 p8 p14 p16 p17 p18
  · exact leaf28 p9 p14 p16 p17 p18
  · exact leaf16 p10 p14 p16 p17 p18
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node212992 {P : Fin 20 → Prop} (H : Hits P) (p14 : P 14) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h8 with p0 | p11 | p12 | p13 | p18
  · exact node212993 H p0 p14 p16 p17
  · exact node215040 H p11 p14 p16 p17
  · exact node217088 H p12 p14 p16 p17
  · exact node221184 H p13 p14 p16 p17
  · exact node475136 H p14 p16 p17 p18
private theorem node196608 {P : Fin 20 → Prop} (H : Hits P) (p16 : P 16) (p17 : P 17) : Covered P := by
  rcases H.h4 with p13 | p14 | p15
  · exact node204800 H p13 p16 p17
  · exact node212992 H p14 p16 p17
  · exact node229376 H p15 p16 p17
private theorem node679936 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf159 p1 p13 p14 p17 p19
  · exact leaf142 p2 p13 p14 p17 p19
  · exact leaf124 p3 p13 p14 p17 p19
  · exact leaf104 p4 p13 p14 p17 p19
  · exact leaf85 p5 p13 p14 p17 p19
  · exact leaf66 p6 p13 p14 p17 p19
  · exact leaf48 p7 p13 p14 p17 p19
  · exact leaf35 p8 p13 p14 p17 p19
  · exact leaf23 p9 p13 p14 p17 p19
  · exact leaf11 p10 p13 p14 p17 p19
  · exact leaf5 p11 p13 p14 p17 p19
  · exact leaf2 p13 p17 p18 p19
private theorem node663552 {P : Fin 20 → Prop} (H : Hits P) (p13 : P 13) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h5 with p14 | p15 | p18
  · exact node679936 H p13 p14 p17 p19
  · exact node696320 H p13 p15 p17 p19
  · exact leaf2 p13 p17 p18 p19
private theorem node671745 {P : Fin 20 → Prop} (H : Hits P) (p0 : P 0) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf181 p0 p1 p14 p17 p19
  · exact leaf189 p0 p2 p14 p17 p19
  · exact leaf188 p0 p3 p14 p17 p19
  · exact leaf187 p0 p4 p14 p17 p19
  · exact leaf186 p0 p5 p14 p17 p19
  · exact leaf185 p0 p6 p14 p17 p19
  · exact leaf184 p0 p7 p14 p17 p19
  · exact leaf183 p0 p8 p14 p17 p19
  · exact leaf182 p0 p9 p14 p17 p19
  · exact leaf180 p0 p10 p14 p17 p19
  · exact leaf179 p0 p11 p14 p17 p19
  · exact leaf176 p0 p14 p17 p18 p19
private theorem node675840 {P : Fin 20 → Prop} (H : Hits P) (p12 : P 12) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h12 with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p18
  · exact leaf162 p1 p12 p14 p17 p19
  · exact leaf143 p2 p12 p14 p17 p19
  · exact leaf125 p3 p12 p14 p17 p19
  · exact leaf105 p4 p12 p14 p17 p19
  · exact leaf86 p5 p12 p14 p17 p19
  · exact leaf67 p6 p12 p14 p17 p19
  · exact leaf49 p7 p12 p14 p17 p19
  · exact leaf36 p8 p12 p14 p17 p19
  · exact leaf24 p9 p12 p14 p17 p19
  · exact leaf14 p10 p12 p14 p17 p19
  · exact leaf8 p11 p12 p14 p17 p19
  · exact leaf3 p12 p14 p17 p18 p19
private theorem node737280 {P : Fin 20 → Prop} (H : Hits P) (p14 : P 14) (p16 : P 16) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h8 with p0 | p11 | p12 | p13 | p18
  · exact node737281 H p0 p14 p16 p17 p19
  · exact leaf9 p11 p14 p16 p17 p19
  · exact node741376 H p12 p14 p16 p17 p19
  · exact node745472 H p13 p14 p16 p17 p19
  · exact leaf1 p14 p16 p17 p18 p19
private theorem node671744 {P : Fin 20 → Prop} (H : Hits P) (p14 : P 14) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h7 with p0 | p12 | p13 | p16
  · exact node671745 H p0 p14 p17 p19
  · exact node675840 H p12 p14 p17 p19
  · exact node679936 H p13 p14 p17 p19
  · exact node737280 H p14 p16 p17 p19
private theorem node655360 {P : Fin 20 → Prop} (H : Hits P) (p17 : P 17) (p19 : P 19) : Covered P := by
  rcases H.h4 with p13 | p14 | p15
  · exact node663552 H p13 p17 p19
  · exact node671744 H p14 p17 p19
  · exact node688128 H p15 p17 p19
private theorem node131072 {P : Fin 20 → Prop} (H : Hits P) (p17 : P 17) : Covered P := by
  rcases H.h3 with p16 | p19
  · exact node196608 H p16 p17
  · exact node655360 H p17 p19
theorem support_cover {P : Fin 20 → Prop} (H : Hits P)  : Covered P := by
  rcases H.h0 with p15 | p17
  · exact node32768 H p15
  · exact node131072 H p17
end APPT
