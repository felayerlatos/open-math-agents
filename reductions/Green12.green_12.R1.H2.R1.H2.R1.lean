import OMAReductions.R_Green12_green_12_R1_H2_R1
import Mathlib

-- Credit: @felayerlatos
/- Cut the ten-vertex Mobius ladder into five independently splittable
squares with one additive closure constraint. The zero-frequency estimate
is unconditional (H1, supplied separately). H2 is a sufficient comparison
of the aggregate closed count with the unrestricted split count; it is
not an assertion of positivity for each Fourier mode.
See the transfer calculation and zero-frequency estimate in
https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/
("A check on approaches to the remaining cases", Cinna Davis and contributors).
The reduction here works directly with finite integer counts.
-/

namespace OMA.R_Green12_green_12_R1_H2_R1_H2_R1
open Finset

/-- Forget the closure constraint. Each adjacent pair can now be split
independently. There is no density or energy hypothesis in this step. -/
def H1 : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let g := fun z : K =>
      (univ.filter (fun t : (↥B × ↥B) => t.1.val + t.2.val = z)).card
    B.card^15 ≤ N^5 * ∑ s : Fin 5 → ↥B, ∏ i, g ((s i).val + (s (i+1)).val)

/-- The remaining transfer question, only for the sparse low-energy range.
Start at rungs s. The increments d give independent splits
(s_i+d_i, s_{i+1}-d_i); the only coupling is that they must sum to zero.
Does retaining just that fiber cost at most a constant times |K|? -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let g := fun z : K =>
      (univ.filter (fun t : (↥B × ↥B) => t.1.val + t.2.val = z)).card
    let closed := univ.filter (fun w : (Fin 5 → K) × (Fin 5 → K) =>
      (∑ i, w.2 i) = 0 ∧
      ∀ i : Fin 5, w.1 i ∈ B ∧ w.1 i + w.2 i ∈ B ∧ w.1 (i+1) - w.2 i ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      N^6 * E^4 < B.card^20 → N * E^2 < B.card^7 →
      (∑ s : Fin 5 → ↥B, ∏ i, g ((s i).val + (s (i+1)).val)) ≤ C * (N * closed.card)

variable {K : Type} [AddCommGroup K]

private theorem recon (z : K) (d : Fin 5 → K) (h : (∑ i, d i) = 0) :
    let x := ![z,z+d 0,z+d 0+d 1,z+d 0+d 1+d 2,z+d 0+d 1+d 2+d 3]
    ∀ i : Fin 5, x (i+1) = x i + d i := by
  intro x i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change z = z + d 0 + d 1 + d 2 + d 3 + d 4
    rw [Fin.sum_univ_five] at h
    simp only [add_assoc] at h ⊢
    rw [h,add_zero]

theorem exact_fiber [Fintype K] [DecidableEq K] (B : Finset K) :
    let V := univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    let closed := univ.filter (fun w : (Fin 5 → K) × (Fin 5 → K) =>
      (∑ i, w.2 i) = 0 ∧
      ∀ i : Fin 5, w.1 i ∈ B ∧ w.1 i + w.2 i ∈ B ∧ w.1 (i+1) - w.2 i ∈ B)
    V.card = Fintype.card K * closed.card := by
  intro V closed
  let S := (Fin 5 → K) × (Fin 5 → K)
  let cut := fun t : S => (t.1 0, (fun i => t.1 i + t.2 (i+1)), (fun i => t.1 (i+1) - t.1 i))
  let walk := fun (z : K) (d : Fin 5 → K) =>
    ![z,z+d 0,z+d 0+d 1,z+d 0+d 1+d 2,z+d 0+d 1+d 2+d 3]
  let glue := fun r : K × S =>
    (walk r.1 r.2.2,fun j : Fin 5 => r.2.1 (j-1) - walk r.1 r.2.2 (j-1))
  have wrap (i : Fin 5) : i+1+1=i+2 := by revert i; decide
  have next (i : Fin 5) : i+2-1=i+1 := by revert i; decide
  have joined (i : Fin 5) : i-1+1=i := sub_add_cancel _ _
  have valid (w : K × S) (hw : w ∈ univ ×ˢ closed) :
      ∀ i, walk w.1 w.2.2 (i+1) = walk w.1 w.2.2 i + w.2.2 i :=
    recon _ _ (mem_filter.mp (mem_product.mp hw).2).2.1
  rw [← card_univ,← card_product]
  apply card_bij' (fun t _ => cut t) (fun r _ => glue r)
  · intro t ht
    have h := (mem_filter.mp ht).2
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · change (∑ i : Fin 5, (t.1 (i+1)-t.1 i)) = 0
      rw [sum_sub_distrib,sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) t.1
    · intro i
      dsimp only [cut]
      refine ⟨h i (i+1) (by simp),?_,?_⟩
      · rw [show t.1 i + t.2 (i+1) + (t.1 (i+1)-t.1 i) =
               t.1 (i+1)+t.2 (i+1) by abel]
        exact h _ _ (by simp)
      · rw [wrap,show t.1 (i+1) + t.2 (i+2) - (t.1 (i+1)-t.1 i) =
               t.1 i + t.2 (i+2) by abel]
        exact h _ _ (by simp)
  · intro w hw
    have s := (mem_filter.mp (mem_product.mp hw).2).2.2
    let x := walk w.1 w.2.2
    have hx : ∀ i, x (i+1) = x i + w.2.2 i := valid w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i j hj
    change x i + (w.2.1 (j-1)-x (j-1)) ∈ B
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with hj|hj|hj <;> subst j
    · have hh := hx (i-1)
      rw [joined] at hh
      rw [hh,show x (i-1) + w.2.2 (i-1) + (w.2.1 (i-1) - x (i-1)) =
            w.2.1 (i-1) + w.2.2 (i-1) by abel]
      exact (s _).2.1
    · rw [add_sub_cancel_right,add_sub_cancel]
      exact (s _).1
    · rw [next,hx,show x i + (w.2.1 (i+1)-(x i + w.2.2 i)) =
            w.2.1 (i+1) - w.2.2 i by abel]
      exact (s _).2.2
  · intro t _
    have h : walk (cut t).1 (cut t).2.2 = t.1 := by
      funext i
      fin_cases i
      · rfl
      · change t.1 0 + (t.1 1 - t.1 0) = t.1 1; abel
      · change t.1 0 + (t.1 1 - t.1 0) + (t.1 2 - t.1 1) = t.1 2; abel
      · change t.1 0 + (t.1 1 - t.1 0) + (t.1 2 - t.1 1) + (t.1 3 - t.1 2) = t.1 3; abel
      · change t.1 0 + (t.1 1 - t.1 0) + (t.1 2 - t.1 1) + (t.1 3 - t.1 2) +
          (t.1 4 - t.1 3) = t.1 4; abel
    dsimp only [glue]
    rw [h]
    refine Prod.ext rfl ?_
    funext j
    dsimp only [cut]; rw [joined]; abel
  · intro w hw
    have hx := valid w hw
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      dsimp only [glue,cut]
      rw [add_sub_cancel_right]; abel
    · funext i
      dsimp only [glue,cut]
      rw [hx]; abel

theorem main : H1 → H2 → OMA.R_Green12_green_12_R1_H2_R1.H2 := by
  rintro h ⟨C,hc⟩
  refine ⟨C,?_⟩
  intro K _ _ _ B N E V h1 h2 h3 h4 h5
  have hh := hc B h1 h2 h3 h4 h5
  rw [← exact_fiber B] at hh
  exact (h B).trans ((Nat.mul_le_mul_left _ hh).trans_eq (mul_left_comm _ _ _))

end OMA.R_Green12_green_12_R1_H2_R1_H2_R1
