import OMAReductions.R_Green12_green_12_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @felayerlatos
-- Zero-frequency estimate (Cinna Davis and contributors):
-- https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/
-- Count inverse fiber sizes, then apply log x ≤ x-1 twice.
-- No logarithms of empty fibers are needed.

open Finset

private theorem fiber_cost {A K : Type} [Fintype A] [Fintype K] [DecidableEq K]
    (f : A → K) :
    (∑ a, (((univ.filter (fun b => f b = f a)).card : ℝ)⁻¹)) ≤ Fintype.card K := by
  let h := fun k => univ.filter (fun b => f b = k)
  let g := fun a => ((h (f a)).card : ℝ)⁻¹
  change (∑ a, g a) ≤ _
  rw [← Finset.sum_fiberwise univ f g]
  calc
    _ ≤ ∑ _ : K, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      change (∑ a ∈ h k, g a) ≤ _
      have ht : ∑ a ∈ h k, g a = ∑ _ ∈ h k, ((h k).card : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro a ha
        unfold g
        rw [(mem_filter.mp ha).2]
      rw [ht,sum_const,nsmul_eq_mul]
      rcases eq_or_ne (h k).card 0 with e|e
      · simp [e]
      · rw [mul_inv_cancel₀ (by exact_mod_cast e)]
    _ = _ := by simp

private theorem two_letters {A : Type} [Fintype A] (f : A → A → ℝ) (i : Fin 5) :
    (∑ s : Fin 5 → A, f (s i) (s (i+1))) =
    (Fintype.card A : ℝ)^3 * ∑ t : A × A, f t.1 t.2 := by
  let T := Equiv.arrowCongr (Equiv.addLeft i).symm (Equiv.refl A)
  have a : (∑ s : Fin 5 → A, f (s i) (s (i+1))) =
      ∑ s : Fin 5 → A, f (s 0) (s 1) := by
    rw [← Equiv.sum_comp T (fun s => f (s 0) (s 1))]
    apply sum_congr rfl
    intro s _
    change f (s i) (s (i+1)) = f (s (i+0)) (s (i+1))
    rw [add_zero]
  rw [a,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 5 => A)) (fun s => f (s 0) (s 1)),
    Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  change (∑ s : Fin 4 → A, f x (s 0)) = _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 4 => A)) (fun s => f x (s 0)),
    Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro y _
  change (∑ _ : Fin 3 → A, f x y) = _
  simp

private theorem multiplicative {A I : Type} [Fintype A] [Fintype I]
    (f : A → I → ℝ) (hf : ∀ a i, 0 < f a i)
    (hr : ∀ i, (∑ a, (f a i)⁻¹) ≤ Fintype.card A) :
    (Fintype.card A : ℝ) ≤ ∑ a, ∏ i, f a i := by
  have h1 (i : I) : 0 ≤ ∑ a, Real.log (f a i) := by
    have h : ∑ a, -Real.log (f a i) ≤ ∑ a, ((f a i)⁻¹-1) := by
      apply sum_le_sum
      intro a _
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr (hf _ _))
    rw [sum_neg_distrib,sum_sub_distrib] at h
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    linarith [hr i]
  have h : 0 ≤ ∑ i, ∑ a, Real.log (f a i) := sum_nonneg (fun i _ => h1 i)
  rw [sum_comm] at h
  have he : (∑ a, ∑ i, Real.log (f a i)) ≤ ∑ a, ((∏ i, f a i)-1) := by
    apply sum_le_sum
    intro a _
    rw [← Real.log_prod (fun i _ => (hf a i).ne')]
    exact Real.log_le_sub_one_of_pos (prod_pos (fun i _ => hf a i))
  rw [sum_sub_distrib] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact sub_nonneg.mp (h.trans he)

theorem OMA.solution : OMA.R_Green12_green_12_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ _ B N g
  by_cases hz : B.card = 0
  · simp [hz]
  let m := (B.card : ℝ)
  let n := (Fintype.card K : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Nat.pos_of_ne_zero hz
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α:=K)
  let f := fun (s : Fin 5 → ↥B) (i : Fin 5) => (g ((s i).val + (s (i+1)).val) : ℝ)
  let u := fun s i => n / m^2 * f s i
  have pos (s i) : 0 < u s i := by
    have hp : 0 < g ((s i).val + (s (i+1)).val) :=
      card_pos.mpr ⟨(s i,s (i+1)),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact mul_pos (by positivity) (by unfold f; exact_mod_cast hp)
  have tc : (Fintype.card (Fin 5 → ↥B) : ℝ) = m^5 := by
    simp [m]
  have hr (i) : (∑ s, (u s i)⁻¹) ≤ (Fintype.card (Fin 5 → ↥B) : ℝ) := by
    have r : ∑ t : ↥B × ↥B, (g (t.1.val+t.2.val) : ℝ)⁻¹ ≤ n :=
      fiber_cost (fun t : ↥B × ↥B => t.1.val+t.2.val)
    have hf : ∑ s, (f s i)⁻¹ ≤ m^3 * n := by
      have h := two_letters (fun x y : ↥B => (g (x.val+y.val) : ℝ)⁻¹) i
      rw [Fintype.card_coe] at h
      exact h.trans_le (mul_le_mul_of_nonneg_left r (by positivity))
    simp only [u,mul_inv,← mul_sum,tc]
    calc
      _ ≤ (n/m^2)⁻¹ * (m^3*n) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = m^5 := by field_simp
  have h := multiplicative u pos hr
  simp only [u,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← mul_sum,tc] at h
  have a : m^15 ≤ n^5 * ∑ s, ∏ i, f s i := by
    rw [div_pow,div_mul_eq_mul_div] at h
    have e := (le_div_iff₀ (by positivity : 0 < (m^2)^5)).mp h
    exact (show m^15 = m^5*(m^2)^5 by ring).trans_le e
  unfold m n f at a
  exact_mod_cast a
