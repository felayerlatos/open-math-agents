import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1_H1_R1
import Mathlib

-- Credit: @felayerlatos
-- A four-point Pólya certificate. Sample independent letters for necessity;
-- at most six kinds of repeated indices need be paid for sufficiency.
-- The kernel need not be symmetric. See also Powers and Reznick (2001).

open Finset

variable {A : Type} [Fintype A]

private theorem exchange {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ)
    (f : X → Y → ℝ) : (∑ x, p x * ∑ y, f x y) = ∑ y, ∑ x, p x * f x y := by
  simp_rw [mul_sum]; rw [sum_comm]

private theorem independent {n : ℕ} (p : A → ℝ) (hp : ∑ a, p a = 1)
    (i j k l : Fin n) (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (f g h t : A → ℝ) :
    ∑ w : Fin n → A, (∏ r, p (w r)) * (f (w i) * g (w j) * h (w k) * t (w l)) =
    (∑ a, p a * f a) * (∑ a, p a * g a) * (∑ a, p a * h a) * ∑ a, p a * t a := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  let U := fun (r : Fin n) (a : A) => p a * ((if r=i then f a else 1) *
    (if r=j then g a else 1) * (if r=k then h a else 1) * (if r=l then t a else 1))
  have he (r : Fin n) : ∑ a, U r a =
      (if r=i then ∑ a, p a * f a else 1) * (if r=j then ∑ a, p a * g a else 1) *
      (if r=k then ∑ a, p a * h a else 1) * (if r=l then ∑ a, p a * t a else 1) := by
    by_cases hi : r=i
    · subst r; simp [U,hij,hik,hil]
    by_cases hj : r=j
    · subst r; simp [U,hi,hjk,hjl]
    by_cases hk : r=k
    · subst r; simp [U,hi,hj,hkl]
    by_cases hl : r=l
    · subst r; simp [U,hi,hj,hk]
    simp [U,hi,hj,hk,hl,hp]
  have hU := Fintype.prod_sum (κ := fun _ : Fin n => A) U
  simp_rw [he] at hU
  simp only [prod_mul_distrib, prod_ite_eq',mem_univ,if_true] at hU
  rw [hU]
  refine sum_congr rfl fun w _ => ?_
  simp only [U,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]

private theorem quad_mean {n : ℕ} (p : A → ℝ) (hp : ∑ a, p a = 1)
    (i j k l : Fin n) (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (K : A → A → A → A → ℝ) :
    ∑ w : Fin n → A, (∏ r, p (w r)) * K (w i) (w j) (w k) (w l) =
    ∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d * K a b c d := by
  classical
  let δ : A → A → ℝ := fun x y => if x=y then 1 else 0
  have he (w : Fin n → A) : K (w i) (w j) (w k) (w l) =
      ∑ a, ∑ b, ∑ c, ∑ d, δ a (w i) * δ b (w j) * δ c (w k) * δ d (w l) * K a b c d := by
    simp [δ,ite_mul,mul_ite]
  simp_rw [he]
  rw [exchange]
  refine sum_congr rfl fun a _ => ?_
  rw [exchange]
  refine sum_congr rfl fun b _ => ?_
  rw [exchange]
  refine sum_congr rfl fun c _ => ?_
  rw [exchange]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [← mul_assoc _ _ (K a b c d)]
  rw [← sum_mul,independent p hp i j k l hd]
  simp [δ,mul_ite]


private theorem sample (K : A → A → A → A → ℝ) (p : A → ℝ)
    (h0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (hK : ∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d * K a b c d ≤ 0) (n : ℕ) :
    ∃ w : Fin n → A,
      ∑ i, ∑ j, ∑ k, ∑ l,
        (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
         then K (w i) (w j) (w k) (w l) else 0) ≤ 0 := by
  let wgt := fun w : Fin n → A => ∏ r, p (w r)
  let val := fun (w : Fin n → A) (i j k l : Fin n) =>
    if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
      then K (w i) (w j) (w k) (w l) else 0
  have hm : ∑ w, wgt w * (∑ i, ∑ j, ∑ k, ∑ l, val w i j k l) ≤ 0 := by
    rw [exchange]
    refine sum_nonpos (fun i _ => ?_)
    rw [exchange]
    refine sum_nonpos (fun j _ => ?_)
    rw [exchange]
    refine sum_nonpos (fun k _ => ?_)
    rw [exchange]
    refine sum_nonpos (fun l _ => ?_)
    by_cases hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    · simp only [val,if_pos hd,wgt]
      rwa [quad_mean p hp i j k l hd K]
    · simp [val,hd]
  have hpos : ∃ a, 0 < p a := by
    by_contra! hn
    have he := sum_nonpos (s:=univ) (fun a _ => hn a)
    rw [hp] at he
    norm_num at he
  obtain ⟨a,ha⟩ := hpos
  by_contra! hh
  refine hm.not_gt (sum_pos' (fun w _ => mul_nonneg
    (prod_nonneg (fun i _ => h0 (w i))) (hh w).le) ?_)
  exact ⟨fun _ => a,mem_univ _,mul_pos (prod_pos (fun _ _ => ha)) (hh _)⟩

private theorem collisions (n : ℕ) (L : Fin n → Fin n → Fin n → Fin n → ℝ) (B : ℝ)
    (hb : 0 ≤ B) (h : ∀ i j k l, L i j k l ≤ B) :
    (∑ i, ∑ j, ∑ k, ∑ l, L i j k l) ≤
    (∑ i, ∑ j, ∑ k, ∑ l, (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
                             then L i j k l else 0)) + 6 * B * n^3 := by
  let f := fun i j : Fin n => if i=j then B else 0
  let R := fun (i j k l : Fin n) => f i j + f i k + f i l + f j k + f j l + f k l
  have r : (∑ i, ∑ j, ∑ k, ∑ l, R i j k l) = 6 * B * n^3 := by
    simp only [R,f,sum_add_distrib]
    simp
    ring
  rw [← r]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    sum_le_sum fun l _ => ?_
  have hf (a b) : 0 ≤ f a b := by unfold f; split; exact hb; exact le_rfl
  have hr {a b} (e : a=b) : f a b = B := if_pos e
  have h1 := hf i j
  have h2 := hf i k
  have h3 := hf i l
  have h4 := hf j k
  have h5 := hf j l
  have h6 := hf k l
  have h7 := h i j k l
  unfold R
  split
  · linarith
  · rename_i neg
    simp only [not_and_or,not_not] at neg
    rcases neg with r|r|r|r|r|r <;> linarith [hr r]

private theorem empirical (K : A → A → A → A → ℝ) {n : ℕ} (hn : 0 < n) (w : Fin n → A) :
    ∃ p ∈ stdSimplex ℝ A,
      (n:ℝ)^4 * (∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d * K a b c d) =
      ∑ i, ∑ j, ∑ k, ∑ l, K (w i) (w j) (w k) (w l) := by
  classical
  let p : A → ℝ := fun a => (∑ i, if w i = a then (1:ℝ) else 0) / n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hp (a) : (n:ℝ)*p a = ∑ i, if w i = a then (1:ℝ) else 0 := by
    unfold p; field_simp
  have hg (f : A → ℝ) : ∑ a, (n * p a) * f a = ∑ i, f (w i) := by
    simp_rw [hp,sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  refine ⟨p, ⟨(fun a => div_nonneg (sum_nonneg (fun i _ => by split <;> norm_num))
    (Nat.cast_nonneg _)),?_⟩, ?_⟩
  · have h1 := hg (fun _ => 1)
    simp only [mul_one,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    apply mul_left_cancel₀ hn'
    rw [h1,mul_one]
  have hpoly (a b c d : A) :
      (n:ℝ)^4 * (p a * p b * p c * p d * K a b c d) =
      n*p a * (n*p b * (n*p c * (n*p d * K a b c d))) := by ring
  simp_rw [mul_sum,hpoly]
  simp_rw [← mul_sum,hg]


set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_3_open_R1_H1_R1.H2 := by
  classical
  intro A _ _ K
  constructor
  · rintro ⟨p,h0,hp,hK⟩
    exact sample K p h0 hp hK
  intro h
  let g := fun p : A → ℝ =>
    ∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d * K a b c d
  have hcon : Continuous g := by unfold g; fun_prop
  have hn : (stdSimplex ℝ A).Nonempty :=
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary A)⟩
  obtain ⟨p,hp,hmin⟩ := (isCompact_stdSimplex ℝ A).exists_isMinOn hn hcon.continuousOn
  refine ⟨p,hp.1,hp.2,?_⟩
  change g p ≤ 0
  by_contra! pos
  let cost := fun w : A × A × A × A => |K w.1 w.2.1 w.2.2.1 w.2.2.2|
  obtain ⟨w,hw,hB⟩ := exists_max_image univ cost univ_nonempty
  have hnn : 0 ≤ cost w := abs_nonneg _
  obtain ⟨n,hn⟩ := exists_nat_gt (6 * cost w / g p)
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) hnn) pos.le) hn
  have hn' : 0 < n := by exact_mod_cast hn0
  obtain ⟨u,hu⟩ := h n
  obtain ⟨b,hb,he⟩ := empirical K hn' u
  have ht := collisions n (fun i j k l => K (u i) (u j) (u k) (u l))
    (cost w) hnn (fun i j k l => (le_abs_self _).trans
      (hB (u i,u j,u k,u l) (mem_univ _)))
  have hs : (n:ℝ)^4 * g p ≤ 6 * cost w * n^3 := by
    calc
      _ ≤ (n:ℝ)^4 * g b :=
        mul_le_mul_of_nonneg_left (show g p ≤ g b from hmin hb) (by positivity)
      _ = _ := he
      _ ≤ _ := ht.trans (add_le_of_nonpos_left hu)
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp hn) (pow_pos hn0 3)
  linarith
