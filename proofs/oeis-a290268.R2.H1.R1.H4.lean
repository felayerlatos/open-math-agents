import OMAReductions.R_oeis_a290268_R2_H1_R1

-- Credit: @felayerlatos
-- Source: https://oeis.org/A290268
-- Integral scaling reused from my sibling step, PR 314164.
-- The binomial split modifies Mathlib.NumberTheory.Bertrand.
-- Copyright (c) 2020 Patrick Stevens. All rights reserved.
-- Authors: Patrick Stevens, Bolton Bailey. Apache 2.0 license:
-- https://www.apache.org/licenses/LICENSE-2.0
namespace PrimeTail
open Polynomial Finset

-- Only elementary natural inequalities. Squaring the usual cube bound
-- avoids all rounding in the exponent of 2.
lemma growth (y : ℕ) (hy : 80 ≤ y) : (y+1)^12 ≤ 2^(y-1) := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    have h : (y+1+1)*32 ≤ (y+1)*33 := by omega
    have ht : (33 : ℕ)^12 ≤ 2 * 32^12 := by norm_num
    apply le_of_mul_le_mul_right _ (by norm_num : 0 < (32 : ℕ)^12)
    calc
      (y+1+1)^12 * 32^12 = ((y+1+1)*32)^12 := (mul_pow _ _ _).symm
      _ ≤ ((y+1)*33)^12 := Nat.pow_le_pow_left h _
      _ = (y+1)^12 * 33^12 := mul_pow _ _ _
      _ ≤ 2^(y-1) * (2 * 32^12) := Nat.mul_le_mul ih ht
      _ = 2^(y+1-1) * 32^12 := by
        rw [← mul_assoc, ← pow_succ, show y-1+1 = y+1-1 by omega]

lemma overhead (n : ℕ) (hn : 3200 ≤ n) :
    (n * (2*n)^(Nat.sqrt (2*n)))^6 ≤ 2^(2*n) := by
  let y := Nat.sqrt (2*n)
  have hy : 80 ≤ y := Nat.le_sqrt.mpr (by omega)
  have hu : 2*n ≤ (y+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt _).le
  have h2 : (y-1)*(y+1) ≤ 2*n := by
    have hz : y*y ≤ 2*n := Nat.sqrt_le _
    have hh : y-1+1 = y := by omega
    nlinarith
  calc
    _ ≤ ((2*n)^(y+1))^6 := by
      rw [pow_succ (2*n) y, mul_comm _ (2*n)]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ (((y+1)^2)^(y+1))^6 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hu _) _
    _ = ((y+1)^12)^(y+1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2^(y-1))^(y+1) := Nat.pow_le_pow_left (growth y hy) _
    _ ≤ 2^(2*n) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h2

lemma close_bound {n B : ℕ} (hn : 3200 ≤ n) (hb : B^3 ≤ 2^n) :
    n * ((2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) * B) ≤ 4^n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  have hh := Nat.pow_le_pow_left hb 2
  rw [← pow_mul, ← pow_mul, mul_comm n 2] at hh
  rw [← mul_assoc, ← mul_assoc, mul_pow, mul_pow]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (overhead n hn) le_rfl) hh).trans ?_
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- Keep the primes above n instead of assuming the interval is empty.
-- If all divide B, their squarefree product also divides B.
lemma avoid_prime (n B : ℕ) (hn : 3200 ≤ n) (hb : 0 < B) (hs : B^3 ≤ 2^n) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2*n ∧ ¬ p ∣ B := by
  by_contra! hbad
  let S := {p ∈ range (2*n+1) | Nat.Prime p ∧ (p ≤ 2*n/3 ∨ n < p)}
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have eq : ∏ p ∈ S, f p = n.centralBinom := by
    refine Eq.trans (prod_filter_of_ne ?_) (Nat.prod_pow_factorization_centralBinom n)
    intro p _ h
    by_cases hp : Nat.Prime p
    · refine ⟨hp, ?_⟩
      by_contra! hlt
      have hx := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega : 2 < n) hlt.2 (by omega)
      exact h (by simp only [f, hx, pow_zero])
    · exact (h (by simp only [f, Nat.factorization_eq_zero_of_not_prime _ hp,
        pow_zero])).elim
  have hi (p : ℕ) (hp : Nat.Prime p) (hl : Nat.sqrt (2*n) < p) : f p ≤ p :=
    (pow_right_mono₀ hp.one_lt.le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hl))).trans (pow_one p).le
  have hbin : n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) * B := by
    rw [← eq, ← prod_filter_mul_prod_filter_not S (· ≤ n)]
    apply Nat.mul_le_mul
    · rw [← prod_filter_mul_prod_filter_not _ (· ≤ Nat.sqrt (2*n))]
      apply Nat.mul_le_mul
      · refine (prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
        · exact Nat.pow_factorization_choose_le (by omega)
        rw [prod_const]
        have hcard : (Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
        refine Nat.pow_le_pow_right (by omega) ((card_le_card fun p hp => ?_).trans hcard.le)
        simp only [S, mem_filter] at hp
        exact mem_Icc.mpr ⟨hp.1.1.2.1.one_lt.le, hp.2⟩
      · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
        refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
        · simp only [S, mem_filter] at hp
          exact hi p hp.1.1.2.1 (not_le.mp hp.2)
        refine prod_le_prod_of_subset_of_one_le' ?_ fun p hp _ =>
          (mem_filter.mp hp).2.one_lt.le
        intro p hp
        simp only [S, mem_filter] at hp
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp.1.1.2.1⟩
    · refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · simp only [S, mem_filter] at hp
        apply hi p hp.1.2.1
        rw [Nat.sqrt_lt']; nlinarith [show n < p from not_le.mp hp.2]
      apply Nat.le_of_dvd hb
      refine prod_primes_dvd B ?_ ?_
      · intro p hp
        simp only [S, mem_filter] at hp
        exact Nat.prime_iff.mp hp.1.2.1
      · intro p hp
        simp only [S, mem_filter, mem_range] at hp
        exact hbad p hp.1.2.1 (by omega) (by omega)
  exact (Nat.four_pow_lt_mul_centralBinom n (by omega)).not_ge
    ((Nat.mul_le_mul_left n hbin).trans (close_bound hn hs))

def seed : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

-- Multiply the coefficient row by (X + a).
def lower (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => v i

def addRoot (a : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ := a * v i + lower v i

def plusRow : ℕ → ℕ → ℤ
  | 0 => seed
  | m + 1 => addRoot (m + 1 : ℤ) (plusRow m)

def minusRow (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => v
  | n + 1 => addRoot (-(n + 1 : ℤ)) (minusRow v n)

lemma plus_coeff (m i : ℕ) :
    (∏ j ∈ range m, (C ((j : ℚ) + 1) + X)).coeff i = (plusRow m i : ℚ) := by
  induction m generalizing i with
  | zero => cases i <;> simp [plusRow, seed, coeff_one]
  | succ m ih =>
    rw [prod_range_succ, mul_add]
    cases i <;> simp only [coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero,
      plusRow, addRoot, lower, ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_one, Int.cast_zero] <;> ring

lemma product_coeff (m q i : ℕ) :
    ((∏ j ∈ range m, (C ((j : ℚ) + 1) + X)) *
      ∏ j ∈ range q, (X - C ((j : ℚ) + 1))).coeff i =
      (minusRow (plusRow m) q i : ℚ) := by
  induction q generalizing i with
  | zero => rw [prod_range_zero, mul_one, minusRow, plus_coeff]
  | succ q ih =>
    rw [prod_range_succ (f := fun j : ℕ => X - C ((j : ℚ) + 1)), ← mul_assoc, mul_sub]
    cases i <;> simp only [coeff_sub, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero,
      minusRow, addRoot, lower, ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring

lemma plus_zero (m : ℕ) : plusRow m 0 = (m.factorial : ℤ) := by
  induction m with
  | zero => simp [plusRow, seed]
  | succ m ih => simp [plusRow, addRoot, lower, ih, Nat.factorial_succ]

-- After X ↦ pX, divide out one p for each multiple of p in 1,...,q.
-- The remaining row modulo p is a unit times the row of length q / p.
-- Giving an integer lift for each coefficient avoids any division modulo p.
lemma scale {p : ℕ} (hp : p.Prime) {v : ℕ → ℤ} (hv : ¬ (p : ℤ) ∣ v 0) (q : ℕ) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ ∀ i : ℕ, ∃ z : ℤ,
      minusRow v q i * (p : ℤ)^i =
        (p : ℤ)^(q / p) * (u * minusRow seed (q / p) i + (p : ℤ) * z) := by
  induction q with
  | zero =>
    refine ⟨v 0, hv, ?_⟩
    intro i
    cases i with
    | zero => exact ⟨0, by simp [minusRow, seed]⟩
    | succ i =>
      refine ⟨v (i+1) * (p : ℤ)^i, ?_⟩
      simp only [Nat.zero_div, minusRow, seed, pow_zero, pow_succ]
      ring
  | succ q ih =>
    obtain ⟨u, hu, h⟩ := ih
    have lo (i : ℕ) : ∃ b : ℤ,
        lower (minusRow v q) i * (p : ℤ)^i =
          (p : ℤ)^(q/p) * p * (u * lower (minusRow seed (q/p)) i + p * b) := by
      cases i with
      | zero => exact ⟨0, by simp [lower]⟩
      | succ i =>
        obtain ⟨z, hz⟩ := h i
        refine ⟨z, ?_⟩
        rw [lower, lower, pow_succ, ← mul_assoc, hz]
        ring
    by_cases hd : p ∣ q+1
    · have hm : (q : ℤ)+1 = p * (((q / p : ℕ) : ℤ) + 1) := by
        have hq := Nat.mul_div_cancel' hd
        rw [Nat.succ_div_of_dvd hd] at hq
        exact_mod_cast hq.symm
      refine ⟨u, hu, ?_⟩
      intro i
      obtain ⟨a, ha⟩ := h i
      obtain ⟨b, hb⟩ := lo i
      refine ⟨b - (((q / p : ℕ) : ℤ) + 1) * a, ?_⟩
      rw [Nat.succ_div_of_dvd hd, minusRow, minusRow, addRoot, addRoot, add_mul,
        mul_assoc, ha, hb, hm, pow_succ]
      ring
    · have hpr := Nat.prime_iff_prime_int.mp hp
      have hu' : ¬ (p : ℤ) ∣ -((q : ℤ)+1) * u := by
        rw [hpr.dvd_mul, dvd_neg]
        exact not_or.mpr ⟨by exact_mod_cast hd, hu⟩
      refine ⟨_, hu', ?_⟩
      intro i
      obtain ⟨a, ha⟩ := h i
      obtain ⟨b, hb⟩ := lo i
      refine ⟨-((q : ℤ)+1)*a + u * lower (minusRow seed (q/p)) i + p*b, ?_⟩
      rw [Nat.succ_div_of_not_dvd hd, minusRow, addRoot, add_mul, mul_assoc, ha, hb]
      ring

lemma detected {p m q k : ℕ} (hp : p.Prime) (hm : m < p)
    (good : ¬ (p : ℤ) ∣ minusRow seed (q / p) k) : minusRow (plusRow m) q k ≠ 0 := by
  have hv : ¬ (p : ℤ) ∣ plusRow m 0 := by
    rw [plus_zero, Int.natCast_dvd_natCast, hp.dvd_factorial]
    exact not_le.mpr hm
  obtain ⟨u, hu, h⟩ := scale hp hv q
  obtain ⟨z, hz⟩ := h k
  intro he
  rw [he, zero_mul] at hz
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr := (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hn)
  have hd : (p : ℤ) ∣ u * minusRow seed (q / p) k := ⟨-z, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hr⟩
  exact good (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left hu)

noncomputable def short (s k : ℕ) : ℕ :=
  (∏ j ∈ range s, (X + C (j+1) : Polynomial ℕ)).coeff k

lemma short_pos (s k : ℕ) (hk : k ≤ s) : 0 < short s k := by
  induction s generalizing k with
  | zero => simp [short, Nat.eq_zero_of_le_zero hk]
  | succ s ih =>
    unfold short
    rw [prod_range_succ, mul_add, coeff_add, coeff_mul_C]
    cases k with
    | zero => exact Nat.add_pos_right _ (Nat.mul_pos (ih 0 (Nat.zero_le _)) (Nat.succ_pos _))
    | succ k =>
      rw [coeff_mul_X]
      exact Nat.add_pos_left (ih k (by omega)) _

lemma signed_short (s k : ℕ) :
    (-1 : ℤ)^s * (-1)^k * minusRow seed s k = (short s k : ℤ) := by
  induction s generalizing k with
  | zero => cases k <;> simp [short, minusRow, seed, coeff_one]
  | succ s ih =>
    unfold short at *
    rw [prod_range_succ, mul_add, coeff_add, coeff_mul_C, Nat.cast_add, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, ← ih k, minusRow, addRoot, pow_succ]
    cases k with
    | zero => rw [lower, coeff_mul_X_zero, Nat.cast_zero]; ring
    | succ k => rw [lower, coeff_mul_X, ← ih k, pow_succ (-1 : ℤ) k]; ring

-- The only information about q needed for the prime search is q / (2*k).
lemma detect_tail (m k q : ℕ) (hk0 : 0 < k)
    (hq : 2*k * max (max 3200 m)
      (Nat.clog 2 ((∏ s ∈ Ico k (2*k), short s k)^3)) ≤ q) :
    minusRow (plusRow m) q k ≠ 0 := by
  let B := ∏ s ∈ Ico k (2*k), short s k
  have hb : 0 < B := prod_pos fun s hs => short_pos s k (mem_Ico.mp hs).1
  have hk : 0 < 2*k := by omega
  let x := q / (2*k)
  rw [mul_comm] at hq
  have hx : max (max 3200 m) (Nat.clog 2 (B^3)) ≤ x := (Nat.le_div_iff_mul_le hk).mpr hq
  have hs : B^3 ≤ 2^x := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (max_le_iff.mp hx).2
  obtain ⟨p, hp, hxp, hpx, hgood⟩ := avoid_prime x B (by omega) hb hs
  have low : k ≤ q / p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    calc
      k * p ≤ k * (2*x) := Nat.mul_le_mul_left _ hpx
      _ = 2*k*x := by ring
      _ ≤ q := Nat.mul_div_le _ _
  have high : q / p < 2*k := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp hxp
  apply detected hp (by omega)
  intro hd
  have hdiv : (p : ℤ) ∣ (short (q / p) k : ℤ) := by
    rw [← signed_short]
    exact dvd_mul_of_dvd_right hd _
  exact hgood ((Int.natCast_dvd_natCast.mp hdiv).trans
    (dvd_prod_of_mem (fun s => short s k) (mem_Ico.mpr ⟨low, high⟩)))

end PrimeTail

open Polynomial Finset

theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1.H4 := by
  intro D q hd hq
  have hc : 2 * (D : ℚ) = ((2*D : ℕ) : ℚ) := by push_cast; rfl
  rw [hc, OMA.R_oeis_a290268_R2_H1_R1.fallen]
  have h := coeff_X_mul
    ((∏ j ∈ range (2*D), (C ((j : ℚ) + 1) + X)) *
      ∏ j ∈ range q, (X - C ((j : ℚ) + 1))) (D-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h
  rw [h, PrimeTail.product_coeff]
  exact fun hz => PrimeTail.detect_tail (2*D) (D-1) q (by omega) hq (Int.cast_eq_zero.mp hz)
