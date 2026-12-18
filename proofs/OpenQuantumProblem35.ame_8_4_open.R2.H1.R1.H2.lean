import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1
import Mathlib

-- Credit: @felayerlatos
-- Column histograms from row histograms, including the common weight.
-- Use the sign idempotent in the rational group ring, not a numerical test at one root.
open Finset OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1

/-- Work in an idempotent summand without introducing a second ring type.
Adjoin the identity on the other summand and use direct finiteness. -/
private theorem corner_flip {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (d : R) (hd : d * d = d) (A B : Matrix I I R)
    (h : d • (A * B) = d • (1 : Matrix I I R)) :
    d • (B * A) = d • (1 : Matrix I I R) := by
  have h01 : d * (1 - d) = 0 := by rw [mul_sub, mul_one, hd, sub_self]
  have h10 : (1 - d) * d = 0 := (mul_comm _ _).trans h01
  have h00 : (1 - d) * (1 - d) = 1 - d := by rw [mul_sub, mul_one, h10, sub_zero]
  let mix := fun M : Matrix I I R => d • M + (1 - d) • (1 : Matrix I I R)
  have mul (M N : Matrix I I R) : mix M * mix N = mix (M * N) := by
    simp only [mix, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hd, h01, h10, h00, zero_smul, mul_one, add_zero, zero_add]
  have one : mix 1 = 1 := by
    dsimp only [mix]
    rw [← add_smul, add_sub_cancel, one_smul]
  have hab : mix A * mix B = 1 := by
    rw [mul]
    rw [← one]
    exact congrArg (· + (1 - d) • (1 : Matrix I I R)) h
  have hba := mul_eq_one_comm.mp hab
  rw [mul] at hba
  rw [← one] at hba
  exact add_right_cancel hba

private theorem corner_scaled {R I : Type} [CommRing R] [Algebra ℚ R] [Fintype I]
    [DecidableEq I] (d : R) (hd : d * d = d) (A B : Matrix I I R) (k : ℕ) (hk : 0 < k)
    (h : d • (A * B) = d • ((k : R) • (1 : Matrix I I R))) :
    d • (B * A) = d • ((k : R) • (1 : Matrix I I R)) := by
  have hu : IsUnit (k : R) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (show (k : ℚ) ≠ 0 by positivity)).map (algebraMap ℚ R)
  obtain ⟨u, hu⟩ := hu
  have ih : d • ((↑u⁻¹ : R) • A * B) = d • (1 : Matrix I I R) := by
    rw [Matrix.smul_mul, smul_comm, h, smul_comm (↑u⁻¹ : R), ← hu, smul_smul (↑u⁻¹ : R) (↑u : R),
      Units.inv_mul, one_smul]
  have hba := corner_flip d hd _ B ih
  rw [Matrix.mul_smul, smul_comm d] at hba
  rw [smul_comm d (k : R), ← hba, ← hu, smul_smul, Units.mul_inv, one_smul]

open AddMonoidAlgebra in
private theorem idempotent_sign {G : Type} [AddCommGroup G] (h : G) (hh : h + h = 0) :
    let d := single (0 : G) (1/2 : ℚ) - single h (1/2 : ℚ)
    d * d = d := by
  classical
  dsimp only
  simp only [sub_mul, mul_sub, single_mul_single, zero_add, add_zero, hh]
  apply AddMonoidAlgebra.ext
  ext t
  simp only [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

open AddMonoidAlgebra in
private theorem signed_hist {G I : Type} [AddCommGroup G] [DecidableEq G]
    (h : G) (hh : h + h = 0) (s : Finset I) (f : I → G) (t : G) :
    let d := single (0 : G) (1/2 : ℚ) - single h (1/2 : ℚ)
    (d * ∑ i ∈ s, single (f i) (1 : ℚ)).coeff t =
      ((s.filter fun i => f i = t).card - ((s.filter fun i => f i = t + h).card : ℚ)) / 2 := by
  have e (x : G) : h + x = t ↔ x = t + h := by
    rw [add_comm h, ← eq_sub_iff_add_eq, sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr hh]
  dsimp only
  simp only [Finset.mul_sum, sub_mul, single_mul_single, zero_add, mul_one, coeff_sum,
    Finsupp.finsetSum_apply, coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply, e, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

private theorem cancel_nat {R : Type} [CommRing R] [Algebra ℚ R] (d : R) (hd : d ≠ 0)
    (m n : ℕ) (he : d * (m : R) = d * (n : R)) : m = n := by
  by_contra h
  have hh : (m : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hu : IsUnit ((m : R) - n) := by
    simpa only [map_sub, map_natCast] using (isUnit_iff_ne_zero.mpr hh).map (algebraMap ℚ R)
  exact hd (hu.mul_right_cancel (by rw [mul_sub, zero_mul, he, sub_self]))

open AddMonoidAlgebra in
private theorem row_criterion {G I X : Type} [AddCommGroup G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [DecidableEq X] (C : Finset X) (f : X → G)
    (P : I → I → X) (h : G) (hh : h + h = 0) (hn : h ≠ 0) (k : ℕ) :
    let R := AddMonoidAlgebra ℚ G
    let d := single (0 : G) (1/2 : ℚ) - single h (1/2 : ℚ)
    let A : Matrix I I R := Matrix.of fun i b =>
      if P i b ∈ C then single (f (P i b)) (1 : ℚ) else 0
    let B : Matrix I I R := Matrix.of fun b j =>
      if P j b ∈ C then single (-f (P j b)) (1 : ℚ) else 0
    d • (A * B) = d • ((k : R) • (1 : Matrix I I R)) ↔
      (∀ a, (univ.filter fun b => P a b ∈ C).card = k) ∧
      ∀ a a', a ≠ a' →
        let hist := fun t : G =>
          (univ.filter fun b => P a b ∈ C ∧ P a' b ∈ C ∧ f (P a b) - f (P a' b) = t).card
        ∀ t, hist t = hist (t + h) := by
  intro R d A B
  have hd : d ≠ 0 := by
    intro he
    have h0 := congrArg (fun x : AddMonoidAlgebra ℚ G => x.coeff 0) he
    norm_num [d, coeff_single, Finsupp.single_apply, hn] at h0
  let S := fun i j => univ.filter fun b => P i b ∈ C ∧ P j b ∈ C
  let V := fun i j b => f (P i b) - f (P j b)
  have prod (i j : I) : (A * B) i j = ∑ b ∈ S i j, single (V i j b) (1 : ℚ) := by
    dsimp only [S]
    rw [Matrix.mul_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hi : P i b ∈ C <;> by_cases hj : P j b ∈ C <;>
      simp [A, B, V, hi, hj, sub_eq_add_neg]
    exact (single_mul_single (f (P i b)) (-f (P j b)) (1 : ℚ) 1).trans (by rw [mul_one])
  have self (i : I) :
      (A * B) i i = (((univ.filter fun b => P i b ∈ C).card : ℕ) : R) := by
    rw [prod]
    simp [V, S, ← AddMonoidAlgebra.one_def, nsmul_eq_mul]
  have pair (i j : I) : d * (A * B) i j = 0 ↔
      ∀ t : G, (S i j |>.filter fun b => V i j b = t).card =
        (S i j |>.filter fun b => V i j b = t + h).card := by
    rw [prod]
    constructor
    · intro eq t
      have e := signed_hist h hh (S i j) (V i j) t
      change (d * _).coeff t = _ at e
      rw [eq] at e
      simp only [coeff_zero, Finsupp.zero_apply] at e
      exact_mod_cast (show (((S i j).filter fun b => V i j b = t).card : ℚ) =
        ((S i j).filter fun b => V i j b = t + h).card by linarith)
    · intro hist
      apply AddMonoidAlgebra.ext
      ext t
      dsimp only [d]
      rw [signed_hist h hh, hist, sub_self, zero_div]
      rfl
  constructor
  · intro eq
    constructor
    · intro a
      apply cancel_nat d hd
      have e := congrFun (congrFun eq a) a
      simpa only [Matrix.smul_apply, self, Matrix.one_apply, if_true, smul_eq_mul, mul_one] using e
    · intro a a' ha
      have e := congrFun (congrFun eq a) a'
      have t : d * (A * B) a a' = 0 := by
        simpa only [Matrix.smul_apply, Matrix.one_apply, if_neg ha, smul_eq_mul, mul_zero] using e
      simpa only [S, V, filter_filter, and_assoc] using (pair a a').mp t
  · rintro ⟨diag, hist⟩
    apply Matrix.ext
    intro i j
    by_cases he : i = j
    · subst j
      simp only [Matrix.smul_apply, self, Matrix.one_apply, if_true, smul_eq_mul, mul_one, diag]
    · simp only [Matrix.smul_apply, Matrix.one_apply, if_neg he, smul_eq_mul, mul_zero]
      apply (pair i j).mpr
      simpa only [S, V, filter_filter, and_assoc] using hist i j he

open AddMonoidAlgebra in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1.H2 := by
  intro I X _ _ _ n k C f T hk ok test
  obtain ⟨hn, hh⟩ := turn_facts n
  let h := ((2^n : ℕ) : ZMod (2 * 2^n))
  let R := AddMonoidAlgebra ℚ (ZMod (2 * 2^n))
  let d := single (0 : ZMod (2 * 2^n)) (1/2 : ℚ) - single h (1/2 : ℚ)
  let A : Matrix I I R := Matrix.of fun i b =>
    if T i b ∈ C then single (f (T i b)) (1 : ℚ) else 0
  let B : Matrix I I R := Matrix.of fun b j =>
    if T j b ∈ C then single (-f (T j b)) (1 : ℚ) else 0
  have prod : d • (A * B) = d • ((k : R) • (1 : Matrix I I R)) :=
    (row_criterion C f T h hh hn k).mpr test
  have swapped := corner_scaled d (idempotent_sign h hh) A B k hk prod
  have eq := congrArg Matrix.transpose swapped
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one] at eq
  exact (row_criterion C f (fun a b => T b a) h hh hn k).mp eq
