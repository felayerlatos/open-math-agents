import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1
import Mathlib

/-!
# A finite alphabet hierarchy for AME(11,3)

Source: Open Quantum Problem 35, E14, https://openquantumproblems.com/p/E14 .
This is a reduction of the purity-equality step R1.H1, NOT a solution.
A state with five-party maximally mixed reductions exists iff the
four-distinct-indices score has a nonpositive word at every length.
The necessity lemma uses the actual AME predicate, not an assumed ansatz.
Use the parent R1.H2 (already solved separately) to go back from R1.H1
to AME. Our H2 is the independent order-four Pólya criterion.
No floating point test or disappearance of a positive epsilon is assumed.
-/

namespace OMA.R_OpenQuantumProblem35_ame_11_3_open_R1_H1_R1

open OpenQuantumProblem35

open Finset

/-- Finite signed-word test at every length. All entries of G are Gaussian
integers; K is real only for convenience, and is integer valued. Each letter is a
configuration and a pair of signs. The four slots are sampled at DISTINCT indices,
not necessarily with distinct letters. The value depends only on multiplicities. -/
def H1 : Prop :=
  let I := {S : Finset (Fin 11) // S.card = 5}
  let pack := fun (S : I) (x : Config 5 3) (z : Config 6 3) (t : Fin 11) =>
    if ht : t ∈ S.1 then
      x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
    else
      z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
        ⟨t, by simpa using ht⟩)
  let score := fun {X Z I Y : Type} [Fintype Z] [Fintype X] [Fintype I] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (embed : I → Y → Z → X) =>
    let A := X × Bool × Bool
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let V := fun (a : A) (x : X) =>
      if x = a.1 then (Fintype.card X : ℂ) *
        ((sign a.2.1 : ℂ) + (sign a.2.2 : ℂ) * Complex.I) else 0
    let G := fun (q : Option (I × Y × Y)) (a b : A) =>
      match q with
      | none => (∑ x, V a x * star (V b x)) - 1
      | some (S,x,y) =>
        (3:ℂ)^5 * (∑ z, V a (embed S x z) * star (V b (embed S y z))) -
          (if x = y then 1 else 0)
    let K := fun a b c d => ∑ q, (G q a b * star (G q c d)).re
    ∀ n : ℕ, ∃ w : Fin n → A,
      ∑ i, ∑ j, ∑ k, ∑ l,
        (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
         then K (w i) (w j) (w k) (w l) else 0) ≤ 0
  score (X := Config 11 3) (I := I) (Y := Config 5 3) (Z := Config 6 3) pack

/-- Order-four coefficient test on a finite alphabet (Pólya with strict
positivity as the dual condition). Does not assume symmetry of the kernel. -/
def H2 : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (K : A → A → A → A → ℝ),
    (∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      ∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d * K a b c d ≤ 0) ↔
    ∀ n : ℕ, ∃ w : Fin n → A,
      ∑ i, ∑ j, ∑ k, ∑ l,
        (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
         then K (w i) (w j) (w k) (w l) else 0) ≤ 0

/-- The real four-letter score is the squared norm of the measurement residual. -/
theorem quartic {A Q : Type} [Fintype A] [Fintype Q]
    (p : A → ℝ) (G : Q → A → A → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d *
      ∑ q, (G q a b * star (G q c d)).re) =
    ∑ q, ‖∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * G q a b‖ ^ 2 := by
  have he (q : Q) :
      ‖∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * G q a b‖ ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d *
        (G q a b * star (G q c d)).re := by
    let u := ∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * G q a b
    have hh : ‖u‖ ^ 2 = (u * star u).re := by
      simp [Complex.mul_re,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    rw [hh]
    unfold u
    simp only [star_sum, sum_mul, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    simp [Complex.mul_re,Complex.mul_im]
    ring
  simp_rw [he,mul_sum]
  conv_lhs =>
    enter [2,a,2,b,2,c]
    rw [sum_comm]
  conv_lhs =>
    enter [2,a,2,b]
    rw [sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]

private theorem average {A X Z : Type} [Fintype A] [Fintype Z]
    (p : A → ℝ) (hp : ∑ a, p a = 1) (V : A → X → ℂ)
    (s t : Z → X) (k r : ℂ) :
    (∑ a, ∑ b, (p a : ℂ)*(p b : ℂ) *
      (k * (∑ z, V a (s z) * star (V b (t z))) - r)) =
    k * (∑ z, (∑ a, (p a : ℂ) * V a (s z)) *
       star (∑ b, (p b : ℂ) * V b (t z))) - r := by
  have hc : (∑ a, (p a : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,hp,Complex.ofReal_one]
  simp only [mul_sub, sum_sub_distrib]
  have hh : (∑ a, ∑ b, (p a : ℂ)*(p b : ℂ)*r) = r := by
    simp only [← sum_mul, ← mul_sum,hc, one_mul]
  rw [hh]
  congr 1
  simp only [star_sum,sum_mul,mul_sum]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs =>
    enter [2,z]
    rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem basis_coeffs {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (ψ : X → ℂ) (hm : ∀ x, ‖ψ x‖ ≤ 1) :
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let V := fun (a : X × Bool × Bool) (x : X) =>
      if x = a.1 then (Fintype.card X : ℂ) *
        ((sign a.2.1 : ℂ) + (sign a.2.2 : ℂ) * Complex.I) else 0
    ∃ p : X × Bool × Bool → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      ∀ x, ∑ a, (p a : ℂ)*V a x = ψ x := by
  intro sign V
  let M := (Fintype.card X : ℝ)
  have hpos : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  let p : X × Bool × Bool → ℝ := fun a =>
    (1 + sign a.2.1 * (ψ a.1).re) * (1 + sign a.2.2 * (ψ a.1).im) / (4*M)
  refine ⟨p,?_,?_,?_⟩
  · rintro ⟨x,b,c⟩
    have ht : |(ψ x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hm _)
    have hu : |(ψ x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hm _)
    apply div_nonneg _ (by positivity)
    apply mul_nonneg
    · cases b <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;>
        linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
    · cases c <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;>
        linarith [abs_le.mp hu |>.1, abs_le.mp hu |>.2]
  · have he (x : X) : ∑ b, ∑ c, p (x,b,c) = 1/M := by
      simp [p,sign]
      field_simp; ring
    simp only [Fintype.sum_prod_type,he,sum_const,card_univ,nsmul_eq_mul]
    change M * (1 / M) = 1
    field_simp
  · intro x
    have he (y : X) :
        (∑ b, ∑ c, (p (y,b,c) : ℂ) * V (y,b,c) x) =
        if x = y then ψ x else 0 := by
      by_cases he : x = y
      · subst y
        have h0 : (Fintype.card X : ℂ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        simp [p,V,sign,M]
        refine Eq.trans ?_ (Complex.re_add_im (ψ x))
        field_simp
        ring
      · simp [V,he]
    simp only [Fintype.sum_prod_type,he]
    simp


set_option maxHeartbeats 550000 in
private theorem gram {A : Type} [Fintype A] {X Z I : Type} [Fintype Z] [Fintype X] [Fintype I]
    {Y : Type} [Fintype Y] [DecidableEq Y]
    (pack : I → Y → Z → X) (V : A → X → ℂ)
    (p : A → ℝ) (hp : ∑ a, p a = 1) :
    let ψ := fun x => ∑ a, (p a : ℂ) * V a x
    let G := fun (q : Option (I × Y × Y)) (a b : A) =>
      match q with
      | none => (∑ x, V a x * star (V b x)) - 1
      | some (S,x,y) =>
        (3:ℂ)^5 * (∑ z, V a (pack S x z) * star (V b (pack S y z))) -
          (if x = y then 1 else 0)
    (∑ a, ∑ b, ∑ c, ∑ d, p a * p b * p c * p d *
        ∑ q, (G q a b * star (G q c d)).re) ≤ 0 ↔
    (∑ x, ‖ψ x‖^2) = 1 ∧ ∀ S x y,
      (3:ℂ)^5 * (∑ z, ψ (pack S x z) * star (ψ (pack S y z))) =
        (if x = y then 1 else 0) := by
  intro ψ G
  rw [quartic]
  let E := fun q => ∑ a, ∑ b, (p a:ℂ) * (p b:ℂ) * G q a b
  have hz : (∑ q, ‖E q‖^2) ≤ 0 ↔ ∀ q, E q = 0 := by
    have hp' : 0 ≤ ∑ q, ‖E q‖^2 := by positivity
    rw [show (∑ q, ‖E q‖^2) ≤ 0 ↔ (∑ q, ‖E q‖^2) = 0 from
        ⟨fun t => le_antisymm t hp',fun t => t.le⟩,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
  have hnorm : E none = 0 ↔ ∑ x, ‖ψ x‖^2 = 1 := by
    have he : E none = 1 * (∑ x, ψ x * star (ψ x)) - 1 := by
      simpa only [E, G, ψ, one_mul, id] using average p hp V id id 1 1
    rw [he,one_mul,sub_eq_zero]
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum,Complex.ofReal_eq_one]
  have hgram (S : I) (x y : Y) : E (some (S,x,y)) =
      (3:ℂ)^5 * (∑ z, ψ (pack S x z) * star (ψ (pack S y z))) -
        (if x = y then 1 else 0) :=
    average p hp V (pack S x) (pack S y) _ _
  rw [hz]
  constructor
  · intro ht
    refine ⟨hnorm.mp (ht none), fun S x y => sub_eq_zero.mp ?_⟩
    rw [← hgram]
    exact ht (some (S,x,y))
  · rintro ⟨hn,hm⟩ q
    rcases q with _|⟨S,x,y⟩
    · exact hnorm.mpr hn
    · rw [hgram,hm,sub_self]


/- Signed sparse vertices span every coordinatewise unit disk in their convex hull.
We include the normalization equation as an additional quadratic measurement. -/
set_option maxHeartbeats 650000 in
private theorem test_iff (h : H2)
    {X Z I Y : Type} [Fintype Z] [Fintype X] [Fintype I] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X]
    (pack : I → Y → Z → X) :
    let A := X × Bool × Bool
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let V := fun (a : A) (x : X) =>
      if x = a.1 then (Fintype.card X : ℂ) *
        ((sign a.2.1 : ℂ) + (sign a.2.2 : ℂ) * Complex.I) else 0
    let G := fun (q : Option (I × Y × Y)) (a b : A) =>
      match q with
      | none => (∑ x, V a x * star (V b x)) - 1
      | some (S,x,y) =>
        (3:ℂ)^5 * (∑ z, V a (pack S x z) * star (V b (pack S y z))) -
          (if x = y then 1 else 0)
    let K := fun a b c d => ∑ q, (G q a b * star (G q c d)).re
    (∀ n : ℕ, ∃ w : Fin n → A,
      ∑ i, ∑ j, ∑ k, ∑ l,
        (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
         then K (w i) (w j) (w k) (w l) else 0) ≤ 0) ↔
    ∃ ψ : EuclideanSpace ℂ X, ‖ψ‖ = 1 ∧ ∀ S x y,
      (3:ℂ)^5 * (∑ z, ψ (pack S x z) * star (ψ (pack S y z))) =
        (if x = y then 1 else 0) := by
  intro A sign V G K
  rw [← h A K]
  constructor
  · rintro ⟨p,_,hp,hK⟩
    obtain ⟨hn,hm⟩ := (gram pack V p hp).mp hK
    let ψ : EuclideanSpace ℂ X := WithLp.toLp 2 (fun x => ∑ a, (p a : ℂ) * V a x)
    refine ⟨ψ,?_,hm⟩
    have hs : ‖ψ‖^2 = 1 := (EuclideanSpace.norm_sq_eq ψ).trans hn
    nlinarith [norm_nonneg ψ]
  · rintro ⟨ψ,hn,hm⟩
    obtain ⟨p,h0,hp,he⟩ := basis_coeffs ψ.ofLp (fun x => (PiLp.norm_apply_le ψ x).trans hn.le)
    refine ⟨p,h0,hp,(gram pack V p hp).mpr ?_⟩
    have hV : ∀ x, ∑ a, (p a : ℂ) * V a x = ψ x := he
    change (∑ x, ‖∑ a, (p a : ℂ) * V a x‖^2) = 1 ∧ ∀ S x y,
      (3:ℂ)^5 * (∑ z, (∑ a, (p a : ℂ) * V a (pack S x z)) *
        star (∑ a, (p a : ℂ) * V a (pack S y z))) = (if x = y then 1 else 0)
    simp_rw [hV]
    exact ⟨by rw [← EuclideanSpace.norm_sq_eq,hn,one_pow],hm⟩


/- Every AME witness yields nonpositive distinct-index statistics at every
length. Thus a single level with ALL scores positive rules out the witness. -/
set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem necessary (h : ExistsAME 11 3) (h2 : H2) : H1 := by
  let I := {S : Finset (Fin 11) // S.card = 5}
  let pack := fun (S : I) (x : Config 5 3) (z : Config 6 3) (t : Fin 11) =>
    if ht : t ∈ S.1 then
      x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
    else
      z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
        ⟨t, by simpa using ht⟩)
  unfold H1
  refine (test_iff (X := Config 11 3) (I := I) (Y := Config 5 3) (Z := Config 6 3) h2 pack).mpr ?_
  obtain ⟨ψ,hn,hm⟩ := h
  refine ⟨ψ,hn,?_⟩
  intro S x y
  obtain ⟨π,hπ⟩ := OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.exists_canonical_perm
    (n := 11) (m := 5) (by decide) S.1 S.2
  have harg (w : Config 5 3) (z : Config 6 3) :
      permuteConfig π (combineFirst (n:=11) (d:=3) 5 (by decide) w z) = pack S w z := by
    funext t
    simp only [permuteConfig, hπ t, pack]
    by_cases ht : t ∈ S.1 <;> simp [ht]
  have he := congrFun (congrFun (hm π) x) y
  change reducedDensityFirst (n := 11) (d := 3) 5 (by decide) (permuteState π ψ) x y =
    maximallyMixed 5 3 x y at he
  simp only [reducedDensityFirst,permuteState_apply,harg,maximallyMixed_apply] at he
  rw [he]
  have hh : Fintype.card (Config 5 3) = 3 ^ 5 := by simp [Config]
  rw [hh]
  split <;> norm_num

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H1 := by
  intro h1 h2
  let I := {S : Finset (Fin 11) // S.card = 5}
  let pack := fun (S : I) (x : Config 5 3) (z : Config 6 3) (t : Fin 11) =>
    if ht : t ∈ S.1 then
      x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
    else
      z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
        ⟨t, by simpa using ht⟩)
  unfold H1 at h1
  obtain ⟨ψ,hn,he⟩ := (test_iff (X := Config 11 3) (I := I) (Y := Config 5 3) (Z := Config 6 3) h2 pack).mp h1
  refine ⟨ψ,hn,?_⟩
  let R := fun S x y => ∑ z, ψ (pack S x z) * star (ψ (pack S y z))
  have entry (S : I) (x y : Config 5 3) :
      R S x y = if x = y then ((3:ℂ)^5)⁻¹ else 0 := by
    apply mul_left_cancel₀ (show (3:ℂ)^5 ≠ 0 by norm_num)
    unfold R
    rw [he]
    split <;> norm_num
  have row (S : I) (x : Config 5 3) :
      (∑ y, ‖R S x y‖ ^ 2) = ((3:ℝ)^5)⁻¹ ^ 2 := by
    rw [sum_eq_single x]
    · rw [entry,if_pos rfl]
      norm_num
    · intro y _ hne
      rw [entry,if_neg hne.symm]
      simp
    · simp
  change (∑ S : I, ∑ x, ∑ y, ‖R S x y‖^2) = _
  have cardI : Fintype.card I = Nat.choose 11 5 := OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.card_sub_card_eq _ _
  have cardX : Fintype.card (Config 5 3) = 3 ^ 5 := by simp [Config]
  simp only [row,sum_const,card_univ,cardI,cardX,nsmul_eq_mul]
  push_cast
  ring

end OMA.R_OpenQuantumProblem35_ame_11_3_open_R1_H1_R1
