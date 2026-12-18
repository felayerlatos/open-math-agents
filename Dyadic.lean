import Mathlib

/- === Polar === -/

/- MathWorkbench / felayerlatos, produced with Codex (gpt-6.3-astra, persistent).
Polarization of *congruences*, prior to any division or passage to a field.
The geometric estimates in the accompanying paper are external results. -/
noncomputable section
namespace BitCost
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, AddCommGroup (V i)]
abbrev Grid (V : I → Type) := (i : I) → V i

def pair {A : Type} [Add A] (x y : A) (s : Fin 3) : A :=
  if s = 0 then x + y else if s = 1 then x else y
def coef (s : Fin 3) : ℤ := if s = 0 then 1 else -1

def polar (f : Grid V → ℤ) (x y : Grid V) : ℤ :=
  ∑ s : I → Fin 3, (∏ i, coef (s i)) * f (fun i => pair (x i) (y i) (s i))

theorem polar_prod (Q : (i : I) → V i → ℤ) (x y : Grid V) :
    polar (fun z => ∏ i, Q i (z i)) x y =
    ∏ i, (Q i (x i + y i) - Q i (x i) - Q i (y i)) := by
  have h (i : I) : Q i (x i + y i) - Q i (x i) - Q i (y i) =
      ∑ s : Fin 3, coef s * Q i (pair (x i) (y i) s) := by
    simp [Fin.sum_univ_succ,coef,pair]; ring
  simp_rw [h]
  rw [Fintype.prod_sum]
  simp only [polar,prod_mul_distrib]

theorem polar_mod {a : ℤ} {f g : Grid V → ℤ}
    (h : ∀ z, a ∣ f z - g z) (x y : Grid V) :
    a ∣ polar f x y - polar g x y := by
  unfold polar
  rw [← sum_sub_distrib]
  exact dvd_sum fun s _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (h _) _

theorem polar_sum {J : Type} [Fintype J] (f : J → Grid V → ℤ) (x y : Grid V) :
    polar (fun z => ∑ j, f j z) x y = ∑ j, polar (f j) x y := by
  simp only [polar,mul_sum]
  rw [sum_comm]

def pick (s : I → Bool) (x y : Grid V) : Grid V := fun i => if s i then x i else y i

def comp (f g : Grid V → ℤ) (x y : Grid V) : ℤ :=
  ∑ s : I → Bool, f (pick s x y) * g (pick s y x)

theorem polar_sep (L M : (i : I) → V i →+ ℤ) (x y : Grid V) :
    polar (fun z => (∏ i, L i (z i)) * ∏ i, M i (z i)) x y =
    comp (fun z => ∏ i, L i (z i)) (fun z => ∏ i, M i (z i)) x y := by
  simp_rw [← prod_mul_distrib]
  rw [polar_prod (V := V) (fun i u => L i u * M i u)]
  have h (i : I) : L i (x i + y i) * M i (x i + y i) -
      L i (x i) * M i (x i) - L i (y i) * M i (y i) =
      ∑ b : Bool, L i (if b then x i else y i) * M i (if b then y i else x i) := by
    simp; ring
  simp_rw [h]
  rw [Fintype.prod_sum]
  simp only [comp,pick,prod_mul_distrib]

def Blocks (f : Grid V → ℤ) : Prop :=
  ∃ (m : ℕ) (L : Fin m → (i : I) → V i →+ ℤ) (c : Fin m → ℤ),
  ∀ z, f z = ∑ j, c j * ∏ i, L j i (z i)

theorem polar_scale (c : ℤ) (f : Grid V → ℤ) (x y : Grid V) :
    polar (fun z => c * f z) x y = c * polar f x y := by
  unfold polar
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem polar_pair {f g : Grid V → ℤ} (hf : Blocks f) (hg : Blocks g) (x y : Grid V) :
    polar (fun z => f z * g z) x y = comp f g x y := by
  obtain ⟨m,L,c,ef⟩ := hf
  obtain ⟨n,M,d,eg⟩ := hg
  simp_rw [ef,eg,sum_mul_sum]
  rw [polar_sum]
  simp_rw [polar_sum]
  unfold comp
  simp_rw [ef,eg,sum_mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_mul_mul_comm (c i) _ (d j)]
  rw [polar_scale,polar_sep,comp,mul_sum]

/-- Exact statement before power-of-two division; no assumptions about coefficients
of a hypothetical decomposition reducing well. -/
theorem full_polar {J : Type} [Fintype J] (Q : (i : I) → V i → ℤ)
    {F G : J → Grid V → ℤ} (hf : ∀ j, Blocks (F j)) (hg : ∀ j, Blocks (G j))
    {m : ℤ} (c : ℤ)
    (solution : ∀ z, m ∣ (∑ j, F j z * G j z) - c * ∏ i, Q i (z i)) (x y : Grid V) :
    m ∣ (∑ j, comp (F j) (G j) x y) -
        c * ∏ i, (Q i (x i + y i) - Q i (x i) - Q i (y i)) := by
  have h := polar_mod (f := fun z => ∑ j, F j z * G j z)
    (g := fun z => c * ∏ i, Q i (z i)) solution x y
  rw [polar_sum,polar_scale,polar_prod] at h
  simp_rw [fun j => polar_pair (hf j) (hg j)] at h
  exact h

theorem survive {a b : ℕ} (hab : b < a) {u v : ℤ}
    (h : (2:ℤ)^a ∣ u - 2^b * v) : ∃ z : ℤ, u = 2^b * z ∧ 2 ∣ z - v := by
  obtain ⟨w,hw⟩ := dvd_trans (pow_dvd_pow (2:ℤ) (show b+1 ≤ a from hab)) h
  rw [pow_succ] at hw
  refine ⟨v+2*w,?_, w,?_⟩ <;> linarith only [hw]

/-- Restrict the polar form in each slot to any prescribed rectangular
left/right lists. In particular these may be Smith-basis vectors.
Only the *sum* of the product terms is divided. -/
theorem extract {J : Type} [Fintype J] (Q : (i : I) → V i → ℤ)
    {F G : J → Grid V → ℤ} (hf : ∀ j, Blocks (F j)) (hg : ∀ j, Blocks (G j))
    {a b : ℕ} (hab : b < a) (c : ℤ)
    (solution : ∀ z, (2:ℤ)^a ∣ (∑ j, F j z * G j z) - c * ∏ i, Q i (z i))
    {X Y : Type} (x : X → Grid V) (y : Y → Grid V) (T : X → Y → ℤ)
    (localTest : ∀ p q, (2:ℤ)^a ∣ c * (∏ i, (Q i (x p i + y q i) - Q i (x p i) -
      Q i (y q i))) - 2^b * T p q) :
    ∃ Z : X → Y → ℤ, ∀ p q,
      (∑ j, comp (F j) (G j) (x p) (y q)) = 2^b * Z p q ∧ 2 ∣ Z p q - T p q := by
  have one (p : X) (q : Y) := dvd_add
    (full_polar Q hf hg c solution (x p) (y q)) (localTest p q)
  simp only [sub_add_sub_cancel] at one
  have res (p : X) (q : Y) := survive hab (one p q)
  choose Z hz using res
  exact ⟨Z, hz⟩

end BitCost
end

/- === Norm === -/

noncomputable section
namespace BitCost

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

abbrev Vecs (A : I → Type) := Grid (fun i => A i → ℤ)
def basis (u : Grid A) : Vecs A := fun i j => if u i = j then 1 else 0
def norms (x : Vecs A) : ℤ := ∏ i, ∑ j, x i j ^ 2

theorem pair_sq {T : Type} [Fintype T] [DecidableEq T] (p q : T) :
    (∑ j : T, ((if p = j then (1:ℤ) else 0) + (if q = j then 1 else 0))^2) -
      (∑ j : T, (if p = j then (1:ℤ) else 0)^2) -
      (∑ j : T, (if q = j then (1:ℤ) else 0)^2) = 2 * (if p=q then 1 else 0) := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  calc
    _ = ∑ j, if p = j then (2:ℤ) * (if q = j then 1 else 0) else 0 := by
      apply sum_congr rfl
      intro j _
      split_ifs <;> norm_num
    _ = _ := by simp [eq_comm]

def wire (u v : Grid A) : ℤ := ∏ i, if u i = v i then (1:ℤ) else 0

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem wire_eq (u v : Grid A) : wire u v = if u = v then 1 else 0 := by
  unfold wire
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := not_forall.mp (fun hc => h (funext hc))
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Any pointwise dyadic composition of norms, using arbitrary products.
The very same conclusion therefore holds for sums of squares (F=G). -/
theorem lifted_wires {J : Type} [Fintype J]
    {F G : J → Vecs A → ℤ} (hf : ∀ j, Blocks (F j)) (hg : ∀ j, Blocks (G j))
    {a : ℕ} (hi : Fintype.card I < a)
    (solution : ∀ z, (2:ℤ)^a ∣ (∑ j, F j z * G j z) - norms z) :
    ∃ Z : Grid A → Grid A → ℤ, ∀ u v,
       (∑ j, comp (F j) (G j) (basis u) (basis v)) =
         2^Fintype.card I * Z u v ∧ 2 ∣ Z u v - wire u v := by
  refine extract (V := fun i => A i → ℤ) (fun i x => ∑ j, x j ^ 2)
    hf hg hi 1 (by simpa only [one_mul,norms] using solution) basis basis wire ?_
  intro u v
  simp only [one_mul,basis,Pi.add_apply,pair_sq,prod_mul_distrib,
    prod_const,card_univ,wire,sub_self,dvd_zero]


omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem pick_basis (s : I → Bool) (x y : Grid A) :
    basis (pick s x y) = pick s (basis x) (basis y) := by
  ext i j
  by_cases h : s i <;> simp [pick,basis,h]

/-- Both sides are explicit: Z is an integral lift of the identity wires,
and every orientation of the product contribution uses a common matrix M
of small rank. No positivity of a Gram matrix is needed. -/
theorem common_matrix {J : Type} [Fintype J]
    {F G : J → Vecs A → ℤ} (hf : ∀ j, Blocks (F j)) (hg : ∀ j, Blocks (G j))
    {a : ℕ} (hi : Fintype.card I < a)
    (solution : ∀ z, (2:ℤ)^a ∣ (∑ j, F j z * G j z) - norms z) :
    ∃ (Z : Grid A → Grid A → ℤ) (M : Matrix (Grid A) (Grid A) ℂ),
       M.rank ≤ Fintype.card J ∧ ∀ u v, (2 ∣ Z u v - wire u v) ∧
       (2:ℂ)^Fintype.card I * (Z u v : ℂ) =
       ∑ s : I → Bool, M (pick s u v) (pick s v u) := by
  obtain ⟨Z, h⟩ := lifted_wires hf hg hi solution
  let L : Matrix (Grid A) J ℂ := Matrix.of fun u j => F j (basis u)
  let R : Matrix J (Grid A) ℂ := Matrix.of fun j v => G j (basis v)
  refine ⟨Z,L * R,(Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L),
    fun u v => ⟨(h u v).2,?_⟩⟩
  have t := congrArg (Int.cast (R := ℂ)) (h u v).1
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simpa only [comp,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    L,R,Matrix.of_apply,pick_basis] using t.symm

theorem four_lower {T J : Type} [Fintype T] [DecidableEq T] [Fintype J]
    (v : J → (T → ℤ) →+ ℤ)
    (h : ∀ x : T → ℤ, (4:ℤ) ∣ (∑ j, v j x ^ 2) - ∑ p, x p ^ 2) :
    Fintype.card T ≤ Fintype.card J := by
  let e (p q : T) : ℤ := if p=q then 1 else 0
  let M : Matrix T J (ZMod 2) := Matrix.of fun p j => v j (e p)
  have gram : M * M.transpose = 1 := by
    ext p q
    have h0 := dvd_sub (dvd_sub (h (e p + e q)) (h (e p))) (h (e q))
    rw [show ∀ x y z u t r : ℤ, x-y-(z-u)-(t-r) = x-z-t-(y-u-r)
      from fun _ _ _ _ _ _ => by ring] at h0
    have h1 : (∑ i, (e p + e q) i ^ 2) - (∑ i, e p i ^ 2) - (∑ i, e q i ^ 2)
        = 2 * e p q := pair_sq p q
    have h2 : (∑ j, v j (e p + e q) ^ 2) - (∑ j, v j (e p) ^ 2) -
        (∑ j, v j (e q) ^ 2) = 2 * ∑ j, v j (e p) * v j (e q) := by
      rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by rw [map_add]; ring
    rw [h1,h2,← mul_sub] at h0
    obtain ⟨w,hw⟩ := h0
    have dv : ((2:ℕ):ℤ) ∣ (∑ j, v j (e p) * v j (e q)) - e p q := by
      refine ⟨w,?_⟩
      push_cast; linarith
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr dv
    simpa [Matrix.mul_apply, Matrix.one_apply, M,e] using hh.symm
  calc
    _ = (1 : Matrix T T (ZMod 2)).rank := Matrix.rank_one.symm
    _ = (M * M.transpose).rank := by rw [gram]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _

end BitCost
end

/- === Xor === -/

/- Exact length at precision two for equal power-of-two alphabets.
We work with integer lifts and make no orthogonality assumption. -/
noncomputable section
namespace BitCost
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G]

def n2 (a : G → ℤ) := ∑ i, a i ^ 2
def ac (a : G → ℤ) (d : G) := ∑ i, a i * a (i+d)
def xorForm (a b : G → ℤ) (s : G) := ∑ i, a i * b (s+i)

theorem energy (a b : G → ℤ) :
    n2 (xorForm a b) = ∑ d, ac a d * ac b d := by
  unfold n2 xorForm ac
  simp only [sq,sum_mul_sum]
  have hh (s i : G) :
      (∑ j, a i * b (s+i) * (a j * b (s+j))) =
      ∑ d, a i * a (i+d) * (b (s+i) * b (s+i+d)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => a i * b (s+i) * (a j * b (s+j)))]
    exact sum_congr rfl fun _ _ => by simp [add_assoc]; ring
  simp_rw [hh]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun d _ => Equiv.sum_comp (Equiv.addRight i)
    (fun j => a i * a (i+d) * (b j * b (j+d)))

theorem ac_even (h : ∀ d : G, d+d=0) (a : G → ℤ) {d : G} (hd : d ≠ 0) :
    (2:ℤ) ∣ ac a d := by
  have eq (x : ZMod 2) : x + x = 0 := by rw [← two_mul,show (2:ZMod 2) = 0 by decide, zero_mul]
  change ((2 : ℕ) : ℤ) ∣ ac a d
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ac, Int.cast_sum]
  apply sum_ninvolution (fun i => i+d)
  · intro i
    simp only [add_assoc,h,add_zero, mul_comm (a (i+d))]
    exact eq _
  · intro i _
    exact fun e => hd (add_left_cancel (e.trans (add_zero i).symm))
  · exact fun _ => mem_univ _
  · intro i; rw [add_assoc,h,add_zero]

theorem xor_mod_four (h : ∀ d : G, d+d=0) (a b : G → ℤ) :
    (4:ℤ) ∣ n2 (xorForm a b) - n2 a * n2 b := by
  classical
  have ha (x : G → ℤ) : n2 x = ac x 0 := by simp [n2,ac,sq]
  rw [energy,ha a,ha b, ← sum_erase_eq_sub (mem_univ (0:G))]
  apply dvd_sum
  intro i hi
  have e : i ≠ 0 := (mem_erase.mp hi).1
  exact mul_dvd_mul (ac_even h a e) (ac_even h b e)

open scoped Classical in
def foldX : List (G → ℤ) → (G → ℤ)
  | [] => fun i => if i = 0 then 1 else 0
  | x::xs => xorForm x (foldX xs)

theorem foldX_mod_four (h : ∀ d : G, d+d=0) (xs : List (G → ℤ)) :
    (4:ℤ) ∣ n2 (foldX xs) - (xs.map n2).prod := by
  induction xs with
  | nil =>
    have h0 : n2 (foldX ([] : List (G → ℤ))) = 1 := by
      rw [n2,sum_eq_single (0:G)]
      · simp [foldX]
      · intro b _ hb; simp [foldX,hb]
      · simp
    rw [h0]
    simp
  | cons x xs ih =>
    simp only [foldX,List.map_cons,List.prod_cons]
    have t := dvd_add (xor_mod_four h x (foldX xs)) (dvd_mul_of_dvd_right ih (n2 x))
    rwa [mul_sub,sub_add_sub_cancel] at t

end BitCost
end

/- === Truncate === -/

noncomputable section
namespace BitCost
open Finset

/-- Signed integer squares need no half-integral coefficients here. -/
theorem twice_product (x y : ℤ) : 2 * (x*y) = (x+y)^2 - x^2 - y^2 := by ring

/-- A low-cost square and an integral triangular quadratic. -/
def cross {T : Type} [Fintype T] [LinearOrder T] (x : T → ℤ) :=
  ∑ i, ∑ j, if i < j then -(x i * x j) else 0

theorem low_bit {T : Type} [Fintype T] [LinearOrder T] (x : T → ℤ) :
    ∑ i, x i ^ 2 = 2 * cross x + (∑ i, x i)^2 := by
  let U (i j : T) := if i < j then -(x i * x j) else 0
  have h : 2 * cross x = (∑ i, ∑ j, U i j) + ∑ i, ∑ j, U j i := by
    rw [two_mul, sum_comm (f := fun i j => U j i)]
    rfl
  rw [h, sq (∑ i, x i), sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib, sum_eq_single i]
  · simp [U,sq]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with e|e
    · simp [U,e,not_lt.mpr e.le,mul_comm]
    · simp [U,e,not_lt.mpr e.le]
  · simp

theorem truncate {I : Type} [Fintype I] [DecidableEq I] (r l : I → ℤ) (a : ℕ) :
    (2:ℤ)^a ∣ (∏ i, (2 * r i + l i)) -
      ∑ S : Finset I, if S.card < a then
        (2:ℤ)^S.card * (∏ i ∈ S, r i) * ∏ i ∈ Sᶜ, l i else 0 := by
  rw [Fintype.prod_add, ← sum_sub_distrib]
  apply dvd_sum
  intro S _
  rw [prod_mul_distrib,prod_const]
  split
  · rw [sub_self]; exact dvd_zero _
  · rename_i h
    rw [sub_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _) _

theorem truncated_norms {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    (x : (i : I) → A i → ℤ) (a : ℕ) :
    (2:ℤ)^a ∣ (∏ i, ∑ j, x i j ^ 2) -
      ∑ S : Finset I, if S.card < a then
        (2:ℤ)^S.card * (∏ i ∈ S, cross (x i)) * ∏ i ∈ Sᶜ, (∑ j, x i j)^2 else 0 := by
  have h (i : I) := low_bit (x i)
  simp_rw [h]
  exact truncate (fun i => cross (x i)) (fun i => (∑ j, x i j)^2) a

end BitCost
end

/- === Price === -/

/- Finite geometric loss, in bit units. We take as explicit hypotheses
exactly the modular comparison and wire estimates used in the note. -/
noncomputable section
namespace BitCost
open Finset
variable {I : Type} [Fintype I]

theorem centered (L u t : ℝ) (hL : 0 ≤ L) (hu : u ≤ 1) (ht : 0 ≤ t) :
    2 * (L * Real.sqrt (1-2*t*u+t^2)) ≤ 2*L - 2*t*(L*u) + t^2*L := by
  have z : 0 ≤ 1 - 2*t*u + t^2 := by
    nlinarith only [sq_nonneg (t-1),mul_nonneg ht (sub_nonneg.mpr hu)]
  have hh := sq_nonneg (Real.sqrt (1-2*t*u+t^2) - 1)
  have hb : 2 * Real.sqrt (1-2*t*u+t^2) ≤ 2 - 2*t*u + t^2 := by
    nlinarith only [hh,Real.sq_sqrt z]
  linarith only [mul_le_mul_of_nonneg_left hb hL]

/-- L_i are log widths, A their Euclidean length, u the common
axis of motion in signed coordinates. C is the direct-sum loss.
The inequality needed for the supremum need not be attained. -/
theorem price_lower (L u : I → ℝ) (hL : ∀ i, 0 ≤ L i) (hu : ∀ i, u i ≤ 1)
    {S A C r : ℝ} (s : ∑ i, L i = S) (axis : ∑ i, L i * u i = A)
    (positive : 0 < S) (hc : 0 ≤ C)
    (comparison : ∀ t : ℝ, 0 ≤ t → 2*S ≤
      2*t*r + 2 * ∑ i, L i * Real.sqrt (1-2*t*u i+t^2) + C) :
    A - Real.sqrt (C*S) ≤ r := by
  by_cases h : A ≤ r
  · linarith only [h,Real.sqrt_nonneg (C*S)]
  let t := (A-r)/S
  have ht : 0 ≤ t := div_nonneg (by linarith) positive.le
  have hh := sum_le_sum (s := univ) (fun i _ => centered (L i) (u i) t (hL i) (hu i) ht)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, s,axis] at hh
  have g : (A-r)^2 ≤ C*S := by
    have he : t*S = A-r := div_mul_cancel₀ _ positive.ne'
    have hb : t^2*S = t*(A-r) := by rw [sq,mul_assoc,he]
    have ha : t*(A-r) ≤ C := by linarith only [comparison t ht,hh,hb]
    have hx := mul_le_mul_of_nonneg_right ha positive.le
    rwa [mul_right_comm t,he,← sq] at hx
  have hq := Real.sq_sqrt (mul_nonneg hc positive.le)
  nlinarith only [g,hq,Real.sqrt_nonneg (C*S)]

end BitCost
end
