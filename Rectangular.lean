import Mathlib

/-
  MathWorkbench • felayerlatos • 18 Dec 2026
  AI-assisted research: Codex (gpt-6.3-astra, persistent).
  Rectangular bilinear identities at three bits. Lean 4.33.1.
-/
noncomputable section
/-
  Read from Rectangular.main at the end. All quantifiers on the integer
  inputs are literal. No bound on either input width is assumed.
  The index proof for the all-negative clock uses a second differential
  (Exterior.boxD), not a syzygy theorem or assumptions on real lifts.
-/
namespace Rectangular
open Matrix Finset

abbrev R := ZMod 4
abbrev K := ZMod 2
abbrev Mat (D : ℕ) (S : Type) := Matrix (Fin D) (Fin D) S

def norm {I : Type} [Fintype I] (x : I → ℤ) := ∑ i, x i ^ 2
def mul {D m n : ℕ} (C : Fin n → Fin D → Fin m → ℤ) (x : Fin D → ℤ) (y : Fin m → ℤ) :=
  fun k => ∑ i, ∑ j, C k i j * x i * y j

def ModEight (D m n : ℕ) :=
  ∃ C : Fin n → Fin D → Fin m → ℤ, ∀ x y, (8 : ℤ) ∣ norm (mul C x y) - norm x * norm y

def Integral (D m n : ℕ) :=
  ∃ C : Fin n → Fin D → Fin m → ℤ, ∀ x y, norm (mul C x y) = norm x * norm y

variable {D m n r : ℕ}

def Family (D r : ℕ) (J : Fin r → Mat D R) : Prop :=
  (∀ i, J i * J i = -1) ∧ (∀ i j, i ≠ j → J i * J j + J j * J i = 0)

theorem polar {I : Type} [Fintype I] (x y : I → ℤ) :
    norm (x+y) = norm x + norm y + 2 * (x ⬝ᵥ y) := by
  simp only [norm,Pi.add_apply,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro _ _; ring

def unit {r : ℕ} (i : Fin r) : Fin r → ℤ := Pi.single i 1

@[simp] theorem unit_dot (i j : Fin r) : unit i ⬝ᵥ unit j = if i=j then 1 else 0 := by
  rw [unit, dotProduct_comm, dotProduct_single_one]
  simp [unit,Pi.single_apply]

@[simp] theorem unit_norm (i : Fin r) : norm (unit i) = 1 := by
  simp [norm,unit,Pi.single_apply]

theorem slice_gram {C : Fin n → Fin D → Fin m → ℤ}
    (hC : ∀ x y, (8 : ℤ) ∣ norm (mul C x y) - norm x * norm y) :
    ∃ A : Fin m → Matrix (Fin n) (Fin D) R, (∀ j, (A j)ᵀ * A j = 1) ∧
      ∀ i j, i ≠ j → (A i)ᵀ * A j + (A j)ᵀ * A i = 0 ∧
        ∀ x : Fin D, ((A i)ᵀ * A j) x x = 0 := by
  let L (y : Fin m → ℤ) : Matrix (Fin n) (Fin D) R := of fun k i => ↑(mul C (unit i) y k)
  have addx (x y z) : mul C (x+y) z = mul C x z + mul C y z := by
    funext i; simp [mul, _root_.mul_add, _root_.add_mul, sum_add_distrib]
  have addy (x y z) : mul C x (y+z) = mul C x y + mul C x z := by
    funext i; simp [mul, _root_.mul_add, sum_add_distrib]
  have add (y z) : L (y+z) = L y + L z := by
    ext; simp [L,addy]
  have cancel (a : ℤ) (h : (8:ℤ) ∣ 2*a) : (a:R) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by norm_num; omega)
  have gram (y) : (L y)ᵀ * L y = (norm y:R) • (1 : Mat D R) := by
    ext i j
    have hd := dvd_sub (dvd_sub (hC (unit i+unit j) y) (hC (unit i) y)) (hC (unit j) y)
    rw [addx,polar,polar] at hd
    have h : (8:ℤ) ∣ 2*(mul C (unit i) y ⬝ᵥ mul C (unit j) y - norm y * (unit i ⬝ᵥ unit j)) := by
      convert! hd using 1; ring
    have ee := (show ((mul C (unit i) y ⬝ᵥ mul C (unit j) y:ℤ):R) =
        ((norm y * (unit i ⬝ᵥ unit j) : ℤ):R) from by
          exact sub_eq_zero.mp (by rw [← Int.cast_sub]; exact cancel _ h))
    rw [unit_dot] at ee
    simpa [L,Matrix.mul_apply,Matrix.one_apply,dotProduct] using ee
  refine ⟨fun j => L (unit j),fun j => by rw [gram];simp,?_⟩
  intro i j h
  constructor
  · have g := gram (unit i + unit j)
    rw [add,transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,gram,gram] at g
    rw [polar,unit_dot,if_neg h] at g
    simp only [mul_zero,add_zero,Int.cast_add,add_smul] at g
    linear_combination (norm := abel) g
  · intro a
    have hd := dvd_sub (dvd_sub (hC (unit a) (unit i+unit j)) (hC (unit a) (unit i)))
      (hC (unit a) (unit j))
    rw [addy,polar,polar (unit i) (unit j),unit_dot,if_neg h] at hd
    have e : (8:ℤ) ∣ 2*(mul C (unit a) (unit i) ⬝ᵥ mul C (unit a) (unit j)) := by
      convert! hd using 1; ring
    simpa [L,dotProduct,Matrix.mul_apply] using cancel _ e

theorem normalize (A : Fin (r+1) → Mat D R) (ha : ∀ j, (A j)ᵀ * A j = 1)
    (hp : ∀ i j, i ≠ j → (A i)ᵀ * A j + (A j)ᵀ * A i = 0) :
    Family D r (fun i => (A 0)ᵀ * A i.succ) := by
  have h0 : A 0 * (A 0)ᵀ = 1 := mul_eq_one_comm.mp (ha 0)
  have prod (i j : Fin r) :
      ((A 0)ᵀ * A i.succ) * ((A 0)ᵀ * A j.succ) = -((A i.succ)ᵀ * A j.succ) := by
    rw [eq_neg_of_add_eq_zero_left (hp 0 i.succ (Ne.symm (Fin.succ_ne_zero _))),
        neg_mul,Matrix.mul_assoc,← Matrix.mul_assoc (A 0),h0,Matrix.one_mul]
  constructor
  · intro i; rw [prod,ha]
  · intro i j h; rw [prod,prod, ← neg_add, hp _ _ (by simpa),neg_zero]

theorem necessary (h : ModEight D (r+1) D) : ∃ J, Family D r J := by
  obtain ⟨_,h⟩ := h
  obtain ⟨A,g,p⟩ := slice_gram h
  exact ⟨_,normalize A g (fun i j h => (p i j h).1)⟩

open MvPolynomial

def quad {S : Type} [CommRing S] (t : Fin r → S) : S :=
  ∑ i, ∑ j, if j ≤ i then t i * t j else 0

theorem quad_dbl {S : Type} [CommRing S] (t : Fin r → S) :
    quad t + quad t = (∑ i, t i)^2 + ∑ i, t i^2 := by
  unfold quad
  conv_lhs => rhs; rw [sum_comm]
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_ite_eq' univ i (fun j => t j^2) |>.trans (if_pos (mem_univ i)),
      ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with e|e|e
  · simp [e.le,not_le.mpr e,e.ne',mul_comm]
  · subst j; simp [pow_two]
  · simp [e.le,not_le.mpr e,e.ne]

theorem sym_sum {S : Type} [Ring S] (A : Fin r → S)
    (h : ∀ i j, i ≠ j → A i * A j + A j * A i = 0)
    (s : Finset (Fin r)) : (∑ i ∈ s, A i)^2 = ∑ i ∈ s, (A i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hn ih =>
    have u : A i * (∑ j ∈ s, A j) + (∑ j ∈ s, A j) * A i = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
      exact sum_eq_zero fun j hj => h i j (by rintro rfl; contradiction)
    rw [sum_insert hn, sum_insert hn, ← ih]
    rw [sq, _root_.add_mul,_root_.mul_add,_root_.mul_add,sq,sq]
    rw [eq_neg_of_add_eq_zero_left u]
    abel

theorem lin_sq {S : Type} [CommRing S] (t : Fin r → S)
    (A : Fin r → Mat D S)
    (ha : ∀ i, A i * A i = -1)
    (hp : ∀ i j, i ≠ j → A i * A j + A j * A i = 0) :
    (∑ i, t i • A i)^2 = -(∑ i, t i^2) • (1 : Mat D S) := by
  have h i j (hij : i ≠ j) :
      (t i • A i) * (t j • A j) + (t j • A j) * (t i • A i) = 0 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,smul_smul,mul_comm (t j),←smul_add, hp i j hij,smul_zero]
  rw [sym_sum (fun i => t i • A i) h univ,neg_smul,Finset.sum_smul,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [sq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,smul_neg,sq]

theorem shifted_sq {S : Type} [CommRing S] (t : Fin r → S)
    (A : Fin r → Mat D S)
    (ha : ∀ i, A i * A i = -1)
    (hp : ∀ i j, i ≠ j → A i * A j + A j * A i = 0) :
    let s := ∑ i, t i
    let L := ∑ i, t i • A i
    let B := L - s • (1 : Mat D S)
    B * B = -((quad t • (1 : Mat D S)) + s • B) - (quad t • (1 : Mat D S) + s • B) := by
  intro s L B
  have h : L * L = -(∑ i, t i ^ 2) • (1 : Mat D S) := by rw [←sq]; exact lin_sq t A ha hp
  have u := congrArg (fun a => a • (1 : Mat D S)) (quad_dbl t)
  simp only [add_smul,sq] at u
  dsimp only [B]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_sub,smul_smul,neg_smul]
  simp only [sq]
  unfold s
  linear_combination (norm := abel) u

abbrev P (r : ℕ) := MvPolynomial (Fin r) R
abbrev S (r : ℕ) := MvPolynomial (Fin r) K
def bit : R →+* K := ZMod.castHom (by decide : 2 ∣ 4) K
def down : P r →+* S r := MvPolynomial.map bit

theorem onto (a : S r) : ∃ b, down b = a := by
  have h : Function.Surjective bit := by
    intro x
    have : x = 0 ∨ x = 1 := by revert x; decide
    rcases this with rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨1,map_one _⟩
  exact MvPolynomial.map_surjective bit h a

theorem cancel_two {a : P r} : down a = 0 ↔ a + a = 0 := by
  rw [MvPolynomial.ext_iff,MvPolynomial.ext_iff]
  simp only [down,coeff_map,coeff_zero,coeff_add]
  have h (x : R) : bit x = 0 ↔ x+x=0 := by revert x; decide
  simp [h]

theorem twice {a : P r} (h : down a = 0) : ∃ u, a = u+u := by
  have aux (x : R) : bit x = 0 → ∃ y : R, x=y+y := by revert x; decide
  have e (j : Fin r →₀ ℕ) : ∃ u, coeff j a = u + u := by
    apply aux
    have := congrArg (coeff j) h
    simpa only [down,coeff_map,coeff_zero] using this
  choose f hf using e
  refine ⟨∑ j ∈ a.support, monomial j (f j),?_⟩
  rw [← sum_add_distrib]
  conv_lhs => rw [a.as_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_add, ← hf]

theorem kchar (x : S r) : x+x=0 := by
  rw [←two_mul,show (2:S r) = 0 by exact CharP.cast_eq_zero (S r) 2,zero_mul]

def proj (v : Fin D → P r) := fun i => down (v i)

theorem proj_mul (B : Mat D (P r)) (v : Fin D → P r) :
    (down.mapMatrix B) *ᵥ proj v = proj (B *ᵥ v) := by
  funext i
  simp [proj,mulVec,dotProduct]

/-- Killing a class means reaching an actual boundary, over the polynomial ring. -/
def Kills (A : Mat D (S r)) (q : S r) :=
  ∀ v : Fin D → S r, A *ᵥ v = 0 → ∃ u, q • v = A *ᵥ u

theorem homology (B : Mat D (P r)) (q s : P r)
    (h : B * B = -(q • (1:Mat D (P r)) + s • B) - (q • (1:Mat D (P r)) + s • B)) :
    (down.mapMatrix B) * (down.mapMatrix B) = 0 ∧ Kills (down.mapMatrix B) (down q) := by
  constructor
  · rw [←map_mul,h,map_sub,map_neg]
    apply Matrix.ext;intro i j
    rw [Matrix.sub_apply,Matrix.neg_apply,Matrix.zero_apply]
    have h' := kchar ((down.mapMatrix (q • 1 + s • B)) i j)
    exact sub_eq_zero.mpr (neg_eq_of_add_eq_zero_left h')
  · intro v hv
    choose a ha using fun i => onto (v i)
    have eq : proj a = v := funext ha
    rw [← eq,proj_mul] at hv
    choose b hb using fun i => twice (congrFun hv i)
    have e : B *ᵥ a = b + b := funext hb
    have u : B *ᵥ b + B *ᵥ b = -((q • a + s • (b+b)) + (q • a + s • (b+b))) := by
      calc
        _ = (B * B) *ᵥ a := by rw [← mulVec_mulVec,e,mulVec_add]
        _ = _ := by rw [h,Matrix.sub_mulVec,Matrix.neg_mulVec,Matrix.add_mulVec,
                        Matrix.smul_mulVec,Matrix.smul_mulVec,e,one_mulVec]; abel
    have z : proj (B *ᵥ b + (q • a + s • (b+b))) = 0 := by
      funext i
      apply (cancel_two).mpr
      have g := congrFun u i
      simp only [Pi.add_apply,Pi.neg_apply] at g ⊢
      rw [add_add_add_comm, g, neg_add_cancel]
    refine ⟨proj b,?_⟩
    rw [← eq,proj_mul]
    funext i
    have g := congrFun z i
    simp only [proj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_add,
      map_mul,kchar,mul_zero,add_zero] at g ⊢
    exact (eq_neg_of_add_eq_zero_left g).trans (neg_eq_of_add_eq_zero_left (kchar _)) |>.symm

def stdQuad (r : ℕ) : S r := quad X

def linearDifferential (D r : ℕ) :=
  ∃ A : Fin r → Mat D K,
    let M := ∑ i, (X i : S r) • (MvPolynomial.C.mapMatrix (A i))
    M * M = 0 ∧ Kills M (stdQuad r)

theorem linear_reduction (J : Fin r → Mat D R) (h : Family D r J) :
    linearDifferential D r := by
  let V : Fin r → Mat D (P r) := fun i => MvPolynomial.C.mapMatrix (J i)
  have mul' (i) : V i * V i = -1 := by
    dsimp only [V];rw [←map_mul,h.1,map_neg,map_one]
  have anti (i j) (hij : i ≠ j) : V i * V j + V j * V i = 0 := by
    dsimp only [V];rw [←map_mul,←map_mul,←map_add,h.2 i j hij,map_zero]
  let B := (∑ i, (X i:P r) • V i) - (∑ i, (X i:P r)) • (1 : Mat D (P r))
  have t := homology B _ _ (shifted_sq (X: Fin r → P r) V mul' anti)
  have q : down (quad (X: Fin r → P r)) = stdQuad r := by
    simp [stdQuad,quad,down,apply_ite (MvPolynomial.map bit)]
  let A := fun i => bit.mapMatrix (J i) - 1
  have e : down.mapMatrix B = ∑ i, (X i:S r) • (MvPolynomial.C.mapMatrix (A i)) := by
    apply Matrix.ext;intro i j
    simp [B,V,Matrix.sum_apply,down,A,Matrix.one_apply,apply_ite (MvPolynomial.map bit),
      Matrix.smul_apply,smul_eq_mul, _root_.mul_sub,sum_sub_distrib]
  refine ⟨A,?_⟩
  rw [q,e] at t
  exact t

/-- From the literal modular array to a graded binary homology obstruction. -/
theorem support (h : ModEight D (r+1) D) : linearDifferential D r := by
  obtain ⟨J,hJ⟩ := necessary h
  exact linear_reduction J hJ

/- Signed permutations. b_i(x) is the exponent of the sign on row x. -/
structure Moves (I A : Type) where
  p : I → A → A
  b : I → A → K
  inv : ∀ i x, p i (p i x) = x
  flip : ∀ i x, b i (p i x) = b i x + 1
  comm : ∀ i j x, p j (p i x) = p i (p j x)
  sign : ∀ i j, i ≠ j → ∀ x, b i x + b j (p i x) = b j x + b i (p j x) + 1

namespace Moves
variable {I A J B : Type}

def pull (s : Moves I A) (f : J ↪ I) (g : B ≃ A) : Moves J B where
  p j x := g.symm (s.p (f j) (g x))
  b j x := s.b (f j) (g x)
  inv i x := by simp [s.inv]
  flip i x := by simp [s.flip]
  comm i j x := by simp [s.comm (f i) (f j)]
  sign i j h x := by simpa using s.sign _ _ (f.injective.ne h) (g x)

def enlarge (s : Moves I A) (B : Type) : Moves I (A × B) where
  p i x := (s.p i x.1,x.2)
  b i x := s.b i x.1
  inv i x := by simp [s.inv]
  flip i x := s.flip i _
  comm i j x := by simp [s.comm i j]
  sign i j h x := s.sign _ _ h x.1

def step (s : Moves I A) : Moves (Option I) (A × K) where
  p i x := match i with
    | none => (x.1,x.2+1)
    | some j => (s.p j x.1,x.2+1)
  b i x := match i with
    | none => x.2
    | some j => s.b j x.1
  inv i x := by
    have hh (a : K) : a+1+1=a := by revert a;decide
    cases i <;> simp [s.inv,hh]
  flip i x := by cases i <;> simp [s.flip]
  comm i j x := by cases i <;> cases j <;> simp [s.comm]
  sign i j h x := by
    have hh (a b : K) : a+b=b+(a+1)+1 := by revert a b;decide
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j => exact hh _ _
    | some i =>
      cases j with
      | none => change _+(_+1)=_+_+1; abel
      | some j => exact s.sign i j (by simpa using h) x.1

def extend (s : Moves I A) (t : Moves J B) : Moves (Option I ⊕ J) ((A × K) × B) where
  p i x := match i with
    | Sum.inl j => (s.step.p j x.1,x.2)
    | Sum.inr j => (x.1,t.p j x.2)
  b i x := match i with
    | Sum.inl j => s.step.b j x.1
    | Sum.inr j => x.1.2 + t.b j x.2
  inv i x := by cases i <;> simp [s.step.inv,t.inv]
  flip i x := by cases i <;> simp [s.step.flip,t.flip,add_assoc]
  comm i j x := by cases i <;> cases j <;> simp [s.step.comm,t.comm]
  sign i j h x := by
    have grade (i) : (s.step.p i x.1).2 = x.1.2+1 := by cases i <;> rfl
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.step.sign i j (by simpa using h) _
      | inr j =>
        change s.step.b i x.1 + ((s.step.p i x.1).2 + t.b j x.2) = (x.1.2 + t.b j x.2) + s.step.b i x.1 + 1
        rw [grade]; ring
    | inr i =>
      cases j with
      | inl j =>
        have hh (a : K) : a + 1 + 1 = a := by revert a;decide
        change (x.1.2+t.b i x.2) + s.step.b j x.1 = s.step.b j x.1 + ((s.step.p j x.1).2+t.b i x.2) + 1
        rw [grade]
        linear_combination -(hh x.1.2)
      | inr j =>
        have eq := t.sign i j (by simpa using h) x.2
        change (x.1.2 + _) + (x.1.2 + _) = (x.1.2 + _) + (x.1.2 + _) + 1
        linear_combination (norm:=abel) eq

def zero : Moves (Fin 0) (Fin 1) where
  p i := Fin.elim0 i
  b i := Fin.elim0 i
  inv i := Fin.elim0 i
  flip i := Fin.elim0 i
  comm i := Fin.elim0 i
  sign i := Fin.elim0 i

def base2 : Moves (Fin 1) (Fin 2) where
  p := ![![1,0]]
  b := ![![0,1]]
  inv := by decide
  flip := by decide
  comm := by decide
  sign := by decide

def base4 : Moves (Fin 3) (Fin 4) where
  p := ![![1,0,3,2],
         ![2,3,0,1],
         ![3,2,1,0]]
  b := ![![0,1,0,1],
         ![0,1,1,0],
         ![0,0,1,1]]
  inv := by decide
  flip := by decide
  comm := by decide
  sign := by decide

def base8 : Moves (Fin 7) (Fin 8) where
  p := ![![1,0,3,2,5,4,7,6],
         ![2,3,0,1,6,7,4,5],
         ![3,2,1,0,7,6,5,4],
         ![4,5,6,7,0,1,2,3],
         ![5,4,7,6,1,0,3,2],
         ![6,7,4,5,2,3,0,1],
         ![7,6,5,4,3,2,1,0]]
  b := ![![0,1,0,1,0,1,0,1],
         ![0,1,1,0,0,1,1,0],
         ![0,0,1,1,1,1,0,0],
         ![0,1,1,0,1,0,0,1],
         ![0,0,0,0,1,1,1,1],
         ![0,1,0,1,1,0,1,0],
         ![0,0,1,1,0,0,1,1]]
  inv := by decide
  flip := by decide
  comm := by decide
  sign := by decide
end Moves

def phi (r : ℕ) : ℕ :=
  4*(r/8) + (if 1 ≤ r%8 then 1 else 0) + (if 2 ≤ r%8 then 1 else 0) +
    (if 4 ≤ r%8 then 1 else 0)

theorem phi_eight (r : ℕ) : phi (r+8) = 4 + phi r := by
  unfold phi
  rw [show (r+8)%8 = r%8 by omega]
  omega

theorem cast_moves {I A : Type} [Fintype I] [Fintype A] (s : Moves I A)
    (h : r ≤ Fintype.card I) (g : D = Fintype.card A) :
    Nonempty (Moves (Fin r) (Fin D)) := by
  have inj : Nonempty (Fin r ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨s.pull inj.some (Fintype.equivOfCardEq (by simpa))⟩

theorem min_moves (r : ℕ) : Nonempty (Moves (Fin r) (Fin (2^phi r))) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hn : r < 8
    · interval_cases r
      · exact ⟨Moves.zero⟩
      · exact ⟨Moves.base2⟩
      · exact cast_moves Moves.base4 (by decide) (by decide)
      · exact ⟨Moves.base4⟩
      · exact cast_moves Moves.base8 (by decide) (by decide)
      · exact cast_moves Moves.base8 (by decide) (by decide)
      · exact cast_moves Moves.base8 (by decide) (by decide)
      · exact ⟨Moves.base8⟩
    · have hh : r = r-8+8 := by omega
      obtain ⟨s⟩ := ih (r-8) (by omega)
      apply cast_moves (Moves.base8.extend s)
      · simp;omega
      · conv_lhs => rw [hh,phi_eight,pow_add]
        simp [K]

theorem moves_of_dvd (h : 2^phi r ∣ D) : Nonempty (Moves (Fin r) (Fin D)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s⟩ := min_moves r
  exact cast_moves (s.enlarge (Fin t)) (by simp) (by simpa using ht)

namespace Moves
variable {I : Type} (s : Moves I (Fin D))

def paritySign (a : K) : ℤ := if a=0 then 1 else -1
theorem sign_one (a : K) : paritySign (a+1) = -paritySign a := by revert a;decide
theorem sign_pair (a b : K) : paritySign a * paritySign b = paritySign (a+b) := by
  revert a b; decide

def op (i : I) : Mat D ℤ := of fun x y => if s.p i x = y then paritySign (s.b i x) else 0

theorem op_mul (i j : I) (x y : Fin D) :
    (s.op i * s.op j) x y = if s.p j (s.p i x) = y then
       paritySign (s.b i x + s.b j (s.p i x)) else 0 := by
  rw [Matrix.mul_apply,sum_eq_single (s.p i x)]
  · simp [op,sign_pair]
  · intro a _ ha; simp [op,Ne.symm ha]
  · intro ha; exact (ha (mem_univ _)).elim

theorem op_sq (i : I) : s.op i * s.op i = -1 := by
  ext x y
  have ss (a : K) : paritySign (a+(a+1)) = -1 := by revert a;decide
  simp [s.op_mul,s.inv,s.flip,ss,one_apply];split <;> simp

theorem op_skew (i : I) : (s.op i)ᵀ = -s.op i := by
  ext x y
  have h : s.p i y = x ↔ s.p i x = y :=
    ⟨fun e => by rw [← e,s.inv],fun e => by rw [← e,s.inv]⟩
  simp only [Matrix.transpose_apply,op,of_apply,Matrix.neg_apply,h]
  split
  · next e => rw [← e,s.flip,sign_one]
  · exact neg_zero.symm

theorem op_comm (i j : I) (h : i ≠ j) : s.op i * s.op j + s.op j * s.op i = 0 := by
  ext x y
  simp only [Matrix.add_apply,s.op_mul,s.comm i j,s.sign _ _ h,sign_one,Matrix.zero_apply]
  split <;> simp

end Moves

theorem single_integral (A : Fin (r+1) → Mat D ℤ)
    (gram : ∀ y : Fin (r+1) → ℤ, let L := ∑ i, y i • A i
                                 Lᵀ * L = norm y • (1 : Mat D ℤ)) :
    Integral D (r+1) D := by
  let C : Fin D → Fin D → Fin (r+1) → ℤ := fun k i j => A j k i
  refine ⟨C,?_⟩
  intro x y
  let L := ∑ i, y i • A i
  have e : mul C x y = L *ᵥ x := by
    funext k
    simp only [C,mul,mulVec,dotProduct,L,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  have t : Lᵀ * L = norm y • (1:Mat D ℤ) := gram y
  have norm_eq (v : Fin D → ℤ) : norm v = v ⬝ᵥ v := by simp [norm,dotProduct,sq]
  rw [e,norm_eq,norm_eq x, dotProduct_mulVec, ← mulVec_transpose,dotProduct_comm]
  rw [mulVec_mulVec,t,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,mul_comm]

theorem sufficient (h : 2^phi r ∣ D) : Integral D (r+1) D := by
  obtain ⟨s⟩ := moves_of_dvd h
  let A := Fin.cons (α:=fun _ : Fin (r+1) => Mat D ℤ) 1 s.op
  apply single_integral A
  intro y L
  let z := fun i : Fin r => y i.succ
  let P := ∑ i, z i • s.op i
  have sqr : P * P = -(∑ i, z i^2) • (1:Mat D ℤ) := by
    rw [← sq]
    exact lin_sq z s.op s.op_sq s.op_comm
  have iskew : Pᵀ = -P := by
    ext i j
    have p (k) : s.op k j i = -s.op k i j := congrFun (congrFun (s.op_skew k) i) j
    simp only [P,Matrix.transpose_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,p,
      smul_neg,Finset.sum_neg_distrib]
  have hl : L = y 0 • (1:Mat D ℤ) + P := by
    unfold L;rw [Fin.sum_univ_succ];simp [A,z,P]
  have hy : norm y = y 0^2 + ∑ i, z i^2 := Fin.sum_univ_succ _
  rw [hl,hy,transpose_add,transpose_smul,transpose_one,iskew,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,neg_mul,neg_mul,sqr,neg_smul,neg_neg,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,add_smul,sq]
  abel

/- The Hilbert index. A graded subquotient is recorded by two sequences
   of finite-dimensional subspaces A(n) ≤ B(n) in a free module.
   Noetherianity kills the tail when each variable kills B/A.
   Differences in the degree sequence then implement multiplication
   of the series by 1-z, one variable at a time. -/
namespace Hilbert
open MvPolynomial

abbrev Vec (I : Type) (r : ℕ) := I → S r
abbrev Seq (I : Type) (r : ℕ) := ℕ → Submodule K (Vec I r)
variable {I : Type}

def topDeg (I : Type) (r n : ℕ) : Submodule K (Vec I r) :=
  Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Fin r) K n)

theorem deg_mem {n : ℕ} {v : Vec I r} :
    v ∈ topDeg I r n ↔ ∀ i, (v i).IsHomogeneous n := by
  simp [topDeg,Submodule.mem_pi]

def xm (i : Fin r) : Vec I r →ₗ[K] Vec I r := (X i : S r) • LinearMap.id

theorem xt (i j : Fin r) (v : Vec I r) : xm i (xm j v) = xm j (xm i v) :=
  smul_comm (X i : S r) (X j : S r) v

structure Good (U : Seq I r) : Prop where
  deg : ∀ n, U n ≤ topDeg I r n
  step : ∀ n i v, v ∈ U n → xm i v ∈ U (n+1)

theorem good_top : Good (topDeg I r) where
  deg _ := le_rfl
  step n i v hv := deg_mem.mpr fun j => by
    change (X i * v j).IsHomogeneous _
    rw [mul_comm]
    exact (deg_mem.mp hv j).mul (isHomogeneous_X _ _)

theorem good_bot : Good (fun _ => (⊥ : Submodule K (Vec I r))) where
  deg _ := bot_le
  step n i v hv := by simp at hv; simp [hv]

def part (n : ℕ) (a : Vec I r) := fun i => homogeneousComponent n (a i)
theorem part_eq {a : Vec I r} (h : a ∈ topDeg I r n) (m) :
    part m a = if m = n then a else 0 := by
  funext i
  have u := homogeneousComponent_of_mem (m:=m) ((mem_homogeneousSubmodule n _).mpr (deg_mem.mp h i))
  simp only [part,u]
  split <;> rfl

theorem part_x (a : Vec I r) (i : Fin r) (n : ℕ) :
    part (n+1) (xm i a) = xm i (part n a) := by
  funext j
  change homogeneousComponent (n+1) (X i * a j) =
    X i * homogeneousComponent n (a j)
  apply MvPolynomial.ext; intro m
  rw [coeff_homogeneousComponent,coeff_X_mul',coeff_X_mul',coeff_homogeneousComponent]
  by_cases he : i ∈ m.support
  · have hl : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff];exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)
    have hm : m.degree = (m - Finsupp.single i 1).degree + 1 := by
      have t := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
      simpa using t.symm
    simp [he,hm]
  · simp [he]

theorem part_zero_x (a : Vec I r) (i : Fin r) :
    part 0 (xm i a) = 0 := by
  funext j
  change homogeneousComponent 0 (X i * a j) = 0
  simp [homogeneousComponent_zero, coeff_X_mul']

namespace Good
variable {U P : Seq I r}

theorem closed (u : Good U) (a : Vec I r) (h : ∀ n, part n a ∈ U n)
    (f : S r) : ∀ n, part n (f • a) ∈ U n := by
  induction f using MvPolynomial.induction_on with
  | C b =>
    intro n
    have e : part n ((C b:S r) • a) = b • part n a := by
      funext j
      change homogeneousComponent n (C b * a j) = b • homogeneousComponent n (a j)
      rw [homogeneousComponent_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [e];exact Submodule.smul_mem _ b (h n)
  | add p q hp hq =>
    intro n
    rw [add_smul,show part n (p • a+q • a) = part n (p • a) + part n (q • a)
      by funext j; simp [part]]
    exact Submodule.add_mem _ (hp n) (hq n)
  | mul_X p i hp =>
    rw [mul_comm,mul_smul]
    intro n
    change part n (xm i (p • a)) ∈ U n
    cases n with
    | zero => rw [part_zero_x];exact zero_mem _
    | succ n => rw [part_x];exact u.step n i _ (hp n)

def whole (u : Good U) : Submodule (S r) (Vec I r) where
  carrier := {a | ∀ n, part n a ∈ U n}
  zero_mem' n := by
    have e : part n (0 : Vec I r) = 0 := by funext j; simp [part]
    rw [e]; exact zero_mem _
  add_mem' {a b} h g n := by
    rw [show part n (a+b) = part n a + part n b by funext j; simp [part]]
    exact add_mem (h n) (g n)
  smul_mem' f a h := u.closed a h f

theorem whole_le (u : Good U) (p : Good P) :
    u.whole ≤ p.whole ↔ U ≤ P := by
  constructor
  · intro h n v hv
    have he := part_eq (u.deg n hv)
    have hm : v ∈ u.whole := by
      intro m
      rw [he]
      split
      · next e => exact e.symm ▸ hv
      · exact zero_mem _
    simpa only [he n,if_true] using (show part n v ∈ P n from h hm n)
  · intro hl a ha n; exact hl n (ha n)

end Good

variable [Fintype I] {U A B : Seq I r}

def asPi (I : Type) (r n : ℕ) :
    topDeg I r n ≃ₗ[K] (I → homogeneousSubmodule (Fin r) K n) where
  toFun u := fun i => ⟨u.1 i,deg_mem.mp u.2 i⟩
  invFun v := ⟨fun i => v i,deg_mem.mpr fun i => (v i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance finite_deg (n : ℕ) : Module.Finite K (topDeg I r n) := by
  let h := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin r) K n)
  exact Module.Finite.equiv (asPi I r n).symm

theorem Good.finite (h : Good U) (n) : Module.Finite K (U n) :=
  Module.Finite.of_injective (Submodule.inclusion (h.deg n)) (Submodule.inclusion_injective _)

def size (U : Seq I r) (n : ℕ) : ℤ := Module.finrank K (U n)
def gap (A B : Seq I r) := size B - size A

theorem Good.finite_gap (a : Good A) (b : Good B) (h : A ≤ B)
    (hk : ∀ n i v, v ∈ B n → xm i v ∈ A (n+1)) :
    ∃ N, ∀ n, N ≤ n → B n = A n := by
  let U := fun i n : ℕ => if n ≤ i then B n else A n
  have g (i) : Good (U i) := by
    constructor
    · intro n;unfold U;split
      · exact b.deg n
      · exact a.deg n
    · intro n j v hv
      have hb : v ∈ B n := by
        unfold U at hv
        split at hv
        · assumption
        · exact h _ hv
      unfold U;split
      · exact b.step _ _ _ hb
      · exact hk _ _ _ hb
  let F : ℕ →o Submodule (S r) (Vec I r) :=
    ⟨fun i => (g i).whole,by
      intro i j hij
      apply ((g i).whole_le (g j)).mpr
      intro n
      unfold U
      split <;> split <;> first | exact le_rfl | exact h n | omega⟩
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  refine ⟨N+1, fun n hn => le_antisymm ?_ (h n)⟩
  have hh := ((g n).whole_le (g N)).mp (show F n ≤ F N from
    (hN n (by omega)).ge) n
  simpa [U,show ¬ n ≤ N by omega] using hh

omit [Fintype I] in
theorem under {F : Vec I r →ₗ[K] Vec I r}
    (a : Good A) (b : Good B)
    (hcomm : ∀ i v, F (xm i v) = xm i (F v)) :
    Good (fun n => B n ⊓ (A (n+1)).comap F) := by
  constructor
  · intro n;exact inf_le_left.trans (b.deg n)
  · intro n i v hv
    refine ⟨b.step _ _ _ hv.1,?_⟩
    change F (xm i v) ∈ A (n+2)
    rw [hcomm]
    exact a.step _ _ _ hv.2

def post (A B : Seq I r) (F : Vec I r →ₗ[K] Vec I r) : Seq I r
  | 0 => A 0
  | n+1 => A (n+1) ⊔ (B n).map F

omit [Fintype I] in
theorem good_post {F : Vec I r →ₗ[K] Vec I r}
    (a : Good A) (b : Good B)
    (hF : ∀ n v, v ∈ B n → F v ∈ B (n+1))
    (hcomm : ∀ i v, F (xm i v) = xm i (F v)) :
    Good (post A B F) := by
  constructor
  · intro n
    cases n with
    | zero => exact a.deg _
    | succ n =>
      refine sup_le (a.deg _) ?_
      rintro _ ⟨v,hv,rfl⟩
      exact b.deg _ (hF _ _ hv)
  · intro n i v hv
    cases n with
    | zero => exact (le_sup_left : A 1 ≤ post A B F 1) (a.step _ _ _ hv)
    | succ n =>
      obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
      exact Submodule.mem_sup.mpr ⟨_,a.step _ i _ hy,_,⟨_,b.step _ i _ hz,hcomm _ _⟩,
        (map_add _ _ _).symm⟩

open Module

theorem map_dim {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (p : Submodule K E) [Module.Finite K p] (f : E →ₗ[K] F) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K E) = finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker f).comap p.subtype =
      (p ⊓ LinearMap.ker f).comap p.subtype := by
    ext x
    exact ⟨fun hx => ⟨x.2,hx⟩, fun hx => hx.2⟩
  rw [e, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

theorem step_dim {E : Type} [AddCommGroup E] [Module K E]
    (p q : Submodule K E) [Module.Finite K p] [Module.Finite K q] (f : E →ₗ[K] E) :
    (finrank K p : ℤ) - finrank K (p ⊓ q.comap f : Submodule K E) =
      (finrank K (q ⊔ p.map f : Submodule K E) : ℤ) - finrank K q := by
  have h := map_dim p (q.mkQ.comp f)
  have u := map_dim (q ⊔ p.map f) q.mkQ
  have e : q.map q.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hx
  rw [Submodule.map_sup,e,bot_sup_eq,Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left] at u
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.map_comp] at h
  omega

def shift (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f n

def pre (A B : Seq I r) (f : Vec I r →ₗ[K] Vec I r) : Seq I r :=
  fun n => B n ⊓ (A (n+1)).comap f

theorem post_dim (a : Good A) (b : Good B) (f : Vec I r →ₗ[K] Vec I r) :
    gap A (post A B f) = shift (gap (pre A B f) B) := by
  funext n
  cases n with
  | zero => exact sub_self (size A 0)
  | succ n =>
    let ha := a.finite (n+1)
    let hb := b.finite n
    exact (step_dim (B n) (A (n+1)) f).symm

abbrev Fn := ℕ → ℤ
def diff (f : Fn) := f - shift f
def delta : ℕ → Fn → Fn
  | 0,f => f
  | n+1,f => diff (delta n f)

def Ends (f : Fn) : Prop := ∃ N, ∀ n, N ≤ n → f n = 0
def Reg (r : ℕ) (f : Fn) := Ends (delta r f)

variable {f g : Fn}
theorem Ends.sub (u : Ends f) (v : Ends g) : Ends (f-g) := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i+j,fun n hn => by simp [hi n (by omega),hj n (by omega)]⟩

theorem Ends.shift (u : Ends f) : Ends (shift f) := by
  obtain ⟨i,hi⟩ := u
  refine ⟨i+1, ?_⟩
  rintro (_ | n) h
  · rfl
  · exact hi n (by omega)

theorem shift_sub (f g : Fn) : shift (f-g) = shift f - shift g := by
  funext n;cases n <;> simp [shift]

theorem delta_sub (f g : Fn) (r) : delta r (f-g) = delta r f - delta r g := by
  induction r with
  | zero => rfl
  | succ n ih => simp only [delta,ih,diff,shift_sub];abel

theorem delta_shift (f : Fn) (r) : delta r (shift f) = shift (delta r f) := by
  induction r with
  | zero => rfl
  | succ n ih => simp only [delta,diff,ih,shift_sub]

theorem delta_succ (f : Fn) (r) : delta (r+1) f = delta r (diff f) := by
  simp only [delta,diff,delta_sub,delta_shift]

theorem Reg.sub (u : Reg r f) (v : Reg r g) : Reg r (f-g) := by
  unfold Reg; rw [delta_sub];exact Ends.sub u v

theorem Reg.shift (u : Reg r f) : Reg r (shift f) := by
  unfold Reg;rw [delta_shift];exact Ends.shift u

omit [Fintype I] in
theorem post_in (A B : Seq I r) (f : Vec I r →ₗ[K] Vec I r) :
    A ≤ post A B f := by
  intro n;cases n
  · exact le_rfl
  · exact le_sup_left

omit [Fintype I] in
theorem post_le {f : Vec I r →ₗ[K] Vec I r} (h : A ≤ B)
    (hb : ∀ n v, v ∈ B n → f v ∈ B (n+1)) :
    post A B f ≤ B := by
  intro n;cases n with
  | zero => exact h 0
  | succ n =>
    refine sup_le (h _) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hb n _ hx

omit [Fintype I] in
theorem pre_in {f : Vec I r →ₗ[K] Vec I r} (h : A ≤ B)
    (ha : ∀ n v, v ∈ A n → f v ∈ A (n+1)) :
    A ≤ pre A B f :=
  fun n v hv => ⟨h n hv,ha n v hv⟩

theorem reg_aux (t : Finset (Fin r)) (a : Good A) (b : Good B) (h : A ≤ B)
    (kill : ∀ i, i ∉ t → ∀ n v, v ∈ B n → xm i v ∈ A (n+1)) :
    Reg t.card (gap A B) := by
  induction t using Finset.induction_on generalizing A B with
  | empty =>
    obtain ⟨N,hN⟩ := a.finite_gap b h fun n i => kill i (by simp) n
    refine ⟨N,fun n hn => ?_⟩
    change size B n - size A n = 0
    unfold size; rw [hN n hn,sub_self]
  | @insert i t hi ih =>
    have hs : diff (gap A B) =
        gap (post A B (xm i)) B - shift (gap A (pre A B (xm i))) := by
      have e := post_dim a b (xm i)
      simp only [diff,gap,shift_sub] at e ⊢
      rw [sub_eq_iff_eq_add.mp e];abel
    have ai := post_in A B (xm i)
    have bi := post_le h (fun n v hv => b.step n i v hv)
    have ci := pre_in h (fun n v hv => a.step n i v hv)
    rw [card_insert_of_notMem hi]
    unfold Reg; rw [delta_succ,hs]
    apply Reg.sub
    · refine ih (good_post a b (fun n v hv => b.step n i v hv) (xt i)) b bi ?_
      intro j hj n v hv
      by_cases eji : j = i
      · subst j
        exact (le_sup_right : (B n).map (xm i) ≤ post A B (xm i) (n+1)) ⟨v,hv,rfl⟩
      · exact ai _ (kill j (by simp [eji,hj]) _ _ hv)
    · apply Reg.shift
      refine ih a (under a b (xt i)) ci ?_
      intro j hj n v hv
      by_cases eji : j = i
      · subst j; exact hv.2
      · exact kill j (by simp [eji,hj]) _ _ hv.1

theorem regular (a : Good A) (b : Good B) (h : A ≤ B) :
    Reg r (gap A B) := by
  simpa using reg_aux univ a b h (by simp)

theorem dimH (r n : ℕ) :
    finrank K (homogeneousSubmodule (Fin r) K n) = r.multichoose n := by
  let T := {f : Fin r →₀ ℕ | f.degree = n}
  let _ : Fintype T := (Finsupp.finite_of_degree_eq n).fintype
  have e : T ≃ Sym (Fin r) n := Equiv.subtypeEquiv
    (Multiset.toFinsupp.symm.toEquiv) (fun x => by
      change x.degree = n ↔ x.toMultiset.card = n
      rw [Finsupp.card_toMultiset];rfl)
  rw [homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R:=K) (S:=K) T).finrank_eq,
    finrank_finsupp,Module.finrank_self,mul_one,Fintype.card_congr e,
    Sym.card_sym_fin_eq_multichoose]

theorem size_top (I : Type) [Fintype I] (r n : ℕ) :
    size (topDeg I r) n = (Fintype.card I : ℤ) * r.multichoose n := by
  let _ := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin r) K n)
  unfold size
  rw [(asPi I r n).finrank_eq,finrank_pi_fintype]
  simp [dimH]

theorem diff_top (I : Type) [Fintype I] (r : ℕ) :
    diff (size (topDeg I (r+1))) = size (topDeg I r) := by
  funext n
  cases n with
  | zero => simp [diff,shift,size_top]
  | succ n => simp [diff,shift,size_top,Nat.multichoose_succ_succ];ring

def pulse (n : ℤ) : Fn := fun j => if j = 0 then n else 0

theorem top_delta (I : Type) [Fintype I] (r : ℕ) :
    delta r (size (topDeg I r)) = pulse (Fintype.card I) := by
  induction r with
  | zero =>
    funext n;cases n <;> simp [delta,pulse,size_top]
  | succ n ih => rw [delta_succ,diff_top,ih]

def alt (f : Fn) : ℤ := ∑' n : ℕ, (-1:ℤ)^n * f n
/-- Alternating sum of the r-th difference. Used only with Reg,
    so this is evaluation of a finite numerator. -/
def index (r : ℕ) (f : Fn) := alt (delta r f)

theorem Ends.summable (u : Ends f) : Summable (fun n => (-1:ℤ)^n * f n) := by
  obtain ⟨N,hN⟩ := u
  refine summable_of_ne_finset_zero (s:=Finset.range N) ?_
  intro n hn
  simp [hN n (by simpa using hn)]

theorem alt_sub (u : Ends f) (v : Ends g) : alt (f-g) = alt f - alt g := by
  unfold alt;simp only [Pi.sub_apply,mul_sub]
  exact u.summable.tsum_sub v.summable

theorem alt_shift (u : Ends f) : alt (shift f) = -alt f := by
  unfold alt
  rw [u.shift.summable.tsum_eq_zero_add]
  simp [shift,pow_succ,tsum_neg]

theorem Ends.delta (u : Ends f) (r : ℕ) : Reg r f := by
  unfold Reg
  induction r with
  | zero => exact u
  | succ r ih => exact ih.sub ih.shift

theorem index_sub (u : Reg r f) (v : Reg r g) :
    index r (f-g) = index r f - index r g := by
  unfold index;rw [delta_sub];exact alt_sub u v

theorem index_shift (u : Reg r f) :
    index r (shift f) = -index r f := by
  unfold index;rw [delta_shift];exact alt_shift u

theorem index_ends (u : Ends f) (r : ℕ) : index r f = 2^r * alt f := by
  induction r with
  | zero => simp [index,delta]
  | succ r ih =>
    have h := u.delta r
    change Ends (delta r f) at h
    change alt (diff (delta r f)) = _
    rw [diff,alt_sub h h.shift,alt_shift h]
    unfold index at ih
    rw [ih,pow_succ]
    ring

theorem alt_dvd {m : ℕ} (u : Ends f) (h : ∀ n, (m : ℤ) ∣ f n) :
    (m : ℤ) ∣ alt f := by
  obtain ⟨N,hN⟩ := u
  unfold alt
  rw [tsum_eq_sum (s:=Finset.range N) (fun n hn => by simp [hN n (by simpa using hn)])]
  exact Finset.dvd_sum fun n _ => dvd_mul_of_dvd_right (h n) _

theorem index_top (I : Type) [Fintype I] (r : ℕ) :
    index r (size (topDeg I r)) = Fintype.card I := by
  rw [index,top_delta]
  simp [alt,pulse,mul_ite]

theorem index_gap (a : Good A) (b : Good B) (c : Good U) (ab : A ≤ B) (bc : B ≤ U) :
    index r (gap A U) = index r (gap B U) + index r (gap A B) := by
  have e : gap B U = gap A U - gap A B := by unfold gap; abel
  rw [e,index_sub (regular a c (ab.trans bc)) (regular a b ab)]
  abel

structure Complex (A B : Seq I r) (f : Vec I r →ₗ[K] Vec I r) : Prop where
  left : Good A
  right : Good B
  le : A ≤ B
  stepA : ∀ n v, v ∈ A n → f v ∈ A (n+1)
  stepB : ∀ n v, v ∈ B n → f v ∈ B (n+1)
  comm : ∀ i v, f (xm i v) = xm i (f v)
  sq : ∀ n v, v ∈ B n → f (f v) ∈ A (n+2)

namespace Complex
variable {F : Vec I r →ₗ[K] Vec I r}

omit [Fintype I] in
theorem maps (h : Complex A B F) : post A B F ≤ pre A B F := by
  intro n
  refine le_inf (post_le h.le h.stepB n) ?_
  cases n with
  | zero => exact fun x hx => h.stepA 0 x hx
  | succ n =>
    refine sup_le (fun x hx => h.stepA _ x hx) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact h.sq n _ hx

omit [Fintype I] in
theorem cycles (h : Complex A B F) : Good (pre A B F) :=
  under h.left h.right h.comm
omit [Fintype I] in
theorem boundaries (h : Complex A B F) : Good (post A B F) :=
  good_post h.left h.right h.stepB h.comm

theorem preserve (h : Complex A B F) :
    index r (gap (post A B F) (pre A B F)) = index r (gap A B) := by
  have hb : pre A B F ≤ B := fun _ => inf_le_left
  rw [index_gap h.left h.cycles h.right (pre_in h.le h.stepA) hb,
    index_gap h.left h.boundaries h.cycles (post_in _ _ _) h.maps,
    post_dim h.left h.right F,index_shift (regular h.cycles h.right hb)]
  abel
end Complex

def scale (m : ℕ) (f : Fn) : Fn := fun j => (m:ℤ)*f j

theorem delta_scale (m : ℕ) (f : Fn) (r) :
    delta r (scale m f) = scale m (delta r f) := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [delta,delta,ih]
    funext j;cases j <;> simp [diff,scale,shift,mul_sub]

theorem index_scale (m : ℕ) (u : Reg r f) :
    index r (scale m f) = (m : ℤ) * index r f := by
  unfold index alt
  rw [delta_scale]
  obtain ⟨N,hN⟩ := u
  rw [tsum_eq_sum (s:=Finset.range N) (fun n hn => by
      simp [scale,hN n (by simpa using hn)]),
    tsum_eq_sum (s:=Finset.range N) (fun n hn => by simp [hN n (by simpa using hn)]),
    Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

structure Flag (A B : Seq I r) : Prop where
  a : Good A
  b : Good B
  le : A ≤ B
  kill : ∀ n v, v ∈ B n → stdQuad r • v ∈ A (n+2)

def pencil (C₀ : Fin r → Mat D K) : Mat D (S r) :=
  ∑ i, (X i : S r) • (C.mapMatrix (C₀ i))

theorem pencil_homogeneous (C₀ : Fin r → Mat D K) {v : Vec (Fin D) r}
    (hv : v ∈ topDeg (Fin D) r n) : pencil C₀ *ᵥ v ∈ topDeg (Fin D) r (n+1) := by
  apply deg_mem.mpr;intro i
  simp only [pencil,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,Finset.sum_mul]
  apply IsHomogeneous.sum;intro j _
  apply IsHomogeneous.sum;intro k _
  rw [mul_comm]
  exact (deg_mem.mp hv j).mul ((isHomogeneous_X _ _).mul (isHomogeneous_C _ _))

theorem pencil_part (C₀ : Fin r → Mat D K) (v : Vec (Fin D) r) (n) :
    part (n+1) (pencil C₀ *ᵥ v) = pencil C₀ *ᵥ part n v := by
  funext i
  simp only [part,pencil,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have e : homogeneousComponent (n+1) (X k * v j) = X k * homogeneousComponent n (v j) :=
    congrFun (part_x v k n) j
  rw [mul_comm (X k) (C _),mul_assoc,homogeneousComponent_C_mul,e,mul_assoc]

theorem quad_homogeneous {v : Vec (Fin D) r}
    (hv : v ∈ topDeg (Fin D) r n) : stdQuad r • v ∈ topDeg (Fin D) r (n+2) := by
  have e : (stdQuad r).IsHomogeneous 2 := by
    unfold stdQuad quad
    apply IsHomogeneous.sum;intro i _
    apply IsHomogeneous.sum;intro j _
    split
    · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    · exact zero_mem (homogeneousSubmodule _ _ _)
  apply deg_mem.mpr; intro i
  change (stdQuad r * v i).IsHomogeneous _
  rw [mul_comm]
  exact (deg_mem.mp hv _).mul e

theorem first_flag (h : linearDifferential D r) :
    ∃ A B : Seq (Fin D) r, Flag A B ∧ index r (gap A B) = D := by
  obtain ⟨C₀,hh⟩ := h
  change pencil C₀ * pencil C₀ = 0 ∧ Kills (pencil C₀) (stdQuad r) at hh
  let F := (pencil C₀).mulVecLin.restrictScalars K
  let T := topDeg (Fin D) r
  let O : Seq (Fin D) r := fun _ => ⊥
  have c : Complex O T F := by
    refine ⟨good_bot,good_top,fun _ => bot_le,?_,fun _ _ hv => pencil_homogeneous _ hv,?_,?_⟩
    · intro n v hv
      rw [show v = 0 from hv,map_zero];exact zero_mem _
    · intro i v; exact Matrix.mulVec_smul (pencil C₀) (X i : S r) v
    · intro n v _
      change pencil C₀ *ᵥ (pencil C₀ *ᵥ v) = 0
      rw [mulVec_mulVec,hh.1,zero_mulVec]
  refine ⟨post O T F,pre O T F,⟨c.boundaries,c.cycles,c.maps,?_⟩,?_⟩
  · intro n v hv
    obtain ⟨u,hu⟩ := hh.2 v hv.2
    have he := part_eq (quad_homogeneous hv.1) (n+2)
    rw [if_pos rfl,hu,pencil_part] at he
    refine (le_sup_right : (T (n+1)).map F ≤ post O T F (n+2)) ⟨part (n+1) u,?_,he.trans hu.symm⟩
    exact deg_mem.mpr fun i => homogeneousComponent_mem _ _
  · rw [c.preserve]
    have hO : size O = 0 := by funext i;simp [O,size]
    rw [gap,hO,sub_zero,index_top];simp

end Hilbert

/- Finite graded modules for the right action. G is the projection onto
   odd exterior degree. Taking a stable kernel halves dimension. The
   period-eight step uses four square-zero combinations from the two
   groups A,B of four: U_i = A_i + sum of all B except B_i.
   For the anisotropic pair the order-three action on ker G detects
   the extra factor of two without extending the field. -/
namespace Binary

open Module

variable {E : Type} [AddCommGroup E] [Module K E]

theorem db (x : E) : x+x=0 := by
  simpa [add_smul] using congrArg (fun a : K => a • x) (show (1:K)+1=0 by decide)

theorem flip {x y z : E} (h : x+y=z) : x = z+y := by rw [← h,add_assoc,db,add_zero]
theorem same {x y : E} (h : x+y=0) : x = y := (flip h).trans (zero_add _)

theorem even_order [Module.Finite K E] (T : End K E)
    (h : ∀ x, T (T x) + T x = x) : 2 ∣ finrank K E := by
  classical
  let _ : Finite E := Module.finite_of_finite K
  let _ := Fintype.ofFinite E
  let f : Function.End E := fun x => T x
  have hf : f^(3^1:ℕ) = 1 := by
    funext x
    change T (T (T x)) = x
    rw [flip (h (T x)),flip (h x)]
    rw [add_left_comm,db,add_zero]
  have hc := Equiv.Perm.card_fixedPoints_modEq (p:=3) (n:=1) hf
  have he : Function.fixedPoints f = {0} := by
    ext x
    change T x = x ↔ x = 0
    constructor
    · intro hh
      have t := h x
      rw [hh,hh,db] at t
      exact t.symm
    · rintro rfl;exact map_zero _
  rw [Module.card_eq_pow_finrank (K:=K),ZMod.card] at hc
  have hh : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0,he.symm ▸ Set.mem_singleton _⟩,fun x =>
      Subtype.ext (Set.mem_singleton_iff.mp (he ▸ x.2))⟩
  erw [hh] at hc
  rcases Nat.even_or_odd (finrank K E) with ht | ⟨k,hk⟩
  · exact even_iff_two_dvd.mp ht
  rw [hk,pow_succ,pow_mul] at hc
  have eq := (Nat.ModEq.pow k (show 2^2 ≡ 1 [MOD 3] by decide)).mul_right 2
  rw [one_pow,one_mul] at eq
  exact absurd (eq.symm.trans hc) (by decide)

def pair (U V : End K E) := U * V + V * U
theorem pair_sym (U V : End K E) : pair U V = pair V U := add_comm _ _
theorem pair_self (U : End K E) : pair U U = 0 := db _
theorem pair_sum (U V W : End K E) : pair (U+V) W = pair U W + pair V W := by
  unfold pair;rw [add_mul,mul_add,add_add_add_comm]
theorem pair_sum' (U V W : End K E) : pair U (V+W) = pair U V + pair U W := by
  rw [pair_sym,pair_sum,pair_sym V,pair_sym W]
theorem pair_mul (U V W : End K E) : pair U (V*W) = pair U V * W + V * pair U W := by
  unfold pair
  rw [add_mul,mul_add,mul_assoc,mul_assoc,← mul_assoc V U,← add_assoc,add_assoc (U * _),
    mul_assoc V U,db,add_zero]
theorem sq_sum (U V : End K E) :
    (U+V)*(U+V) = (U*U+V*V)+pair U V := by
  unfold pair;rw [add_mul,mul_add,mul_add];abel

theorem eq_comm {U V : End K E} (h : pair U V = 0) (x : E) :
    U (V x) = V (U x) := LinearMap.congr_fun (same h) x

theorem restrictKer {U V : End K E} (h : pair U V = 0 ∨ pair U V = U) :
    ∀ x ∈ LinearMap.ker U, V x ∈ LinearMap.ker U := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  have e : (pair U V) x = 0 := by
    rcases h with he|he
    · rw [he];rfl
    · rw [he];exact hx
  change U (V x) + V (U x) = 0 at e
  rwa [LinearMap.mem_ker.mp hx,map_zero,add_zero] at e

def subOp {U : End K E} (V : End K E) (h : pair U V = 0 ∨ pair U V = U) :
    End K (LinearMap.ker U) := V.restrict (restrictKer h)

@[simp] theorem subOp_apply {U V : End K E} {h} (x : LinearMap.ker U) :
    (subOp V h x).val = V x.val := rfl

structure Clock (G : End K E) (J : Fin r → End K E) : Prop where
  grade : G * G = G
  odd : ∀ i, pair G (J i) = J i
  sq : ∀ i, J i * J i = 1
  anti : ∀ i j, i ≠ j → pair (J i) (J j) = 1

theorem halve [Module.Finite K E] {U V : End K E}
    (u : U * U = 0) (p : pair U V = 1) :
    finrank K E = 2 * finrank K (LinearMap.ker U) := by
  have e : LinearMap.range U = LinearMap.ker U := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact LinearMap.congr_fun u v
    · intro x hx
      have hh : U (V x) + V (U x) = x := LinearMap.congr_fun p x
      rw [LinearMap.mem_ker.mp hx,map_zero,add_zero] at hh
      exact ⟨_,hh⟩
  rw [← U.finrank_range_add_finrank_ker,e,two_mul]

variable {G : End K E} {J : Fin r → End K E}

theorem even_dim [Module.Finite K E] (c : Clock G J) (i : Fin r) :
    finrank K E = 2 * finrank K (LinearMap.ker G) := by
  have p : pair (J i * G) (J i) = 1 := by
    rw [pair_sym,pair_mul,pair_self,zero_mul,zero_add,pair_sym,c.odd,c.sq]
  have ss : (J i * G) * (J i * G) = 0 := by
    have e : G * J i = J i + J i * G := flip (c.odd i)
    rw [mul_assoc,← mul_assoc G,e,add_mul,mul_assoc (J i) G,c.grade,db,mul_zero]
  have eq : LinearMap.ker (J i * G) = LinearMap.ker G := by
    ext x
    simp only [LinearMap.mem_ker,Module.End.mul_apply]
    constructor
    · intro h
      have he := LinearMap.congr_fun (c.sq i) (G x)
      rw [Module.End.mul_apply,h,map_zero] at he
      exact he.symm
    · intro h;rw [h,map_zero]
  rw [← eq];exact halve ss p

theorem four_dim [Module.Finite K E] (c : Clock G J) (i j : Fin r) (hij : i ≠ j) :
    4 ∣ finrank K E := by
  let T := J i * J j
  have h : pair G T = 0 := by rw [show T = _ from rfl,pair_mul,c.odd,c.odd,db]
  have ht : T*T + T = 1 := by
    have e : J j * J i = 1 + J i * J j := flip (c.anti _ _ hij.symm)
    unfold T
    rw [mul_assoc,← mul_assoc (J j),e,add_mul,one_mul,mul_assoc (J i),c.sq,mul_one,
      mul_add,c.sq,add_comm _ (1:_),add_assoc,db,add_zero]
  have he : 2 ∣ finrank K (LinearMap.ker G) := by
    apply even_order (subOp T (Or.inl h))
    intro x
    exact Subtype.ext (LinearMap.congr_fun ht x.val)
  rw [even_dim c i]
  exact Nat.mul_dvd_mul_left 2 he

theorem on_kernel {U : End K E} (c : Clock G J)
    (g : pair U G = 0 ∨ pair U G = U) (j : ∀ i, pair U (J i) = 0) :
    Clock (subOp G g) (fun i => subOp (J i) (Or.inl (j i))) := by
  constructor
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun c.grade x.val)
  · exact fun i => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (c.odd i) x.val)
  · exact fun i => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (c.sq i) x.val)
  · exact fun i k h => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (c.anti i k h) x.val)

def Divisor (r m : ℕ) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]
    {G : End K E} {J : Fin r → End K E}, Clock G J → m ∣ finrank K E

theorem drop_one [Module.Finite K E] {U V : End K E} (c : Clock G J)
    (u : U * U = 0) (p : pair U V = 1)
    (g : pair U G = 0 ∨ pair U G = U) (j : ∀ i, pair U (J i) = 0)
    (d : Divisor r m) : 2 * m ∣ finrank K E := by
  rw [halve u p]
  exact Nat.mul_dvd_mul_left 2 (d (on_kernel c g j))

structure Packet (G : End K E) (J : Fin r → End K E) (U V : Fin n → End K E) : Prop where
  zero : ∀ i, U i * U i = 0
  mate : ∀ i, pair (U i) (V i) = 1
  parity : ∀ i, pair (U i) G = U i
  rest : ∀ i j, pair (U i) (J j) = 0
  dead : ∀ i j, i ≠ j → pair (U i) (U j) = 0
  other : ∀ i j, i ≠ j → pair (U i) (V j) = 0

theorem drop_many {U V : Fin n → End K E} [Module.Finite K E]
    (c : Clock G J) (p : Packet G J U V) (d : Divisor r m) :
    2^n * m ∣ finrank K E := by
  induction n generalizing E with
  | zero => simpa using d c
  | succ n ih =>
    let A := subOp G (Or.inr (p.parity 0))
    let B := fun j => subOp (J j) (Or.inl (p.rest 0 j))
    let L := fun i : Fin n => subOp (U i.succ) (Or.inl (p.dead 0 _ (Fin.succ_ne_zero i).symm))
    let R := fun i : Fin n => subOp (V i.succ) (Or.inl (p.other 0 _ (Fin.succ_ne_zero i).symm))
    have pc : Packet A B L R := by
      constructor
      · exact fun i => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.zero i.succ) x.val)
      · exact fun i => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.mate i.succ) x.val)
      · exact fun i => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.parity i.succ) x.val)
      · exact fun i j => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.rest i.succ j) x.val)
      · exact fun i j h => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.dead i.succ j.succ (by simpa)) x.val)
      · exact fun i j h => LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun (p.other i.succ j.succ (by simpa)) x.val)
    rw [pow_succ',mul_assoc,halve (p.zero 0) (p.mate 0)]
    exact Nat.mul_dvd_mul_left 2 (ih (on_kernel c (Or.inr (p.parity 0)) (p.rest 0)) pc)

theorem Clock.select (c : Clock G J) {k} (f : Fin k → Fin r) (hf : Function.Injective f) :
    Clock G (fun i => J (f i)) where
  grade := c.grade
  sq i := c.sq (f i)
  odd i := c.odd (f i)
  anti _ _ h := c.anti _ _ (hf.ne h)

theorem mono {k} (h : k ≤ r) (d : Divisor k m) : Divisor r m := by
  intro E _ _ _ G J c
  exact d (c.select (Fin.castLE h) (Fin.castLE_injective h))

theorem base1 : Divisor 1 2 := by
  intro E _ _ _ G J c
  rw [even_dim c 0];exact dvd_mul_right _ _
theorem base2 : Divisor 2 4 := by
  intro E _ _ _ G J c
  exact four_dim c 0 1 (by decide)
theorem base4 : Divisor 4 8 := by
  intro E _ _ _ G J c
  let U := J 0 + J 1 + J 2
  have e : U*U = 0 := by
    unfold U
    rw [sq_sum,sq_sum,c.sq,c.sq,c.sq,pair_sum,c.anti 0 1 (by decide),
      c.anti 0 2 (by decide),c.anti 1 2 (by decide),db,zero_add,db,db]
  have p : pair U (J 3) = 1 := by
    unfold U
    rw [pair_sum,pair_sum,c.anti 0 3 (by decide),c.anti 1 3 (by decide),
      c.anti 2 3 (by decide),db,zero_add]
  have g : pair U G = U := by rw [pair_sym]; unfold U;rw [pair_sum',pair_sum',c.odd,c.odd,c.odd]
  let f : Fin 2 → Fin 4 := Fin.castLE (by decide)
  have hr : ∀ i, pair U (J (f i)) = 0 := by
    intro i
    fin_cases i
    · change pair (J 0 + J 1 + J 2) (J 0) = 0
      rw [pair_sum,pair_sum,pair_self,zero_add,c.anti 1 0 (by decide),c.anti 2 0 (by decide),db]
    · change pair (J 0 + J 1 + J 2) (J 1) = 0
      rw [pair_sum,pair_sum,pair_self,add_zero,c.anti 0 1 (by decide),c.anti 2 1 (by decide),db]
  exact drop_one (c.select f (Fin.castLE_injective _)) e p (Or.inr g) hr base2

def lo (r : ℕ) (i : Fin 4) : Fin (r+8) := ⟨i,by omega⟩
def hi (r : ℕ) (i : Fin 4) : Fin (r+8) := ⟨i+4,by omega⟩
def tail (i : Fin r) : Fin (r+8) := ⟨i+8,by omega⟩

theorem periodic (d : Divisor r m) : Divisor (r+8) (2^4*m) := by
  intro E _ _ _ G J c
  let A := fun i => J (lo r i)
  let B := fun i => J (hi r i)
  let C := fun i => J (tail i)
  have cl : Clock G A := c.select _ (by intro i j e;simp [lo,Fin.ext_iff] at e;omega)
  have ch : Clock G B := c.select _ (by intro i j e;simp [hi,Fin.ext_iff] at e;omega)
  have ct : Clock G C := c.select _ (by intro i j e;simp [tail,Fin.ext_iff] at e;omega)
  have ab (i j) : pair (A i) (B j) = 1 := c.anti _ _ (by simp only [lo,hi,ne_eq,Fin.ext_iff];omega)
  have ba (i j) : pair (B i) (A j) = 1 := by rw [pair_sym,ab]
  have ac (i j) : pair (A i) (C j) = 1 := c.anti _ _ (by simp only [lo,tail,ne_eq,Fin.ext_iff];omega)
  have bc (i j) : pair (B i) (C j) = 1 := c.anti _ _ (by simp only [hi,tail,ne_eq,Fin.ext_iff];omega)
  let T := B 0 + B 1 + (B 2 + B 3)
  have ta (i) : pair T (A i) = 0 := by
    unfold T;rw [pair_sum,pair_sum,pair_sum,ba,ba,ba,ba,db]
  have tb (i) : pair T (B i) = 1 := by
    have e (a b) : pair (B a) (B b) = if a = b then 0 else 1 := by
      by_cases h : a = b
      · simp [h,pair_self]
      · simp [h,ch.anti _ _ h]
    unfold T
    fin_cases i <;> simp [pair_sum,e,db,Fin.ext_iff]
  have tc (i) : pair T (C i) = 0 := by
    unfold T;rw [pair_sum,pair_sum,pair_sum,bc,bc,bc,bc,db]
  have tg : pair G T = T := by
    unfold T; rw [pair_sum',pair_sum',pair_sum',ch.odd,ch.odd,ch.odd,ch.odd]
  have tt : T*T = 0 := by
    unfold T;rw [sq_sum,sq_sum,sq_sum,pair_sum,pair_sum',pair_sum',ch.sq,ch.sq,ch.sq,ch.sq,
      ch.anti 0 1 (by decide),ch.anti 2 3 (by decide),ch.anti 0 2 (by decide),
      ch.anti 0 3 (by decide),ch.anti 1 2 (by decide),ch.anti 1 3 (by decide)]
    simp only [db,zero_add]
  let U := fun i => T + (A i+B i)
  have pk : Packet G C U A := by
    constructor
    · intro i
      unfold U;rw [sq_sum,tt,sq_sum,cl.sq,ch.sq,ab,pair_sum',ta,tb]
      simp only [db,zero_add]
    · intro i
      unfold U;rw [pair_sum,ta,pair_sum,pair_self,ba,zero_add,zero_add]
    · intro i
      unfold U;rw [pair_sym,pair_sum',tg,pair_sum',cl.odd,ch.odd]
    · intro i j
      unfold U;rw [pair_sum,tc,pair_sum,ac,bc,db,db]
    · intro i j h
      unfold U
      rw [pair_sum,pair_sum',pair_self,pair_sum',ta,tb,pair_sum' (A i+B i),
        pair_sym _ T,pair_sum',ta,tb,pair_sum',pair_sum,pair_sum,
        cl.anti _ _ h,ch.anti _ _ h,ba,ab]
      simp only [db,zero_add,add_zero]
    · intro i j h
      unfold U;rw [pair_sum,ta,pair_sum,cl.anti _ _ h,ba,db,db]
  exact drop_many ct pk d

theorem divisor : ∀ r, Divisor r (2^phi r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < 8
    · interval_cases r
      · intro _; exact one_dvd _
      · exact base1
      · exact base2
      · exact mono (by decide) base2
      · exact base4
      · exact mono (by decide) base4
      · exact mono (by decide) base4
      · exact mono (by decide) base4
    · obtain ⟨s,rfl⟩ : ∃ s, r = s+8 := ⟨r-8,by omega⟩
      rw [phi_eight,pow_add]
      exact periodic (ih s (by omega))

def stable (A : Submodule K E) (V : End K E) :=
  ∀ x ∈ A, V x ∈ A

def keeps (A : Submodule K E) (G : End K E) (J : Fin r → End K E) :=
  stable A G ∧ ∀ i, stable A (J i)

theorem quotient (c : Clock G J) (A : Submodule K E) (h : keeps A G J) :
    Clock (A.mapQ A G h.1) (fun i => A.mapQ A (J i) (h.2 i)) := by
  constructor
  · apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective A x
    exact congrArg (Submodule.Quotient.mk (p:=A)) (LinearMap.congr_fun c.grade u)
  · intro i
    apply LinearMap.ext; intro x
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective A x
    have e := congrArg (Submodule.Quotient.mk (p:=A)) (LinearMap.congr_fun (c.odd i) u)
    rw [pair,LinearMap.add_apply,Submodule.Quotient.mk_add] at e
    exact e
  · intro i
    apply LinearMap.ext;intro x
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective A x
    exact congrArg (Submodule.Quotient.mk (p:=A)) (LinearMap.congr_fun (c.sq i) u)
  · intro i j h
    apply LinearMap.ext;intro x
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective A x
    have e := congrArg (Submodule.Quotient.mk (p:=A)) (LinearMap.congr_fun (c.anti i j h) u)
    rw [pair,LinearMap.add_apply,Submodule.Quotient.mk_add] at e
    exact e

theorem restrictClock (c : Clock G J) (A : Submodule K E) (h : keeps A G J) :
    Clock (G.restrict h.1) (fun i => (J i).restrict (h.2 i)) := by
  constructor
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun c.grade x.val)
  · exact fun i => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (c.odd i) x.val)
  · exact fun i => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (c.sq i) x.val)
  · exact fun i k e => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (c.anti i k e) x.val)

theorem difference (c : Clock G J) (A B : Submodule K E) [Module.Finite K B]
    (hle : A ≤ B) (ha : keeps A G J) (hb : keeps B G J) :
    (↑(2^phi r : ℕ) : ℤ) ∣ (finrank K B : ℤ) - finrank K A := by
  have h : keeps (A.submoduleOf B) (G.restrict hb.1) (fun i => (J i).restrict (hb.2 i)) :=
    ⟨fun x hx => ha.1 x.val hx,fun i x hx => ha.2 i x.val hx⟩
  have d := divisor r (quotient (restrictClock c B hb) (A.submoduleOf B) h)
  have e := (A.submoduleOf B).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at e
  rw [← e,Nat.cast_add,add_sub_cancel_right]
  exact_mod_cast d

end Binary

/- The second differential acts on 2^r copies. The bits index the
   exterior monomials, cut true means wedge and cut false contraction.
   Keep the polynomial degree and exterior parity separate. -/
namespace Exterior
open Module Hilbert Binary MvPolynomial
abbrev Bits (r : ℕ) := Fin r → Bool
abbrev Box (I : Type) (r : ℕ) := Vec (Bits r × I) r
abbrev Op (I : Type) (r : ℕ) := End K (Box I r)

variable {I : Type} {E : Type} [AddCommGroup E] [Module K E]
variable {ι : Type}

theorem pair_fsum (U : End K E) (V : ι → End K E) (s : Finset ι) :
    pair U (∑ i ∈ s, V i) = ∑ i ∈ s, pair U (V i) := by
  simp only [pair,Finset.sum_mul,Finset.mul_sum,sum_add_distrib]

theorem pair_lsum (U : ι → End K E) (s : Finset ι) (V : End K E) :
    pair (∑ i ∈ s, U i) V = ∑ i ∈ s, pair (U i) V := by
  simp only [pair,Finset.sum_mul,Finset.mul_sum,sum_add_distrib]

def cut (b : Bool) (i : Fin r) : Op I r where
  toFun v x := if x.1 i = b then v (Function.update x.1 i (!b),x.2) else 0
  map_add' v w := by funext x;split <;> simp_all
  map_smul' k v := by funext x;split <;> simp_all

theorem cut_val (b : Bool) (i : Fin r) (v : Box I r) (x : Bits r) (k : I) :
    cut b i v (x,k) = if x i = b then v (Function.update x i (!b),k) else 0 := rfl

theorem cut_other (b c : Bool) {i j : Fin r} (h : i ≠ j) :
    pair (cut b i : Op I r) (cut c j) = 0 := by
  have e : (cut b i : Op I r) * cut c j = cut c j * cut b i := by
    apply LinearMap.ext
    intro v;funext ⟨x,k⟩
    simp only [End.mul_apply,cut_val,Function.update_of_ne h,Function.update_of_ne h.symm,
      Function.update_comm h]
    split <;> split <;> rfl
  rw [pair,e,db]

theorem cut_square (b : Bool) (i : Fin r) : (cut b i : Op I r) * cut b i = 0 := by
  apply LinearMap.ext; intro v;funext ⟨x,k⟩
  cases b <;> simp [cut_val]

theorem cut_flip (i : Fin r) : pair (cut false i : Op I r) (cut true i) = 1 := by
  apply LinearMap.ext;intro v;funext ⟨x,k⟩
  cases e : x i
  · simp [pair,cut_val,e,show Function.update x i false = x from
      e ▸ Function.update_eq_self i x]
  · simp [pair,cut_val,e,show Function.update x i true = x from
      e ▸ Function.update_eq_self i x]

theorem same_cut (b : Bool) (i j : Fin r) :
    pair (cut b i : Op I r) (cut b j) = 0 := by
  by_cases h : i = j
  · subst j;exact pair_self _
  · exact cut_other _ _ h

theorem diff_cut (i j : Fin r) :
    pair (cut false i : Op I r) (cut true j) = if i=j then 1 else 0 := by
  by_cases h : i = j
  · subst j;rw [if_pos rfl,cut_flip]
  · rw [if_neg h,cut_other _ _ h]

def num (i : Fin r) : Op I r := cut true i * cut false i
def grade (r : ℕ) : Op I r := ∑ i, num i

theorem pair_num (b : Bool) (i j : Fin r) :
    pair (cut b i : Op I r) (num j) = if i=j then cut b i else 0 := by
  unfold num
  cases b
  · rw [pair_mul,same_cut,diff_cut]
    by_cases h : i=j <;> simp [h]
  · rw [pair_mul,same_cut,pair_sym (cut true i),diff_cut]
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h]

theorem grade_cut (b : Bool) (i : Fin r) :
    pair (grade r : Op I r) (cut b i) = cut b i := by
  rw [pair_sym,grade,pair_fsum];simp [pair_num]

theorem num_pair (i j : Fin r) : pair (num i : Op I r) (num j) = 0 := by
  by_cases h : i=j
  · subst j;exact pair_self _
  · change pair (cut true i * cut false i : Op I r) (num j) = 0
    rw [pair_sym,pair_mul,pair_sym (num j),pair_sym (num j),pair_num,pair_num,
      if_neg h,if_neg h,zero_mul,mul_zero,zero_add]

theorem num_square (i : Fin r) : (num i : Op I r) * num i = num i := by
  have e : (cut false i : Op I r) * cut true i = 1 + cut true i * cut false i :=
    flip (cut_flip i)
  unfold num
  rw [mul_assoc,← mul_assoc (cut false i),e,add_mul,one_mul,mul_assoc (cut true i),
     cut_square,mul_zero,add_zero]

theorem grade_sq : (grade r : Op I r) * grade r = grade r := by
  unfold grade
  rw [← pow_two,sym_sum _ (fun i j _ => num_pair i j)]
  exact sum_congr rfl fun i _ => by rw [pow_two,num_square]

def mix (i : Fin r) (s : Finset (Fin r)) : Op I r := cut false i + ∑ j ∈ s, cut true j

theorem grade_mix (i : Fin r) (s) :
    pair (grade r : Op I r) (mix i s) = mix i s := by
  unfold mix;rw [pair_sum',pair_fsum];simp only [grade_cut]

theorem mix_sq (i : Fin r) (s) (hi : i ∈ s) :
    (mix i s : Op I r) * mix i s = 1 := by
  unfold mix
  rw [sq_sum,cut_square,← pow_two,sym_sum _ (fun i j _ => same_cut _ _ _),
    pair_fsum]
  simp [pow_two,cut_square,diff_cut,hi]

theorem mix_pair (i j : Fin r) (s t) :
    pair (mix i s : Op I r) (mix j t) =
      (if i ∈ t then 1 else 0) + (if j ∈ s then 1 else 0) := by
  unfold mix
  rw [pair_sum,pair_sum',pair_sum',pair_sym (∑ k ∈ s, cut true k) (cut false j)]
  simp [pair_fsum,pair_lsum,same_cut,diff_cut]

theorem mix_cut (i j : Fin r) (s) :
    pair (mix i s : Op I r) (cut true j) = if i=j then 1 else 0 := by
  unfold mix
  simp [pair_sum,pair_lsum,diff_cut,same_cut]

def leftC (i : Fin r) : Op I r := mix i (Finset.Iic i)
def rightC (i : Fin r) : Op I r := mix i (Finset.Ici i)

theorem clock : Clock (grade r : Op I r) rightC := by
  refine ⟨grade_sq,fun i => grade_mix _ _,fun i => mix_sq _ _ (by simp),?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with e|e
  · simp [rightC,mix_pair,e.le,not_le.mpr e]
  · simp [rightC,mix_pair,e.le,not_le.mpr e]

theorem left_sq (i : Fin r) : (leftC i : Op I r) * leftC i = 1 :=
  mix_sq _ _ (by simp)

theorem left_pair (i j : Fin r) (h : i ≠ j) :
    pair (leftC i : Op I r) (leftC j) = 1 := by
  rcases lt_or_gt_of_ne h with e|e
  · simp [leftC,mix_pair,e.le,not_le.mpr e]
  · simp [leftC,mix_pair,e.le,not_le.mpr e]

theorem left_right (i j : Fin r) : pair (leftC i : Op I r) (rightC j) = 0 := by
  simp [leftC,rightC,mix_pair,db]

def aligned (A : Op I r) := ∀ (i : Fin r) v, A (xm i v) = xm i (A v)

theorem aligned_cut (b : Bool) (j : Fin r) : aligned (cut b j : Op I r) := by
  intro i v;funext ⟨x,k⟩
  simp only [cut_val,xm,LinearMap.smul_apply,LinearMap.id_apply,Pi.smul_apply]
  split
  · rfl
  · simp

theorem aligned_mix (j : Fin r) (s) : aligned (mix j s : Op I r) := by
  intro i v
  simp only [mix,LinearMap.add_apply,LinearMap.sum_apply,map_sum,map_add,
    show ∀ b j, cut b j (xm i v) = xm i (cut b j v) from fun b j => aligned_cut b j i v]

theorem aligned_grade : aligned (grade r : Op I r) := by
  intro i v
  simp only [grade,num,LinearMap.sum_apply,End.mul_apply,map_sum,
    show ∀ b j (u : Box I r), cut b j (xm i u) = xm i (cut b j u)
      from fun b j u => aligned_cut b j i u]

def boxD (r : ℕ) : Op I r := ∑ i, (xm i) * leftC i

theorem evalD (v : Box I r) : boxD r v = ∑ i, xm i (leftC i v) := by
  simp only [boxD,LinearMap.sum_apply,End.mul_apply]

theorem aligned_D : aligned (boxD r : Op I r) := by
  intro i v
  rw [evalD,evalD,map_sum]
  exact sum_congr rfl fun j _ => by rw [show leftC j (xm i v) = xm i (leftC j v)
    from aligned_mix _ _ _ _,xt]

theorem pair_D (U : Op I r) (h : aligned U) (v : Box I r) :
    (pair (boxD r) U) v = ∑ i, xm i (pair (leftC i) U v) := by
  unfold aligned at h
  simp only [pair,LinearMap.add_apply,End.mul_apply,evalD,map_sum,h,map_add,sum_add_distrib]

theorem homotopy (i : Fin r) (v : Box I r) :
    (boxD r) (cut true i v) + cut true i (boxD r v) = xm i v := by
  change (pair (boxD r) (cut true i)) v = _
  rw [pair_D _ (aligned_cut _ _)]
  rw [sum_eq_single i]
  · rw [leftC,mix_cut,if_pos rfl];rfl
  · intro b _ hb;rw [leftC,mix_cut,if_neg hb,LinearMap.zero_apply,map_zero]
  · simp

theorem closed_odd (j : Fin r) : pair (boxD r : Op I r) (rightC j) = 0 := by
  apply LinearMap.ext; intro v
  rw [pair_D _ (show aligned (rightC j : Op I r) from aligned_mix _ _)]
  simp [left_right]

theorem closed_grade : pair (boxD r : Op I r) (grade r) = boxD r := by
  apply LinearMap.ext;intro v
  rw [pair_D _ aligned_grade,evalD]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sym,show pair (grade r : Op I r) (leftC i) = leftC i from grade_mix _ _]

omit [Module K E] in
theorem collect (M : Fin r → Fin r → E) :
    (∑ i, ∑ j, M i j) = ∑ i, ∑ j, if j ≤ i then
        (if j = i then M i j else M i j + M j i) else 0 := by
  have he (i j) : M i j =
      (if j ≤ i then M i j else 0) + (if i < j then M i j else 0) := by
    rcases le_or_gt j i with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]
  conv_lhs =>
    arg 2;ext i; arg 2;ext j;rw [he]
  simp only [sum_add_distrib]
  conv_lhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.le,h.ne]
  · subst j;simp
  · simp [not_le.mpr h,not_lt.mpr h.le]

theorem square_D (v : Box I r) : boxD r (boxD r v) = stdQuad r • v := by
  have ae (i j) : leftC i (xm j (leftC j v)) = xm j (leftC i (leftC j v)) :=
    aligned_mix _ _ _ _
  rw [evalD,evalD]
  simp only [map_sum,ae,stdQuad,quad,Finset.sum_smul]
  rw [collect]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · split
    · next e =>
        subst j
        have he : leftC i (leftC i v) = v := LinearMap.congr_fun (left_sq i) v
        rw [he,mul_smul];rfl
    · next h =>
        have he : leftC i (leftC j v) + leftC j (leftC i v) = v :=
          LinearMap.congr_fun (left_pair _ _ (Ne.symm h)) v
        rw [xt j i,← map_add,← map_add,he,mul_smul];rfl
  · rw [zero_smul]

def slice (x : Bits r) : Box I r →ₗ[K] Vec I r where
  toFun v k := v (x,k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def copies (A : Seq I r) : Seq (Bits r × I) r :=
  fun n => ⨅ x : Bits r, (A n).comap (slice x)

variable {A B : Seq I r}

theorem mem_copies {v : Box I r} :
    v ∈ copies A n ↔ ∀ x : Bits r, slice x v ∈ A n := by
  simp only [copies,Submodule.mem_iInf,Submodule.mem_comap]

theorem good_copies (h : Good A) : Good (copies A) := by
  constructor
  · intro n v hv
    refine deg_mem.mpr ?_
    rintro ⟨x,i⟩
    exact deg_mem.mp (h.deg n (mem_copies.mp hv x)) i
  · intro n i v hv
    exact mem_copies.mpr fun x => h.step _ i _ (mem_copies.mp hv x)

theorem copies_le (h : A ≤ B) : copies A ≤ copies B :=
  fun n _ hv => mem_copies.mpr fun x => h n (mem_copies.mp hv x)

def splitCopies (A : Seq I r) (n : ℕ) :
    copies A n ≃ₗ[K] (Bits r → A n) where
  toFun v := fun x => ⟨slice x v.val,mem_copies.mp v.2 x⟩
  invFun w := ⟨fun p => (w p.1).val p.2,mem_copies.mpr fun x => (w x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem size_copies [Fintype I] (h : Good A) (n) :
    size (copies A) n = (2:ℤ)^r * size A n := by
  let hn := h.finite n
  unfold size
  rw [(splitCopies A n).finrank_eq,finrank_pi_fintype]
  simp [Bits]

theorem gap_copies [Fintype I] (a : Good A) (b : Good B) :
    gap (copies A) (copies B) = scale (2^r) (gap A B) := by
  funext n
  simp [gap,scale,size_copies a,size_copies b,mul_sub]

theorem cut_mem (b : Bool) (i : Fin r) {v} (hv : v ∈ copies A n) :
    cut b i v ∈ copies A n := by
  apply mem_copies.mpr
  intro x
  by_cases h : x i = b
  · have e : slice x (cut b i v) = slice (Function.update x i (!b)) v := by
      funext k;change cut b i v (x,k) = _;rw [cut_val,if_pos h];rfl
    rw [e]
    exact mem_copies.mp hv _
  · have e : slice x (cut b i v) = 0 := by
      funext k;change cut b i v (x,k) = _;rw [cut_val,if_neg h];rfl
    rw [e];exact zero_mem _

theorem mix_mem (i : Fin r) (s) {v} (hv : v ∈ copies A n) :
    mix i s v ∈ copies A n := by
  rw [mix,LinearMap.add_apply,LinearMap.sum_apply]
  exact add_mem (cut_mem _ _ hv) (Submodule.sum_mem _ fun j _ => cut_mem _ j hv)

theorem grade_mem {v} (hv : v ∈ copies A n) : grade r v ∈ copies A n := by
  rw [grade,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => cut_mem _ i (cut_mem _ i hv)

theorem step_D (a : Good A) (n) (v) (hv : v ∈ copies A n) :
    boxD r v ∈ copies A (n+1) := by
  rw [evalD]
  exact Submodule.sum_mem _ fun i _ => (good_copies a).step n i _ (mix_mem _ _ hv)

theorem double_complex (h : Flag A B) :
    Hilbert.Complex (copies A) (copies B) (boxD r) := by
  refine ⟨good_copies h.a,good_copies h.b,copies_le h.le,
    step_D h.a,step_D h.b,aligned_D,?_⟩
  intro n v hv
  rw [square_D]
  exact mem_copies.mpr fun x => h.kill _ _ (mem_copies.mp hv x)

abbrev Cy (A B : Seq I r) := pre (copies A) (copies B) (boxD r)
abbrev Bd (A B : Seq I r) := post (copies A) (copies B) (boxD r)

theorem acts_cycles {U : Op I r}
    (ha : ∀ n, stable (copies A n) U) (hb : ∀ n, stable (copies B n) U)
    (hu : pair (boxD r) U = 0 ∨ pair (boxD r) U = boxD r) :
    stable (Cy A B n) U := by
  intro v hv
  refine ⟨hb n _ hv.1,?_⟩
  change boxD r (U v) ∈ copies A (n+1)
  rcases hu with h|h
  · rw [eq_comm h]
    exact ha _ _ hv.2
  · have e : boxD r (U v) = boxD r v + U (boxD r v) := LinearMap.congr_fun (flip h) v
    rw [e]
    exact add_mem hv.2 (ha _ _ hv.2)

theorem acts_boundaries {U : Op I r}
    (ha : ∀ n, stable (copies A n) U) (hb : ∀ n, stable (copies B n) U)
    (hu : pair (boxD r) U = 0 ∨ pair (boxD r) U = boxD r) :
    stable (Bd A B n) U := by
  intro v hv
  cases n with
  | zero => exact ha 0 v hv
  | succ n =>
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    apply Submodule.mem_sup.mpr
    refine ⟨_,ha _ _ hx,U (boxD r y),?_,rfl⟩
    rcases hu with h|h
    · exact ⟨_,hb _ _ hy,eq_comm h y⟩
    · have e : boxD r (U y) + U (boxD r y) = boxD r y := LinearMap.congr_fun h y
      refine ⟨y+U y,add_mem hy (hb _ _ hy),?_⟩
      rw [map_add]; exact (flip ((add_comm _ _).trans e)).symm

theorem acts {U : Op I r}
    (ha : ∀ n, stable (copies A n) U) (hb : ∀ n, stable (copies B n) U)
    (hu : pair (boxD r) U = 0 ∨ pair (boxD r) U = boxD r) :
    stable (Bd A B n) U ∧ stable (Cy A B n) U :=
  ⟨acts_boundaries ha hb hu,acts_cycles ha hb hu⟩

theorem gap_dvd [Fintype I] (h : Flag A B) (n) :
    (↑(2^phi r : ℕ) : ℤ) ∣ gap (Bd A B) (Cy A B) n := by
  have hd := double_complex h
  have eg : stable (Bd A B n) (grade r) ∧ stable (Cy A B n) (grade r) :=
    acts (fun _ _ hv => grade_mem hv) (fun _ _ hv => grade_mem hv) (Or.inr closed_grade)
  have ej (j) : stable (Bd A B n) (rightC j) ∧ stable (Cy A B n) (rightC j) :=
    acts (fun _ _ hv => mix_mem _ _ hv) (fun _ _ hv => mix_mem _ _ hv) (Or.inl (closed_odd j))
  let _ := hd.cycles.finite n
  exact difference clock (Bd A B n) (Cy A B n) (hd.maps n)
    ⟨eg.1,fun j => (ej j).1⟩ ⟨eg.2,fun j => (ej j).2⟩

theorem gap_ends [Fintype I] (h : Flag A B) : Ends (gap (Bd A B) (Cy A B)) := by
  have hd := double_complex h
  have hk : ∀ n i v, v ∈ Cy A B n → xm i v ∈ Bd A B (n+1) := by
    intro n i v hv
    rw [← homotopy]
    exact add_mem ((le_sup_right : (copies B n).map (boxD r) ≤ Bd A B (n+1))
      ⟨_,cut_mem true i hv.1,rfl⟩)
      (post_in _ _ _ _ (cut_mem true i (show boxD r v ∈ copies A (n+1) from hv.2)))
  obtain ⟨N,hN⟩ := hd.boundaries.finite_gap hd.cycles hd.maps hk
  refine ⟨N,fun n hn => ?_⟩
  unfold gap;rw [Pi.sub_apply];unfold size Cy Bd
  rw [hN n hn,sub_self]

theorem signed_index [Fintype I] (h : Flag A B) :
    alt (gap (Bd A B) (Cy A B)) = index r (gap A B) := by
  have hh : index r (gap (Bd A B) (Cy A B)) = index r (gap (copies A) (copies B)) :=
    (double_complex h).preserve
  rw [index_ends (gap_ends h),gap_copies h.a h.b,index_scale _ (regular h.a h.b h.le),
    Nat.cast_pow,Nat.cast_ofNat] at hh
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^r ≠ 0) hh

theorem dimension [Fintype I] (h : Flag A B) :
    (↑(2^phi r : ℕ) : ℤ) ∣ index r (gap A B) := by
  rw [← signed_index h]
  exact alt_dvd (gap_ends h) (gap_dvd h)

end Exterior

theorem index_obstruction (h : linearDifferential D r) : 2^phi r ∣ D := by
  obtain ⟨A,B,hf,hi⟩ := Hilbert.first_flag h
  have hd := Exterior.dimension hf
  rw [hi] at hd
  exact_mod_cast hd

theorem matrix_divisibility {J : Fin r → Mat D R} (h : Family D r J) :
    2^phi r ∣ D := index_obstruction (linear_reduction J h)

theorem Integral.modEight (h : Integral D m n) : ModEight D m n := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x y => by rw [hC,sub_self];exact dvd_zero _⟩

theorem rectangular (D r : ℕ) :
    ModEight D (r+1) D ↔ 2^phi r ∣ D :=
  ⟨fun h => index_obstruction (support h),fun h => (sufficient h).modEight⟩

theorem exact_iff (D r : ℕ) : Integral D (r+1) D ↔ 2^phi r ∣ D :=
  ⟨fun h => (rectangular D r).mp h.modEight,sufficient⟩

theorem three_bits (D m : ℕ) : ModEight D m D ↔ Integral D m D := by
  cases m with
  | zero =>
    refine ⟨fun _ => ⟨0,fun x y => ?_⟩,Integral.modEight⟩
    simp [norm,mul]
  | succ r => exact (rectangular D r).trans (exact_iff D r).symm

def Modulus (d : ℤ) (D m n : ℕ) :=
  ∃ C : Fin n → Fin D → Fin m → ℤ, ∀ x y, d ∣ norm (mul C x y) - norm x * norm y

theorem all_multiples {d : ℤ} (h : 8 ∣ d) (D m : ℕ) :
    Modulus d D m D ↔ Integral D m D := by
  constructor
  · rintro ⟨C,hC⟩
    exact (three_bits D m).mp ⟨C,fun x y => h.trans (hC x y)⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x y => by rw [hC,sub_self];exact dvd_zero _⟩

/- Codimension one. Complete the first slice by a column of its
   complementary projector. The Gram determinant is a nonzero square
   modulo four. Each remaining column either vanishes modulo two or
   has a unit pivot; the trace decides which. -/
namespace Border
abbrev Col (D : ℕ) := Matrix (Fin D) Unit R
abbrev Frame (D : ℕ) := Matrix (Fin (D+1)) (Fin D) R
abbrev Extra (D : ℕ) := Fin D ⊕ Unit

def perm (D : ℕ) : Extra D ≃ Fin (D+1) := Fintype.equivOfCardEq (by simp [Extra])

theorem sq_det (Z : Matrix (Fin (D+1)) (Extra D) R) :
    ∃ z : R, (Zᵀ * Z).det = z * z := by
  let M := Z.submatrix (perm D) id
  refine ⟨M.det,?_⟩
  have e : Mᵀ * M = Zᵀ * Z := by
    unfold M
    rw [transpose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  rw [←e,det_mul,det_transpose]

theorem complete {A : Frame D} (ha : Aᵀ*A = 1) :
    ∃ e : Col (D+1), A*Aᵀ+e*eᵀ = 1 := by
  let P := (1 : Mat (D+1) R) - A * Aᵀ
  have pp : Pᵀ * P = P := by
    unfold P
    rw [transpose_sub,transpose_mul,transpose_transpose,transpose_one,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc A,
      ← Matrix.mul_assoc Aᵀ,ha,Matrix.one_mul,sub_self,sub_zero]
  have hp : Aᵀ * P = 0 := by
    unfold P;rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ha,Matrix.one_mul,sub_self]
  have ht : P.trace = 1 := by
    unfold P
    rw [trace_sub,trace_mul_comm,ha,trace_one,trace_one]
    simp
  obtain ⟨k,hk⟩ : ∃ k, P k k ≠ 0 := by
    by_contra! h
    simp [Matrix.trace,h] at ht
    exact (by decide : (0:R) ≠ 1) ht
  let e : Col (D+1) := P * single k () (1:R)
  have ae : Aᵀ * e = 0 := by unfold e; rw [← Matrix.mul_assoc,hp,Matrix.zero_mul]
  have ea : eᵀ * A = 0 := by
    simpa using congrArg (fun W => Wᵀ) ae
  have ee : (eᵀ * e) () () = P k k := by
    unfold e
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,pp,transpose_single,
      single_mul_apply_same,mul_single_apply_same,one_mul,mul_one]
  let Z := fromCols A e
  have g : Zᵀ * Z = fromBlocks 1 0 0 (eᵀ * e) := by
    unfold Z
    rw [transpose_fromCols,fromRows_mul_fromCols,ha,ae,ea]
  have hn : eᵀ * e = 1 := by
    obtain ⟨z,hz⟩ := sq_det Z
    rw [g,det_fromBlocks_zero₁₂,det_one,one_mul,det_unique] at hz
    have t : z * z ≠ 0 := by rw [← hz];exact ee.symm ▸ hk
    have o : z*z = 1 := (show ∀ x : R, x*x ≠ 0 → x*x = 1 by decide) z t
    ext i j;cases i;cases j;exact hz.trans o
  rw [hn,fromBlocks_one] at g
  have p := (Matrix.mul_eq_one_comm_of_equiv (perm D)).mp g
  unfold Z at p
  rw [transpose_fromCols,fromCols_mul_fromRows] at p
  exact ⟨e,p⟩

def Alt (T : Mat D R) : Prop := Tᵀ = -T ∧ ∀ i, T i i = 0

variable {T : Mat D R}

theorem cancel_pairs {E : Type} [AddCommGroup E] (M : Fin D → Fin D → E)
    (d : ∀ i, M i i = 0) (h : ∀ i j, M i j + M j i = 0) :
    ∑ i, ∑ j, M i j = 0 := by
  rw [Exterior.collect]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    split
    · split
      · next e => subst j; exact d i
      · exact h i j
    · rfl

theorem Alt.skew (h : Alt T) (i j) : T j i = -T i j :=
  congrFun (congrFun h.1 i) j

theorem Alt.norm (h : Alt T) (c : Col D) : cᵀ * T * c = 0 := by
  ext i j;cases i;cases j
  simp only [Matrix.mul_apply,transpose_apply,Matrix.zero_apply,Finset.sum_mul]
  apply cancel_pairs
  · intro a;rw [h.2,mul_zero,zero_mul]
  · intro a b;rw [h.skew a b];ring

theorem Alt.sandwich (h : Alt T) (V : Mat D R) : Alt (Vᵀ * T * V) := by
  constructor
  · rw [transpose_mul,transpose_mul,transpose_transpose,h.1,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_assoc]
  · intro i
    let c : Col D := V * single i () (1:R)
    have u := h.norm c
    have e : (cᵀ*T*c) () () = (Vᵀ*T*V) i i := by
      unfold c
      rw [transpose_mul,transpose_single,Matrix.mul_assoc,Matrix.mul_assoc,
        single_mul_apply_same,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
        mul_single_apply_same,mul_one]
    rw [←e,u];rfl

theorem Alt.trace (h : Alt T) : bit (Matrix.trace (T*T)) = 0 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum]
  apply cancel_pairs
  · intro i;rw [h.2,mul_zero,map_zero]
  · intro i j;rw [mul_comm (T i j),Binary.db]

theorem Alt.cube (h : Alt T) : Alt (T*T*T) := by
  have e := h.sandwich T
  rw [h.1,Matrix.neg_mul,Matrix.neg_mul] at e
  constructor
  · have t := e.1
    rw [transpose_neg,neg_neg] at t
    exact neg_injective (t.trans (neg_neg _).symm)
  · intro i;simpa using e.2 i

theorem Alt.sum {U : Mat D R} (h : Alt T) (g : Alt U) : Alt (T+U) :=
  ⟨by rw [transpose_add,h.1,g.1,neg_add],fun i => by simp [h.2,g.2]⟩

def pivot (c : Col D) : Prop := ∃ i, bit (c i ()) = 1

theorem no_pivot {c : Col D} (h : ¬ pivot c) (i) : bit (c i ()) = 0 :=
  (show ∀ x : K, x ≠ 1 → x=0 by decide) _ fun p => h ⟨i,p⟩

theorem even_mul {c d : Col D} (h : ¬ pivot c) (g : ¬ pivot d) :
    c * dᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_unique,transpose_apply,Matrix.zero_apply]
  exact (show ∀ a b : R, bit a = 0 → bit b = 0 → a*b=0 by decide)
    _ _ (no_pivot h i) (no_pivot g j)

theorem cancel_pivot {a b d : R} (ha : bit a = 1) (h : b*a=d*a) : b=d :=
  (show ∀ a b d : R, bit a = 1 → b*a=d*a → b=d by decide) a b d ha h

theorem Alt.column {c v : Col D} (h : Alt (v*cᵀ)) (hc : pivot c) : v = 0 := by
  obtain ⟨k,hk⟩ := hc
  have hh : v k () = 0 := by
    apply cancel_pivot hk
    simpa [Matrix.mul_apply] using h.2 k
  ext i j
  cases j
  apply cancel_pivot hk
  simpa [Matrix.mul_apply,hh] using h.skew k i

structure Sector (T : Mat D R) (c : Col D) : Prop where
  alt : Alt T
  sq : T*T = c*cᵀ - 1

variable {c d : Col D} {U : Mat D R}

theorem Sector.null (h : Sector T c) (p : pivot c) : T*c = 0 := by
  refine Alt.column ?_ p
  rw [Matrix.mul_assoc,eq_add_of_sub_eq' h.sq.symm,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc]
  exact h.alt.sum h.alt.cube

theorem Sector.unit (h : Sector T c) (p : pivot c) : cᵀ * c = 1 := by
  have e : c * (cᵀ*c) = c := by
    have g : T*T*c = 0 := by rw [Matrix.mul_assoc,h.null p,Matrix.mul_zero]
    rw [h.sq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at g
    exact sub_eq_zero.mp g
  obtain ⟨i,hi⟩ := p
  ext x y; cases x;cases y
  apply cancel_pivot hi
  rw [mul_comm]
  simpa [Matrix.mul_apply] using congrFun (congrFun e i) ()

theorem Sector.odd_iff (h : Sector T c) : pivot c ↔ D%2=1 := by
  have ht := h.alt.trace
  rw [h.sq,trace_sub,map_sub,sub_eq_zero,trace_one,Fintype.card_fin,map_natCast] at ht
  have he : bit (cᵀ * c).trace = (D:K) := by rw [trace_mul_comm];exact ht
  constructor
  · intro p
    rw [h.unit p,trace_one] at he
    have hD : (D:K) = 1 := by simpa using he.symm
    simpa [show (1:K).val=1 by decide] using congrArg ZMod.val hD
  · intro p
    by_contra np
    rw [even_mul np np,trace_zero,map_zero] at ht
    have j := congrArg ZMod.val ht.symm
    simp [ZMod.val_natCast,p] at j

theorem Sector.row_null (h : Sector T c) (p : pivot c) : cᵀ*T = 0 := by
  have g := congrArg Matrix.transpose (h.null p)
  rw [transpose_mul,h.alt.1,Matrix.mul_neg,transpose_zero,neg_eq_zero] at g
  exact g

def Cross (T U : Mat D R) (c d : Col D) := T*U+U*T = c*dᵀ+d*cᵀ

theorem cross_equations (t : Sector T c) (u : Sector U d) (p : pivot c)
    (h : Cross T U c d) :
    T*d+U*c = 0 ∧ cᵀ*d+dᵀ*c = 0 := by
  let w := T*d+U*c
  let m := cᵀ*d+dᵀ*c
  have g : T*w = c*m := by
    have he := congrArg (fun Z => Z*c) h
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc U,t.null p,Matrix.mul_zero,add_zero,
      Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc d,t.unit p,Matrix.mul_one] at he
    unfold w m
    rw [Matrix.mul_add,← Matrix.mul_assoc,t.sq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,he,Matrix.mul_add]
    abel
  have em : m = 0 := by
    have z := congrArg (fun y => cᵀ*y) g
    simp only [← Matrix.mul_assoc,t.unit p,t.row_null p,Matrix.one_mul,Matrix.zero_mul] at z
    exact z.symm
  refine ⟨?_,em⟩
  have ew : cᵀ*w = 0 := by
    unfold w;rw [Matrix.mul_add,← Matrix.mul_assoc,t.row_null p,Matrix.zero_mul,zero_add,
      ← Matrix.mul_assoc,u.alt.norm]
  have e : T*T*w = 0 := by rw [Matrix.mul_assoc,g,em,Matrix.mul_zero,Matrix.mul_zero]
  rw [t.sq,Matrix.sub_mul,Matrix.mul_assoc,ew,Matrix.mul_zero,Matrix.one_mul,
    zero_sub,neg_eq_zero] at e
  exact e

def border (T : Mat D R) (c : Col D) : Matrix (Extra D) (Extra D) R :=
  fromBlocks T (-c) cᵀ 0

theorem border_sq (t : Sector T c) (p : pivot c) : border T c * border T c = -1 := by
  rw [border,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_neg,Matrix.neg_mul,add_zero,
    t.sq,t.null p,t.row_null p,t.unit p,neg_zero]
  rw [show c * cᵀ - 1 + -(c * cᵀ) = -1 by abel]
  simpa only [fromBlocks_neg,neg_zero] using
    congrArg (fun M : Matrix (Extra D) (Extra D) R => -M) fromBlocks_one

theorem border_anti (t : Sector T c) (u : Sector U d) (p : pivot c)
    (h : Cross T U c d) :
    border T c * border U d + border U d * border T c = 0 := by
  obtain ⟨he,hm⟩ := cross_equations t u p h
  have hr : cᵀ*U + dᵀ*T = 0 := by
    have v := congrArg Matrix.transpose he
    rw [transpose_add,transpose_mul,transpose_mul,t.alt.1,u.alt.1,Matrix.mul_neg,
      Matrix.mul_neg,← neg_add,transpose_zero,neg_eq_zero] at v
    exact (add_comm _ _).trans v
  simp only [border,fromBlocks_multiply,fromBlocks_add,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    Matrix.neg_mul,Matrix.mul_neg,← neg_add,he,hr,hm,neg_zero]
  unfold Cross at h
  rw [add_add_add_comm,h,← neg_add,add_neg_cancel,fromBlocks_zero]

theorem dimensions {M : Fin r → Mat D R} {v : Fin r → Col D}
    (t : ∀ i, Sector (M i) (v i))
    (h : ∀ i j, i ≠ j → Cross (M i) (M j) (v i) (v j)) :
    2^phi r ∣ D + D%2 := by
  rcases Nat.mod_two_eq_zero_or_one D with he|ho
  · rw [he,add_zero]
    have np (i) : ¬ pivot (v i) := by rw [(t i).odd_iff,he];decide
    apply matrix_divisibility (J:=M)
    constructor
    · intro i;rw [(t i).sq,even_mul (np i) (np i),zero_sub]
    · intro i j hij
      rw [show M i*M j + M j*M i = _ from h _ _ hij,
        even_mul (np i) (np j),even_mul (np j) (np i),zero_add]
  · rw [ho]
    let e := Matrix.reindexAlgEquiv R R (perm D)
    have p (i) : pivot (v i) := (t i).odd_iff.mpr ho
    apply matrix_divisibility (J:=fun i => e (border (M i) (v i)))
    constructor
    · intro i
      rw [← map_mul,border_sq (t i) (p i),map_neg,map_one]
    · intro i j hij
      rw [← map_mul,← map_mul,← map_add,border_anti (t i) (t j) (p i) (h _ _ hij),map_zero]

theorem one_more (h : ModEight D (r+1) (D+1)) : 2^phi r ∣ D + D%2 := by
  obtain ⟨_,h⟩ := h
  obtain ⟨A,g,b⟩ := slice_gram h
  obtain ⟨e,he⟩ := complete (g 0)
  let M := fun i : Fin r => (A 0)ᵀ * A i.succ
  let v := fun i : Fin r => (A i.succ)ᵀ * e
  have a (i) : Alt (M i) := by
    obtain ⟨p,q⟩ := b 0 i.succ (Fin.succ_ne_zero _).symm
    refine ⟨?_,q⟩
    rw [show M i = _ from rfl,transpose_mul,transpose_transpose]
    exact eq_neg_of_add_eq_zero_right p
  have f (i j) : M i * M j = v i * (v j)ᵀ - (A i.succ)ᵀ * (A j.succ) := by
    have u : M i = -((A i.succ)ᵀ * A 0) :=
      eq_neg_of_add_eq_zero_left (b 0 i.succ (Fin.succ_ne_zero _).symm).1
    rw [u]
    unfold M v
    rw [transpose_mul,transpose_transpose,Matrix.neg_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (A 0),eq_sub_of_add_eq he,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,neg_sub,Matrix.mul_assoc,Matrix.mul_assoc]
  refine dimensions (M:=M) (v:=v) (fun i => ⟨a i,by rw [f,g]⟩) ?_
  intro i j ij
  unfold Cross;rw [f,f,sub_add_sub_comm,(b _ _ (Fin.succ_injective _ |>.ne ij)).1,sub_zero]

end Border

theorem Integral.extend (h : Integral D m n) : Integral D m (n+1) := by
  obtain ⟨C,g⟩ := h
  let B := Fin.cons (α:=fun _ : Fin (n+1) => Fin D → Fin m → ℤ) 0 C
  refine ⟨B,fun x y => ?_⟩
  rw [←g,norm,Fin.sum_univ_succ]
  simp [B,norm,mul]

theorem Integral.trim (h : Integral (D+1) m n) : Integral D m n := by
  obtain ⟨C,g⟩ := h
  refine ⟨fun k i => C k i.succ,fun x y => ?_⟩
  let x' := Fin.cons (α:=fun _ : Fin (D+1) => ℤ) 0 x
  have e : mul C x' y = mul (fun k (i : Fin D) => C k i.succ) x y := by
    funext k
    unfold mul; rw [Fin.sum_univ_succ];simp [x']
  have t : norm x' = norm x := by rw [norm,Fin.sum_univ_succ];simp [x',norm]
  rw [←e,g,t]

theorem extra (D r : ℕ) : ModEight D (r+1) (D+1) ↔ 2^phi r ∣ D+D%2 := by
  refine ⟨Border.one_more,fun h => Integral.modEight ?_⟩
  rcases Nat.mod_two_eq_zero_or_one D with e|e
  · rw [e,add_zero] at h
    exact (sufficient h).extend
  · rw [e] at h
    exact (sufficient h).trim

theorem extra_iff (D m : ℕ) : ModEight D m (D+1) ↔ Integral D m (D+1) := by
  refine ⟨?_,Integral.modEight⟩
  intro h
  cases m with
  | zero =>
    refine ⟨0,fun x y => ?_⟩;simp [norm,mul]
  | succ r =>
    have g := Border.one_more h
    rcases Nat.mod_two_eq_zero_or_one D with e|e
    · rw [e,add_zero] at g
      exact (sufficient g).extend
    · rw [e] at g
      exact (sufficient g).trim

theorem extra_multiples {d : ℤ} (h : 8 ∣ d) (D m : ℕ) :
    Modulus d D m (D+1) ↔ Integral D m (D+1) := by
  constructor
  · rintro ⟨C,hC⟩
    exact (extra_iff D m).mp ⟨C,fun x y => h.trans (hC x y)⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x y => by rw [hC,sub_self];exact dvd_zero _⟩

def rho (D : ℕ) := 8 * (D.factorization 2 / 4) + 2^(D.factorization 2 % 4)

theorem threshold (r k : ℕ) :
    phi r ≤ k ↔ r+1 ≤ 8 * (k/4) + 2^(k%4) := by
  have h : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  unfold phi
  rcases h with h|h|h|h <;> rw [h] <;> norm_num <;> split_ifs <;> omega

theorem hurwitz_radon (D m : ℕ) (h : 0 < D) :
    ModEight D m D ↔ m ≤ rho D := by
  cases m with
  | zero => simp only [Nat.zero_le,iff_true]
            exact Integral.modEight ⟨0,fun x y => by simp [norm,mul]⟩
  | succ r =>
    rw [rectangular,Nat.prime_two.pow_dvd_iff_le_factorization h.ne',threshold];rfl

theorem hurwitz_radon_extra (D m : ℕ) (h : 0 < D) :
    ModEight D m (D+1) ↔ m ≤ rho (2*((D+1)/2)) := by
  rw [show 2*((D+1)/2) = D + D%2 by omega]
  cases m with
  | zero => simp only [Nat.zero_le,iff_true]
            exact Integral.modEight ⟨0,fun x y => by simp [norm,mul]⟩
  | succ r =>
    rw [extra,Nat.prime_two.pow_dvd_iff_le_factorization (by omega),threshold];rfl

/-- Both output lengths: mod eight detects exact integral existence,
    and the explicit numerical limits are sharp. -/
theorem main (D m : ℕ) (h : 0 < D) :
    (ModEight D m D ↔ m ≤ rho D) ∧ (ModEight D m D ↔ Integral D m D) ∧
    (ModEight D m (D+1) ↔ m ≤ rho (2*((D+1)/2))) ∧
    (ModEight D m (D+1) ↔ Integral D m (D+1)) :=
  ⟨hurwitz_radon D m h,three_bits D m,hurwitz_radon_extra D m h,extra_iff D m⟩

end Rectangular
end
