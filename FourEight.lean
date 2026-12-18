import Mathlib

/-
  The exact four-residue composition problem
  MathWorkbench • felayerlatos • 18 December 2026
  AI-assisted research: Codex (gpt-6.3-astra, persistent).
  Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

  Public entry points in namespace Four:
  * Formula, exact_two, exact_square: explicit integral coefficient arrays.
  * Blocks, multi, Composite, exact_many, exact_one, exact_empty:
    arbitrarily many integral input blocks; only the first two widths
    must be ordered and maximal. The input entries are arbitrary integers.
  * width: exact least number of squares, including the 3-column exception.

  Proof path: quadratic refinement on binary words → codimension 0, 1, 2
  restrictions → constructions and lower bounds → integral coefficients
  → slicing and composition for any positive block sizes.
  The result concerns congruence modulo four, not real composition.
-/

/- === Basic === -/
/- Modulo four, the square of an integer only sees its parity. We use the
associated quadratic refinement of the dot product on binary words. -/
noncomputable section
namespace Four
open Matrix Finset

abbrev F := ZMod 2
abbrev R := ZMod 4
abbrev V (I : Type) := I → F
abbrev M (I J : Type) := Matrix I J F

def bit (x : F) : R := x.val
def dbl : F →+ R where
  toFun x := 2 * bit x
  map_zero' := by decide
  map_add' := by decide

theorem d_inj {x y : F} : dbl x = dbl y ↔ x = y := by revert x y; decide
@[simp] theorem d_one : dbl 1 = 2 := by decide
theorem f2 (x : F) : x * x = x := by revert x; decide
@[simp] theorem two (x : F) : x + x = 0 := by revert x; decide
theorem fcase (x : F) : x = 0 ∨ x = 1 := by revert x; decide

variable {I J : Type} [Fintype I] [Fintype J]

def w (I : Type) : V I := fun _ => 1
def q (x : V I) := ∑ i, bit (x i)
def p (x : V I) := x ⬝ᵥ w I
def e [DecidableEq I] (i : I) : V I := Pi.single i 1

omit [Fintype I] in
@[simp] theorem self_add (x : V I) : x + x = 0 := by ext; simp
@[simp] theorem p_add (x y : V I) : p (x+y) = p x + p y := add_dotProduct _ _ _
@[simp] theorem dot_w (x : V I) : x ⬝ᵥ w I = p x := rfl
@[simp] theorem w_dot (x : V I) : w I ⬝ᵥ x = p x := dotProduct_comm _ _
@[simp] theorem dot_self (x : V I) : x ⬝ᵥ x = p x := by simp [p,w,dotProduct,f2]
@[simp] theorem p_w (I : Type) [Fintype I] : p (w I) = (Fintype.card I : F) := by
  simp [p,w,dotProduct]
@[simp] theorem q_w (I : Type) [Fintype I] : q (w I) = (Fintype.card I : R) := by
  simp [q,w,show bit 1 = 1 by decide]
@[simp] theorem p_zero : p (0 : V I) = 0 := by simp [p]
@[simp] theorem q_zero : q (0 : V I) = 0 := by simp [q,show bit 0 = 0 by decide]

theorem q_add (x y : V I) : q (x+y) = q x + q y + dbl (x ⬝ᵥ y) := by
  have h : ∀ a b : F, bit (a+b) = bit a + bit b + dbl (a*b) := by decide
  simp only [q,Pi.add_apply,h,sum_add_distrib,dotProduct,map_sum]

theorem parity (x : V I) : 2 * q x = dbl (p x) := by
  simp only [p,q,w,dotProduct,mul_one,mul_sum,map_sum]
  rfl

theorem p_of_q {x : V I} {y : V J} (h : q x = q y) : p x = p y := by
  rw [← d_inj,← parity,← parity,h]

theorem q_smul (a : F) (x : V I) : q (a • x) = bit a * q x := by
  rcases fcase a with rfl|rfl <;> simp [show bit 0 = 0 by decide,show bit 1 = 1 by decide]

variable [DecidableEq I]
@[simp] theorem dot_e (x : V I) (i : I) : x ⬝ᵥ e i = x i := dotProduct_single_one _ _
@[simp] theorem e_dot (x : V I) (i : I) : e i ⬝ᵥ x = x i := by rw [dotProduct_comm,dot_e]
omit [Fintype I] in
@[simp] theorem e_same (i : I) : e i i = 1 := by simp [e]
omit [Fintype I] in
theorem e_other {i j : I} (h : i ≠ j) : e i j = 0 := by simp [e,h.symm]
@[simp] theorem q_e (i : I) : q (e i) = 1 := by
  rw [q,sum_eq_single i]
  · rw [e_same]; decide
  · intro j _ h; rw [e_other h.symm]; decide
  · simp

theorem vext {x y : V I} (h : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x=y := by
  funext i
  simpa using h (e i)

end Four
end

/- === Forms === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {A B : M J I} {S T : M I I}

def Isom (A : M J I) := ∀ x, q (A *ᵥ x) = q x
def Pair (A B : M J I) := ∀ x, A *ᵥ x ⬝ᵥ B *ᵥ x = 0
def Alt (S : M I I) := ∀ x, x ⬝ᵥ S *ᵥ x = 0
def Orth (A : M J I) := ∀ x y, A *ᵥ x ⬝ᵥ A *ᵥ y = x ⬝ᵥ y

theorem cancel {a b : F} (h : a + b = 0) : a = b := by
  rw [← add_zero a,← two b,← add_assoc,h,zero_add]

theorem adj (A : M J I) (x : V I) (y : V J) :
    x ⬝ᵥ Aᵀ *ᵥ y = A *ᵥ x ⬝ᵥ y := by
  rw [dotProduct_transpose_mulVec,dotProduct_comm]

theorem dual (A : M J I) (x : V I) (y : V J) :
    Aᵀ *ᵥ y ⬝ᵥ x = y ⬝ᵥ A *ᵥ x := by rw [dotProduct_comm, dotProduct_transpose_mulVec]

theorem Isom.orth (h : Isom A) : Orth A := by
  intro x y
  have hz := h (x+y)
  rw [mulVec_add,q_add,q_add,h,h] at hz
  exact d_inj.mp (add_left_cancel hz)

theorem Orth.par (h : Orth A) (x) : p (A *ᵥ x) = p x := by
  rw [← dot_self, h, dot_self]

theorem Pair.symm (h : Pair A B) : Pair B A := fun x => by rw [dotProduct_comm,h]

theorem Pair.alt (h : Pair A B) : Alt (Aᵀ * B) := by
  intro x; rw [← mulVec_mulVec,adj,h]

theorem Alt.flip (h : Alt S) (x y) : S *ᵥ x ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  have hx := h (x+y)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,zero_add,add_zero] at hx
  rw [dotProduct_comm]
  exact (cancel hx).symm

variable [DecidableEq I]
theorem Orth.left (h : Orth A) (x : V I) : Aᵀ *ᵥ (A *ᵥ x) = x :=
  vext fun y => by rw [dual,h]

theorem Orth.id (h : Orth A) : Aᵀ * A = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i; rw [← mulVec_mulVec,h.left,one_mulVec]

theorem Orth.size (h : Orth A) : Fintype.card I ≤ Fintype.card J := by
  calc
    _ = (1 : M I I).rank := Matrix.rank_one.symm
    _ = (Aᵀ * A).rank := by rw [h.id]
    _ ≤ Aᵀ.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _

theorem Orth.ones (h : Orth A) : Aᵀ *ᵥ w J = w I := by
  apply vext; intro y
  rw [dual,w_dot,w_dot,h.par]

theorem Alt.sym (h : Alt S) : Sᵀ = S := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact vext fun y => by rw [dual,h.flip,dotProduct_comm]

theorem toDot (f : V I →ₗ[F] F) : ∃ z, ∀ x, f x = z ⬝ᵥ x := by
  refine ⟨fun i => f (e i),fun x => ?_⟩
  have ht : ∑ i, x i • e i = x := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  calc
    f x = f (∑ i, x i • e i) := by rw [ht]
    _ = _ := by simp [dotProduct,mul_comm]

theorem range_w (S : M I I) (hs : Sᵀ = S)
    (hw : ∀ x, x ⬝ᵥ S *ᵥ x = p x) : ∃ z, S *ᵥ z = w I := by
  change w I ∈ LinearMap.range S.mulVecLin
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨z,hz⟩ := toDot f
  have he : S *ᵥ z = 0 := by
    apply vext
    intro y
    rw [← hs,dual,zero_dotProduct,← hz]
    exact hk (show S *ᵥ y ∈ LinearMap.range S.mulVecLin from ⟨y,rfl⟩)
  apply hf
  rw [hz,dot_w,← hw,he,dotProduct_zero]


def gap (A : M J I) : V J := w J + A *ᵥ w I

theorem Orth.null (h : Orth A) : Aᵀ *ᵥ gap A = 0 := by
  rw [gap,mulVec_add,h.ones,h.left,self_add]

theorem Orth.perp (h : Orth A) (x) : A *ᵥ x ⬝ᵥ gap A = 0 := by
  rw [← adj,h.null,dotProduct_zero]

theorem Isom.qgap (h : Isom A) : q (gap A) + (Fintype.card I : R) = (Fintype.card J : R) := by
  have ht := q_add (A *ᵥ w I) (gap A)
  rw [h.orth.perp,map_zero,add_zero,h,q_w,add_comm] at ht
  rw [add_comm,← ht,gap,add_assoc,self_add,add_zero,q_w]

theorem sym_pair (h : Pair A B) : Aᵀ * B = Bᵀ * A := by
  simpa only [transpose_mul,transpose_transpose] using h.alt.sym.symm

theorem gap_swap (ha : Orth A) (hb : Orth B) (h : Pair A B) :
    Aᵀ *ᵥ gap B = Bᵀ *ᵥ gap A := by
  rw [gap,gap,mulVec_add,mulVec_add,ha.ones,hb.ones,mulVec_mulVec,mulVec_mulVec,sym_pair h]

omit [DecidableEq I] in
theorem gap_dot (ha : Orth A) (hb : Orth B) (h : Pair A B) :
    gap A ⬝ᵥ gap B = (Fintype.card J : F) := by
  rw [gap,gap,add_dotProduct,dotProduct_add,dotProduct_add,h,w_dot,w_dot,dot_w,ha.par,hb.par,
      add_zero,add_assoc,two,add_zero,p_w]

omit [DecidableEq I] in
theorem sees_gap (hb : Orth B) (h : Pair A B) :
    B *ᵥ w I ⬝ᵥ gap A = (Fintype.card I : F) := by
  rw [gap,dotProduct_add,h.symm,add_zero,dot_w,hb.par,p_w]

variable [DecidableEq J]
theorem Orth.right (h : Orth A) (n : Fintype.card I = Fintype.card J)
    (y : V J) : A *ᵥ (Aᵀ *ᵥ y) = y := by
  rw [mulVec_mulVec,(Matrix.mul_eq_one_comm_of_card_eq I J F n).mp h.id, one_mulVec]

end Four
end

/- === Same === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {A B C : M J I} {S T : M I I}

theorem twice (hs : Alt S) (qi : Isom S) (x : V I) :
    q (x + S *ᵥ x) = 2 * q x := by
  rw [q_add,hs,map_zero,add_zero,qi,two_mul]

variable [DecidableEq I]

theorem div_four (hs : Alt S) (ht : Alt T) (hst : Pair S T)
    (qs : Isom S) (qt : Isom T) : (Fintype.card I : R) = 0 := by
  let P := (1+S)*(1+T)
  have sym : Pᵀ = P := by
    have eq := sym_pair hst
    rw [hs.sym,ht.sym] at eq
    simp only [P,transpose_mul,transpose_add,transpose_one,ht.sym,hs.sym]
    rw [add_mul,one_mul,mul_add,mul_one,← eq]
    rw [add_mul (1:M I I) S,one_mul,mul_add,mul_one]
    abel
  have diag (x) : x ⬝ᵥ P *ᵥ x = p x := by
    simp only [P,← mulVec_mulVec,add_mulVec,one_mulVec,mulVec_add,dotProduct_add,
      dot_self,hs x,ht x,← hs.flip,hst x,add_zero]
  obtain ⟨x,hx⟩ := range_w P sym diag
  rw [← q_w,← hx]
  simp only [P,← mulVec_mulVec,add_mulVec,one_mulVec,twice hs qs, twice ht qt]
  rw [← mul_assoc,show (2:R)*2=0 by decide,zero_mul]

variable [DecidableEq J]

theorem equal_size (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (h : Fintype.card I = Fintype.card J) : (Fintype.card I : R) = 0 := by
  have hlo (y : V J) : q (Aᵀ *ᵥ y) = q y := by
    rw [← ha (Aᵀ *ᵥ y),ha.orth.right h]
  apply div_four ab.alt ac.alt
  · intro x
    rw [← mulVec_mulVec,← mulVec_mulVec,dual,ha.orth.right h,bc]
  · intro x; rw [← mulVec_mulVec,hlo,hb]
  · intro x; rw [← mulVec_mulVec,hlo,hc]

theorem equal_even (ha : Isom A) (hb : Isom B) (ab : Pair A B)
    (h : Fintype.card I = Fintype.card J) : (Fintype.card I : F) = 0 := by
  have hz : gap A = 0 := by rw [gap,← ha.orth.ones,ha.orth.right h,self_add]
  rw [← sees_gap hb.orth ab,hz,dotProduct_zero]

end Four
end

/- === Expand === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] {A B : M J I}

def more (A : M J I) (u : V J) : M J (Option I) :=
  Matrix.of fun i j => Option.elim j (u i) (A i)
omit [Fintype J] in
theorem more_mul (A : M J I) (u : V J) (x : V (Option I)) :
    (more A u) *ᵥ x = (x none) • u + A *ᵥ (fun i => x (some i)) := by
  funext i
  simp [mulVec,dotProduct,more,Fintype.sum_option,mul_comm]

theorem more_proj (A : M J I) (u y : V J) :
    (more A u) *ᵥ ((more A u)ᵀ *ᵥ y) = (u ⬝ᵥ y) • u + A *ᵥ (Aᵀ *ᵥ y) := by
  rw [more_mul]
  rfl

theorem orth_more (ha : Orth A) {u : V J} (hp : p u = 1)
    (he : ∀ x, A *ᵥ x ⬝ᵥ u = 0) : Orth (more A u) := by
  intro x y
  have e (t) : u ⬝ᵥ A *ᵥ t = 0 := by rw [dotProduct_comm,he]
  rw [more_mul,more_mul]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    dot_self,hp,he,e,ha _ _,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
  conv_rhs => rw [dotProduct,Fintype.sum_option]
  rw [mul_comm (y none)]; rfl

variable [DecidableEq I]

theorem isom_more (ha : Isom A) (he : q (gap A) = 1) :
    Isom (more A (gap A)) := by
  intro x
  rw [more_mul,add_comm,q_add,dotProduct_smul,ha.orth.perp,smul_zero,map_zero,
      ha,q_smul,he]
  conv_rhs => rw [q,Fintype.sum_option]
  simp [q,add_comm]

theorem pair_more (ha : Orth A) (hb : Orth B) (ab : Pair A B)
    (even : (Fintype.card J : F) = 0) : Pair (more A (gap A)) (more B (gap B)) := by
  intro x
  have h (z : V I) : gap A ⬝ᵥ B *ᵥ z = A *ᵥ z ⬝ᵥ gap B := by
    rw [← dual B,← adj A,gap_swap ha hb ab,dotProduct_comm]
  rw [more_mul,more_mul]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,ab _,
    h,gap_dot ha hb ab,even,smul_zero,zero_add,add_zero,two]

variable [DecidableEq J]
theorem proj_one (ha : Orth A) {u : V J} (hp : p u = 1)
    (he : ∀ x, A *ᵥ x ⬝ᵥ u = 0) (n : Fintype.card J = Fintype.card I + 1) (y) :
    y = (u ⬝ᵥ y) • u + A *ᵥ (Aᵀ *ᵥ y) := by
  rw [← more_proj,(orth_more ha hp he).right (by simpa using n.symm)]

theorem proj_two (ha : Orth A) {u v : V J} (hu : p u = 1) (hv : p v = 1)
    (eu : ∀ x, A *ᵥ x ⬝ᵥ u = 0) (ev : ∀ x, A *ᵥ x ⬝ᵥ v = 0) (uv : u ⬝ᵥ v = 0)
    (n : Fintype.card J = Fintype.card I + 2) (y) :
    y = (v ⬝ᵥ y) • v + ((u ⬝ᵥ y) • u + A *ᵥ (Aᵀ *ᵥ y)) := by
  rw [← more_proj]
  apply proj_one (orth_more ha hu eu) hv
  · intro x; rw [more_mul,add_dotProduct,smul_dotProduct,uv,smul_zero,ev,zero_add]
  · simpa using n

end Four
end

/- === Small === -/
noncomputable section
namespace Four
open Matrix Finset

variable {I : Type} [Fintype I] {S : M I I} {x y : V I}

omit [Fintype I] in
theorem vcancel {x y : V I} (h : x+y=0) : x = y := by
  rw [← add_zero x,← self_add y,← add_assoc,h,zero_add]

def Loss (S : M I I) (x y : V I) := ∀ t : V I,
  S *ᵥ (S *ᵥ t) = t + (x ⬝ᵥ t) • x + (y ⬝ᵥ t) • y

theorem Loss.swap (h : Loss S x y) : Loss S y x := by
  intro t; rw [h,add_right_comm]

variable [DecidableEq I]

theorem Loss.ones (h : Loss S x y) (a : Alt S) :
    S *ᵥ w I = w I + x + y := by
  apply vext
  intro t
  rw [a.flip,w_dot,← dot_self,a.flip,h,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_comm t x,dotProduct_comm t y,
    smul_eq_mul,smul_eq_mul,f2,f2,dot_self,add_dotProduct,add_dotProduct,w_dot]

omit [DecidableEq I] in
theorem Loss.last (h : Loss S x y) (a : Alt S) (hx : S *ᵥ x = 0)
    (hy : S *ᵥ y = y) : y = 0 := by
  classical
  apply vext
  intro t
  have ht := a (S *ᵥ t)
  rw [h, dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    a.flip,a.flip,a.flip,a,hx,hy,dotProduct_zero,smul_zero,add_zero,zero_add,
    dotProduct_comm t y,smul_eq_mul,f2] at ht
  rw [ht,zero_dotProduct]

theorem Loss.single (h : Loss S (0:V I) y) (a : Alt S) (he : p y = 0) :
    y = 0 := by
  have v := h.ones a
  rw [add_zero] at v
  have t := h (w I)
  rw [v,mulVec_add,v,smul_zero,add_zero,dot_w,he,zero_smul,add_zero,add_assoc] at t
  exact h.last a (mulVec_zero S) (vcancel (show S *ᵥ y + y = 0 from by
    rw [add_comm]
    exact add_left_cancel (t.trans (add_zero _).symm)))

theorem Loss.reduce (h : Loss S x y) (a : Alt S) (ho : p x = 1) (he : p y = 0) :
    y = 0 ∧ S *ᵥ x = 0 := by
  have v := h.ones a
  have z := h (w I)
  rw [v, add_assoc, mulVec_add,v, dot_w,dot_w,ho,he,one_smul,zero_smul,
      add_zero] at z
  have step : S *ᵥ (x+y) = y := by
    have hh : (w I + x) + (y + S *ᵥ (x+y)) = (w I+x) + 0 := by
      rw [← add_assoc,z,add_zero]
    exact (vcancel (add_left_cancel hh)).symm
  have xy := a (x+y)
  rw [step,add_dotProduct,dot_self,he,add_zero] at xy
  have hy := h (x+y)
  rw [step,dotProduct_add,dot_self,ho,xy,add_zero,one_smul,dotProduct_add,
      dotProduct_comm y x,xy,dot_self,he,add_zero,zero_smul,add_zero,
      add_right_comm,self_add,zero_add] at hy
  rw [mulVec_add,hy] at step
  have hx : S *ᵥ x = 0 := add_right_cancel (step.trans (zero_add y).symm)
  exact ⟨h.last a hx hy,hx⟩

end Four
end

/- === Planes === -/
noncomputable section
namespace Four
open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] {A B C : M J I} {u v : V J}

structure Extra (A : M J I) (u : V J) : Prop where
  odd : p u = 1
  perp : ∀ x, A *ᵥ x ⬝ᵥ u = 0

variable [DecidableEq I] [DecidableEq J]

theorem extras (ha : Isom A) (hh : q (gap A) = 2) :
    ∃ u v, Extra A u ∧ Extra A v ∧ u ⬝ᵥ v = 0 ∧ gap A = u+v := by
  have ne : gap A ≠ 0 := by intro e; rw [e,q_zero] at hh; exact (by decide : (0:R) ≠ 2) hh
  have hz : p (gap A) = 0 := by rw [← d_inj,← parity,hh,map_zero]; decide
  obtain ⟨i,hi⟩ : ∃ i, gap A i ≠ 0 := not_forall.mp fun h => ne (funext h)
  let u := e i + A *ᵥ (Aᵀ *ᵥ e i)
  have ho : ∀ x, A *ᵥ x ⬝ᵥ u = 0 := fun x => by
    rw [← adj]; simp only [u,mulVec_add,ha.orth.left,self_add,dotProduct_zero]
  have hc : u ⬝ᵥ gap A = 1 := by
    unfold u; rw [add_dotProduct,e_dot,ha.orth.perp,add_zero]
    exact (fcase _).resolve_left hi
  have hp : p u = 1 := by
    rw [gap,dotProduct_add,dotProduct_comm u (A *ᵥ w I),ho,add_zero,dot_w] at hc
    exact hc
  refine ⟨u,u+gap A,⟨hp,ho⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [p_add,hz,hp,add_zero]
  · intro t; rw [dotProduct_add,ho,ha.orth.perp,zero_add]
  · rw [dotProduct_add,dot_self,hp,hc,two]
  · rw [← add_assoc,self_add,zero_add]

omit [DecidableEq J] in
theorem loss_of_decomp (hb : Orth B) (ab : Pair A B) (x y : V I)
    (h : ∀ t, B *ᵥ t = A *ᵥ ((Aᵀ*B) *ᵥ t) +
         (x ⬝ᵥ t) • u + (y ⬝ᵥ t) • v)
    (hx : Bᵀ *ᵥ u = x) (hy : Bᵀ *ᵥ v = y) :
    Loss (Aᵀ*B) x y := by
  intro t
  have e := congrArg (fun z => Bᵀ *ᵥ z) (h t)
  rw [hb.left,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,hx,hy,
      mulVec_mulVec,← sym_pair ab] at e
  have flip (j k l m : V I) (g : j = k + l + m) : k = j + l + m := by
    rw [g,add_right_comm (k + l),add_assoc k l l,self_add,add_zero,add_assoc,self_add,add_zero]
  exact flip _ _ _ _ e

theorem residual1 (ha : Orth A) (hb : Orth B) (ab : Pair A B)
    (hu : Extra A u) (n : Fintype.card J = Fintype.card I + 1) :
    Loss (Aᵀ*B) 0 (Bᵀ *ᵥ u) := by
  apply loss_of_decomp (u := 0) (v := u) hb ab _ _ _ (mulVec_zero _) rfl
  intro t
  rw [← mulVec_mulVec,smul_zero,add_zero,dual,add_comm]
  exact proj_one ha hu.odd hu.perp n _

theorem residual2 (ha : Orth A) (hb : Orth B) (ab : Pair A B)
    (hu : Extra A u) (hv : Extra A v) (uv : u ⬝ᵥ v = 0)
    (n : Fintype.card J = Fintype.card I + 2) :
    Loss (Aᵀ*B) (Bᵀ *ᵥ u) (Bᵀ *ᵥ v) := by
  apply loss_of_decomp (u := u) (v := v) hb ab _ _ _ rfl rfl
  intro t
  rw [← mulVec_mulVec,dual,dual,add_comm _ ((v ⬝ᵥ _) • v),add_comm (A *ᵥ _)]
  exact proj_two ha hu.odd hv.odd hu.perp hv.perp uv n _

omit [DecidableEq J] in
theorem cut_down (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (hb' : ∀ x, A *ᵥ (Aᵀ *ᵥ (B *ᵥ x)) = B *ᵥ x)
    (hc' : ∀ x, A *ᵥ (Aᵀ *ᵥ (C *ᵥ x)) = C *ᵥ x) :
    (Fintype.card I : R) = 0 := by
  apply div_four ab.alt ac.alt
  · intro x; rw [← mulVec_mulVec,← mulVec_mulVec,dual,hc',bc]
  · intro x; rw [← mulVec_mulVec,← ha,hb',hb]
  · intro x; rw [← mulVec_mulVec,← ha,hc',hc]

end Four
end

/- === One === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C : M J I}

omit [DecidableEq J] in
theorem unit_gap (ha : Isom A) (ne : Fintype.card J = Fintype.card I + 1) :
    q (gap A) = 1 := by
  have z := ha.qgap
  rw [ne,Nat.cast_add,Nat.cast_one,add_comm] at z
  exact add_left_cancel z

omit [DecidableEq I] [DecidableEq J] in
theorem gap_column (hb : Orth B) (ab : Pair A B) :
    p (Bᵀ *ᵥ gap A) = (Fintype.card I : F) := by
  rw [p,dual,dotProduct_comm,sees_gap hb ab]

theorem one_even_proj (ha : Isom A) (hb : Isom B) (ab : Pair A B)
    (n : Fintype.card J = Fintype.card I + 1) (e : (Fintype.card I : F)=0)
    (t : V I) : A *ᵥ (Aᵀ *ᵥ (B *ᵥ t)) = B *ᵥ t := by
  have hu : Extra A (gap A) := ⟨by rw [← d_inj,← parity, unit_gap ha n, mul_one,d_one],
     ha.orth.perp⟩
  have z := (residual1 ha.orth hb.orth ab hu n).single ab.alt
    ((gap_column hb.orth ab).trans e)
  have ht := proj_one ha.orth hu.odd hu.perp n (B *ᵥ t)
  rw [← dual,z,zero_dotProduct,zero_smul,zero_add] at ht
  exact ht.symm

theorem one_even (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (n : Fintype.card J = Fintype.card I + 1) (e : (Fintype.card I : F)=0) :
    (Fintype.card I : R) = 0 :=
  cut_down ha hb hc ab ac bc (one_even_proj ha hb ab n e) (one_even_proj ha hc ac n e)

theorem one_odd (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (n : Fintype.card J = Fintype.card I + 1) (e : (Fintype.card I : F)=1) :
    (Fintype.card J : R) = 0 := by
  have even : (Fintype.card J : F) = 0 := by rw [n,Nat.cast_add,Nat.cast_one,e,two]
  have h := equal_size (isom_more ha (unit_gap ha n)) (isom_more hb (unit_gap hb n))
    (isom_more hc (unit_gap hc n)) (pair_more ha.orth hb.orth ab even)
    (pair_more ha.orth hc.orth ac even) (pair_more hb.orth hc.orth bc even)
    (by simpa using n.symm)
  rw [n]
  simpa using h

end Four
end

/- === Gauss === -/
noncomputable section
namespace Four
open Matrix Finset

def chi (a : R) : ZMod 5 := (2:ZMod 5)^a.val
theorem chi_add (x y) : chi (x+y) = chi x * chi y := by revert x y; decide

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : M J I} {u v : V J}

theorem gauss (I : Type) [Fintype I] [DecidableEq I] :
    ∑ x : V I, chi (q x) = 3 ^ Fintype.card I := by
  have help (s : Finset I) (f : I → R) : chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [show chi 0 = 1 by decide]
    | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,chi_add,ih]
  have hh : ∑ b : F, chi (bit b) = 3 := by decide
  calc
    _ = ∑ x : V I, ∏ i : I, chi (bit (x i)) := sum_congr rfl fun _ _ => help _ _
    _ = ∏ _ : I, ∑ b : F, chi (bit b) := by rw [Fintype.prod_sum]
    _ = _ := by simp [hh]

theorem unit_pair (ha : Isom A) (hu : Extra A u) (hv : Extra A v)
    (uv : u ⬝ᵥ v = 0) (n : Fintype.card J = Fintype.card I + 2) :
    q u = 1 ∧ q v = 1 := by
  have vu := (dotProduct_comm v u).trans uv
  let D : (F × F × V I) ≃ V J := {
    toFun := fun z => z.1 • v + (z.2.1 • u + A *ᵥ z.2.2)
    invFun := fun t => (v ⬝ᵥ t,u ⬝ᵥ t,Aᵀ *ᵥ t)
    left_inv := by
      rintro ⟨a,b,x⟩
      have h₁ : Aᵀ *ᵥ v = 0 := vext fun t => by rw [dual,dotProduct_comm,hv.perp,zero_dotProduct]
      have h₂ : Aᵀ *ᵥ u = 0 := vext fun t => by rw [dual,dotProduct_comm,hu.perp,zero_dotProduct]
      simp only [dotProduct_add,dotProduct_smul,dot_self,hv.odd,hu.odd,uv,vu,
        mulVec_add,mulVec_smul,h₁,h₂,ha.orth.left,dotProduct_comm v (A *ᵥ x),
        dotProduct_comm u (A *ᵥ x),hu.perp,hv.perp,smul_eq_mul,mul_one,mul_zero,
        smul_zero,zero_add,add_zero]
    right_inv := fun y => (proj_two ha.orth hu.odd hv.odd hu.perp hv.perp uv n y).symm }
  let g (u : R) := ∑ t : F, chi (bit t * u)
  have hf (a b : F) (x : V I) :
      chi (q (D (a,b,x))) = chi (bit a * q v) * (chi (bit b * q u) * chi (q x)) := by
    change chi (q (a • v + (b • u + A *ᵥ x))) = _
    simp only [q_add,q_smul,ha x,dotProduct_add,dotProduct_smul,smul_dotProduct,
      dotProduct_comm v (A *ᵥ x),dotProduct_comm u (A *ᵥ x),hu.perp,hv.perp,vu,
      smul_zero,map_zero,add_zero,chi_add]
  have eq : (3:ZMod 5)^Fintype.card J = g (q v) * g (q u) * 3^Fintype.card I := by
    rw [← gauss J,← D.sum_comp,← gauss I]
    simp only [Fintype.sum_prod_type,hf,g,← mul_sum,← sum_mul,mul_assoc]
  rw [n,pow_add,mul_comm ((3:ZMod 5)^Fintype.card I)] at eq
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e := (mul_right_cancel₀ (show (3:ZMod 5)^Fintype.card I ≠ 0 from
    pow_ne_zero _ (by decide)) eq).symm
  have h : ∀ s t : R, g t * g s = 3^2 → 2*s=2 → 2*t=2 → s=1 ∧ t=1 := by
    unfold g
    decide
  exact h _ _ e (by rw [parity,hu.odd,d_one]) (by rw [parity,hv.odd,d_one])

end Four
end

/- === Codim === -/
noncomputable section
namespace Four
open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C : M J I} {u v : V J}

omit [DecidableEq J] in
theorem two_gap (ha : Isom A) (n : Fintype.card J = Fintype.card I + 2) :
    q (gap A) = 2 := by
  have z := ha.qgap
  rw [n,Nat.cast_add,Nat.cast_ofNat,add_comm] at z
  exact add_left_cancel z

omit [DecidableEq I] [DecidableEq J] in
theorem Extra.gap (hu : Extra A u) : gap A ⬝ᵥ u = 1 := by
  rw [Four.gap,add_dotProduct,hu.perp,w_dot,hu.odd,add_zero]

omit [DecidableEq J] in
theorem fit (ha : Isom A) (hu : Extra A u) (qu : q u = 1)
    (n : Fintype.card J = Fintype.card I + 2) :
    Isom (more A (gap A + u)) := by
  have h0 : q (gap A + u) = 1 := by
    rw [q_add,hu.gap,qu,two_gap ha n]; decide
  intro x
  rw [more_mul,add_comm,q_add,dotProduct_smul,dotProduct_add,ha.orth.perp,
    hu.perp,add_zero,smul_zero,map_zero,add_zero,ha,q_smul,h0,mul_one]
  conv_rhs => rw [q,Fintype.sum_option]
  simp only [q,add_comm]

omit [DecidableEq J] in
theorem fit_pair (ha : Orth A) (hb : Orth B) (ab : Pair A B)
    (hu : Extra A u) (hv : Extra B u) (odd : (Fintype.card J : F)=1) :
    Pair (more A (gap A+u)) (more B (gap B+u)) := by
  have h (z : V I) : (gap A+u) ⬝ᵥ B *ᵥ z = A *ᵥ z ⬝ᵥ (gap B+u) := by
    rw [add_dotProduct,dotProduct_comm u,hv.perp,add_zero,dotProduct_add,hu.perp,add_zero,
      ← dual B,← adj A,gap_swap ha hb ab,dotProduct_comm]
  have z : (gap A+u) ⬝ᵥ (gap B+u) = 0 := by
    rw [add_dotProduct,dotProduct_add,dotProduct_add,gap_dot ha hb ab,odd,hu.gap,
       dotProduct_comm u,hv.gap,dot_self,hu.odd,two]
  intro x
  rw [more_mul,more_mul]
  rw [add_dotProduct,dotProduct_add,dotProduct_add,ab,smul_dotProduct,dotProduct_smul,
       z,smul_zero,smul_zero,zero_add,smul_dotProduct,dotProduct_smul,h,add_zero,two]

theorem missing (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (n : Fintype.card J = Fintype.card I + 2) (odd : (Fintype.card I : F) = 1)
    (hu : Extra A u) (hv : Extra B u) (hw : Extra C u) (qu : q u = 1) :
    (Fintype.card I : R)+1 = 0 := by
  have odd' : (Fintype.card J : F) = 1 := by
    rw [n,Nat.cast_add,Nat.cast_ofNat,odd]; decide
  have eq := one_even (fit ha hu qu n) (fit hb hv qu n) (fit hc hw qu n)
    (fit_pair ha.orth hb.orth ab hu hv odd')
    (fit_pair ha.orth hc.orth ac hu hw odd')
    (fit_pair hb.orth hc.orth bc hv hw odd')
    (by simp [n]) (by simp [odd])
  simpa using eq

end Four
end



noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C : M J I} {u v : V J}

structure Position (A B : M J I) (u v : V J) : Prop where
  present : p (Bᵀ *ᵥ u) = 1
  absent : Bᵀ *ᵥ v = 0
  kill : (Aᵀ*B) *ᵥ (Bᵀ *ᵥ u) = 0

omit [DecidableEq I] [DecidableEq J] in
theorem Position.spare (d : Position A B u v) (hv : Extra A v) : Extra B v := by
  refine ⟨hv.odd, fun x => ?_⟩
  rw [← adj,d.absent,dotProduct_zero]

theorem position (ha : Isom A) (hb : Isom B) (ab : Pair A B)
    (hu : Extra A u) (hv : Extra A v) (uv : u ⬝ᵥ v = 0) (h : gap A = u+v)
    (n : Fintype.card J = Fintype.card I + 2) (odd : (Fintype.card I : F) = 1) :
    Position A B u v ∨ Position A B v u := by
  have l := residual2 ha.orth hb.orth ab hu hv uv n
  have g := gap_column hb.orth ab
  rw [h,mulVec_add,p_add,odd] at g
  rcases fcase (p (Bᵀ *ᵥ u)) with e|e
  · rw [e,zero_add] at g
    exact .inr ⟨g,(l.swap.reduce ab.alt g e).1,(l.swap.reduce ab.alt g e).2⟩
  · have z : p (Bᵀ *ᵥ v) = 0 := by
      rw [e] at g
      exact add_left_cancel (g.trans (add_zero _).symm)
    exact .inl ⟨e,(l.reduce ab.alt e z).1,(l.reduce ab.alt e z).2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem alt_kernel {S T : M I I} {y : V I} (as' : Alt S) (at' : Alt T)
    (st : Pair S T) (ly : Loss T y 0) (ky : T *ᵥ y = 0) :
    S *ᵥ y = 0 := by
  have he : T *ᵥ (S *ᵥ y) = 0 := by
    classical
    have eq := sym_pair st
    rw [as'.sym,at'.sym] at eq
    rw [mulVec_mulVec,← eq,← mulVec_mulVec,ky,mulVec_zero]
  have h := ly (S *ᵥ y)
  rw [he,mulVec_zero,as',zero_smul,smul_zero,add_zero,add_zero] at h
  exact h.symm

theorem Position.common (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (hu : Extra A u) (hv : Extra A v) (uv : u ⬝ᵥ v = 0)
    (n : Fintype.card J = Fintype.card I + 2)
    (d : Position A B u v) (f : Position A C v u) :
    Bᵀ *ᵥ u = Cᵀ *ᵥ v := by
  have lb := residual2 ha.orth hb.orth ab hu hv uv n
  have lc := (residual2 ha.orth hc.orth ac hu hv uv n).swap
  rw [d.absent] at lb
  rw [f.absent] at lc
  have h : Pair (Aᵀ * B) (Aᵀ * C) := by
    intro z
    rw [← mulVec_mulVec,← mulVec_mulVec,dual]
    have eq := proj_two ha.orth hu.odd hv.odd hu.perp hv.perp uv n (C *ᵥ z)
    rw [← dual,← dual C z u,f.absent,zero_dotProduct,zero_smul,zero_add] at eq
    have hh := bc z
    rw [eq,dotProduct_add,dotProduct_smul,(d.spare hv).perp,smul_zero,zero_add] at hh
    exact hh
  have hh := lb (Cᵀ *ᵥ v)
  rw [alt_kernel ab.alt ac.alt h lc f.kill,mulVec_zero,smul_zero,add_zero] at hh
  rcases fcase (Bᵀ *ᵥ u ⬝ᵥ Cᵀ *ᵥ v) with e|e
  · rw [e,zero_smul,add_zero] at hh
    have := f.present
    rw [← hh,p_zero] at this
    exact (zero_ne_one this).elim
  · rw [e,one_smul,add_comm] at hh
    exact vcancel hh.symm

end Four
end



noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C G : M J I} {u v : V J}

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem gap_plus (A B C : M J I) : gap (A+B+C) = gap A + gap B + gap C := by
  simp only [gap,add_mulVec]
  have hh : ∀ (u x y z : V J), u+(x+y+z) = (u+x+(u+y))+(u+z) := by
    intro u x y z
    calc
      _ = (u+u)+(u+(x+y+z)) := by rw [self_add,zero_add]
      _ = _ := by abel
  apply hh

omit [DecidableEq I] [DecidableEq J] in
theorem dot_gap (A : M J I) (u : V J) :
    u ⬝ᵥ gap A = p u + p (Aᵀ *ᵥ u) := by rw [gap,dotProduct_add,dot_w,← dual]; rfl

theorem no_gap (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (hu : Extra A u) (hv : Extra A v) (uv : u ⬝ᵥ v = 0) (h : gap A = u+v)
    (n : Fintype.card J = Fintype.card I + 2)
    (d : Position A B u v) (f : Position A C v u) :
    gap (A+B+C) = 0 := by
  have he := Position.common ha hb hc ab ac bc hu hv uv n d f
  have hh := proj_two ha.orth hu.odd hv.odd hu.perp hv.perp uv n (gap (A+B+C))
  have H : Aᵀ *ᵥ gap (A+B+C) = 0 := by
    rw [gap_plus,mulVec_add,mulVec_add,ha.orth.null,zero_add,
      gap_swap ha.orth hb.orth ab,gap_swap ha.orth hc.orth ac,h,
      mulVec_add,mulVec_add,d.absent,f.absent,zero_add,add_zero,he,self_add]
  have h1 : u ⬝ᵥ gap (A+B+C) = 0 := by
    rw [gap_plus,dotProduct_add,dotProduct_add,dotProduct_comm u (gap A),hu.gap,
       dot_gap,dot_gap,hu.odd,d.present,f.absent,p_zero]; decide
  have h2 : v ⬝ᵥ gap (A+B+C) = 0 := by
    rw [gap_plus,dotProduct_add,dotProduct_add,dotProduct_comm v (gap A),hv.gap,
       dot_gap,dot_gap,hv.odd,f.present,d.absent,p_zero]; decide
  rw [h1,h2,H,mulVec_zero,zero_smul,zero_smul,zero_add,zero_add] at hh
  exact hh

theorem two_forbidden (ha : Isom A) (hb : Isom B) (hc : Isom C)
    (ab : Pair A B) (ac : Pair A C) (bc : Pair B C)
    (n : Fintype.card J = Fintype.card I + 2)
    (odd : (Fintype.card I : F)=1) (bad : (Fintype.card I : R)+1 ≠ 0)
    (hg : Orth G) (ag : Pair (A+B+C) G) : False := by
  obtain ⟨u,v,hu,hv,uv,h⟩ := extras ha (two_gap ha n)
  obtain ⟨qu,qv⟩ := unit_pair ha hu hv uv n
  have hx : gap (A+B+C) ≠ 0 := by
    intro he
    have hh := sees_gap hg ag
    rw [he,dotProduct_zero,odd] at hh
    exact zero_ne_one hh
  rcases position ha hb ab hu hv uv h n odd with d|d <;>
    rcases position ha hc ac hu hv uv h n odd with f|f
  · exact bad (missing ha hb hc ab ac bc n odd hv (d.spare hv) (f.spare hv) qv)
  · exact hx (no_gap ha hb hc ab ac bc hu hv uv h n d f)
  · exact hx (no_gap ha hb hc ab ac bc hv hu ((dotProduct_comm _ _).trans uv)
      (h.trans (add_comm _ _)) n d f)
  · exact bad (missing ha hb hc ab ac bc n odd hu (d.spare hu) (f.spare hu) qu)

end Four
end

/- === Star === -/
noncomputable section
namespace Four
open Matrix Finset

set_option maxHeartbeats 1800000 in
private theorem scalar :
    ∀ a b d l m : F, ∀ s t : R, 2*s = dbl a → 2*t = dbl b →
    let k := d + a*b + a*m + b*l
    bit a*t + bit b*s + dbl (b*(a*d)) + bit (a*b)*1 +
      dbl ((a*b)*(a*m+b*l)) + bit k*0 +
      dbl (k*(a*b+b*a+(a*b)*1)) = s*t := by decide +kernel

variable {I : Type} [Fintype I] [DecidableEq I]

def product (i : I) (x y : V I) :=
  p x • y + p y • x + (p x*p y) • e i +
   (x ⬝ᵥ y + p x*p y + p x*y i + p y*x i) • w I

theorem product_q (i : I) (n : (Fintype.card I : R)=0) (x y : V I) :
    q (product i x y) = q x * q y := by
  unfold product
  simp only [q_add,q_smul,q_e,q_w,n]
  simp only [add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm y x,dot_e,dot_e,dot_w,dot_w,e_dot]
  exact scalar (p x) (p y) (x ⬝ᵥ y) (x i) (y i) (q x) (q y) (parity x) (parity y)

theorem product_comm (i : I) (x y : V I) : product i x y = product i y x := by
  unfold product
  rw [dotProduct_comm x y,mul_comm (p x),add_right_comm _ (p x*y i),add_comm (p x • y)]

theorem product_add (i : I) (x y z : V I) :
    product i (x+y) z = product i x z + product i y z := by
  unfold product
  simp only [p_add,Pi.add_apply,add_dotProduct,add_mul,mul_add,add_smul,smul_add]
  abel

end Four
end

/- === Map === -/
noncomputable section
namespace Four
open Matrix Finset

structure Binary (I J K : Type) [Fintype I] [Fintype J] [Fintype K] where
  f : V I → V J → V K
  left : ∀ x y z, f (x+y) z = f x z + f y z
  right : ∀ x y z, f x (y+z) = f x y + f x z
  norm : ∀ x y, q (f x y) = q x * q y

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] [Fintype J] in
theorem scale_additive (f : V I → V J) (h : ∀ x y, f (x+y) = f x + f y)
    (r : F) (x) : f (r • x) = r • f x := by
  have z := h 0 0
  rw [add_zero,self_add] at z
  rcases fcase r with rfl|rfl <;> simp [z]

variable [DecidableEq I]
omit [Fintype J] in
theorem rep (f : V I → V J) (h : ∀ x y, f (x+y) = f x + f y) (x : V I) :
    Matrix.of (fun j i => f (e i) j) *ᵥ x = f x := by
  have z := h 0 0
  rw [add_zero,self_add] at z
  let L : V I →+ V J := ⟨⟨f,z⟩,h⟩
  have ht : ∑ i, x i • e i = x := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  have hx := congrArg L ht
  rw [map_sum] at hx
  change (∑ i, f (x i • e i)) = f x at hx
  rw [← hx]
  funext j
  simp only [mulVec,of_apply,dotProduct, Finset.sum_apply,scale_additive f h,
    Pi.smul_apply, smul_eq_mul,mul_comm]

def Binary.slice (g : Binary I J K) (y : V J) : M K I :=
  Matrix.of fun j i => g.f (e i) y j

theorem Binary.slice_eval (g : Binary I J K) (y : V J) (x : V I) :
    g.slice y *ᵥ x = g.f x y :=
  rep (fun p => g.f p y) (fun _ _ => g.left _ _ _) x

theorem Binary.preserve (g : Binary I J K) {y : V J} (hy : q y = 1) :
    Isom (g.slice y) := fun x => by rw [slice_eval,g.norm,hy,mul_one]

theorem Binary.ort (g : Binary I J K) {y : V J} (hy : p y = 1) :
    Orth (g.slice y) := by
  intro x z
  have eq := g.norm (x+z) y
  rw [g.left,q_add,g.norm,g.norm,q_add,add_mul,add_mul (q x) (q z)] at eq
  have h : ∀ d : F, dbl d * q y = dbl d := by
    intro d
    rcases fcase d with rfl|rfl
    · simp
    · rw [d_one,parity,hy,d_one]
  rw [h] at eq
  rw [slice_eval,slice_eval]
  exact d_inj.mp (add_left_cancel eq)

theorem Binary.relate (g : Binary I J K) {y z : V J} (h : y ⬝ᵥ z = 0) :
    Pair (g.slice y) (g.slice z) := by
  intro x
  have eq := g.norm x (y+z)
  rw [g.right,q_add,g.norm,g.norm,q_add,h,map_zero,add_zero,mul_add] at eq
  rw [slice_eval,slice_eval]
  apply d_inj.mp
  rw [map_zero]
  exact add_left_cancel (eq.trans (add_zero _).symm)

variable [DecidableEq J]

theorem Binary.by_index (g : Binary I J K) (i : J) : Isom (g.slice (e i)) :=
  g.preserve (q_e _)

theorem Binary.by_pair (g : Binary I J K) {i j : J} (h : i ≠ j) :
    Pair (g.slice (e i)) (g.slice (e j)) :=
  g.relate (by rw [dot_e,e_other h])

end Four
end

/- === Lower === -/
noncomputable section
namespace Four
open Matrix Finset
variable {d m r : ℕ}

def evenUp (d : ℕ) := 2 * ((d+1) / 2)
def fourUp (d : ℕ) := 4 * ((d+3) / 4)

def width (d m : ℕ) (extra : Prop) [Decidable extra] :=
  if m ≤ 1 then d
  else if m = 2 then evenUp d
  else if m = 3 ∧ d % 4 = 1 ∧ ¬extra then d+2
  else fourUp d

abbrev Table (d m r : ℕ) := Binary (Fin d) (Fin m) (Fin r)

theorem Binary.at_least (g : Table d m r) (hm : 0 < m) : d ≤ r := by
  simpa using (g.by_index ⟨0,hm⟩).orth.size

theorem Binary.at_even (g : Table d m r) (hm : 2 ≤ m) : evenUp d ≤ r := by
  have h := g.at_least (by omega)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have a : i ≠ j := by simp [i,j]
  have e : d = r → 2 ∣ d := by
    intro he
    have b := equal_even (g.by_index i) (g.by_index j) (g.by_pair a) (by simp [he])
    rw [Fintype.card_fin] at b
    exact (CharP.cast_eq_zero_iff F 2 _).mp b
  unfold evenUp
  by_cases ne : d = r
  · have := e ne; omega
  · omega

def Spare (g : Table d m r) :=
  ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
    ∃ G : M (Fin r) (Fin d), Orth G ∧
      Pair (g.slice (e i)+g.slice (e j)+g.slice (e k)) G

theorem Binary.at_three (g : Table d m r) (hm : 3 ≤ m)
    {a : Prop} [Decidable a] (sp : m = 3 → a → Spare g) : width d m a ≤ r := by
  have h := g.at_least (by omega)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have x := g.by_index i
  have y := g.by_index j
  have z := g.by_index k
  have u : i ≠ j := by simp [i,j]
  have v : i ≠ k := by simp [i,k]
  have t : j ≠ k := by simp [j,k]
  have ab := g.by_pair u
  have ac := g.by_pair v
  have bc := g.by_pair t
  have h0 : r = d → 4 ∣ d := by
    intro he
    have b := equal_size x y z ab ac bc (by simp [he])
    rw [Fintype.card_fin] at b
    exact (CharP.cast_eq_zero_iff R 4 _).mp b
  have h1 : r = d+1 → 4 ∣ d ∨ 4 ∣ r := by
    intro he
    have ne : Fintype.card (Fin r) = Fintype.card (Fin d) + 1 := by simp [he]
    rcases fcase (Fintype.card (Fin d) : F) with e|e
    · left
      exact (CharP.cast_eq_zero_iff R 4 _).mp (by simpa using one_even x y z ab ac bc ne e)
    · right
      exact (CharP.cast_eq_zero_iff R 4 _).mp (by simpa using one_odd x y z ab ac bc ne e)
  have h2 : r = d+2 → d % 4 = 1 → m = 3 ∧ ¬a := by
    intro he hp
    have b : (Fintype.card (Fin d) : R) + 1 ≠ 0 := by
      rw [Fintype.card_fin, ← Nat.cast_succ,ne_eq,CharP.cast_eq_zero_iff R 4]
      omega
    have o : (Fintype.card (Fin d) : F) = 1 := by
      rw [Fintype.card_fin]
      rcases fcase (d : F) with c|c
      · have := (CharP.cast_eq_zero_iff F 2 _).mp c; omega
      · exact c
    have hh {G : M (Fin r) (Fin d)} := @two_forbidden _ _ _ _ _ _ _ _ _ G x y z ab ac bc (by simp [he]) o b
    by_cases h3 : m = 3
    · refine ⟨h3, fun ha => ?_⟩
      obtain ⟨G,hG,aG⟩ := sp h3 ha i j k u v t
      exact hh hG aG
    · let l : Fin m := ⟨3,by omega⟩
      have al := g.by_pair (show i ≠ l by simp [i,l])
      have bl := g.by_pair (show j ≠ l by simp [j,l])
      have cl := g.by_pair (show k ≠ l by simp [k,l])
      exfalso
      apply hh (g.by_index l).orth
      intro f
      rw [add_mulVec,add_mulVec,add_dotProduct,add_dotProduct,al,bl,cl,add_zero,zero_add]
  unfold width fourUp evenUp
  by_cases e0 : r = d
  · have := h0 e0; split_ifs <;> omega
  by_cases e1 : r = d+1
  · have := h1 e1; split_ifs <;> omega
  by_cases e2 : r = d+2 ∧ d % 4 = 1
  · obtain ⟨k1,k2⟩ := h2 e2.1 e2.2
    rw [if_neg (by omega),if_neg (by omega),if_pos ⟨k1,e2.2,k2⟩]; omega
  split_ifs <;> omega

theorem Binary.bound (g : Table d m r) (hm : 0 < m) :
    width d m False ≤ r := by
  by_cases h3 : 3 ≤ m
  · exact g.at_three h3 (by simp)
  by_cases h2 : m = 2
  · simpa [width,h2] using g.at_even h2.ge
  · rw [width, if_pos (by omega)]; exact g.at_least hm

end Four
end

/- === Pad === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def pad (ι : I ↪ J) (x : V I) : V J := Function.extend ι x 0

omit [Fintype I] [Fintype J] in
theorem pad_add (ι : I ↪ J) (x y : V I) :
    pad ι (x+y) = pad ι x + pad ι y := by
  funext j
  by_cases h : ∃ i, ι i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [pad,Pi.add_apply,ι.injective.extend_apply]
  · simp [pad,Function.extend_apply' _ _ j h]

theorem q_pad (ι : I ↪ J) (x : V I) : q (pad ι x) = q x := by
  unfold q
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
  · intro j hj
    rw [pad,Function.extend_apply' x (0 : V J) j hj,Pi.zero_apply]; decide
  · intro i; rw [pad,ι.injective.extend_apply]

theorem q_relabel (ι : I ≃ J) (x : V J) : q (fun i => x (ι i)) = q x :=
  Equiv.sum_comp ι (fun j => bit (x j))

theorem q_sum (x : V I) (y : V J) :
    q (Sum.elim x y) = q x + q y := by
  simp only [q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

def Binary.relabel (g : Binary I J K) {A B : Type} [Fintype A] [Fintype B]
    (f : I ≃ A) (h : B ≃ K) : Binary A J B where
  f x y i := g.f (fun j => x (f j)) y (h i)
  left x y z := by
    change (fun i => g.f ((fun j => x (f j)) + (fun j => y (f j))) z (h i)) = _
    rw [g.left]; rfl
  right _ _ _ := by simp only [g.right]; rfl
  norm x y := by rw [q_relabel h (g.f _ _),g.norm,q_relabel f]

def Binary.splice (g : Binary I J K) {A : Type} [Fintype A]
    (t : Binary L J A) : Binary (I ⊕ L) J (K ⊕ A) where
  f x y := Sum.elim (g.f (x ∘ Sum.inl) y) (t.f (x ∘ Sum.inr) y)
  left x y z := by
    have e : ∀ {T : Type} (i : T → I ⊕ L), (x+y) ∘ i = x ∘ i + y ∘ i := fun _ => rfl
    rw [e,e,g.left,t.left]
    funext b; cases b <;> rfl
  right x y z := by
    rw [g.right,t.right]
    funext b; cases b <;> rfl
  norm x y := by
    rw [q_sum,g.norm,t.norm,← add_mul,← q_sum]
    have h : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext b; cases b <;> rfl
    rw [h]

def Binary.unit (I : Type) [Fintype I] : Binary I (Fin 1) I where
  f x y := y 0 • x
  left _ _ _ := smul_add _ _ _
  right _ _ _ := add_smul _ _ _
  norm x y := by rw [q_smul, mul_comm]; simp [q]

def Binary.flip (g : Binary I J K) : Binary J I K where
  f x y := g.f y x
  left _ _ _ := g.right _ _ _
  right _ _ _ := g.left _ _ _
  norm _ _ := (g.norm _ _).trans (mul_comm _ _)

def big {d m r : ℕ} (hd : d ≤ r) (hm : m ≤ r)
    (hp : 0 < r) (hv : 4 ∣ r) : Binary (Fin d) (Fin m) (Fin r) where
  f x y := product ⟨0,hp⟩ (pad (Fin.castLEEmb hd) x) (pad (Fin.castLEEmb hm) y)
  left x y z := by rw [pad_add,product_add]
  right x y z := by
    rw [pad_add,product_comm,product_add,product_comm _ _ (pad (Fin.castLEEmb hd) x),
      product_comm _ _ (pad (Fin.castLEEmb hd) x)]
  norm x y := by
    have h : (Fintype.card (Fin r) : R) = 0 := by
      rw [Fintype.card_fin]; exact (CharP.cast_eq_zero_iff R 4 _).mpr hv
    rw [product_q _ h,q_pad,q_pad]

end Four
end

/- === Bridge === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev ZV (I : Type) := I → ℤ
def ss (x : ZV I) : ℤ := ∑ i, x i ^ 2
def red (x : ZV I) : V I := fun i => (x i : F)
def lift (x : V I) : ZV I := fun i => (x i).val

omit [Fintype I] in
@[simp] theorem red_lift (x : V I) : red (lift x) = x := by
  funext i; simp [red,lift]

omit [Fintype I] in
theorem red_sum (x y : ZV I) : red (x+y) = red x + red y := by
  funext i; simp [red]

theorem square (z : ℤ) : (z : R)^2 = bit (z : F) := by
  let H := ZMod.castHom (show 2 ∣ 4 by decide) F
  have h : ∀ a : R, a^2 = bit (H a) := by decide
  rw [h,map_intCast]

theorem ss_cast (x : ZV I) : (ss x : R) = q (red x) := by
  simp only [ss,Int.cast_sum,Int.cast_pow,square,q,red]

theorem test (a b : ℤ) : 4 ∣ a-b ↔ (a : R) = (b : R) := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num

def bil {S : Type} [CommRing S] (C : K → I → J → S) (x : I → S) (y : J → S) : K → S :=
  fun k => ∑ i, ∑ j, C k i j * x i * y j

omit [Fintype K] in
theorem bil_left {S : Type} [CommRing S] (C : K → I → J → S) (x y z) :
    bil C (x+y) z = bil C x z + bil C y z := by
  funext k
  simp [bil,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

omit [Fintype K] in
theorem bil_right {S : Type} [CommRing S] (C : K → I → J → S) (x y z) :
    bil C x (y+z) = bil C x y + bil C x z := by
  funext k
  simp [bil,Pi.add_apply,mul_add,sum_add_distrib]

def bars (C : K → I → J → ℤ) : K → I → J → F := fun k i j => (C k i j : F)

omit [Fintype K] in
theorem bil_red (C : K → I → J → ℤ) (x y) :
    red (bil C x y) = bil (bars C) (red x) (red y) := by
  funext k
  simp [red,bil,bars]

/-- An integral sum of squares with all coefficients explicit. -/
def Formula (d m r : ℕ) : Prop :=
  ∃ C : Fin r → Fin d → Fin m → ℤ, ∀ (x : ZV (Fin d)) (y : ZV (Fin m)),
    (4:ℤ) ∣ ss (bil C x y) - ss x * ss y

variable [DecidableEq I] [DecidableEq J]

def Binary.coeff (g : Binary I J K) : K → I → J → ℤ := fun k i j => (g.f (e i) (e j) k).val

theorem Binary.recover (g : Binary I J K) (x y) :
    bil (bars g.coeff) x y = g.f x y := by
  have a : ∀ i, Matrix.of (fun k j => g.f (e i) (e j) k) *ᵥ y = g.f (e i) y :=
    fun i => rep (g.f (e i)) (g.right _) _
  rw [← g.slice_eval]
  funext k
  simp only [slice, mulVec,dotProduct,of_apply,← a, bil,bars,coeff,
    Int.cast_natCast,ZMod.natCast_zmod_val,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Binary.lifted (g : Binary I J K) (x y) :
    red (bil g.coeff x y) = g.f (red x) (red y) := by
  rw [bil_red,g.recover]

theorem Binary.over_Z (g : Binary I J K) (x y) :
    (ss (bil g.coeff x y) : R) = (ss x : R) * (ss y : R) := by
  rw [ss_cast,ss_cast,ss_cast,g.lifted,g.norm]

theorem to_table {d m r : ℕ} : Formula d m r ↔
    Nonempty (Binary (Fin d) (Fin m) (Fin r)) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨⟨bil (bars C),bil_left _,bil_right _,?_⟩⟩
    intro x y
    have a := (test _ _).mp (h (lift x) (lift y))
    rwa [ss_cast,bil_red,Int.cast_mul,ss_cast,ss_cast,red_lift,red_lift] at a
  · rintro ⟨g⟩
    refine ⟨g.coeff,fun x y => (test _ _).mpr ?_⟩
    rw [g.over_Z,Int.cast_mul]

end Four
end

/- === Upper === -/
noncomputable section
namespace Four
open Matrix Finset
variable {d m r s t : ℕ}

def Binary.crop (g : Table r s t) (h : d ≤ r) (k : m ≤ s) : Table d m t where
  f x y := g.f (pad (Fin.castLEEmb h) x) (pad (Fin.castLEEmb k) y)
  left _ _ _ := by rw [pad_add,g.left]
  right _ _ _ := by rw [pad_add,g.right]
  norm _ _ := by rw [g.norm,q_pad,q_pad]

def Binary.join (g : Table d m r) (f : Table s m t) : Table (d+s) m (r+t) :=
  (g.splice f).relabel finSumFinEquiv finSumFinEquiv.symm

def pairMul : Table 2 2 2 where
  f x y := ![x 0*y 0+x 1*y 1, x 0*y 1+x 1*y 0]
  left x y z := by
    funext i; fin_cases i <;> simp [add_mul] <;> ring
  right x y z := by
    funext i; fin_cases i <;> simp [mul_add] <;> ring
  norm x y := by
    have h : ∀ a b c t : F, bit (a*c+b*t)+bit (a*t+b*c) =
        (bit a+bit b)*(bit c+bit t) := by decide
    simpa [q,Fin.sum_univ_two] using h (x 0) (x 1) (y 0) (y 1)

theorem all_pairs (k : ℕ) (h : 0 < k) : Nonempty (Table (2*k) 2 (2*k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with he|hp
    · subst k; exact ⟨pairMul⟩
    obtain ⟨g⟩ := ih hp
    rw [Nat.mul_succ]
    exact ⟨g.join pairMul⟩

theorem pairs (d : ℕ) (h : 0 < d) : Nonempty (Table d 2 (evenUp d)) := by
  obtain ⟨g⟩ := all_pairs ((d+1)/2) (by omega)
  exact ⟨g.crop (by omega) le_rfl⟩

theorem odd_three (hd : 3 ≤ d) (e : d % 4 = 1) :
    Nonempty (Table d 3 (d+2)) := by
  let a : Table (d-1) 3 (d-1) := big le_rfl (by omega) (by omega) (by omega)
  have h : Nonempty (Table (d-1+1) 3 (d-1+3)) :=
    ⟨a.join (Binary.unit (Fin 3)).flip⟩
  rwa [show d-1+1=d by omega,show d-1+3=d+2 by omega] at h

theorem exists_binary (hm : 0 < m) (h : m ≤ d) :
    Nonempty (Table d m (width d m False)) := by
  unfold width
  split
  · have : m = 1 := by omega
    subst m; exact ⟨Binary.unit _⟩
  split
  · subst m; exact pairs _ (by omega)
  split
  · rename_i he
    obtain ⟨rfl,e,_⟩ := he
    exact odd_three h e
  · unfold fourUp; exact ⟨big (by omega) (by omega) (by omega) (by omega)⟩

theorem exact_two (hm : 0 < m) (h : m ≤ d) : IsLeast {r | Formula d m r} (width d m False) := by
  refine ⟨to_table.mpr (exists_binary hm h),?_⟩
  intro r hr
  obtain ⟨g⟩ := to_table.mp hr
  exact g.bound hm

theorem exact_square (hd : 3 ≤ d) :
    IsLeast {r | Formula d d r} (4*((d+3)/4)) := by
  have e : width d d False = 4*((d+3)/4) := by
    unfold width fourUp; split_ifs <;> omega
  rw [← e]; exact exact_two (by omega) le_rfl

end Four
end

/- === Chain === -/
noncomputable section
namespace Four
open Matrix Finset
variable {I J : Type} {d m r : ℕ}

theorem same_red {x y : ZV I} (h : red x = red y) :
    ∃ z : ZV I, x = y+(z+z) := by
  have hz (i : I) : ∃ k : ℤ, x i - y i = k + k := by
    have hi : (x i : F) = (y i : F) := congrFun h i
    have hp : ((x i - y i : ℤ) : F) = 0 := by rw [Int.cast_sub,hi,sub_self]
    exact (ZMod.intCast_eq_zero_iff_even.mp hp)
  choose z hz using hz
  refine ⟨z,?_⟩
  funext i
  simp only [Pi.add_apply]
  have := hz i
  omega

theorem red_additive (f : ZV I → ZV J) (h : ∀ x y, f (x+y) = f x + f y)
    (x y : V I) :
    red (f (lift (x+y))) = red (f (lift x)) + red (f (lift y)) := by
  obtain ⟨z,hz⟩ := same_red (show red (lift (x+y)) = red (lift x + lift y)
    by rw [red_sum,red_lift,red_lift,red_lift])
  rw [hz,h,h,h,red_sum,red_sum,red_sum,self_add,add_zero]

/-- Ordered input blocks; the empty product has one possible argument. -/
abbrev Blocks : List ℕ → Type
  | [] => Unit
  | d :: ds => ZV (Fin d) × Blocks ds

def energy : (ds : List ℕ) → Blocks ds → ℤ
  | [], _ => 1
  | _d :: ds, (x,t) => ss x * energy ds t

/-- Separately additive is equivalent to separately Z-linear over Z. -/
def multi {T : Type} [Add T] : (ds : List ℕ) → (Blocks ds → T) → Prop
  | [], _ => True
  | d :: ds, f => (∀ (x y : ZV (Fin d)) (t : Blocks ds),
      f (x+y,t) = f (x,t) + f (y,t)) ∧
      ∀ x, multi ds (fun t => f (x,t))

def Composite (ds : List ℕ) (r : ℕ) :=
  ∃ f : Blocks ds → ZV (Fin r), multi ds f ∧ ∀ x, (4:ℤ) ∣ ss (f x) - energy ds x

def active (ds : List ℕ) := ∃ i ∈ ds, 2 ≤ i
instance (ds : List ℕ) : Decidable (active ds) := by unfold active; infer_instance

theorem pin (ds : List ℕ) (h : ∀ i ∈ ds, 0 < i) :
    ∃ t : Blocks ds, (energy ds t : R) = 1 ∧
      (active ds → ∃ u v : Blocks ds, (energy ds u : R) = 1 ∧
        (energy ds v : R) = 2 ∧
        ∀ (s : ℕ) (f : Blocks ds → ZV (Fin s)), multi ds f → f v = f t + f u) := by
  induction ds with
  | nil => exact ⟨(),by simp [energy],by simp [active]⟩
  | cons d ds ih =>
    obtain ⟨t,ht,hv⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    let a : Fin d := ⟨0,h _ List.mem_cons_self⟩
    let x := lift (e a)
    have ex : (ss x : R) = 1 := by rw [ss_cast,red_lift,q_e]
    refine ⟨(x,t),by rw [energy,Int.cast_mul,ex,ht,mul_one],?_⟩
    intro ac
    by_cases h2 : 2 ≤ d
    · let b : Fin d := ⟨1,by omega⟩
      let y := lift (e b)
      have n : a ≠ b := by simp [a,b]
      have ey : (ss y : R) = 1 := by rw [ss_cast,red_lift,q_e]
      have ez : (ss (x+y) : R) = 2 := by
        rw [ss_cast,red_sum,red_lift,red_lift,q_add,q_e,q_e,dot_e,e_other n]; decide
      refine ⟨(y,t),(x+y,t),by rw [energy,Int.cast_mul,ey,ht,mul_one],
        by rw [energy,Int.cast_mul,ez,ht,mul_one],?_⟩
      intro s f hf
      rw [multi] at hf
      exact hf.1 x y t
    · have tail : active ds := by
        obtain ⟨i,hi,ge⟩ := ac
        rcases List.mem_cons.mp hi with he|he
        · omega
        exact ⟨i,he,ge⟩
      obtain ⟨u,v,hu,hw,hf⟩ := hv tail
      refine ⟨(x,u),(x,v),by rw [energy,Int.cast_mul,ex,hu,mul_one],
        by rw [energy,Int.cast_mul,ex,hw,one_mul],?_⟩
      intro s f hg
      rw [multi] at hg
      exact hf s (fun t => f (x,t)) (hg.2 x)

variable {ds : List ℕ}

def fixTail (f : Blocks (d::m::ds) → ZV (Fin r)) (t : Blocks ds)
    (hf : multi (d::m::ds) f)
    (he : ∀ z, (ss (f z) : R) = (energy (d::m::ds) z : R))
    (ht : (energy ds t : R) = 1) : Table d m r where
  f x y := red (f (lift x,lift y,t))
  left x y z := by
    rw [multi] at hf
    exact red_additive (fun a => f (a,lift z,t)) (fun _ _ => hf.1 _ _ _) x y
  right x y z := by
    rw [multi] at hf
    have hh := hf.2 (lift x)
    rw [multi] at hh
    exact red_additive (fun a => f (lift x,a,t)) (fun _ _ => hh.1 _ _ _) y z
  norm x y := by
    rw [← ss_cast,he (lift x,lift y,t),energy,energy,Int.cast_mul,Int.cast_mul,ht,mul_one,
       ss_cast,ss_cast,red_lift,red_lift]

theorem two_tables (g h : Table d m r)
    (hh : ∀ x y, g.f x y ⬝ᵥ h.f x y = 0) : Spare g := by
  intro i j k u v t
  let a := e i + e j + e k
  have od : p a = 1 := by
    have pe (b : Fin m) : p (e b) = 1 := by rw [p,e_dot]; rfl
    unfold a
    rw [p_add,p_add,pe,pe,pe,two,zero_add]
  refine ⟨h.slice a,h.ort od,?_⟩
  intro x
  rw [add_mulVec,add_mulVec,g.slice_eval,g.slice_eval,g.slice_eval,h.slice_eval,
      ← g.right,← g.right]
  exact hh x a

end Four
end

/- === Tail === -/
noncomputable section
namespace Four
open Matrix Finset
variable {d m r : ℕ} {ds : List ℕ}

theorem lower_many (hm : 0 < m) (ht : ∀ i ∈ ds, 0 < i)
    (c : Composite (d::m::ds) r) : width d m (active ds) ≤ r := by
  obtain ⟨f,hf,h⟩ := c
  have he := fun z => (test _ _).mp (h z)
  obtain ⟨t,et,hv⟩ := pin ds ht
  let g := fixTail f t hf he et
  by_cases m3 : 3 ≤ m
  · apply g.at_three m3
    intro _ a
    obtain ⟨u,v,eu,ev,hv⟩ := hv a
    let k := fixTail f u hf he eu
    apply two_tables g k
    intro x y
    have lin : multi ds (fun w => f (lift x,lift y,w)) := by
      rw [multi] at hf
      have h2 := hf.2 (lift x)
      rw [multi] at h2
      exact h2.2 (lift y)
    have hs : red (f (lift x,lift y,v)) = g.f x y + k.f x y := by
      rw [hv r (fun w => f (lift x,lift y,w)) lin,red_sum]; rfl
    have hq := he (lift x,lift y,v)
    rw [ss_cast,hs,q_add,g.norm,k.norm,energy,energy,Int.cast_mul,Int.cast_mul,
      ev,ss_cast,ss_cast,red_lift,red_lift,← mul_assoc,mul_two] at hq
    exact d_inj.mp (by rw [map_zero]; exact add_left_cancel (hq.trans (add_zero _).symm))
  by_cases m2 : m = 2
  · simpa [width,m2] using g.at_even m2.ge
  · rw [width,if_pos (by omega)]; exact g.at_least hm

theorem drive (ds : List ℕ) (ops : ∀ i ∈ ds, Formula r i r) :
    ∃ H : ZV (Fin r) → Blocks ds → ZV (Fin r),
      (∀ x y t, H (x+y) t = H x t + H y t) ∧
      (∀ x, multi ds (H x)) ∧
      (∀ x t, (ss (H x t) : R) = (ss x : R) * (energy ds t : R)) := by
  induction ds with
  | nil => exact ⟨fun x _ => x,by intros; rfl,by simp [multi],by simp [energy]⟩
  | cons d ds ih =>
    obtain ⟨C,hC⟩ := ops d List.mem_cons_self
    obtain ⟨H,A,B,E⟩ := ih (fun i hi => ops i (List.mem_cons_of_mem _ hi))
    refine ⟨fun x z => H (bil C x z.1) z.2,?_,?_,?_⟩
    · intro x y t; dsimp only; rw [bil_left,A]
    · intro x
      rw [multi]
      exact ⟨fun a b t => by dsimp only; rw [bil_right,A],fun y => B (bil C x y)⟩
    · rintro x ⟨y,t⟩
      rw [E,(test _ _).mp (hC _ _),Int.cast_mul,energy,Int.cast_mul,mul_assoc]

theorem add_tail (b : Formula d m r) (ops : ∀ i ∈ ds, Formula r i r) :
    Composite (d::m::ds) r := by
  obtain ⟨C,hC⟩ := b
  obtain ⟨H,A,B,E⟩ := drive ds ops
  refine ⟨fun z => H (bil C z.1 z.2.1) z.2.2,?_,?_⟩
  · rw [multi]
    refine ⟨fun x y t => by rw [bil_left,A],?_⟩
    intro x
    rw [multi]
    exact ⟨fun a b t => by rw [bil_right,A], fun y => B (bil C x y)⟩
  · rintro ⟨x,y,t⟩
    apply (test _ _).mpr
    rw [E,(test _ _).mp (hC _ _),Int.cast_mul,energy,energy,Int.cast_mul,
      Int.cast_mul,mul_assoc]

end Four
end

/- === Many === -/
noncomputable section
namespace Four
open Matrix Finset
variable {d m r : ℕ} {ds : List ℕ}

theorem has_width (hm : 0 < m) (hd : m ≤ d) (ht : ∀ i ∈ ds, 0 < i ∧ i ≤ m) :
    Composite (d::m::ds) (width d m (active ds)) := by
  have u (n) : Formula n 1 n := to_table.mpr ⟨Binary.unit _⟩
  unfold width
  split
  · have : m = 1 := by omega
    subst m
    apply add_tail (u _)
    intro i hi
    have := ht i hi
    rw [show i = 1 by omega]; exact u _
  split
  · subst m
    apply add_tail (to_table.mpr (pairs d (by omega)))
    intro i hi
    have := ht i hi
    by_cases he : i = 1
    · rw [he]; exact u _
    rw [show i = 2 by omega]
    have h : evenUp (evenUp d) = evenUp d := by unfold evenUp; omega
    have hp := pairs (evenUp d) (by unfold evenUp; omega)
    rw [h] at hp
    exact to_table.mpr hp
  split
  · rename_i hs
    obtain ⟨rfl,e,a⟩ := hs
    apply add_tail (to_table.mpr (odd_three hd e))
    intro i hi
    have hx := ht i hi
    have hi1 : i = 1 := by
      by_contra hn
      exact a ⟨i,hi,by omega⟩
    rw [hi1]; exact u _
  · unfold fourUp
    apply add_tail (to_table.mpr ⟨big (by omega) (by omega) (by omega) (by omega)⟩)
    intro i hi
    have := ht i hi
    exact to_table.mpr ⟨big le_rfl (by omega) (by omega) (by omega)⟩

/-- The exact answer for an arbitrary number of blocks. Put the two largest
lengths first, in decreasing order; the tail need not be sorted. -/
theorem exact_many (hm : 0 < m) (hd : m ≤ d) (ht : ∀ i ∈ ds, 0 < i ∧ i ≤ m) :
    IsLeast {r | Composite (d::m::ds) r} (width d m (active ds)) :=
  ⟨has_width hm hd ht,fun _ h => lower_many hm (fun i hi => (ht i hi).1) h⟩

theorem exact_one (d : ℕ) : IsLeast {r | Composite [d] r} d := by
  constructor
  · refine ⟨fun z => z.1,?_,?_⟩
    · rw [multi]; exact ⟨by intros; rfl,by simp [multi]⟩
    · rintro ⟨x,t⟩; simp [energy]
  · intro r h
    obtain ⟨f,hf,he⟩ := h
    let g := fun x : V (Fin d) => red (f (lift x,()))
    have ha : ∀ x y, g (x+y) = g x + g y := by
      rw [multi] at hf
      exact red_additive (fun t => f (t,())) (fun _ _ => hf.1 _ _ _)
    have hi : Isom (Matrix.of (fun j i => g (e i) j)) := by
      intro x
      rw [rep g ha x]
      have hh := (test _ _).mp (he (lift x,()))
      rw [energy,energy,mul_one,ss_cast,ss_cast,red_lift] at hh
      exact hh
    simpa using hi.orth.size

theorem exact_empty : IsLeast {r | Composite [] r} 1 := by
  constructor
  · refine ⟨fun _ _ => 1,by simp [multi],?_⟩
    intro; simp [ss,energy]
  · intro r h
    obtain ⟨f,_,he⟩ := h
    by_contra hn
    have hr : r = 0 := by omega
    subst r
    have := (test _ _).mp (he ())
    simp [ss,energy] at this
    exact absurd this (by decide)

end Four
end

/-
  Part II. Three bits detect integral composition in equal width.
  Main results: Eight.mod_eight_iff, Eight.detects_integral, Eight.sharp.
  Equality of the input and output dimensions is essential. All inputs
  are arbitrary integer vectors; the coefficient arrays are existential.
  We do not say that every residue solution lifts. The proof polarizes
  modulo 8, obtains similarities over Z/4, and uses the two paths around
  the associativity pentagon on a deliberately chosen orthogonal frame.
-/

/- === Primitive === -/
noncomputable section
namespace Eight
open Four Matrix Finset
abbrev W (d : ℕ) := Fin d → R
variable {d k : ℕ}

theorem primitive (v : Fin d → Fin k → ℤ) (i : Fin d)
    (x : Fin d → ℤ) (hx : x i ≠ 0) (hr : ∑ j, x j • v j = 0) :
    ∃ y : Fin d → ℤ, ∑ j, y j • v j = 0 ∧ ∃ j, ¬Even (y j) := by
  by_cases h : ∃ j, ¬Even (x j)
  · exact ⟨x,hr,h⟩
  push Not at h
  choose y hy using (show ∀ j, ∃ z : ℤ, x j = z+z from h)
  have hn : y i ≠ 0 := by rw [hy] at hx; omega
  have hs : ∑ j, y j • v j = 0 := by
    simp only [hy,add_smul,Finset.sum_add_distrib] at hr
    funext j
    have hh := congrFun hr j
    rw [Pi.add_apply,Pi.zero_apply] at hh
    rw [Pi.zero_apply]
    omega
  exact primitive v i y hn hs
termination_by (x i).natAbs
decreasing_by rw [hy]; omega

theorem avoid (n : k < d) (rows : Fin k → W d) :
    ∃ x : W d, x+x ≠ 0 ∧ ∀ j, rows j ⬝ᵥ x = 0 := by
  let v : Fin d → Fin k → ℤ := fun i j => (rows j i).val
  have hl : ¬ LinearIndependent ℤ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi,Fintype.card_fin] at this
    omega
  obtain ⟨y,hy,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hl
  obtain ⟨z,hz,j,hj⟩ := primitive v i y hi hy
  refine ⟨fun i => z i,?_,?_⟩
  · intro he
    have hh : (z j : R)+(z j : R)=0 := congrFun he j
    rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    norm_num at hh
    apply hj
    exact ⟨z j / 2,by omega⟩
  · intro l
    have h := congrArg (fun t : ℤ => (t : R)) (congrFun hz l)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h
    simp only [zsmul_eq_mul,Int.cast_id,Int.cast_sum,Int.cast_mul,v,Int.cast_natCast,
        ZMod.natCast_zmod_val,Int.cast_zero] at h
    rw [dotProduct_comm]
    exact h

end Eight
end

/- === Isotope === -/
noncomputable section
namespace Eight
open Four Matrix Finset
variable {d : ℕ}

def u (i : Fin d) : W d := Pi.single i 1

@[simp] theorem dot_u (x : W d) (i : Fin d) : x ⬝ᵥ u i = x i := dotProduct_single_one _ _
@[simp] theorem u_dot (x : W d) (i : Fin d) : u i ⬝ᵥ x = x i := by rw [dotProduct_comm,dot_u]
@[simp] theorem u_eq (i : Fin d) : u i i = 1 := by simp [u]
theorem u_ne {i j : Fin d} (h : i ≠ j) : u i j = 0 := by simp [u,h.symm]

structure Scaled (d : ℕ) where
  f : W d → W d → W d
  la : ∀ x y z, f (x+y) z = f x z + f y z
  ra : ∀ x y z, f x (y+z) = f x y + f x z
  ls : ∀ x y z, f x y ⬝ᵥ f x z = (x ⬝ᵥ x) * (y ⬝ᵥ z)
  rs : ∀ x y z, f y x ⬝ᵥ f z x = (x ⬝ᵥ x) * (y ⬝ᵥ z)

structure Unital (i : Fin d) extends Scaled d where
  oneL : ∀ y, f (u i) y = y
  oneR : ∀ y, f y (u i) = y

def isoe (f : W d → W d) (a : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) : W d ≃+ W d := by
  have inj : Function.Injective f := by
    intro x y hxy
    funext j
    rw [← dot_u x j,← dot_u y j,← h,← h y,hxy]
  exact { Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj) with map_add' := a }

theorem isotope (g : Scaled d) (i : Fin d) : Nonempty (Unital i) := by
  let A := fun x => g.f x (u i)
  let B := g.f (u i)
  have ha : ∀ x y, A x ⬝ᵥ A y = x ⬝ᵥ y := by
    intro x y; simp [A,g.rs]
  have hb : ∀ x y, B x ⬝ᵥ B y = x ⬝ᵥ y := by
    intro x y; simp [B,g.ls]
  let E := isoe A (fun x y => g.la x y _) ha
  let F' := isoe B (g.ra _) hb
  have ea : ∀ x y, E x ⬝ᵥ E y = x ⬝ᵥ y := ha
  have eb : ∀ x y, F' x ⬝ᵥ F' y = x ⬝ᵥ y := hb
  have sa (x y) : E.symm x ⬝ᵥ E.symm y = x ⬝ᵥ y := by rw [← ea]; simp
  have sb (x y) : F'.symm x ⬝ᵥ F'.symm y = x ⬝ᵥ y := by rw [← eb]; simp
  refine ⟨{ f := fun x y => E.symm (g.f x (F'.symm (E y)))
            la := ?_, ra := ?_, ls := ?_, rs := ?_, oneL := ?_, oneR := ?_ }⟩
  · intro x y z; rw [g.la,map_add]
  · intro x y z; rw [map_add,map_add,g.ra,map_add]
  · intro x y z; rw [sa,g.ls,sb,ea]
  · intro x y z; rw [sa,g.rs,sb,ea]
  · intro y
    change E.symm (F' (F'.symm (E y))) = y
    simp
  · intro y
    have h : E (u i) = F' (u i) := rfl
    rw [h,AddEquiv.symm_apply_apply]
    exact E.symm_apply_apply y

def Exact (d : ℕ) :=
  ∃ C : Fin d → Fin d → Fin d → ℤ, ∀ (x y : ZV (Fin d)),
    (8:ℤ) ∣ ss (bil C x y) - ss x * ss y

def project (x : ZV (Fin d)) : W d := fun i => x i

theorem surj (x : W d) : ∃ a, project a = x :=
  ⟨fun i => (x i).val,by funext i; simp [project]⟩

theorem ss_add (x y : ZV (Fin d)) : ss (x+y) = ss x + ss y + 2 * (x ⬝ᵥ y) := by
  simp only [ss,Pi.add_apply,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _; ring

theorem scale (A : ZV (Fin d) → ZV (Fin d)) (c : ℤ) (h : ∀ x y, A (x+y)=A x+A y)
    (t : ∀ x, 8 ∣ ss (A x)-c*ss x) (x y : ZV (Fin d)) :
    project (A x) ⬝ᵥ project (A y) = (c : R) * (project x ⬝ᵥ project y) := by
  have d8 := dvd_sub (dvd_sub (t (x+y)) (t x)) (t y)
  rw [h,ss_add,ss_add] at d8
  have e : 4 ∣ A x ⬝ᵥ A y - c*(x ⬝ᵥ y) := by
    have hh : 8 ∣ 2 * (A x ⬝ᵥ A y - c * (x ⬝ᵥ y)) := by
      convert! d8 using 1
      ring
    omega
  simpa [dotProduct,project] using (test _ _).mp e

theorem norm_project (x : ZV (Fin d)) : (ss x : R) = project x ⬝ᵥ project x := by
  simp [ss,dotProduct,project,pow_two]

theorem algebra (h : Exact d) (i : Fin d) : Nonempty (Unital i) := by
  obtain ⟨C,hC⟩ := h
  let D : Fin d → Fin d → Fin d → R := fun j a b => (C j a b : R)
  have comm (x y) : bil D (project x) (project y) = project (bil C x y) := by
    funext j; simp [bil,project,D]
  apply isotope ⟨bil D,bil_left _,bil_right _,?_,?_⟩ i
  · intro x y z
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    rw [comm,comm,← norm_project]
    exact scale (bil C x) (ss x) (bil_right _ _) (hC _) y z
  · intro x y z
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    rw [comm,comm,← norm_project]
    exact scale (fun t => bil C t x) (ss x) (fun _ _ => bil_left _ _ _ _)
      (fun a => by rw [mul_comm]; exact hC _ _) y z

end Eight
end

/- === Skew === -/
noncomputable section
namespace Eight
open Four Matrix Finset
variable {d : ℕ} {i : Fin d} {x y z : W d}

def Pure (i : Fin d) (x : W d) := x ⬝ᵥ u i = 0

namespace Unital
variable (g : Unital i)

theorem lzero (z) : g.f 0 z = 0 := by
  have h := g.la 0 0 z
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem rzero (z) : g.f z 0 = 0 := by
  have h := g.ra z 0 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem lneg (x y) : g.f (-x) y = -g.f x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← g.la,neg_add_cancel,g.lzero]

theorem rneg (x y) : g.f x (-y) = -g.f x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← g.ra,neg_add_cancel,g.rzero]

theorem left_inj (h : x ⬝ᵥ x = 1) : Function.Injective (g.f x) := by
  intro a b he
  funext j
  have t := g.ls x a (u j)
  rw [he,g.ls,h,one_mul,one_mul,dot_u,dot_u] at t
  exact t.symm

theorem skew (h : Pure i x) (y z) : g.f x y ⬝ᵥ z = -(y ⬝ᵥ g.f x z) := by
  apply eq_neg_of_add_eq_zero_left
  have a := g.ls (x+u i) y z
  rw [g.la,g.la,g.oneL,g.oneL,add_dotProduct,dotProduct_add,dotProduct_add,g.ls,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (u i) x,
    show x ⬝ᵥ u i = 0 from h,u_dot,u_eq] at a
  linear_combination a

theorem anti (hx : Pure i x) (hy : Pure i y) (h : x ⬝ᵥ y = 0) (t) :
    g.f x (g.f y t) = -g.f y (g.f x t) := by
  funext j
  apply eq_neg_of_add_eq_zero_left
  have a := g.ls (x+y) (u j) t
  rw [g.la,g.la,add_dotProduct,dotProduct_add,dotProduct_add,g.ls,g.ls,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x,h,
    g.skew hx (u j) (g.f y t),g.skew hy (u j) (g.f x t),u_dot,u_dot,u_dot] at a
  linear_combination -a

theorem anticomm (hx : Pure i x) (hy : Pure i y) (h : x ⬝ᵥ y = 0) :
    g.f x y = -g.f y x := by simpa only [g.oneR] using g.anti hx hy h (u i)

theorem pure_mul (hx : Pure i x) (h : x ⬝ᵥ y = 0) : Pure i (g.f x y) := by
  rw [Pure,g.skew hx,g.oneR,dotProduct_comm,h,neg_zero]

theorem perp_first (hy : Pure i y) (x) : g.f x y ⬝ᵥ x = 0 := by
  calc
    _ = g.f x y ⬝ᵥ g.f x (u i) := by rw [g.oneR]
    _ = 0 := by rw [g.ls,show y ⬝ᵥ u i = 0 from hy,mul_zero]

theorem perp_last (hx : Pure i x) (y) : g.f x y ⬝ᵥ y = 0 := by
  calc
    _ = g.f x y ⬝ᵥ g.f (u i) y := by rw [g.oneL]
    _ = 0 := by rw [g.rs,show x ⬝ᵥ u i = 0 from hx,mul_zero]

theorem twist (hx : Pure i x) (hy : Pure i y) (hz : Pure i z)
    (h : x ⬝ᵥ y = 0) (k : x ⬝ᵥ z = 0) (l : y ⬝ᵥ z = 0)
    (m : g.f x y ⬝ᵥ z = 0) :
    g.f (g.f x y) z = - g.f x (g.f y z) := by
  rw [g.anticomm (g.pure_mul hx h) hz m,g.anti hz hx ((dotProduct_comm _ _).trans k),
    neg_neg,g.anticomm hz hy ((dotProduct_comm _ _).trans l),g.rneg]

end Unital
end Eight
end

/- === Step === -/
noncomputable section
namespace Eight
open Four Matrix Finset
variable {d : ℕ} {i : Fin d}

theorem ev_zero {x y : W d} (a : x+x = 0) (b : y+y = 0) : x ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have h : ∀ s t : R, s+s=0 → t+t=0 → s*t=0 := by decide
  exact h _ _ (congrFun a j) (congrFun b j)

namespace Unital
variable (g : Unital i) {a b c : W d}

def step (a x : W d) := x + g.f a x

theorem step_dot (p : Pure i a) (h : a ⬝ᵥ a = 1) (x y : W d) :
    g.step a x ⬝ᵥ g.step a y = x ⬝ᵥ y + x ⬝ᵥ y := by
  unfold step
  rw [add_dotProduct,dotProduct_add,dotProduct_add,g.ls,h,one_mul,g.skew p]
  abel

theorem find_pair {j k l m : Fin d} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (im : i ≠ m) (jk : j ≠ k) (jl : j ≠ l) (jm : j ≠ m) (kl : k ≠ l)
    (km : k ≠ m) (lm : l ≠ m) :
    ∃ b t : Fin d, i ≠ b ∧ j ≠ b ∧ i ≠ t ∧ j ≠ t ∧ b ≠ t ∧
      g.f (u j) (u b) t * g.f (u j) (u b) t = 0 := by
  by_contra! hn
  have pj : Pure i (u j) := by rw [Pure,dot_u,u_ne ij.symm]
  let X := fun b => g.step (u j) (u b)
  have col (b : Fin d) (ib : i ≠ b) (jb : j ≠ b) (t : Fin d) :
      X b t + X b t = (if t = i ∨ t = j then 0 else 2) := by
    have pb : Pure i (u b) := by rw [Pure,dot_u,u_ne ib.symm]
    have h := g.pure_mul pj (show u j ⬝ᵥ u b = 0 by rw [dot_u,u_ne jb])
    rw [Pure,dot_u] at h
    have f := g.perp_first pb (u j)
    have s := g.perp_last pj (u b)
    rw [dot_u] at f s
    simp only [X,step,Pi.add_apply]
    by_cases hi : i = t
    · subst t; rw [u_ne ib.symm,h,if_pos (Or.inl rfl),add_zero,zero_add]
    by_cases hj : j = t
    · subst t; rw [u_ne jb.symm,f,if_pos (Or.inr rfl),add_zero,zero_add]
    rw [if_neg (not_or.mpr ⟨Ne.symm hi,Ne.symm hj⟩)]
    by_cases hb : b = t
    · subst t; rw [u_eq,s]; decide
    rw [u_ne hb,zero_add]
    exact (show ∀ x : R, x*x ≠ 0 → x+x=2 by decide) _ (hn b t ib jb hi hj hb)
  have kill (b : Fin d) (ib : i ≠ b) (jb : j ≠ b) : X k + X b + (X k + X b) = 0 := by
    funext t
    simp only [Pi.add_apply,Pi.zero_apply]
    rw [add_add_add_comm,col k ik jk,col b ib jb]
    split <;> decide
  have hx := ev_zero (kill l il jl) (kill m im jm)
  have sew (b) : X k + X b = g.step (u j) (u k + u b) := by
    simp only [X,step,g.ra]; abel
  rw [sew,sew,g.step_dot pj (by rw [dot_u,u_eq]),
    add_dotProduct,dotProduct_add,dotProduct_add,dot_u,dot_u,dot_u,dot_u,
    u_eq,u_ne km,u_ne kl.symm,u_ne lm] at hx
  exact absurd hx (by decide)

end Unital
end Eight
end

/- === Pentagon === -/
noncomputable section
namespace Eight.Unital
open Four Matrix Finset
variable {d : ℕ} {i : Fin d} (g : Unital i) {a b c z : W d}

theorem pentagon (pa : Pure i a) (pb : Pure i b) (pc : Pure i c) (pz : Pure i z)
    (ab : a ⬝ᵥ b = 0) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0)
    (abc : g.f a b ⬝ᵥ c = 0)
    (az : a ⬝ᵥ z = 0) (bz : b ⬝ᵥ z = 0) (cz : c ⬝ᵥ z = 0)
    (abz : g.f a b ⬝ᵥ z = 0) (acz : g.f a c ⬝ᵥ z = 0)
    (bcz : g.f b c ⬝ᵥ z = 0) (abcz : g.f (g.f a b) c ⬝ᵥ z = 0) :
    g.f a (g.f b (g.f c z)) = -g.f a (g.f b (g.f c z)) := by
  have transfer {x} (px : Pure i x) (xc : x ⬝ᵥ c = 0)
      (h : g.f x c ⬝ᵥ z = 0) : x ⬝ᵥ g.f c z = 0 := by
    rw [g.anticomm px pc xc,neg_dotProduct,g.skew pc,neg_neg] at h
    exact h
  have p := g.pure_mul pa ab
  have u := g.twist pa pb pc ab ac bc abc
  have az' : a ⬝ᵥ g.f b c = 0 := by
    have t := abc
    rw [g.anticomm pa pb ab,neg_dotProduct,g.skew pb,neg_neg] at t
    exact t
  have z' : g.f a (g.f b c) ⬝ᵥ z = 0 := by
    rw [u,neg_dotProduct,neg_eq_zero] at abcz; exact abcz
  have e1 : g.f (g.f (g.f a b) c) z = g.f a (g.f b (g.f c z)) := by
    rw [g.twist p pc pz abc abz cz abcz,
      g.twist pa pb (g.pure_mul pc cz) ab (transfer pa ac acz)
        (transfer pb bc bcz) (transfer p abc abcz),neg_neg]
  have e2 : g.f (g.f (g.f a b) c) z = - g.f a (g.f b (g.f c z)) := by
    rw [u,g.lneg,g.twist pa (g.pure_mul pb bc) pz az' az bcz z',neg_neg,
        g.twist pb pc pz bc bz cz bcz,g.rneg]
  exact e1.symm.trans e2

theorem forbidden (n : 8 < d)
    (pa : Pure i a) (pb : Pure i b) (pc : Pure i c)
    (aa : a ⬝ᵥ a = 1) (bb : b ⬝ᵥ b = 1) (cc : c ⬝ᵥ c = 1)
    (ab : a ⬝ᵥ b = 0) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0)
    (abc : g.f a b ⬝ᵥ c = 0) : False := by
  let L : Fin 8 → W d :=
    ![u i,a,b,c,g.f a b,g.f a c,g.f b c,g.f (g.f a b) c]
  obtain ⟨z,hz,p⟩ := avoid n L
  have pz : Pure i z := (dotProduct_comm z _).trans (p 0)
  have h := g.pentagon pa pb pc pz ab ac bc abc (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
  have r := eq_neg_iff_add_eq_zero.mp h
  apply hz
  apply g.left_inj cc
  apply g.left_inj bb
  apply g.left_inj aa
  rw [g.ra,g.ra,g.ra,g.rzero,g.rzero,g.rzero]
  exact r

end Eight.Unital
end

/- === Limit === -/
noncomputable section
namespace Eight
open Four Matrix Finset

theorem limit {d : ℕ} (h : Exact d) : d ≤ 8 := by
  by_contra! hn
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  let l : Fin d := ⟨3,by omega⟩
  let m : Fin d := ⟨4,by omega⟩
  obtain ⟨g⟩ := algebra h i
  have ij : i ≠ j := by simp [i,j]
  obtain ⟨b,t,ib,jb,it,jt,bt,ht⟩ := g.find_pair (k:=k) (l:=l) (m:=m) ij
    (by simp [i,k]) (by simp [i,l]) (by simp [i,m]) (by simp [j,k])
    (by simp [j,l]) (by simp [j,m]) (by simp [k,l]) (by simp [k,m]) (by simp [l,m])
  let r := g.f (u j) (u b)
  let c := u t - r t • r
  have pa : Pure i (u j) := by rw [Pure,dot_u,u_ne ij.symm]
  have pb : Pure i (u b) := by rw [Pure,dot_u,u_ne ib.symm]
  have ab : u j ⬝ᵥ u b = 0 := by rw [dot_u,u_ne jb]
  have pr : r ⬝ᵥ u i = 0 := g.pure_mul pa ab
  have ar : u j ⬝ᵥ r = 0 := (dotProduct_comm _ _).trans (g.perp_first pb (u j))
  have br : u b ⬝ᵥ r = 0 := (dotProduct_comm _ _).trans (g.perp_last pa (u b))
  have rr : r ⬝ᵥ r = 1 := by unfold r; simp [g.ls]
  have pc : Pure i c := by
    unfold Pure c
    rw [sub_dotProduct,smul_dotProduct,pr,smul_zero,dot_u,u_ne it.symm,sub_zero]
  have ac : u j ⬝ᵥ c = 0 := by
    unfold c
    rw [dotProduct_sub,dotProduct_smul,ar,smul_zero,dot_u,u_ne jt,sub_zero]
  have bc : u b ⬝ᵥ c = 0 := by
    unfold c
    rw [dotProduct_sub,dotProduct_smul,br,smul_zero,dot_u,u_ne bt,sub_zero]
  have rc : r ⬝ᵥ c = 0 := by
    unfold c
    rw [dotProduct_sub,dotProduct_smul,rr,smul_eq_mul,mul_one,dot_u,sub_self]
  have cc : c ⬝ᵥ c = 1 := by
    have rt : r t * r t = 0 := ht
    change (u t - r t • r) ⬝ᵥ c = 1
    rw [sub_dotProduct,smul_dotProduct,rc,smul_zero,sub_zero]
    unfold c
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,u_dot,u_dot,u_eq,rt,sub_zero]
  exact g.forbidden hn pa pb pc (by simp) (by simp) cc ab ac bc rc

end Eight
end

/- === Oct === -/
noncomputable section
namespace Eight
open Four Matrix Finset

def Integral (d : ℕ) :=
  ∃ C : Fin d → Fin d → Fin d → ℤ, ∀ (x y : ZV (Fin d)),
    ss (bil C x y) = ss x * ss y

/- The four arrays below are the ordinary Cayley--Dickson tables.
The identity for each table is a polynomial calculation in ℤ. -/
private def coeff1 : Fin 1 → Fin 1 → Fin 1 → ℤ :=
  ![![![1]]]

set_option maxHeartbeats 4500000 in
theorem integral1 : Integral 1 := by
  refine ⟨coeff1,?_⟩
  intro x y
  simp [ss,bil,coeff1]
  ring

private def coeff2 : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![1,0],![0,-1]],
   ![![0,1],![1,0]]]

set_option maxHeartbeats 4500000 in
theorem integral2 : Integral 2 := by
  refine ⟨coeff2,?_⟩
  intro x y
  simp [ss,bil,coeff2,Fin.sum_univ_succ]
  ring

private def coeff4 : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1,0,0,0],![0,-1,0,0],![0,0,-1,0],![0,0,0,-1]],
   ![![0,1,0,0],![1,0,0,0],![0,0,0,1],![0,0,-1,0]],
   ![![0,0,1,0],![0,0,0,-1],![1,0,0,0],![0,1,0,0]],
   ![![0,0,0,1],![0,0,1,0],![0,-1,0,0],![1,0,0,0]]]

set_option maxHeartbeats 4500000 in
theorem integral4 : Integral 4 := by
  refine ⟨coeff4,?_⟩
  intro x y
  simp [ss,bil,coeff4,Fin.sum_univ_succ]
  ring

private def coeff8 : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![1,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0],![0,0,-1,0,0,0,0,0],![0,0,0,-1,0,0,0,0],![0,0,0,0,-1,0,0,0],![0,0,0,0,0,-1,0,0],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,0,0,-1]],
   ![![0,1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,-1,0,0,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,-1,0,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,0]],
   ![![0,0,1,0,0,0,0,0],![0,0,0,-1,0,0,0,0],![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,-1,0,0,0],![0,0,0,0,0,-1,0,0]],
   ![![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0],![0,-1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,-1,0,0,0]],
   ![![0,0,0,0,1,0,0,0],![0,0,0,0,0,-1,0,0],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,0,0,-1],![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0]],
   ![![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,0],![0,-1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,-1,0,0,0,0],![0,0,1,0,0,0,0,0]],
   ![![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,0],![0,0,0,0,0,-1,0,0],![0,0,-1,0,0,0,0,0],![0,0,0,1,0,0,0,0],![1,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0]],
   ![![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,1,0,0],![0,0,0,0,1,0,0,0],![0,0,0,-1,0,0,0,0],![0,0,-1,0,0,0,0,0],![0,1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0]]]

set_option maxHeartbeats 4500000 in
theorem integral8 : Integral 8 := by
  refine ⟨coeff8,?_⟩
  intro x y
  simp [ss,bil,coeff8,Fin.sum_univ_succ]
  ring

end Eight
end

/- === Exact === -/
noncomputable section
namespace Eight
open Four
variable {d : ℕ}

theorem reduce4 (h : Exact d) : Formula d d d := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x y => dvd_trans (by decide : (4:ℤ) ∣ 8) (hC x y)⟩

theorem exceptional (hd : 0 < d) (h : Exact d) : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  have := limit h
  by_cases h3 : 3 ≤ d
  · have hl : 4*((d+3)/4) ≤ d := (exact_square h3).2 (reduce4 h)
    omega
  omega

theorem integral_cases (h : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) : Integral d := by
  rcases h with rfl|rfl|rfl|rfl
  · exact integral1
  · exact integral2
  · exact integral4
  · exact integral8

theorem integral_exact (h : Integral d) : Exact d := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x y => by rw [hC,sub_self]; exact dvd_zero _⟩

/-- Existence in the equal input/output format, not a lifting statement
about a particular array of coefficients. -/
theorem mod_eight_iff (hd : 0 < d) :
    Exact d ↔ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 :=
  ⟨exceptional hd,fun h => integral_exact (integral_cases h)⟩

theorem detects_integral (hd : 0 < d) : Exact d ↔ Integral d :=
  ⟨fun h => integral_cases (exceptional hd h),integral_exact⟩

/-- For every such width there is an exact-width congruence modulo four,
but none modulo eight, even with a complete change of coefficients. -/
theorem sharp (hd : 8 < d) (hm : 4 ∣ d) : Formula d d d ∧ ¬ Exact d := by
  have h := (exact_square (show 3 ≤ d by omega)).1
  rw [show 4*((d+3)/4) = d by omega] at h
  exact ⟨h,fun e => (limit e).not_gt hd⟩

end Eight
end
