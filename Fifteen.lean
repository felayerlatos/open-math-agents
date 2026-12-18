import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib

/- MathWorkbench / felayerlatos. Generated with Codex, gpt-6.3-astra, persistent.
Three-copy ordinary and conjugate obstructions for absolutely maximally entangled pure states.
See Fifteen.tex for mathematical background and citations.
Problem: https://openquantumproblems.com/p/E14
Related invariant tests: https://www.gokhanmergen.com/agentic-information-theory/papers/ame-states-invariant-barriers.html -/

/- === Gram === -/

/-! A commutative encoding of positive block kernels on a variable number of sites.
The multiset monomial forgets site order; evaluating it against a symmetrized
matrix coefficient therefore keeps positivity. -/
noncomputable section
namespace Fifteen
open Finset
variable {T I J : Type} [Fintype T] {n m : ℕ}

abbrev R (T : Type) := AddMonoidAlgebra ℂ (Multiset (T × T))
abbrev Seq (T : Type) (n : ℕ) := Fin n → T
def z (a b : T) : R T := .single {(a,b)} 1
def pairs (s t : Seq T n) : R T := ∏ k, z (s k) (t k)

def sq (f g : Seq T n → ℂ) : R T :=
  ∑ s, ∑ t, (f s * star (g t)) • pairs s t

def Gram (n : ℕ) (P : I → I → R T) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (v : I → A → Seq T n → ℂ),
    ∀ i j, P i j = ∑ a, sq (v i a) (v j a)

def Pos (n : ℕ) (p : R T) : Prop := Gram n (fun _ _ : Unit => p)

omit [Fintype T] in
theorem pair_app (x y : Seq T n) (s t : Seq T m) :
    pairs (Fin.append x s) (Fin.append y t) = pairs x y * pairs s t := by
  simp only [pairs, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

def joinV (f : Seq T n → ℂ) (g : Seq T m → ℂ) (s : Seq T (n+m)) : ℂ :=
  f (((Fin.appendEquiv n m).symm s).1) * g (((Fin.appendEquiv n m).symm s).2)

theorem sq_mul (f g : Seq T n → ℂ) (u v : Seq T m → ℂ) :
    sq (joinV f u) (joinV g v) = sq f g * sq u v := by
  unfold sq
  conv_lhs =>
    rw [← (Fin.appendEquiv n m).sum_comp]
    enter [2, s]
    rw [← (Fin.appendEquiv n m).sum_comp]
  simp only [Fintype.sum_prod_type, joinV, Equiv.symm_apply_apply, star_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  change (f x * u s * (star (v t) * star (g y))) • pairs (Fin.append x s) (Fin.append y t) = _
  rw [pair_app,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  ring

theorem Gram.tensor {P : I → I → R T} {Q : J → J → R T}
    (p : Gram n P) (q : Gram m Q) :
    Gram (n+m) (fun x y : I × J => P x.1 y.1 * Q x.2 y.2) := by
  obtain ⟨A,hA,v,hv⟩ := p
  obtain ⟨B,hB,w,hw⟩ := q
  refine ⟨A × B, inferInstance, fun i a => joinV (v i.1 a.1) (w i.2 a.2), ?_⟩
  intro i j
  simp only [hv,hw,Fintype.sum_prod_type,sq_mul,sum_mul_sum]

theorem Gram.pull {P : I → I → R T} (p : Gram n P) (f : J → I) :
    Gram n (fun a b => P (f a) (f b)) := by
  obtain ⟨A,hA,v,hv⟩ := p
  exact ⟨A,hA,fun a => v (f a),fun _ _ => hv _ _⟩

theorem Pos.mul {p q : R T} (hp : Pos n p) (hq : Pos m q) : Pos (n+m) (p*q) :=
  (Gram.tensor hp hq).pull (fun _ : Unit => ((),()))

theorem pos_one : Pos 0 (1 : R T) := by
  refine ⟨Unit, inferInstance, fun _ _ _ => 1, ?_⟩
  intro i j
  simp [sq,pairs]

theorem Pos.pow {p : R T} (hp : Pos n p) (k : ℕ) : Pos (k*n) (p^k) := by
  induction k with
  | zero => simpa using (pos_one (T:=T))
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

theorem Pos.pow1 {p : R T} (hp : Pos 1 p) (k : ℕ) : Pos k (p^k) := by
  simpa using hp.pow k

theorem sq_addL (f g h : Seq T n → ℂ) : sq (f+g) h = sq f h + sq g h := by
  simp only [sq,Pi.add_apply,add_mul,add_smul,sum_add_distrib]
theorem sq_addR (f g h : Seq T n → ℂ) : sq f (g+h) = sq f g + sq f h := by
  simp only [sq,Pi.add_apply,star_add,mul_add,add_smul,sum_add_distrib]
theorem sq_subL (f g h : Seq T n → ℂ) : sq (f-g) h = sq f h - sq g h := by
  simp only [sq,Pi.sub_apply,sub_mul,sub_smul,sum_sub_distrib]
theorem sq_subR (f g h : Seq T n → ℂ) : sq f (g-h) = sq f g - sq f h := by
  simp only [sq,Pi.sub_apply,star_sub,mul_sub,sub_smul,sum_sub_distrib]

theorem Gram.two {P : I → I → R T} (p : Gram n P) (f g : J → I) :
    Gram n (fun a b => P (f a) (f b) + P (f a) (g b) +
      (P (g a) (f b) + P (g a) (g b))) := by
  obtain ⟨A,hA,v,hv⟩ := p
  refine ⟨A,hA,fun i a => v (f i) a + v (g i) a,?_⟩
  intro i j
  simp only [sq_addL,sq_addR,hv,sum_add_distrib]
  ring

theorem Gram.wedge {P : Bool → Bool → R T} (p : Gram 1 P) :
    Pos 2 (2 * (P false false * P true true - P false true * P true false)) := by
  obtain ⟨A,hA,v,hv⟩ := p.tensor p
  let x := (false,true)
  let y := (true,false)
  refine ⟨A,hA,fun _ a => v x a - v y a,?_⟩
  intro i j
  simp only [sq_subL,sq_subR,sum_sub_distrib,←hv,x,y]
  ring
end Fifteen
end

/- === Eval === -/

noncomputable section
namespace Fifteen
open Finset
variable {T A : Type} {n : ℕ}

def charge (f : Seq A n) : Multiset A := ∑ i, {f i}

theorem charge_count [DecidableEq A] (f : Seq A n) (t : A) :
    (charge f).count t = Fintype.card {i // f i = t} := by
  rw [Fintype.card_subtype]
  unfold charge
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases h : f i = t
    · simp [hi, h, ih, filter_insert]
    · simp [hi, h, ih, filter_insert, Ne.symm h]

theorem charge_perm {f g : Seq A n} (h : charge f = charge g) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, g (e i) = f i := by
  classical
  let d : ∀ t, {i // f i = t} ≃ {i // g i = t} :=
    fun t => Fintype.equivOfCardEq (by rw [←charge_count f t, ←charge_count g t, h])
  exact ⟨Equiv.ofFiberEquiv d, Equiv.ofFiberEquiv_map d⟩

def obs (w : Seq T n → ℂ) (f : Seq (T × T) n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), star (w (fun i => (f (π i)).1)) * w (fun i => (f (π i)).2)

theorem obs_eq (w : Seq T n → ℂ) {f g : Seq (T × T) n} (h : charge f = charge g) :
    obs w f = obs w g := by
  obtain ⟨e, he⟩ := charge_perm h
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, he]

def linearObs (w : Seq T n → ℂ) : R T →ₗ[ℂ] ℂ :=
  let V : Multiset (T × T) → ℂ :=
    Function.extend (charge (n:=n)) (obs w) (fun _ => 0)
  ((Finsupp.lift ℂ ℂ _ V).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap)

theorem obs_single (w : Seq T n → ℂ) (f : Seq (T × T) n) :
    linearObs w (.single (charge f) 1) = obs w f := by
  simp only [linearObs, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  unfold Function.extend
  split
  next h => exact obs_eq w (Classical.choose_spec h)
  next h => exact (h ⟨f,rfl⟩).elim

theorem pair_charge (s t : Seq T n) :
    pairs s t = .single (charge (fun i => (s i,t i))) 1 := by
  unfold pairs charge z
  generalize (univ : Finset (Fin n)) = U
  induction U using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert i U hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, AddMonoidAlgebra.single_mul_single, mul_one]

theorem obs_pairs (w : Seq T n → ℂ) (s t : Seq T n) :
    linearObs w (pairs s t) =
    ∑ π : Equiv.Perm (Fin n), star (w (s ∘ π)) * w (t ∘ π) := by
  rw [pair_charge, obs_single]; rfl

variable [Fintype T]
theorem obs_sq (w f : Seq T n → ℂ) :
    0 ≤ (linearObs w (sq f f)).re := by
  have hh : linearObs w (sq f f) =
      ∑ π : Equiv.Perm (Fin n), let a := ∑ s, f s * star (w (s ∘ π)); a * star a := by
    simp only [sq, map_sum, map_smul, obs_pairs, smul_eq_mul, star_sum, star_mul,
      star_star, sum_mul_sum]
    simp only [mul_sum]
    conv_rhs =>
      rw [sum_comm]
      enter [2,s]
      rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [hh, Complex.re_sum]
  refine sum_nonneg fun π _ => ?_
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem Pos.nonneg {p : R T} (hp : Pos n p) (w : Seq T n → ℂ) :
    0 ≤ (linearObs w p).re := by
  obtain ⟨A,hA,v,hv⟩ := hp
  have h : p = ∑ a, sq (v () a) (v () a) := hv () ()
  rw [h,map_sum,Complex.re_sum]
  exact sum_nonneg fun _ _ => obs_sq _ _

end Fifteen
end

/- === Dicke === -/

/-! Positivity of the diagonal weight-i symmetrizer and its exact binomial formula. -/
noncomputable section
namespace Fifteen
open Finset
variable {T A I : Type} [Fintype T] {n h i : ℕ}

theorem Gram.all {P : I → I → R T} (p : Gram n P) (s : Finset I) :
    Pos n (∑ x ∈ s, ∑ y ∈ s, P x y) := by
  obtain ⟨A,hA,v,hv⟩ := p
  refine ⟨A,hA,fun _ a => ∑ i ∈ s, v i a,?_⟩
  intro _ _
  change (∑ x ∈ s, ∑ y ∈ s, P x y) = _
  have hs (a : A) : sq (∑ i ∈ s, v i a) (∑ j ∈ s, v j a) =
      ∑ x ∈ s, ∑ y ∈ s, sq (v x a) (v y a) := by
    have l (t : Finset I) (u : Seq T n → ℂ) : sq (∑ i ∈ t, v i a) u =
        ∑ x ∈ t, sq (v x a) u := by
      classical
      induction t using Finset.induction_on with
      | empty => simp [sq]
      | @insert x t ht ih => rw [sum_insert ht, sum_insert ht, sq_addL, ih]
    have r (t : Finset I) (u : Seq T n → ℂ) : sq u (∑ i ∈ t, v i a) =
        ∑ x ∈ t, sq u (v x a) := by
      classical
      induction t using Finset.induction_on with
      | empty => simp [sq]
      | @insert x t ht ih => rw [sum_insert ht, sum_insert ht, sq_addR, ih]
    rw [l]
    simp_rw [r]
  simp_rw [hs, hv]
  conv_rhs =>
    rw [sum_comm]
    enter [2,x]
    rw [sum_comm]

theorem Gram.powerEntry {P : Bool → Bool → R T} (p : Gram 1 P)
    (s : Finset (Fin h)) :
    Gram s.card (fun u v : Finset (Fin h) =>
      ∏ k ∈ s, P (decide (k ∈ u)) (decide (k ∈ v))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,prod_empty]
    exact (Gram.pull (pos_one (T:=T)) fun _ => ())
  | @insert k s hk ih =>
    simp only [card_insert_of_notMem hk, prod_insert hk, Nat.add_comm s.card]
    exact (p.tensor ih).pull fun u => (decide (k ∈ u),u)

theorem inter_count {u : Finset (Fin h)} (hu : u.card = i) (t : ℕ) (ht : t ≤ i) :
    #{v ∈ powersetCard i (univ : Finset (Fin h)) | (u ∩ v).card = t} =
      Nat.choose i t * Nat.choose (h-i) (i-t) := by
  let F := (u.powersetCard t) ×ˢ ((univ \ u).powersetCard (i-t))
  have parts (X Y : Finset (Fin h)) (hx : X ⊆ u) (hy : Y ⊆ univ \ u) :
      u ∩ (X ∪ Y) = X ∧ (X ∪ Y) \ u = Y ∧ Disjoint X Y := by
    have y (k : Fin h) (hk : k ∈ Y) := (mem_sdiff.mp (hy hk)).2
    constructor
    · ext k; simp only [mem_inter,mem_union]
      exact ⟨fun h => h.2.resolve_right (fun z => y k z h.1), fun h => ⟨hx h,.inl h⟩⟩
    constructor
    · ext k; simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun z => h.2 (hx z)),fun h => ⟨.inr h,y _ h⟩⟩
    · exact disjoint_left.mpr fun _ a b => y _ b (hx a)
  have cardF : F.card = Nat.choose i t * Nat.choose (h-i) (i-t) := by
    simp [F,card_product,card_powersetCard,card_sdiff_of_subset (subset_univ u),hu]
  rw [←cardF]
  apply card_bij' (fun v _ => (u ∩ v,v \ u)) (fun p _ => p.1 ∪ p.2)
  · intro v hv
    obtain ⟨hv,huv⟩ := mem_filter.mp hv
    have hc := (mem_powersetCard.mp hv).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,huv⟩,
      mem_powersetCard.mpr ⟨fun _ hk => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hk).2⟩, by rw [card_sdiff, hc,huv]⟩⟩
  · rintro ⟨X,Y⟩ hxy
    simp only [F,mem_product,mem_powersetCard] at hxy
    obtain ⟨hx,_,hd⟩ := parts X Y hxy.1.1 hxy.2.1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,?_⟩
    · rw [card_union_of_disjoint hd,hxy.1.2,hxy.2.2]; omega
    rw [hx,hxy.1.2]
  · intro v _
    rw [union_comm, inter_comm, sdiff_union_inter]
  · rintro ⟨X,Y⟩ hxy
    simp only [F,mem_product,mem_powersetCard] at hxy
    obtain ⟨hx,hy,_⟩ := parts X Y hxy.1.1 hxy.2.1
    exact Prod.ext hx hy

variable [CommRing A]
def sumD (h i : ℕ) (x y : A) : A :=
  (Nat.choose h i : A) * ∑ t ∈ range (i+1),
    (Nat.choose i t : A) * (Nat.choose (h-i) (i-t) : A) * x^t * y^(i-t)

def dicke (h i : ℕ) (C : Bool → Bool → A) : A :=
  C false false^(h-2*i) *
    sumD h i (C false false * C true true) (C false true * C true false)

theorem entry (C : Bool → Bool → A) {u v : Finset (Fin h)}
    (hu : u.card = i) (hv : v.card = i) (hi : 2*i ≤ h) :
    (∏ k, C (decide (k ∈ u)) (decide (k ∈ v))) =
    C false false^(h-2*i) * (C false false * C true true)^(u ∩ v).card *
    (C false true * C true false)^(i - (u ∩ v).card) := by
  have p (k : Fin h) : C (decide (k ∈ u)) (decide (k ∈ v)) =
      if k ∈ u then (if k ∈ v then C true true else C true false)
      else if k ∈ v then C false true else C false false := by
    split_ifs <;> simp_all
  have hc := card_le_card (inter_subset_left (s₁:=u) (s₂:=v))
  have hlo : (univ \ u) ∩ v = v \ u := by ext; simp [and_comm]
  have hhi : ((univ \ u) \ v).card = h-2*i+(u ∩ v).card := by
    rw [card_sdiff, inter_comm, hlo, card_sdiff_of_subset (subset_univ u),
        card_sdiff, hv, hu, card_univ, Fintype.card_fin]
    omega
  simp_rw [p]
  rw [prod_ite]
  simp only [filter_mem_eq_inter,filter_notMem_eq_sdiff,univ_inter]
  rw [prod_ite,prod_ite]
  simp only [filter_mem_eq_inter,filter_notMem_eq_sdiff,prod_const,hhi,hlo]
  rw [card_sdiff, card_sdiff, inter_comm v, hu, hv, pow_add, mul_pow, mul_pow]
  ring

theorem Gram.dickePos {C : Bool → Bool → R T} (p : Gram 1 C) (hi : 2*i ≤ h) :
    Pos h (dicke h i C) := by
  let W := powersetCard i (univ : Finset (Fin h))
  have hh := (p.powerEntry (univ : Finset (Fin h))).all W
  rw [card_univ,Fintype.card_fin] at hh
  convert hh using 1
  let B := C false false * C true true
  let E := C false true * C true false
  let D := C false false^(h-2*i)
  let z := ∑ t ∈ range (i+1), (Nat.choose i t : R T) *
      (Nat.choose (h-i) (i-t) : R T) * B^t * E^(i-t)
  have row (u : Finset (Fin h)) (hu : u ∈ W) :
      (∑ v ∈ W, ∏ k, C (decide (k ∈ u)) (decide (k ∈ v))) = D*z := by
    have cu := (mem_powersetCard.mp hu).2
    have im (v) (_ : v ∈ W) : (u ∩ v).card ∈ range (i+1) := by
      rw [mem_range]
      have hv : (u ∩ v).card ≤ u.card := card_le_card inter_subset_left
      omega
    rw [← sum_fiberwise_of_maps_to (g:=fun v => (u ∩ v).card) im]
    unfold z
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have lt : t ≤ i := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [sum_congr (g:=fun _ => D*B^t*E^(i-t)) rfl (by
      intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      rw [entry C cu (mem_powersetCard.mp hv).2 hi, he])]
    rw [sum_const,nsmul_eq_mul,inter_count cu t lt,Nat.cast_mul]
    ring
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  have cw : W.card = Nat.choose h i := by simp [W,card_powersetCard]
  rw [cw]
  change D * ((Nat.choose h i : R T)*z) = _
  ring
end Fifteen
end

/- === Single === -/

noncomputable section
namespace Fifteen
open Finset Matrix
variable {T A I : Type} [Fintype T] [Fintype A]

def form : Matrix T T ℂ →ₗ[ℂ] R T where
  toFun M := ∑ x, ∑ y, M x y • z x y
  map_add' M N := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' r M := by simp only [RingHom.id_apply,Matrix.smul_apply,smul_sum,smul_smul,smul_eq_mul]

theorem form_apply (M : Matrix T T ℂ) :
    form M = ∑ x, ∑ y, M x y • z x y := rfl

theorem form_square (U V : Matrix T A ℂ) :
    form (U * Vᴴ) = ∑ a, sq (n:=1) (fun s => U (s 0) a) (fun s => V (s 0) a) := by
  have hs (a : A) :
      sq (n:=1) (fun s => U (s 0) a) (fun s => V (s 0) a) =
        ∑ x, ∑ y, (U x a * star (V y a)) • z x y := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) T) _ _ fun s =>
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) T) _ _ fun t => ?_
    change _ • pairs s t = _ • z (s 0) (t 0)
    simp [pairs]
  simp only [hs,form_apply,Matrix.mul_apply, Matrix.conjTranspose_apply,sum_smul]
  conv_rhs =>
    rw [sum_comm]
    enter [2,x]
    rw [sum_comm]

theorem of_square (M : I → I → Matrix T T ℂ) (U : I → Matrix T A ℂ)
    (c : ℕ) (hc : 0 < c)
    (e : ∀ i j, U i * (U j)ᴴ = (c:ℂ) • M i j) :
    Gram 1 (fun i j => form (M i j)) := by
  let d : ℂ := (Real.sqrt c : ℂ)⁻¹
  have dd : d * star d * c = 1 := by
    have hh : (Real.sqrt c : ℂ) ^ 2 = c := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    have hc' : (c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    simp only [d,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    rw [← mul_inv,← pow_two,hh,inv_mul_cancel₀ hc']
  let W (i) := d • U i
  refine ⟨A,inferInstance,fun i a s => W i (s 0) a,?_⟩
  intro i j
  rw [← form_square (W i) (W j)]
  unfold W
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul,
    smul_smul, dd, one_smul]

theorem of_projector (M : Matrix T T ℂ) (c : ℕ) (hc : 0 < c)
    (he : M * Mᴴ = (c:ℂ) • M) : Pos 1 (form M) :=
  of_square (fun _ _ : Unit => M) (fun _ => M) c hc fun _ _ => he

inductive L where
  | id | rot | rev | ab | ac | bc
  deriving DecidableEq, Repr

instance : Fintype L := ⟨{.id,.rot,.rev,.ab,.ac,.bc}, by intro l;cases l <;> simp⟩

abbrev D := Fin 3
abbrev Tri := D × D × D
abbrev Mat := Matrix Tri Tri ℂ

def act (l : L) (t : Tri) : Tri :=
  let (a,b,c) := t
  match l with
  | .id => (a,b,c)
  | .rot => (c,a,b)
  | .rev => (b,c,a)
  | .ab => (b,a,c)
  | .ac => (c,b,a)
  | .bc => (a,c,b)

def permM (l : L) : Mat := fun a b => if a = act l b then 1 else 0
def move (a b : Tri) : Tri := (a.1,a.2.1,b.2.2)
def transM (M : Mat) : Mat := fun a b => M (move a b) (move b a)
def mixM (l : L) := transM (permM l)
def lin (l : L) := form (permM l)
def mix (l : L) := form (mixM l)

theorem permM_mul (a b c : L) (e : ∀ t, act a (act b t) = act c t) :
    permM a * permM b = permM c := by
  ext i j
  simp [Matrix.mul_apply,permM,e]

theorem permM_star (a b : L) (e : ∀ i j, i = act a j ↔ j = act b i) :
    (permM a)ᴴ = permM b := by
  ext i j
  simp [permM, Matrix.conjTranspose_apply, e]

@[simp] theorem permM_id : permM .id = 1 := by
  ext i j
  simp [Matrix.one_apply,permM,act]

theorem sid : permM .ab * permM .ab = 1 := by
  rw [permM_mul .ab .ab .id (by intro i; rfl), permM_id]

theorem sstar : (permM .ab)ᴴ = permM .ab := by
  apply permM_star
  intro i j; constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

end Fifteen
end

/- === Ordinary === -/

/- The untransposed tests. All projection identities are local, on a triple of qutrits. -/
noncomputable section
namespace Fifteen
open Matrix

def w : ℂ := ⟨-(1/2), Real.sqrt 3 / 2⟩

structure Root3 (a : ℂ) : Prop where
  sq : a * a = star a
  sq' : star a * star a = a
  inv : a * star a = 1

theorem root_one : Root3 1 := by constructor <;> simp

theorem root_w : Root3 w := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> apply Complex.ext <;>
    simp [w,Complex.mul_re,Complex.mul_im] <;> nlinarith

theorem wsum : w + star w = -1 := by
  apply Complex.ext <;> simp [w]
  norm_num

theorem Root3.conj {a} (h : Root3 a) : Root3 (star a) := by
  constructor <;> simp only [star_star,h.sq',h.sq,mul_comm (star a) a,h.inv]

theorem rstar : (permM .rot)ᴴ = permM .rev := by
  apply permM_star
  intro i j; constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

theorem rrstar : (permM .rev)ᴴ = permM .rot := by
  rw [← rstar,conjTranspose_conjTranspose]

def circ (a : ℂ) : Mat :=
  1 + a • permM .rot + star a • permM .rev

def flip (a : ℂ) : Mat :=
  permM .ab + a • permM .ac + star a • permM .bc

theorem star_circ (a) : (circ a)ᴴ = circ a := by
  simp only [circ,conjTranspose_add,conjTranspose_one,conjTranspose_smul,rstar,rrstar,star_star]
  rw [add_right_comm]

theorem circ_mul {a} (ha : Root3 a) : circ a * circ a = (3:ℂ) • circ a := by
  have e1 := permM_mul .rot .rot .rev (by intro; rfl)
  have e2 := permM_mul .rev .rev .rot (by intro; rfl)
  have e3 := permM_mul .rot .rev .id (by intro; rfl)
  have e4 := permM_mul .rev .rot .id (by intro; rfl)
  have h' : star a * a = 1 := by rw [mul_comm, ha.inv]
  simp only [circ,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,e1,e2,e3,e4,permM_id,ha.sq,ha.sq',ha.inv,h',one_smul]
  module

theorem circ_right (a : ℂ) : circ a * permM .ab = flip a := by
  simp only [circ,flip,add_mul,one_mul,Matrix.smul_mul,
    permM_mul .rot .ab .ac (by intro; rfl),permM_mul .rev .ab .bc (by intro; rfl)]

theorem circ_left (a : ℂ) : permM .ab * circ a = circ (star a) * permM .ab := by
  rw [circ_right]
  simp only [circ,mul_add,mul_one,Matrix.mul_smul,flip,star_star,
    permM_mul .ab .rot .bc (by intro; rfl),permM_mul .ab .rev .ac (by intro; rfl)]
  rw [add_right_comm]

def both {A : Type} (a b c d : A) (i j : Bool) :=
  if i then (if j then d else c) else (if j then b else a)

def ordinary (a : ℂ) (i j : Bool) : R Tri :=
  form (both (circ a) (flip a) (flip (star a)) (circ (star a)) i j)

theorem ordinary_gram {a} (ha : Root3 a) : Gram 1 (ordinary a) := by
  let X (i : Bool) := if i then permM .ab * circ a else circ a
  refine of_square (both (circ a) (flip a) (flip (star a)) (circ (star a))) X 3 (by decide) ?_
  intro i j
  have ht : circ a * (permM .ab * circ a)ᴴ = (3:ℂ) • flip a := by
    rw [conjTranspose_mul, sstar, star_circ, ← Matrix.mul_assoc, circ_mul ha,
      Matrix.smul_mul, circ_right]
  have hb : permM .ab * circ a * (circ a)ᴴ = (3:ℂ) • flip (star a) := by
    rw [star_circ, Matrix.mul_assoc, circ_mul ha, Matrix.mul_smul, circ_left, circ_right]
  have hd : permM .ab * circ a * (permM .ab * circ a)ᴴ = (3:ℂ) • circ (star a) := by
    rw [conjTranspose_mul,sstar,← Matrix.mul_assoc,hb,Matrix.smul_mul,← circ_right,
      Matrix.mul_assoc,sid,mul_one]
  cases i <;> cases j <;> simp only [X,both,Bool.false_eq_true,if_true,if_false,Nat.cast_ofNat]
  · rw [star_circ, circ_mul ha]
  · exact ht
  · exact hb
  · exact hd

theorem sign_pos (b : Bool) :
    Pos 1 (form (if b then circ 1 + flip 1 else circ 1 - flip 1)) := by
  have cs : permM .ab * circ 1 = circ 1 * permM .ab := by rw [circ_left,star_one]
  have sk : (flip 1)ᴴ = flip 1 := by
    rw [← circ_right,conjTranspose_mul,sstar,star_circ,cs]
  have af : circ 1 * flip 1 = (3:ℂ) • flip 1 := by
    rw [←circ_right, ←Matrix.mul_assoc, circ_mul root_one, Matrix.smul_mul]
  have fa : flip 1 * circ 1 = (3:ℂ) • flip 1 := by
    rw [←circ_right, Matrix.mul_assoc, cs, ←Matrix.mul_assoc, circ_mul root_one, Matrix.smul_mul]
  have ff : flip 1 * flip 1 = (3:ℂ) • circ 1 := by
    conv_lhs => rhs; rw [←circ_right]
    rw [← Matrix.mul_assoc,fa,Matrix.smul_mul,←circ_right,Matrix.mul_assoc,sid,mul_one]
  apply of_projector _ 6 (by decide)
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,Nat.cast_ofNat,
    conjTranspose_add,conjTranspose_sub,star_circ,sk,mul_add,add_mul,mul_sub,sub_mul,
    circ_mul root_one,af,fa,ff] <;> module
end Fifteen
end

/- === Mixed === -/

/- Two copies and a conjugate: all six matrices are transposed on the last slot. -/
noncomputable section
namespace Fifteen
open Matrix Finset

def U : Matrix Tri D ℂ := fun a i =>
  if a.1 = a.2.2 then (if i = a.2.1 then 1 else 0) else 0

def V : Matrix Tri D ℂ := fun a i =>
  if a.2.1 = a.2.2 then (if i = a.1 then 1 else 0) else 0

theorem uv_00 : U * Uᴴ = mixM .ac := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [U,Matrix.mul_apply,mixM,Matrix.conjTranspose_apply,move,permM,act,transM,
    ite_mul,sum_ite_irrel,eq_comm]
  split_ifs <;> simp_all

theorem uv_01 : U * Vᴴ = mixM .rot := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [U,V,Matrix.mul_apply,mixM,Matrix.conjTranspose_apply,move,permM,act,transM,
    ite_mul,sum_ite_irrel,eq_comm]
  split_ifs <;> simp_all

theorem uv_10 : V * Uᴴ = mixM .rev := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [U,V,Matrix.mul_apply,mixM,Matrix.conjTranspose_apply,move,permM,act,transM,
    ite_mul,sum_ite_irrel,eq_comm]
  split_ifs <;> simp_all

theorem uv_11 : V * Vᴴ = mixM .bc := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [V,Matrix.mul_apply,mixM,Matrix.conjTranspose_apply,move,permM,act,transM,
    ite_mul,sum_ite_irrel,eq_comm]
  split_ifs <;> simp_all

theorem mix_id : mixM .id = 1 := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [mixM,transM,Matrix.one_apply,move,eq_comm]

theorem mix_ab : mixM .ab = permM .ab := by
  ext ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [mixM,transM,permM,move,act,eq_comm]

theorem swapU : permM .ab * U = V := by
  ext ⟨a,b,c⟩ i
  simp [Matrix.mul_apply,permM,act,Fintype.sum_prod_type,U,V,ite_and,sum_ite_irrel,eq_comm]
  split_ifs <;> simp_all

theorem swapV : permM .ab * V = U := by
  rw [←swapU,←Matrix.mul_assoc,sid, Matrix.one_mul]

theorem cap00 : Uᴴ * U = (3:ℂ) • (1 : Matrix D D ℂ) := by
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,U,Fintype.sum_prod_type,
    mul_ite,Matrix.one_apply,eq_comm,D]
  split <;> simp_all

theorem cap01 : Uᴴ * V = 1 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,U,V,Fintype.sum_prod_type,
    mul_ite,Matrix.one_apply,eq_comm]
  rw [← map_sum]; simp

theorem cap11 : Vᴴ * V = (3:ℂ) • (1 : Matrix D D ℂ) := by
  rw [←swapU,conjTranspose_mul,sstar,Matrix.mul_assoc,←Matrix.mul_assoc (permM .ab),
    sid,Matrix.one_mul,cap00]

theorem cap10 : Vᴴ * U = 1 := by
  have h := congrArg Matrix.conjTranspose cap01
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] at h
  exact h

theorem mix_gram :
    Gram 1 (both (mix .ac) (mix .rot) (mix .rev) (mix .bc)) := by
  let X (i : Bool) := if i then V else U
  have h := of_square (fun i j => X i * (X j)ᴴ) X 1 (by decide)
    (fun i j => by rw [Nat.cast_one, one_smul])
  convert h using 1
  funext i j
  cases i <;> cases j <;>
    simp only [X, both, mix, Bool.false_eq_true, if_true, if_false,uv_00,uv_01,uv_10,uv_11]


theorem complementary (A : Mat) (W : Matrix Tri D ℂ)
    (a : Aᴴ = A) (aa : A*A = (2:ℂ) • A)
    (aw : A*W = (2:ℂ) • W) (c : ℕ) (hc : 0 < c)
    (ww : Wᴴ*W = (2*(c:ℂ)) • (1 : Matrix D D ℂ)) :
    Pos 1 (form ((c:ℂ) • A - W * Wᴴ)) := by
  have wa : Wᴴ * A = (2:ℂ) • Wᴴ := by
    have h := congrArg Matrix.conjTranspose aw
    rw [conjTranspose_mul,a,conjTranspose_smul,star_ofNat] at h
    exact h
  have h1 : A*(W*Wᴴ) = (2:ℂ) • (W*Wᴴ) := by
    rw [← Matrix.mul_assoc, aw, Matrix.smul_mul]
  have h2 : W*Wᴴ*A = (2:ℂ) • (W*Wᴴ) := by
    rw [Matrix.mul_assoc,wa,Matrix.mul_smul]
  have h3 : W*Wᴴ*(W*Wᴴ) = (2*(c:ℂ)) • (W*Wᴴ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc W Wᴴ W, ww, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul]
  apply of_projector _ (2*c) (by omega)
  rw [conjTranspose_sub,conjTranspose_smul, a, star_natCast, conjTranspose_mul,
    conjTranspose_conjTranspose, sub_mul,mul_sub,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_smul,aa,h1,h2,h3,Nat.cast_mul,Nat.cast_ofNat]
  module

def mixedP {A : Type} [Ring A] (X : L → A) : A :=
  4 * (X .id + X .ab) - (X .ac + X .bc) - (X .rot + X .rev)
def mixedQ {A : Type} [Ring A] (X : L → A) : A :=
  2 * (X .id - X .ab) - (X .ac + X .bc) + (X .rot + X .rev)

theorem plusPos : Pos 1 (mixedP mix) := by
  have h := complementary (1 + permM .ab) (U + V)
    (by rw [conjTranspose_add,conjTranspose_one,sstar])
    (by rw [add_mul,Matrix.one_mul,mul_add,Matrix.mul_one,sid]; module)
    (by rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,swapU,swapV]; module)
    4 (by decide) (by
      rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,cap00,cap01,cap10,cap11]
      norm_num; module)
  convert h using 1
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,uv_00,uv_01,uv_10,uv_11,
    map_sub,map_add,map_smul, mixedP, mix,mix_id,mix_ab]
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  push_cast
  ring

theorem minusPos : Pos 1 (mixedQ mix) := by
  have h := complementary (1 - permM .ab) (U - V)
    (by rw [conjTranspose_sub,conjTranspose_one,sstar])
    (by rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,sid]; module)
    (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,swapU,swapV]; module)
    2 (by decide) (by
      rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,cap00,cap01,cap10,cap11]
      norm_num; module)
  convert h using 1
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,uv_00,uv_01,uv_10,uv_11,
    map_sub,map_smul,mixedQ,mix,mix_id,mix_ab]
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  push_cast
  ring

end Fifteen
end

/- === Rows === -/
/- Explicit integral test polynomials. Each row is nonnegative; no
diagonalization, rank bound or floating-point optimization is assumed. -/
noncomputable section
namespace Fifteen
open Matrix Finset

def NN (n : ℕ) (p : R Tri) : Prop :=
  ∀ v : Seq Tri n → ℂ, 0 ≤ (linearObs v p).re

theorem NN.add {n : ℕ} {p q : R Tri} (hp : NN n p) (hq : NN n q) : NN n (p+q) := by
  intro v
  rw [map_add,Complex.add_re]
  exact add_nonneg (hp v) (hq v)

theorem NN.scale {n : ℕ} {p : R Tri} (hp : NN n p) (b : ℕ) : NN n (b*p) := by
  intro v
  rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,←Complex.ofReal_natCast,Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (hp v)

def test {A : Type} [CommRing A] (P Q : A) (C : Bool → Bool → A)
    (a b d h i : ℕ) : A :=
  P^a * Q^b * (C false false*C true true-C false true*C true false)^d * dicke h i C

theorem test_nn {P Q : R Tri} {C : Bool → Bool → R Tri}
    (hp : Pos 1 P) (hq : Pos 1 Q) (hc : Gram 1 C)
    (a b d h i : ℕ) (hi : 2*i ≤ h) :
    NN (a+b+2*d+h) (test P Q C a b d h i) := by
  have r := (((hp.pow1 a).mul (hq.pow1 b)).mul (hc.wedge.pow d)).mul (hc.dickePos hi)
  rw [Nat.mul_comm d 2] at r
  have hpos : Pos (a+b+2*d+h) ((((2:ℕ)^d : ℕ) : R Tri) * test P Q C a b d h i) := by
    convert r using 1
    unfold test
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow (2:R Tri)]
    ring
  intro v
  have hv := hpos.nonneg v
  rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,←Complex.ofReal_natCast,
      Complex.re_ofReal_mul] at hv
  exact nonneg_of_mul_nonneg_right hv (by positivity)

variable {A : Type} [CommRing A]

def rotSum (X : L → A) := X .id + X .rot + X .rev
def refSum (X : L → A) := X .ab + X .ac + X .bc
def phase (a b x y z : A) := x + a*y + b*z
def disc (x y z : A) := x^2+y^2+z^2-x*y-y*z-x*z
def cubic (x y z : A) := (2*x-y-z)*(2*y-x-z)*(2*z-x-y)
def dx (X : L → A) := disc (X .id) (X .rot) (X .rev)
def dy (X : L → A) := disc (X .ab) (X .ac) (X .bc)
def wx (X : L → A) := cubic (X .id) (X .rot) (X .rev)
def lead (r : ℕ) (W D : A) :=
  if r=0 then (2:A) else if r=3 then W else W^2-2*D^3

def Urow (X : L → A) (a b d h i : ℕ) : A :=
  (rotSum X + refSum X)^a * (rotSum X - refSum X)^b * (dx X - dy X)^d *
    (lead (h-2*i) (wx X) (dx X) * sumD h i (dx X) (dy X))

def Mrow (X : L → A) (a b d h i : ℕ) : A :=
  2 * test (mixedP X) (mixedQ X) (both (X .ac) (X .rot) (X .rev) (X .bc)) a b d h i

theorem Mrow_nn (a b d h i : ℕ) (hi : 2*i ≤ h) :
    NN (a+b+2*d+h) (Mrow mix a b d h i) := by
  simpa only [Nat.cast_ofNat,Mrow] using
    (test_nn plusPos minusPos mix_gram a b d h i hi).scale 2

theorem phase_prod {a b : A} (h : a+b = -1) (hab : a*b=1) (x y z : A) :
    phase a b x y z * phase b a x y z = disc x y z := by
  unfold phase
  calc
    _ = x^2 + (a+b)*x*(y+z) + (a*b)*(y^2+z^2) + ((a+b)^2-2*(a*b))*y*z := by ring
    _ = _ := by rw [h,hab]; unfold disc; ring

theorem phase_lead {a b : A} (h : a+b = -1) (hab : a*b=1) (x y z : A) {r : ℕ}
    (hr : r=0 ∨ r=3 ∨ r=6) :
    phase a b x y z ^ r + phase b a x y z ^ r = lead r (cubic x y z) (disc x y z) := by
  have h0 : phase a b x y z + phase b a x y z = 2*x-y-z := by
    unfold phase
    calc
      _ = 2*x+(a+b)*(y+z) := by ring
      _ = _ := by rw [h]; ring
  have h3 : phase a b x y z ^ 3 + phase b a x y z ^ 3 = cubic x y z := by
    calc
      _ = (phase a b x y z + phase b a x y z)^3 -
          3*(phase a b x y z*phase b a x y z)*(phase a b x y z+phase b a x y z) := by ring
      _ = _ := by rw [h0,phase_prod h hab]; unfold cubic disc; ring
  rcases hr with rfl|rfl|rfl
  · norm_num [lead]
  · exact h3
  calc
    _ = (phase a b x y z^3 + phase b a x y z^3)^2 -
      2*(phase a b x y z * phase b a x y z)^3 := by ring
    _ = _ := by rw [h3,phase_prod h hab]; rfl

def std (X : L → A) (u v : A) := both
  (phase u v (X .id) (X .rot) (X .rev)) (phase u v (X .ab) (X .ac) (X .bc))
  (phase v u (X .ab) (X .ac) (X .bc)) (phase v u (X .id) (X .rot) (X .rev))

theorem row_id (X : L → A) {u v : A} (s : u+v = -1) (t : u*v = 1)
    (a b d h i : ℕ) (hr : h-2*i=0 ∨ h-2*i=3 ∨ h-2*i=6) :
    test (rotSum X + refSum X) (rotSum X - refSum X) (std X u v) a b d h i +
    test (rotSum X + refSum X) (rotSum X - refSum X) (std X v u) a b d h i =
    Urow X a b d h i := by
  have s' : v+u = -1 := by rw [add_comm,s]
  have t' : v*u = 1 := by rw [mul_comm,t]
  simp only [test,Urow,dicke,std,both,Bool.false_eq_true,if_false,if_true,
    dx,dy,wx,phase_prod s t,phase_prod s' t']
  rw [←mul_add,←add_mul,phase_lead s t _ _ _ hr]

abbrev bar (a : ℂ) := algebraMap ℂ (R Tri) a

theorem std_ok {a : ℂ} (ha : Root3 a) :
    Gram 1 (std lin (bar a) (bar (star a))) := by
  convert ordinary_gram ha using 1
  funext i j
  cases i <;> cases j <;> simp only [std,both,lin,ordinary,phase,bar,
    Bool.false_eq_true,if_false,if_true,circ,flip,map_add,map_smul,
    permM_id,star_star] <;> simp only [Algebra.smul_def]

theorem sym_pos : Pos 1 (rotSum lin + refSum lin) := by
  simpa only [rotSum,refSum,lin,circ,flip,map_add,star_one,one_smul,
    permM_id,if_true] using sign_pos true

theorem alt_pos : Pos 1 (rotSum lin - refSum lin) := by
  simpa only [rotSum,refSum,lin,circ,flip,map_add,map_sub,star_one,one_smul,
    permM_id,Bool.false_eq_true,if_false] using sign_pos false

theorem Urow_nn (a b d h i : ℕ) (hi : 2*i ≤ h)
    (hr : h-2*i=0 ∨ h-2*i=3 ∨ h-2*i=6) :
    NN (a+b+2*d+h) (Urow lin a b d h i) := by
  have s : bar w + bar (star w) = -1 := by
    unfold bar; rw [← map_add, wsum, map_neg, map_one]
  have t : bar w * bar (star w) = 1 := by
    unfold bar; rw [← map_mul, root_w.inv, map_one]
  rw [← row_id lin s t _ _ _ _ _ hr]
  have p := std_ok root_w.conj
  rw [star_star] at p
  exact (test_nn sym_pos alt_pos (std_ok root_w) a b d h i hi).add
    (test_nn sym_pos alt_pos p a b d h i hi)
end Fifteen
end

/- === Moment === -/

/- Evaluation of an ordinary or partially transposed monomial:
the two tests necessarily use the same moments of a pure state. -/
noncomputable section
namespace Fifteen
open Finset Matrix
variable {n : ℕ}
abbrev Conf (n : ℕ) := Seq D n
abbrev Vec (n : ℕ) := Conf n → ℂ
abbrev Word (n : ℕ) := Seq L n
abbrev Full (n : ℕ) := Seq Tri n
abbrev Sites (n : ℕ) := Equiv.Perm (Fin n)

theorem prod_form (M : Seq Mat n) :
    (∏ i, form (M i)) = ∑ a : Full n, ∑ b : Full n,
      (∏ i, M i (a i) (b i)) • pairs a b := by
  simp only [form_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.prod_smul]
  rfl

theorem observe (v : Full n → ℂ) (M : Seq Mat n) :
    linearObs v (∏ i, form (M i)) =
    ∑ π : Sites n, ∑ a : Full n, ∑ b : Full n,
      (∏ i, M i (a i) (b i)) * (star (v (a ∘ π)) * v (b ∘ π)) := by
  simp only [prod_form,map_sum,map_smul,obs_pairs,smul_eq_mul,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    enter [2,a]
    rw [sum_comm]

def copies (ψ : Vec n) (x : Full n) : ℂ :=
  ψ (fun i => (x i).1) * ψ (fun i => (x i).2.1) * ψ (fun i => (x i).2.2)

def mixedCopies (ψ : Vec n) (x : Full n) : ℂ :=
  ψ (fun i => (x i).1) * ψ (fun i => (x i).2.1) * star (ψ (fun i => (x i).2.2))

def mv (a b : Full n) : Full n := fun i => move (a i) (b i)
def transposeEq (n : ℕ) : Full n × Full n ≃ Full n × Full n where
  toFun ab := (mv ab.1 ab.2, mv ab.2 ab.1)
  invFun ab := (mv ab.1 ab.2, mv ab.2 ab.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem transfer (ψ : Vec n) (M : Seq Mat n) :
    linearObs (mixedCopies ψ) (∏ i, form (transM (M i))) =
    linearObs (copies ψ) (∏ i, form (M i)) := by
  rw [observe,observe]
  refine sum_congr rfl fun π _ => ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (transposeEq n) _ _ fun ⟨a,b⟩ => ?_
  rw [show transposeEq n (a,b) = (mv a b,mv b a) from rfl]
  dsimp only [transM,mv,move,copies,mixedCopies,Function.comp_apply]
  simp only [star_mul,star_star]
  ring

def process (g : Word n) (s : Full n) : Full n := fun i => act (g i) (s i)
def relabel (ψ : Vec n) (π : Sites n) : Vec n := fun x => ψ (x ∘ π)
def moment (ψ : Vec n) (g : Word n) : ℂ :=
  ∑ x : Full n, star (copies ψ (process g x)) * copies ψ x

def mono {A : Type} [CommMonoid A] (X : L → A) (g : Word n) : A :=
  ∏ i, X (g i)

theorem perm_delta (g : Word n) (a b : Full n) :
    (∏ i, permM (g i) (a i) (b i)) = if a = process g b then 1 else 0 := by
  by_cases h : a = process g b
  · subst a; simp [permM,process]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem mono_eval (ψ : Vec n) (g : Word n) :
    linearObs (copies ψ) (mono lin g) = ∑ π : Sites n, moment (relabel ψ π) g := by
  unfold mono lin
  rw [observe]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_comm]
  unfold moment
  refine sum_congr rfl fun x _ => ?_
  simp only [perm_delta,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true]
  rfl

theorem mix_eval (ψ : Vec n) (g : Word n) :
    linearObs (mixedCopies ψ) (mono mix g) = linearObs (copies ψ) (mono lin g) :=
  transfer ψ (fun i => permM (g i))

end Fifteen
end

/- === Trace === -/
/-! Tracing against a pure density matrix. Use full register indices
also for partial sums, so auxiliary assignments do not require casts. -/
noncomputable section
namespace Fifteen
open Finset
variable {n : ℕ}
abbrev Cut (n : ℕ) := Finset (Fin n)
def put (S : Cut n) (x y : Conf n) : Conf n := fun i => if i ∈ S then x i else y i
def agree (S : Cut n) (x y : Conf n) := ∀ i ∈ S, x i = y i
instance (S : Cut n) (x y : Conf n) : Decidable (agree S x y) :=
  inferInstanceAs (Decidable (∀ i ∈ S, x i = y i))

def Flat (ψ : Vec n) (S : Cut n) : Prop :=
  ∀ x y : Conf n, (∑ z : Conf n, ψ (put S x z) * star (ψ (put S y z))) =
    if agree S x y then 1 else 0
def Perfect (ψ : Vec n) := ∀ S : Cut n, S.card ≤ n/2 → Flat ψ S

theorem put_put (S : Cut n) (x y z : Conf n) :
    put S x (put S y z) = put S x z := by
  funext i; by_cases hi : i ∈ S <;> simp [put,hi]

theorem put_swap (S : Cut n) (x y : Conf n) :
    put S (put S x y) (put S y x) = x := by
  funext i; by_cases hi : i ∈ S <;> simp [put,hi]

theorem put_same (S : Cut n) (x : Conf n) : put S x x = x := by
  funext i; simp [put]

theorem eq_put (S : Cut n) {x y : Conf n} (h : agree S x y) (z : Conf n) :
    put S x z = put S y z := by
  funext i
  by_cases hi : i ∈ S
  · simp [put, hi, h i hi]
  · simp [put, hi]

theorem put_agree (S : Cut n) (x y : Conf n) : agree S (put S x y) x := by
  intro i hi
  simp [put,hi]

def exchange (S : Cut n) : Conf n × Conf n ≃ Conf n × Conf n where
  toFun p := (put S p.1 p.2, put S p.2 p.1)
  invFun p := (put S p.1 p.2, put S p.2 p.1)
  left_inv _ := Prod.ext (put_swap _ _ _) (put_swap _ _ _)
  right_inv _ := Prod.ext (put_swap _ _ _) (put_swap _ _ _)

theorem patch_sum (S : Cut n) (f : Conf n → ℂ) :
    ∑ x, ∑ y, f (put S x y) = (Fintype.card (Conf n) : ℂ) * (∑ x, f x) := by
  calc
    _ = ∑ x : Conf n, ∑ _y : Conf n, f x := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (exchange S) _ _ fun _ => rfl
    _ = _ := by simp [nsmul_eq_mul,mul_sum]

theorem down_flat (ψ : Vec n) {S T : Cut n} (ht : Flat ψ T) (h : S ⊆ T) : Flat ψ S := by
  intro x y
  let f := fun z => ψ (put S x z) * star (ψ (put S y z))
  have m : (Fintype.card (Conf n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ m
  rw [← patch_sum T f]
  have hp (u v w : Conf n) : put S u (put T v w) = put T (put S u v) w := by
    funext i
    by_cases hi : i ∈ S
    · simp [put,hi,h hi]
    · simp [put,hi]
  have ha (v : Conf n) : agree T (put S x v) (put S y v) ↔ agree S x y := by
    constructor
    · intro hb i hi
      simpa [put,hi] using hb i (h hi)
    · intro hb i _
      exact congrFun (eq_put S hb v) i
  unfold f
  simp_rw [hp,ht _ _,ha]
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem match_count (S : Cut n) (u : Conf n) :
    (∑ x : Conf n, if agree S x u then (1:ℂ) else 0) = 3^(n-S.card) := by
  let g (i : Fin n) (d : D) : ℂ := if i ∈ S then if d = u i then 1 else 0 else 1
  have hs (x : Conf n) :
      (if agree S x u then (1:ℂ) else 0) = ∏ i, g i (x i) := by
    split
    next h =>
      symm; apply prod_eq_one; intro i _
      by_cases hi : i ∈ S
      · simp [g,hi,h i hi]
      · simp [g,hi]
    next h =>
      unfold agree at h
      push Not at h
      obtain ⟨i,hi,hu⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [g,hi,hu])).symm
  have hg (i : Fin n) : ∑ d : D, g i d = if i ∈ S then 1 else 3 := by
    by_cases hi : i ∈ S <;> simp [g,hi,D]
  simp_rw [hs,← Fintype.prod_sum,hg]
  rw [prod_ite]
  simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ S)]

theorem evaluate (ψ : Vec n) {S : Cut n} (hs : Flat ψ S)
    (u : Conf n) (G : Conf n → ℂ)
    (hg : ∀ x y, agree S x y → G x = G y) :
    ∑ z : Conf n, ψ z * star (ψ (put S u z)) * G z =
      ((3:ℂ)^S.card)⁻¹ * G u := by
  let F := fun z => ψ z * star (ψ (put S u z)) * G z
  have row (x : Conf n) : ∑ y, F (put S x y) = (if agree S x u then (1:ℂ) else 0)*G u := by
    unfold F
    simp_rw [put_put, hg _ x (put_agree S x _)]
    rw [← sum_mul, hs]
    split
    next h => rw [hg x u h]
    next => simp
  have he : (Fintype.card (Conf n) : ℂ) = (3:ℂ)^(n-S.card) * 3^S.card := by
    rw [← pow_add, Nat.sub_add_cancel (by simpa using S.card_le_univ)]
    simp [Conf,Seq,D]
  have m : (Fintype.card (Conf n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ m
  rw [← patch_sum S F, he]
  simp_rw [row]
  rw [← sum_mul,match_count, mul_assoc,← mul_assoc ((3:ℂ)^S.card),
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (3:ℂ) ≠ 0)),one_mul]

end Fifteen
end

/- === Contract === -/

/- Contract one heavily matched ket-bra pair. Its complement is small;
on that complement the reduced matrix identifies two legs. The graph
that remains is precisely the two-copy swap on the sites in B. -/
noncomputable section
namespace Fifteen
open Finset
variable {n : ℕ} {ψ : Vec n}

def swapValue (ψ : Vec n) (S : Cut n) : ℂ :=
  ∑ x, ∑ y, ψ y * star (ψ (put S x y)) * (ψ x * star (ψ (put S y x)))

theorem Perfect.norm1 (p : Perfect ψ) : (∑ x, ψ x * star (ψ x)) = 1 := by
  have h := p ∅ (by simp) 0 0
  have he (x : Conf n) : put ∅ 0 x = x := by ext; simp [put]
  simpa [he,agree] using h

theorem swap_flat (p : Perfect ψ) (S : Cut n) (hs : S.card ≤ n/2) :
    swapValue ψ S = ((3:ℂ)^S.card)⁻¹ := by
  have hh (x : Conf n) := evaluate ψ (p S hs) x
    (fun y => ψ x * star (ψ (put S y x))) (by intro u v huv; rw [eq_put S huv])
  simp only [swapValue,hh,put_same,← mul_sum,p.norm1,mul_one]

theorem swap_exact (p : Perfect ψ) (S : Cut n) :
    swapValue ψ S = ((3:ℂ)^(min S.card (n-S.card)))⁻¹ := by
  by_cases hs : S.card ≤ n/2
  · rw [min_eq_left (by omega)]
    exact swap_flat p S hs
  have he (x y) : put Sᶜ x y = put S y x := by
    funext i; simp [put,ite_not]
  have h : swapValue ψ S = swapValue ψ Sᶜ := by
    unfold swapValue
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [he,he]; ring
  rw [h,swap_flat p Sᶜ (by rw [card_compl, Fintype.card_fin]; omega),
    card_compl,Fintype.card_fin,min_eq_right (by omega)]

def openLeg (l : L) : Bool :=
  match l with
  | .id | .ab => false
  | _ => true

def leftSwap (l : L) : Bool :=
  match l with
  | .ab | .rot | .rev => true
  | _ => false

def exposed (g : Word n) : Cut n := univ.filter (fun i => openLeg (g i))
def swapped (g : Word n) : Cut n := univ.filter (fun i => leftSwap (g i))

def source (g : Word n) (x y : Conf n) : Conf n := fun i =>
  match g i with
  | .rot | .bc => y i
  | _ => x i

def boardEquiv (n : ℕ) : Conf n × Conf n × Conf n ≃ Full n where
  toFun p := fun i => (p.1 i,p.2.1 i,p.2.2 i)
  invFun v := (fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def first (g : Word n) (x y z : Conf n) : Conf n :=
  fun i => (act (g i) (x i,y i,z i)).1
def second (g : Word n) (x y z : Conf n) : Conf n :=
  fun i => (act (g i) (x i,y i,z i)).2.1

theorem mem_exposed (g : Word n) (i : Fin n) : i ∈ exposed g ↔ openLeg (g i) = true :=
  (mem_filter (p:=fun j => openLeg (g j) = true)).trans (and_iff_right (mem_univ _))

theorem mem_swapped (g : Word n) (i : Fin n) : i ∈ swapped g ↔ leftSwap (g i) = true :=
  (mem_filter (p:=fun j => leftSwap (g j) = true)).trans (and_iff_right (mem_univ _))

theorem third (g : Word n) (x y z : Conf n) :
    (fun i => (act (g i) (x i,y i,z i)).2.2) = put (exposed g) (source g x y) z := by
  funext i
  cases e : g i <;> simp [put, source,mem_exposed,e,openLeg,act]

theorem splice_fst (g : Word n) (x y : Conf n) :
    first g x y (source g x y) = put (swapped g) y x := by
  funext i; cases e : g i <;> simp [first,put,source,mem_swapped,e,leftSwap,act]
theorem splice_snd (g : Word n) (x y : Conf n) :
    second g x y (source g x y) = put (swapped g) x y := by
  funext i; cases e : g i <;> simp [second,put,source,mem_swapped,e,leftSwap,act]

theorem contract (p : Perfect ψ) (g : Word n) (h : (exposed g).card ≤ n/2) :
    moment ψ g = ((3:ℂ)^(exposed g).card)⁻¹ * swapValue ψ (swapped g) := by
  unfold moment swapValue
  rw [← (boardEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let G (z : Conf n) := ψ x * ψ y * star (ψ (first g x y z)) * star (ψ (second g x y z))
  have hg (u v) (hu : agree (exposed g) u v) : G u = G v := by
    have he (i : Fin n) (e : openLeg (g i) = true) : u i = v i :=
      hu i (mem_filter.mpr ⟨mem_univ _,e⟩)
    have f : first g x y u = first g x y v := by
      funext i; cases e : g i <;> simp [first,e,act] <;> exact he i (by rw [e];rfl)
    have s : second g x y u = second g x y v := by
      funext i; cases e : g i <;> simp [second,e,act] <;> exact he i (by rw [e];rfl)
    unfold G; rw [f,s]
  refine Eq.trans ?_ ((evaluate ψ (p _ h) (source g x y) G hg).trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    change star (ψ (first g x y z) * ψ (second g x y z) *
      ψ (fun i => (act (g i) (x i,y i,z i)).2.2)) *
      (ψ x * ψ y * ψ z) = _
    rw [third]
    unfold G
    simp only [star_mul]; ring
  · unfold G
    rw [splice_fst,splice_snd]; ring

theorem moment_exact (p : Perfect ψ) (g : Word n) (h : (exposed g).card ≤ n/2) :
    moment ψ g = ((3:ℂ)^((exposed g).card + min (swapped g).card (n-(swapped g).card)))⁻¹ := by
  rw [contract p g h, swap_exact p, pow_add, mul_inv]

end Fifteen
end

/- === Symm === -/

noncomputable section
namespace Fifteen
open Finset
variable {n : ℕ}

def invL : L → L
 | .rot => .rev | .rev => .rot | x => x
def leftR : L → L
 | .id => .rot | .rot => .rev | .rev => .id
 | .ab => .ac | .ac => .bc | .bc => .ab
def rightS : L → L
 | .id => .ab | .rot => .ac | .rev => .bc
 | .ab => .id | .ac => .rot | .bc => .rev
def inv01 : L → L
 | .id => .rot | .rot => .id | x => x

theorem process_inv (g : Word n) (x : Full n) :
    process (invL ∘ g) (process g x) = x := by
  funext i
  change act (invL (g i)) (act (g i) (x i)) = _
  cases g i <;> rfl

def rewire (g : Word n) : Full n ≃ Full n where
  toFun := process g
  invFun := process (invL ∘ g)
  left_inv := process_inv g
  right_inv x := by
    funext i
    change act (g i) (act (invL (g i)) (x i)) = _
    cases g i <;> rfl

theorem inv_moment (ψ : Vec n) (g : Word n) :
    moment ψ (invL ∘ g) = star (moment ψ g) := by
  unfold moment
  rw [star_sum]
  symm
  refine Fintype.sum_equiv (rewire g) _ _ fun x => ?_
  rw [show rewire g x = process g x from rfl, process_inv,star_mul,star_star]

theorem cycle_moment (ψ : Vec n) (g : Word n) :
    moment ψ (leftR ∘ g) = moment ψ g := by
  have e (x : Full n) :
      process (leftR ∘ g) x = fun i => act .rot (process g x i) := by
    funext i
    change act (leftR (g i)) (x i) = act .rot (act (g i) (x i))
    cases g i <;> rfl
  have r (y : Full n) :
      copies ψ (fun i => act .rot (y i)) = copies ψ y := by
    simp only [copies,act]; ring
  refine sum_congr rfl fun x _ => ?_
  rw [e,r]

theorem shift_moment (ψ : Vec n) (g : Word n) :
    moment ψ (rightS ∘ g) = moment ψ g := by
  let b : Word n := fun _ => .ab
  have e (x : Full n) : process (rightS ∘ g) x = process g (process b x) := by
    funext i
    change act (rightS (g i)) (x i) = act (g i) (act .ab (x i))
    cases g i <;> rfl
  have r (y : Full n) : copies ψ (process b y) = copies ψ y := by
    simp only [copies,process,b,act]; ring
  refine Fintype.sum_equiv (rewire b) _ _ fun x => ?_
  rw [show rewire b x = process b x from rfl,e,r]

theorem other_moment (ψ : Vec n) (g : Word n) :
    (moment ψ (inv01 ∘ g)).re = (moment ψ g).re := by
  have e : inv01 ∘ g = leftR ∘ (leftR ∘ (invL ∘ (leftR ∘ g))) := by
    funext i; simp only [Function.comp_apply]; cases g i <;> rfl
  rw [e,cycle_moment,cycle_moment, inv_moment,cycle_moment]
  simp

def val (ψ : Vec n) (p : R Tri) : ℝ := (linearObs (copies ψ) p).re
def ValInv (ψ : Vec n) (f : L → L) :=
  ∀ g : Word n, val ψ (mono (lin ∘ f) g) = val ψ (mono lin g)

theorem mono_comp {A : Type} [CommMonoid A] (X : L → A) (f : L → L) (g : Word n) :
    mono (X ∘ f) g = mono X (f ∘ g) := rfl

theorem obs_sum (ψ : Vec n) (g : Word n) :
    val ψ (mono lin g) = ∑ π : Sites n, (moment (relabel ψ π) g).re := by
  unfold val
  rw [mono_eval,Complex.re_sum]

theorem vInv {f : L → L}
    (he : ∀ (ψ : Vec n) (g : Word n), (moment ψ (f ∘ g)).re = (moment ψ g).re)
    (ψ : Vec n) : ValInv ψ f := by
  intro g
  rw [mono_comp,obs_sum,obs_sum]
  exact sum_congr rfl fun π _ => he (relabel ψ π) g

theorem vInv12 (ψ : Vec n) : ValInv ψ invL :=
  vInv (fun _ _ => by rw [inv_moment];simp) ψ
theorem vInv01 (ψ : Vec n) : ValInv ψ inv01 := vInv other_moment ψ
theorem vShift (ψ : Vec n) : ValInv ψ rightS :=
  vInv (fun _ _ => by rw [shift_moment]) ψ

end Fifteen
end

/- === Counts === -/

noncomputable section
namespace Fifteen
open Finset
variable {n : ℕ} {A : Type}
abbrev Three := ℕ × ℕ × ℕ
abbrev Six := Three × Three

def wt (c : Six) := c.1.1 + c.1.2.1 + c.1.2.2 + c.2.1 + c.2.2.1 + c.2.2.2

def m6 [CommMonoid A] (X : L → A) (c : Six) : A :=
  X .id^c.1.1 * X .rot^c.1.2.1 * X .rev^c.1.2.2 *
  X .ab^c.2.1 * X .ac^c.2.2.1 * X .bc^c.2.2.2

def letters (c : Six) : List L :=
  List.replicate c.1.1 .id ++ List.replicate c.1.2.1 .rot ++ List.replicate c.1.2.2 .rev ++
  List.replicate c.2.1 .ab ++ List.replicate c.2.2.1 .ac ++ List.replicate c.2.2.2 .bc

def loose (c : Six) := c.1.2.1 + c.1.2.2 + c.2.2.1 + c.2.2.2
def turns (c : Six) := c.1.2.1 + c.1.2.2 + c.2.1

theorem make_word (c : Six) (hc : wt c = n) :
    ∃ g : Word n, (∀ X : L → R Tri, mono X g = m6 X c) ∧
      (exposed g).card = loose c ∧ (swapped g).card = turns c := by
  have h : (letters c).length = n := by simpa [letters,wt,add_assoc] using hc
  clear hc
  subst n
  refine ⟨(letters c).get, ?_, ?_, ?_⟩
  · intro X
    unfold mono
    rw [← Fin.prod_ofFn, List.ofFn_comp', List.ofFn_get]
    simp [letters,m6,mul_assoc]
  · rw [exposed, ←mul_one (Finset.card _), ←smul_eq_mul, ←sum_const, sum_filter, ← Fin.sum_ofFn]
    have m : (fun i => if openLeg ((letters c).get i) then 1 else 0) =
        (fun t => if openLeg t then (1:ℕ) else 0) ∘ ((letters c).get) := rfl
    rw [m,← List.map_ofFn,List.ofFn_get]
    simp [letters, List.sum_replicate, loose,openLeg,add_assoc]
  · rw [swapped, ←mul_one (Finset.card _), ←smul_eq_mul, ←sum_const, sum_filter, ← Fin.sum_ofFn]
    have m : (fun i => if leftSwap ((letters c).get i) then 1 else 0) =
        (fun t => if leftSwap t then (1:ℕ) else 0) ∘ ((letters c).get) := rfl
    rw [m,← List.map_ofFn,List.ofFn_get]
    simp [letters, List.sum_replicate, turns,leftSwap,add_assoc]

def value (ψ : Vec n) (c : Six) : ℝ := val ψ (m6 lin c)

theorem morph (ψ : Vec n) {f} (hf : ValInv ψ f) {c : Six} (hc : wt c = n) :
    val ψ (m6 (lin ∘ f) c) = value ψ c := by
  obtain ⟨g,hg,_⟩ := make_word c hc
  rw [value,← hg,← hg,hf g]

theorem mixed_value (ψ : Vec n) (c : Six) (hc : wt c = n) :
    (linearObs (mixedCopies ψ) (m6 mix c)).re = value ψ c := by
  obtain ⟨g,hg,_⟩ := make_word c hc
  rw [value,val,←hg,←hg,mix_eval]

theorem value_flat (ψ : Vec n) (p : ∀ π, Perfect (relabel ψ π))
    (c : Six) (hc : wt c = n) (h : loose c ≤ n/2) :
    value ψ c = (Fintype.card (Sites n) : ℝ) *
      ((3:ℝ)^(loose c + min (turns c) (n-turns c)))⁻¹ := by
  obtain ⟨g,hg,h1,h2⟩ := make_word c hc
  rw [value,←hg,obs_sum]
  have he (π : Sites n) := moment_exact (p π) g (by omega)
  simp_rw [he,h1,h2]
  rw [sum_const,card_univ,nsmul_eq_mul]
  rw [← Complex.ofReal_ofNat, ←Complex.ofReal_pow,←Complex.ofReal_inv,Complex.ofReal_re]
end Fifteen
end

/- === Canon === -/
noncomputable section
namespace Fifteen
variable {n : ℕ}

def cmp01 (u : Three) := if u.1 < u.2.1 then (u.2.1,u.1,u.2.2) else u
def cmp12 (u : Three) := if u.2.1 < u.2.2 then (u.1,u.2.2,u.2.1) else u
def sort3 (u : Three) := cmp12 (cmp01 (cmp12 u))
def index3 (u : Three) := u.1 * 256 + u.2.1 * 16 + u.2.2
def key (c : Six) : Six :=
  let x := sort3 c.1
  let y := sort3 c.2
  if index3 x < index3 y then (y,x) else (x,y)

def MassEq (ψ : Vec n) (c z : Six) := wt z = n ∧ value ψ z = value ψ c

section
variable {A : Type} [CommMonoid A] (X : L → A)
theorem mon01 (a b c : ℕ) (y : Three) :
    m6 X ((b,a,c),y) = m6 (X ∘ inv01) ((a,b,c),y) := by
  simp only [m6,Function.comp_apply,inv01]
  ac_rfl
theorem mon12 (a b c : ℕ) (y : Three) :
    m6 X ((a,c,b),y) = m6 (X ∘ invL) ((a,b,c),y) := by
  simp only [m6,Function.comp_apply,invL]
  ac_rfl
theorem monS (x y : Three) :
    m6 X (y,x) = m6 (X ∘ rightS) (x,y) := by
  simp only [m6,Function.comp_apply,rightS]
  ac_rfl
end

theorem cmp_eq (ψ : Vec n) (x y : Three) (h : wt (x,y) = n) :
    MassEq ψ (x,y) (cmp01 x,y) ∧ MassEq ψ (x,y) (cmp12 x,y) := by
  rcases x with ⟨a,b,c⟩
  constructor
  · simp only [cmp01]
    split
    · have he := morph ψ (vInv01 ψ) h
      refine ⟨by simp only [wt] at h ⊢; omega,?_⟩
      exact (congrArg (val ψ) (mon01 lin a b c y)).trans he
    · exact ⟨h,rfl⟩
  · simp only [cmp12]
    split
    · have he := morph ψ (vInv12 ψ) h
      refine ⟨by simp only [wt] at h ⊢; omega,?_⟩
      exact (congrArg (val ψ) (mon12 lin a b c y)).trans he
    · exact ⟨h,rfl⟩

theorem shift_eq (ψ : Vec n) (x y : Three) (h : wt (x,y) = n) :
    MassEq ψ (x,y) (y,x) := by
  refine ⟨by simp only [wt] at *; omega,?_⟩
  exact (congrArg (val ψ) (monS lin x y)).trans (morph ψ (vShift ψ) h)

theorem MassEq.trans {ψ : Vec n} {c d e : Six} (p : MassEq ψ c d) (q : MassEq ψ d e) :
    MassEq ψ c e := ⟨q.1,q.2.trans p.2⟩

theorem sort_eq (ψ : Vec n) (x y : Three) (h : wt (x,y) = n) :
    MassEq ψ (x,y) (sort3 x,y) := by
  have h1 := (cmp_eq ψ x y h).2
  have h2 := (cmp_eq ψ _ _ h1.1).1
  exact (h1.trans h2).trans (cmp_eq ψ _ _ h2.1).2

theorem key_eq (ψ : Vec n) (c : Six) (h : wt c = n) :
    MassEq ψ c (key c) := by
  obtain ⟨x,y⟩ := c
  have h1 := sort_eq ψ x y h
  have h2 := shift_eq ψ _ _ h1.1
  have h3 := sort_eq ψ _ _ h2.1
  have he := h1.trans (h2.trans h3)
  simp only [key]
  split
  · exact he
  exact he.trans (shift_eq ψ _ _ h3.1)
end Fifteen
end

/- === Split === -/
/- The public problem uses first-block marginals after every permutation.
This file takes them to the all-small-subsets condition used in the proof. -/
noncomputable section
namespace Fifteen
open Finset
variable {n m k : ℕ} {ψ : Vec n}

theorem relabel_flat {S T : Cut n} (π : Sites n) (hp : ∀ i, π i ∈ S ↔ i ∈ T)
    (ht : Flat ψ T) : Flat (relabel ψ π) S := by
  intro x y
  have he (u v : Conf n) : put S u v ∘ π = put T (u ∘ π) (v ∘ π) := by
    funext i
    simp [put,hp]
  have ha : agree S x y ↔ agree T (x ∘ π) (y ∘ π) := by
    constructor
    · exact fun h i hi => h _ ((hp i).mpr hi)
    · intro h i hi
      obtain ⟨j,rfl⟩ := π.surjective i
      exact h _ ((hp j).mp hi)
  rw [if_congr ha rfl rfl,← ht]
  unfold relabel
  simp_rw [he]
  let τ : Conf n ≃ Conf n := Equiv.arrowCongr π.symm (Equiv.refl D)
  exact Fintype.sum_equiv τ _ _ fun _ => rfl

theorem relabel_join (ψ : Vec n) (π σ : Sites n) :
    relabel (relabel ψ π) σ = relabel ψ (π.trans σ) := rfl

theorem every_cut (T : Cut n) (hc : T.card = n/2)
    (h : ∀ π, Flat (relabel ψ π) T) : Perfect ψ := by
  intro S hs
  obtain ⟨U,hsu,hu⟩ := exists_superset_card_eq hs (by rw [Fintype.card_fin]; omega)
  let e : {i // i ∈ T} ≃ {i // i ∈ U} :=
    Fintype.equivOfCardEq (by simpa using hc.trans hu.symm)
  have hp (i : Fin n) : e.extendSubtype i ∈ U ↔ i ∈ T := by
    constructor
    · exact fun z => by_contra fun ne => e.extendSubtype_not_mem i ne z
    · intro z; rw [e.extendSubtype_apply_of_mem i z]; exact (e ⟨i,z⟩).property
  have he := relabel_flat _ hp (h e.extendSubtype.symm)
  rw [relabel_join,Equiv.symm_trans_self] at he
  exact down_flat ψ he hsu

def front (m k : ℕ) : Cut (m+k) := image (Fin.castAdd k) (univ : Finset (Fin m))
def fstPart (x : Conf (m+k)) : Conf m := fun i => x (Fin.castAdd k i)

theorem front_card (m k) : (front m k).card = m := by
  rw [front,card_image_of_injective _ (Fin.castAdd_injective m k), card_univ,Fintype.card_fin]

theorem put_front (x : Conf (m+k)) (u : Conf m) (v : Conf k) :
    put (front m k) x (Fin.append u v) = Fin.append (fstPart x) v := by
  refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
  · have hi : Fin.castAdd k i ∈ front m k := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    simp only [put,hi, if_true, Fin.append_left, fstPart]
  · have hj : Fin.natAdd m j ∉ front m k := by
      intro h
      obtain ⟨a,_,ha⟩ := mem_image.mp h
      have hh := congrArg Fin.val ha
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      omega
    simp only [put,hj, if_false, Fin.append_right]

theorem agree_front (x y : Conf (m+k)) :
    agree (front m k) x y ↔ fstPart x = fstPart y := by
  constructor
  · exact fun h => funext fun i => h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · intro h i hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact congrFun h i

def FirstMixed (ψ : Vec (m+k)) : Prop :=
  ∀ x y : Conf m, ∑ v : Conf k, ψ (Fin.append x v) * star (ψ (Fin.append y v)) =
    ((Fintype.card (Conf m) : ℂ))⁻¹ * (if x=y then 1 else 0)

theorem first_flat (v : Vec (m+k)) (h : FirstMixed (m:=m) (k:=k) v) :
    Flat v (front m k) := by
  intro x y
  rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  change (∑ u : Conf m, ∑ w : Conf k, v (put (front m k) x (Fin.append u w)) *
    star (v (put (front m k) y (Fin.append u w)))) = _
  simp_rw [put_front,h _ _,agree_front]
  have hh : (Fintype.card (Conf m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,mul_inv_cancel₀ hh,one_mul]

theorem perfect15 {v : Vec 15} (h : ∀ π, FirstMixed (m:=7) (k:=8) (relabel v π)) :
    ∀ π, Perfect (relabel v π) := by
  intro π
  apply every_cut (front 7 8) (front_card _ _)
  intro σ
  rw [relabel_join]
  exact first_flat _ (h _)

end Fifteen
end

/- === Bridge === -/

/- Bridge to the public Formal Conjectures definition of ExistsAME.
No use is made of the other entries in the benchmark. -/
noncomputable section
namespace Fifteen
open OpenQuantumProblem35

theorem pack78 (x : Conf 7) (y : Conf 8) :
    combineFirst (n:=15) 7 (by decide) x y = Fin.append x y := by
  refine funext (@Fin.addCases 7 8 _ (fun i => ?_) (fun j => ?_))
  · rw [Fin.append_left]
    exact combineFirst_leftIndex (n:=15) (m:=7) (by decide) x y i
  · rw [Fin.append_right]
    exact combineFirst_rightIndex (n:=15) (m:=7) (by decide) x y j

theorem map_problem (ex : OpenQuantumProblem35.ExistsAME 15 3) :
    ∃ v : Vec 15, ∀ π, Perfect (relabel v π) := by
  obtain ⟨ψ,_,h⟩ := ex
  refine ⟨fun x => ψ x,perfect15 ?_⟩
  intro π x y
  have he := congrFun (congrFun (h π) x) y
  change reducedDensityFirst (n:=15) (d:=3) 7 (by decide) (permuteState π ψ) x y =
    maximallyMixed 7 3 x y at he
  simp only [reducedDensityFirst,pack78,permuteState_apply,maximallyMixed,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at he
  exact he
end Fifteen
end

/- === Positive === -/

noncomputable section
namespace Fifteen
variable {A : Type} [CommRing A]

def Upoly (X : L → A) :=
  ((23160 : ℕ) : A) * Urow X 1 14 0 0 0 +
  ((511168 : ℕ) : A) * Urow X 0 13 1 0 0 +
  ((139048 : ℕ) : A) * Urow X 1 12 0 2 1 +
  ((3682224 : ℕ) : A) * Urow X 0 11 1 2 1 +
  ((1511328 : ℕ) : A) * Urow X 0 12 0 3 0 +
  ((53941888 : ℕ) : A) * Urow X 0 10 1 3 0 +
  ((344344 : ℕ) : A) * Urow X 1 10 0 4 2 +
  ((5205200 : ℕ) : A) * Urow X 0 9 1 4 2 +
  ((2602600 : ℕ) : A) * Urow X 1 9 0 5 1 +
  ((30654624 : ℕ) : A) * Urow X 0 8 1 5 1 +
  ((50618568 : ℕ) : A) * Urow X 0 9 0 6 0 +
  ((10100376 : ℕ) : A) * Urow X 0 7 0 8 1

theorem Unonnegative : NN 15 (Upoly lin) := by
  unfold Upoly
  have h0 := (Urow_nn 1 14 0 0 0 (by decide) (by decide)).scale 23160
  have h1 := (Urow_nn 0 13 1 0 0 (by decide) (by decide)).scale 511168
  have h2 := (Urow_nn 1 12 0 2 1 (by decide) (by decide)).scale 139048
  have h3 := (Urow_nn 0 11 1 2 1 (by decide) (by decide)).scale 3682224
  have h4 := (Urow_nn 0 12 0 3 0 (by decide) (by decide)).scale 1511328
  have h5 := (Urow_nn 0 10 1 3 0 (by decide) (by decide)).scale 53941888
  have h6 := (Urow_nn 1 10 0 4 2 (by decide) (by decide)).scale 344344
  have h7 := (Urow_nn 0 9 1 4 2 (by decide) (by decide)).scale 5205200
  have h8 := (Urow_nn 1 9 0 5 1 (by decide) (by decide)).scale 2602600
  have h9 := (Urow_nn 0 8 1 5 1 (by decide) (by decide)).scale 30654624
  have h10 := (Urow_nn 0 9 0 6 0 (by decide) (by decide)).scale 50618568
  have h11 := (Urow_nn 0 7 0 8 1 (by decide) (by decide)).scale 10100376
  exact (((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11)

def Mpoly (X : L → A) :=
  ((8078616 : ℕ) : A) * Mrow X 0 3 0 12 5 +
  ((17671446 : ℕ) : A) * Mrow X 0 1 1 12 6 +
  ((2677374 : ℕ) : A) * Mrow X 0 2 0 13 6 +
  ((244215 : ℕ) : A) * Mrow X 1 0 0 14 7

theorem Mnonnegative : NN 15 (Mpoly mix) := by
  unfold Mpoly
  have h0 := (Mrow_nn 0 3 0 12 5 (by decide)).scale 8078616
  have h1 := (Mrow_nn 0 1 1 12 6 (by decide)).scale 17671446
  have h2 := (Mrow_nn 0 2 0 13 6 (by decide)).scale 2677374
  have h3 := (Mrow_nn 1 0 0 14 7 (by decide)).scale 244215
  exact (((h0.add h1).add h2).add h3)

def score (ψ : Vec 15) : ℝ :=
    val ψ (Upoly lin) + (linearObs (mixedCopies ψ) (Mpoly mix)).re

theorem certificate_nonneg (ψ : Vec 15) : 0 ≤ score ψ :=
  add_nonneg (Unonnegative (copies ψ)) (Mnonnegative (mixedCopies ψ))

end Fifteen
end

/- === Sparse === -/
/- Integer polynomial evaluator. Sortedness affects cost, never correctness. -/
namespace Fifteen
namespace Calc
abbrev Term := Six × ℤ
abbrev Pol := List Term

def idx (u : Six) := index3 u.1 * 4096 + index3 u.2

def plus3 (x y : Three) : Three :=
 (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def plus (x y : Six) : Six := (plus3 x.1 y.1, plus3 x.2 y.2)

def scale (x : Term) : Pol → Pol
 | [] => []
 | y :: ys => (plus x.1 y.1, x.2*y.2) :: scale x ys

def merge : Pol → Pol → Pol
 | [] => id
 | a :: as => go a as (merge as)
where
 go (a : Term) (as : Pol) (more : Pol → Pol) : Pol → Pol
 | [] => a :: as
 | b :: bs =>
   if idx a.1 < idx b.1 then a :: more (b :: bs)
   else if a.1 == b.1 then (a.1,a.2+b.2) :: more bs
   else b :: go a as more bs

def times (g : Pol) : Pol → Pol
 | [] => []
 | x::xs => merge (scale x g) (times g xs)


def zeroKey : Six := ((0,0,0),(0,0,0))
def lit (a : ℤ) : Pol := [(zeroKey,a)]
def var (u : Six) : Pol := [(u,1)]
def X : L → Pol
 | .id => var ((1,0,0),(0,0,0))
 | .rot => var ((0,1,0),(0,0,0))
 | .rev => var ((0,0,1),(0,0,0))
 | .ab => var ((0,0,0),(1,0,0))
 | .ac => var ((0,0,0),(0,1,0))
 | .bc => var ((0,0,0),(0,0,1))
def mulC (k : ℤ) : Pol → Pol
 | [] => []
 | y :: ys => (y.1,k*y.2) :: mulC k ys
def sub (p q : Pol) := merge p (mulC (-1) q)
def rep (x z : Pol) : ℕ → Pol
 | 0 => z
 | n+1 => times (rep x z n) x
def power (x : Pol) := rep x (lit 1)

section
variable {A : Type} [CommRing A] (v : Six → A)

def linSum (v : Six → A) (p : Pol) := (p.map (fun t => (t.2 : A)*v t.1)).sum

theorem lin_cons (x : Term) (p : Pol) :
    linSum v (x::p) = x.2*v x.1 + linSum v p := by simp [linSum]

theorem lin_merge (p q : Pol) :
    linSum v (merge p q) = linSum v p + linSum v q := by
  induction p generalizing q with
  | nil => simp [merge,linSum]
  | cons a ps hp =>
    change linSum v (merge.go a ps (merge ps) q) = _
    induction q with
    | nil => simp [merge.go,linSum]
    | cons b qs hq =>
      rw [merge.go]
      split
      · rw [lin_cons, hp,lin_cons _ a]; ring
      split
      next h =>
        have he := beq_iff_eq.mp h
        rw [lin_cons,hp,lin_cons _ a, lin_cons _ b]
        simp only [Int.cast_add, he];ring
      · rw [lin_cons,hq,lin_cons _ b];ring

theorem lin_mulC (k : ℤ) (p : Pol) :
    linSum v (mulC k p) = k * linSum v p := by
  induction p with
  | nil => simp [mulC,linSum]
  | cons a p ih =>
    rw [mulC,lin_cons,ih,lin_cons _ a]
    simp only [Int.cast_mul]
    ring

theorem lin_sub (p q : Pol) : linSum v (sub p q) = linSum v p - linSum v q := by
  rw [sub,lin_merge,lin_mulC];simp;ring

def atX (ξ : L → A) (p : Pol) : A := linSum (m6 ξ) p

theorem m6plus (ξ : L → A) (x y : Six) : m6 ξ (plus x y) = m6 ξ x * m6 ξ y := by
  simp only [m6,plus,plus3,pow_add]
  ring

variable (ξ : L → A)
@[simp] theorem at_merge (p q) : atX ξ (merge p q) = atX ξ p + atX ξ q :=
  lin_merge _ _ _
@[simp] theorem at_sub (p q) : atX ξ (sub p q) = atX ξ p - atX ξ q := lin_sub _ _ _
@[simp] theorem at_mulC (k p) : atX ξ (mulC k p) = k * atX ξ p := lin_mulC _ _ _
@[simp] theorem at_lit (k) : atX ξ (lit k) = (k : A) := by
  simp [lit,atX,linSum,m6,zeroKey]
@[simp] theorem at_var (i) : atX ξ (X i) = ξ i := by
  cases i <;> simp [X,var,atX,linSum,m6]

theorem at_scale (a : Term) (p : Pol) :
    atX ξ (scale a p) = (a.2:A)*m6 ξ a.1*atX ξ p := by
  unfold atX
  induction p with
  | nil => simp [linSum,scale]
  | cons b p ih =>
    rw [scale,lin_cons,ih,lin_cons _ b]
    simp only [m6plus, Int.cast_mul]
    ring

@[simp] theorem at_times (p q) : atX ξ (times p q) = atX ξ p * atX ξ q := by
  induction q with
  | nil => simp [atX,linSum,times]
  | cons b q ih =>
    rw [times,at_merge,at_scale,ih]
    change _ = _ * linSum (m6 ξ) (b::q)
    rw [lin_cons]
    unfold atX; ring

@[simp] theorem at_rep (x z n) : atX ξ (rep x z n) = (atX ξ x)^n * atX ξ z := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,at_times,ih,pow_succ];ring
@[simp] theorem at_power (x n) : atX ξ (power x n) = (atX ξ x)^n := by
  simp [power]

end
end Calc
end Fifteen

/- === Emit === -/
namespace Fifteen.Calc

/- Carry powers of the sign projector in Horner order, so the large
intermediate products all have one linear factor. -/

def discP (x y z : Pol) :=
  sub (sub (sub (merge (merge (power x 2) (power y 2)) (power z 2))
    (times x y)) (times y z)) (times x z)

def cubeP (x y z : Pol) :=
  times (times (sub (sub (mulC 2 x) y) z) (sub (sub (mulC 2 y) x) z))
    (sub (sub (mulC 2 z) x) y)

def leadP (r : ℕ) (u d : Pol) :=
  if r=0 then lit 2 else if r=3 then u else sub (power u 2) (mulC 2 (power d 3))

def sumPart (h i : ℕ) (x y : Pol) : ℕ → Pol
 | 0 => []
 | t+1 => merge (sumPart h i x y t)
     (mulC ((Nat.choose i t : ℤ) * Nat.choose (h-i) (i-t))
       (rep x (power y (i-t)) t))

def diagP (h i : ℕ) (x y : Pol) :=
  mulC (Nat.choose h i) (sumPart h i x y (i+1))

def xsum := merge (merge (X .id) (X .rot)) (X .rev)
def ysum := merge (merge (X .ab) (X .ac)) (X .bc)
def P := merge xsum ysum
def Q := sub xsum ysum
def D1 := discP (X .id) (X .rot) (X .rev)
def D2 := discP (X .ab) (X .ac) (X .bc)
def W := cubeP (X .id) (X .rot) (X .rev)

def uBlock (a d h i : ℕ) : Pol :=
  rep P (rep (sub D1 D2)
    (times (leadP (h-2*i) W D1) (diagP h i D1 D2)) d) a

def mP := sub (sub (mulC 4 (merge (X .id) (X .ab))) (merge (X .ac) (X .bc)))
  (merge (X .rot) (X .rev))
def mQ := merge (sub (mulC 2 (sub (X .id) (X .ab))) (merge (X .ac) (X .bc)))
  (merge (X .rot) (X .rev))
def dL := times (X .ac) (X .bc)
def dR := times (X .rot) (X .rev)
def mBlock (a b d h i : ℕ) : Pol :=
  mulC 2 (rep mP (rep mQ (rep (sub dL dR)
    (rep (X .ac) (diagP h i dL dR) (h-2*i)) d) b) a)

open Finset
variable {A : Type} [CommRing A] (ξ : L → A)
theorem at_disc (x y z : Pol) : atX ξ (discP x y z) =
    disc (atX ξ x) (atX ξ y) (atX ξ z) := by
  simp only [discP,at_sub,at_merge,at_power,at_times,disc]
theorem at_cube (x y z : Pol) : atX ξ (cubeP x y z) =
    cubic (atX ξ x) (atX ξ y) (atX ξ z) := by
  simp only [cubeP,at_sub,at_times,at_mulC,Int.cast_ofNat,cubic]
theorem at_lead (r : ℕ) (u d : Pol) : atX ξ (leadP r u d) =
    lead r (atX ξ u) (atX ξ d) := by
  unfold leadP lead
  split_ifs <;> simp

theorem at_diag (h i : ℕ) (x y : Pol) :
    atX ξ (diagP h i x y) = sumD h i (atX ξ x) (atX ξ y) := by
  have hs (n : ℕ) : atX ξ (sumPart h i x y n) =
      ∑ t ∈ range n, (Nat.choose i t : A) * (Nat.choose (h-i) (i-t) : A) *
        (atX ξ x)^t * (atX ξ y)^(i-t) := by
    induction n with
    | zero => simp [sumPart,atX,linSum]
    | succ n ih =>
      rw [sumPart,at_merge,ih,at_mulC,at_rep,at_power, sum_range_succ]
      push_cast; ring
  rw [diagP,at_mulC,hs,Int.cast_natCast,sumD]

theorem at_P : atX ξ P = rotSum ξ + refSum ξ := by
  simp only [P,xsum,ysum,rotSum,refSum,at_merge,at_var]
theorem at_Q : atX ξ Q = rotSum ξ - refSum ξ := by
  simp only [Q,xsum,ysum,rotSum,refSum,at_merge,at_sub,at_var]

theorem uBlock_eq (a b d h i : ℕ) : Urow ξ a b d h i =
    (atX ξ Q)^b * atX ξ (uBlock a d h i) := by
  simp only [uBlock,at_Q,at_rep,at_P,at_times,at_sub,at_lead,at_diag,D1,D2,W,
    at_disc,at_cube,at_var,Urow,dx,dy,wx]
  ring

theorem at_mBlock (a b d h i : ℕ) : atX ξ (mBlock a b d h i) = Mrow ξ a b d h i := by
  simp only [mBlock,at_mulC,at_rep,at_sub,at_diag,mP,mQ,at_merge,dL,dR,
    at_times,at_var,Int.cast_ofNat,Mrow,test,dicke,both,Bool.false_eq_true,
    if_true,if_false,mixedP,mixedQ]
  ring

def u14 := mulC 23160 (uBlock 1 0 0 0)
def u13 := merge (times u14 Q) (mulC 511168 (uBlock 0 1 0 0))
def u12 := merge (merge (times u13 Q) (mulC 139048 (uBlock 1 0 2 1))) (mulC 1511328 (uBlock 0 0 3 0))
def u11 := merge (times u12 Q) (mulC 3682224 (uBlock 0 1 2 1))
def u10 := merge (merge (times u11 Q) (mulC 53941888 (uBlock 0 1 3 0))) (mulC 344344 (uBlock 1 0 4 2))
def u9 := merge (merge (merge (times u10 Q) (mulC 5205200 (uBlock 0 1 4 2))) (mulC 2602600 (uBlock 1 0 5 1))) (mulC 50618568 (uBlock 0 0 6 0))
def u8 := merge (times u9 Q) (mulC 30654624 (uBlock 0 1 5 1))
def u7 := merge (times u8 Q) (mulC 10100376 (uBlock 0 0 8 1))

def mBase := merge (merge (merge (mulC 8078616 (mBlock 0 3 0 12 5))
  (mulC 17671446 (mBlock 0 1 1 12 6)))
  (mulC 2677374 (mBlock 0 2 0 13 6)))
  (mulC 244215 (mBlock 1 0 0 14 7))
theorem at_mBase : atX ξ mBase = Mpoly ξ := by
  simp only [mBase,at_merge,at_mulC,at_mBlock,Mpoly,Int.cast_ofNat,Nat.cast_ofNat]

theorem at_uBase : atX ξ (rep Q u7 7) = Upoly ξ := by
  simp only [Upoly,at_rep,u7,u8,u9,u10,u11,u12,u13,u14,at_merge,at_mulC,at_times,
    uBlock_eq,Int.cast_ofNat,Nat.cast_ofNat]
  ring
end Fifteen.Calc

/- === Degree === -/
/- Evaluation is zero off the homogeneous component selected by the number of sites. -/
noncomputable section
namespace Fifteen
open Finset
variable {T A : Type} {n m : ℕ}

theorem charge_length (x : Seq A m) : (charge x).card = m := by
  unfold charge
  have h (s : Finset (Fin m)) : (∑ i ∈ s, ({x i} : Multiset A)).card = s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,Multiset.card_add,Multiset.card_singleton,ih,card_insert_of_notMem hi,
        add_comm]
  rw [h,card_univ,Fintype.card_fin]

theorem off_pairs (w : Seq T n → ℂ) (s t : Seq T m) (hne : m ≠ n) :
    linearObs w (pairs s t) = 0 := by
  rw [pair_charge]
  simp only [linearObs, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  unfold Function.extend
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    have hc := congrArg Multiset.card ha
    rw [charge_length,charge_length] at hc
    exact (hne hc.symm).elim
  next => rfl

theorem off_mono (w : Full n → ℂ) (g : Word m) (f : L → Mat) (hne : m ≠ n) :
    linearObs w (mono (fun i => form (f i)) g) = 0 := by
  unfold mono
  simp only [prod_form,map_sum,map_smul,off_pairs _ _ _ hne,smul_zero,sum_const_zero]

theorem off_value (ψ : Vec n) {c : Six} (hc : wt c ≠ n) : value ψ c = 0 := by
  obtain ⟨g,hg,_⟩ := make_word c rfl
  unfold value val
  rw [← hg,show linearObs (copies ψ) (mono lin g) = 0 from off_mono _ _ permM hc, Complex.zero_re]

theorem all_mix (ψ : Vec n) (c : Six) :
    (linearObs (mixedCopies ψ) (m6 mix c)).re = value ψ c := by
  by_cases hc : wt c = n
  · exact mixed_value ψ c hc
  obtain ⟨g,hg,_⟩ := make_word c rfl
  rw [off_value ψ hc,← hg,show linearObs (mixedCopies ψ) (mono mix g) = 0 from off_mono _ _ mixM hc, Complex.zero_re]

theorem sums_eq (v : Full n → ℂ) (Y : L → R Tri) (p : Calc.Pol) :
    (linearObs v (Calc.atX Y p)).re =
    Calc.linSum (fun c => (linearObs v (m6 Y c)).re) p := by
  unfold Calc.atX
  induction p with
  | nil => simp [Calc.linSum]
  | cons a p ih =>
    rw [Calc.lin_cons, Calc.lin_cons, map_add,Complex.add_re, ih]
    rw [←zsmul_eq_mul,map_zsmul,zsmul_eq_mul,
        ← Complex.ofReal_intCast, Complex.re_ofReal_mul]

theorem score_sum (ψ : Vec 15) :
    score ψ = Calc.linSum (value ψ) (Calc.rep Calc.Q Calc.u7 7) +
      Calc.linSum (value ψ) Calc.mBase := by
  have hm : (fun c => (linearObs (mixedCopies ψ) (m6 mix c)).re) = value ψ :=
    funext (all_mix ψ)
  unfold score val
  rw [← Calc.at_uBase, ← Calc.at_mBase,sums_eq,sums_eq,hm]
  rfl
end Fifteen
end

/- === SymScore === -/
/- Symmetry reduction while multiplying repeatedly by the sign polynomial. -/
namespace Fifteen.Calc

structure SideSym (v : Six → ℝ) : Prop where
  fst (a b c : ℕ) (y : Three) : v ((a,b,c),y) = v ((b,a,c),y)
  lst (a b c : ℕ) (y : Three) : v ((a,b,c),y) = v ((a,c,b),y)

abbrev flipV (v : Six → ℝ) (x : Six) := v (x.2,x.1)

structure Symmetric (v : Six → ℝ) : Prop where
  left : SideSym v
  right : SideSym (flipV v)

theorem val_side {n : ℕ} (ψ : Vec n) : SideSym (value ψ) := by
  constructor
  · intro a b c y
    by_cases h : wt ((a,b,c),y) = n
    · exact ((congrArg (val ψ) (mon01 lin a b c y)).trans (morph ψ (vInv01 ψ) h)).symm
    rw [off_value ψ h, off_value ψ (by simp only [wt] at *; omega)]
  · intro a b c y
    by_cases h : wt ((a,b,c),y) = n
    · exact ((congrArg (val ψ) (mon12 lin a b c y)).trans (morph ψ (vInv12 ψ) h)).symm
    rw [off_value ψ h,off_value ψ (by simp only [wt] at *; omega)]

theorem val_swap {n : ℕ} (ψ : Vec n) : flipV (value ψ) = value ψ := by
  funext c
  obtain ⟨x,y⟩ := c
  change value ψ (y,x) = value ψ (x,y)
  by_cases h : wt (x,y) = n
  · exact (shift_eq ψ x y h).2
  rw [off_value ψ h,off_value ψ (by simp only [wt] at *; omega)]

theorem val_sym {n : ℕ} (ψ : Vec n) : Symmetric (value ψ) :=
  ⟨val_side ψ, by rw [val_swap];exact val_side ψ⟩

variable {v : Six → ℝ}

theorem SideSym.sorted (hv : SideSym v) (x y : Three) : v (sort3 x,y) = v (x,y) := by
  have f (z : Three) : v (cmp01 z,y) = v (z,y) := by
    obtain ⟨a,b,c⟩ := z; unfold cmp01; split; exact hv.fst _ _ _ _; rfl
  have g (z : Three) : v (cmp12 z,y) = v (z,y) := by
    obtain ⟨a,b,c⟩ := z; unfold cmp12; split; exact hv.lst _ _ _ _; rfl
  rw [sort3,g,f,g]

def sorted (x : Six) : Six := (sort3 x.1,sort3 x.2)

theorem Symmetric.sorted (hv : Symmetric v) (x : Six) :
    v (Calc.sorted x) = v x := by
  rw [Calc.sorted,hv.left.sorted]
  exact hv.right.sorted x.2 x.1

def inc1 (x : Three) : Three := (x.1+1,x.2.1,x.2.2)
def inc2 (x : Three) : Three := (x.1,x.2.1+1,x.2.2)
def inc3 (x : Three) : Three := (x.1,x.2.1,x.2.2+1)

noncomputable def side (v : Six → ℝ) (x y : Three) :=
  v (inc1 x,y) + v (inc2 x,y) + v (inc3 x,y)

noncomputable def advance (v : Six → ℝ) (z : Six) :=
  side v z.1 z.2 - side (flipV v) z.2 z.1

theorem Symmetric.advanceL (hv : Symmetric v) : SideSym (advance v) := by
  constructor
  · intro a b c y
    simp only [advance,side,inc1,inc2,inc3,flipV]
    rw [hv.left.fst (a+1) _ _ _,hv.left.fst a (b+1) _ _,hv.left.fst a b (c+1) _,
        hv.left.fst a b c _,hv.left.fst a b c _,hv.left.fst a b c _]
    ring
  · intro a b c y
    simp only [advance,side,inc1,inc2,inc3,flipV]
    rw [hv.left.lst (a+1) _ _ _,hv.left.lst a (b+1) _ _,hv.left.lst a b (c+1) _,
        hv.left.lst a b c _,hv.left.lst a b c _,hv.left.lst a b c _]
    ring

theorem Symmetric.advance (hv : Symmetric v) : Symmetric (Calc.advance v) := by
  refine ⟨hv.advanceL,?_⟩
  have hf : Symmetric (flipV v) := ⟨hv.right,hv.left⟩
  have he (z : Six) : flipV (Calc.advance v) z = -(Calc.advance (flipV v) z) := by
    unfold flipV Calc.advance; simp only [neg_sub]
  constructor
  · intro a b c y; rw [he,he,hf.advanceL.fst]
  · intro a b c y; rw [he,he,hf.advanceL.lst]

theorem lin_times_Q (v : Six → ℝ) (p : Pol) :
    linSum v (times p Q) = linSum (advance v) p := by
  have e : Q = [
    (((0,0,0),(0,0,1)),-1), (((0,0,0),(0,1,0)),-1), (((0,0,0),(1,0,0)),-1),
    (((0,0,1),(0,0,0)),1), (((0,1,0),(0,0,0)),1), (((1,0,0),(0,0,0)),1)] :=
    by decide +kernel
  rw [e]
  simp only [times,lin_merge]
  induction p with
  | nil => simp [linSum,scale]
  | cons x xs ih =>
    simp only [scale,lin_cons, plus,plus3,Nat.zero_add,Nat.one_add,
      Int.cast_mul, Int.cast_neg, Int.cast_one]
    unfold advance side inc1 inc2 inc3 flipV at *
    linarith only [ih]

end Fifteen.Calc

/- === Pack === -/
namespace Fifteen.Calc

/- Balanced collection of equal monomials. A bounded number of passes
is only a performance choice: the fold is sound at any depth. -/
def joinPairs : List Pol → List Pol
 | [] => []
 | [x] => [x]
 | x::y::zs => merge x y :: joinPairs zs

def compact : ℕ → List Pol → Pol
 | 0, ps => ps.flatten
 | k+1, ps => compact k (joinPairs ps)

def collect (k : ℕ) (f : Term → Term) (p : Pol) :=
  compact k (p.map fun x => [f x])

def compress (p : Pol) := collect 12 (fun x => (sorted x.1, x.2)) p

variable (v : Six → ℝ)
theorem lin_pairs (ps : List Pol) :
    (List.map (linSum v) (joinPairs ps)).sum = (ps.map (linSum v)).sum := by
  induction ps using joinPairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 x y t ih =>
    simp only [joinPairs,List.map_cons,List.sum_cons,lin_merge,ih,add_assoc]

theorem lin_compact (k : ℕ) (ps : List Pol) :
    linSum v (compact k ps) = (ps.map (linSum v)).sum := by
  induction k generalizing ps with
  | zero =>
    induction ps with
    | nil => simp [compact,linSum]
    | cons x xs ih =>
      simp only [compact,linSum,List.flatten_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at *
      rw [ih]
  | succ k ih => rw [compact,ih,lin_pairs]

theorem lin_collect (k : ℕ) (f : Term → Term) (p : Pol) :
    linSum v (collect k f p) = linSum v (p.map f) := by
  rw [collect,lin_compact]
  simp [List.map_map,linSum,Function.comp_def]

theorem lin_compress (hv : Symmetric v) (p : Pol) :
    linSum v (compress p) = linSum v p := by
  rw [compress,lin_collect]
  simp only [linSum,List.map_map, Function.comp_def,hv.sorted]

def w1 (x : Three) : ℤ :=
  if x.1 = x.2.1 then if x.2.1 = x.2.2 then 3 else 2 else 1

def w2 (x : Three) : ℤ :=
  if x.1 = x.2.1 then 0 else if x.2.1 = x.2.2 then 2 else 1

def w3 (x : Three) : ℤ := if x.2.1 = x.2.2 then 0 else 1

def sideShift (b : Bool) (f : Three → Three) (k : Three → ℤ) : Pol → Pol
 | [] => []
 | ((x,y),w)::ps =>
    let z := if b then k y else k x
    let r := sideShift b f k ps
    if z = 0 then r
    else ((if b then (x,f y) else (f x,y)),z*w) :: r

def sideStep (b : Bool) (p : Pol) :=
  merge (sideShift b inc1 w1 p)
    (merge (sideShift b inc2 w2 p) (sideShift b inc3 w3 p))

def step (p : Pol) := sub (sideStep false p) (sideStep true p)

def iterate : ℕ → Pol → Pol
 | 0, p => p
 | k+1, p => iterate k (step p)

theorem side_weights {v : Six → ℝ} (hv : SideSym v) (x y : Three) :
    w1 x * v (inc1 x,y) + (w2 x * v (inc2 x,y) + w3 x * v (inc3 x,y)) =
      side v x y := by
  obtain ⟨a,b,c⟩ := x
  unfold w1 w2 w3 side inc1 inc2 inc3
  dsimp only
  by_cases e : a=b
  · subst b
    rw [hv.fst (a+1) a c y]
    by_cases f : a=c
    · subst c; rw [hv.lst a (a+1) a y]; simp; ring
    simp [f];ring
  by_cases f : b=c
  · subst c; rw [hv.lst a (b+1) b y]; simp [e];ring
  simp [e,f]; ring

theorem shifted (b : Bool) (f : Three → Three) (k : Three → ℤ) (x y : Three)
    (a : ℤ) (ps : Pol) :
    linSum v (sideShift b f k (((x,y),a)::ps)) =
    (a:ℝ) * (((if b then k y else k x):ℤ) *
        v (if b then (x,f y) else (f x,y))) + linSum v (sideShift b f k ps) := by
  rw [sideShift]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split
  all_goals first | (simp_all only [Int.cast_zero,zero_mul,mul_zero,zero_add]) | (rw [lin_cons]; simp only [Int.cast_mul]; ring)

theorem lin_step (hv : Symmetric v) (p : Pol) :
    linSum v (step p) = linSum (advance v) p := by
  unfold step sideStep
  simp only [lin_sub,lin_merge]
  induction p with
  | nil => simp [sideShift,linSum]
  | cons a p ih =>
    obtain ⟨⟨x,y⟩,a⟩ := a
    simp only [shifted,Bool.false_eq_true,if_true,if_false,lin_cons]
    have e := side_weights hv.left x y
    have e' := side_weights hv.right y x
    simp only [advance,flipV] at *
    rw [← e,← e']
    linarith only [ih]

theorem lin_iterate {v : Six → ℝ} (hv : Symmetric v) (n : ℕ) (p : Pol) :
    linSum v (iterate n (compress p)) = linSum v (rep Q p n) := by
  have h (k : ℕ) (u : Six → ℝ) (hu : Symmetric u) (s t : Pol)
      (he : ∀ f, Symmetric f → linSum f s = linSum f t) :
      linSum u (iterate k s) = linSum u (rep Q t k) := by
    induction k generalizing s t with
    | zero => exact he u hu
    | succ k ih =>
      have re (m) : rep Q (times t Q) m = rep Q t (m+1) := by
        induction m with
        | zero => rfl
        | succ m h0 =>
          change times (rep Q (times t Q) m) Q = times (rep Q t (m+1)) Q
          rw [h0]
      rw [iterate,← re k]
      exact ih _ _ fun f hf => by rw [lin_step f hf,lin_times_Q,he _ hf.advance]
  exact h n v hv _ _ fun f hf => lin_compress f hf p

def allRows : Pol := merge (iterate 7 (compress u7)) mBase
theorem score_all (ψ : Vec 15) : linSum (value ψ) allRows = score ψ := by
  rw [allRows,lin_merge,lin_iterate (val_sym ψ),score_sum]
end Fifteen.Calc

/- === Number === -/
namespace Fifteen.Calc

def exponent (c : Six) := loose c + min (turns c) (15 - turns c)

def substitute (t : Term) : Term :=
  if wt t.1 = 15 then
    let z := key t.1
    if loose z ≤ 7 then (zeroKey, t.2 * (3:ℤ)^(15-exponent z)) else (z,t.2)
  else (zeroKey,0)

def trim : Pol → Pol
 | [] => []
 | x::xs => if x.2 = 0 then trim xs else x :: trim xs

def result : Pol := trim (collect 12 substitute allRows)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 60000000 in
theorem exact_integer : result = [(zeroKey,-15257631744)] := by decide +kernel
end Fifteen.Calc

/- === Close === -/

/- Finishing argument: substitute the forced values into the integral score.
An exact negative numerator contradicts positivity for every pure vector. -/
noncomputable section
namespace Fifteen.Calc
variable {ψ : Vec 15}
def unitVal : ℝ := (Fintype.card (Sites 15) : ℝ) / 3^15
def price (ψ : Vec 15) (c : Six) : ℝ :=
  if c = zeroKey then unitVal else value ψ c

theorem key_zero (c : Six) (hc : wt c = 15) (ψ : Vec 15) :
    key c ≠ zeroKey := by
  have hz := (key_eq ψ c hc).1
  intro h
  rw [h] at hz
  norm_num [wt,zeroKey] at hz

theorem priced (p : ∀ π, Perfect (relabel ψ π)) (z : Six)
    (he : wt z = 15) (hl : loose z ≤ 7) :
    value ψ z = (3:ℝ)^(15-exponent z) * unitVal := by
  have hx : exponent z ≤ 15 := by
    unfold exponent
    omega
  have hn : (3:ℝ)^15 = 3^(15-exponent z)*3^exponent z := by
    rw [← pow_add,Nat.sub_add_cancel hx]
  rw [value_flat ψ p z he hl,unitVal,hn]
  unfold exponent
  field_simp

theorem one_term (p : ∀ π, Perfect (relabel ψ π)) (t : Term) :
    ((substitute t).2:ℝ) * price ψ (substitute t).1 = (t.2:ℝ) * value ψ t.1 := by
  by_cases h : wt t.1 = 15
  · obtain ⟨hk,he⟩ := key_eq ψ t.1 h
    by_cases hl : loose (key t.1) ≤ 7
    · simp only [substitute,h,hl,if_true,price,Int.cast_mul,Int.cast_pow, Int.cast_ofNat]
      rw [←he, priced p _ hk hl]
      ring
    simp only [substitute,h,hl,if_true,if_false,price,key_zero t.1 h ψ,he]
  simp [substitute,h,off_value ψ h]

theorem lin_trim (v : Six → ℝ) (p : Pol) :
    linSum v (trim p) = linSum v p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trim]
    split
    next h => rw [ih,lin_cons,h,Int.cast_zero,zero_mul,zero_add]
    rw [lin_cons,lin_cons,ih]

theorem certificate_value (p : ∀ π, Perfect (relabel ψ π)) :
    score ψ = (-15257631744:ℝ) * unitVal := by
  have e : linSum (price ψ) result = score ψ := by
    rw [result,lin_trim,lin_collect,←score_all]
    simp only [linSum,List.map_map, Function.comp_def,one_term p]
  rw [← e,exact_integer]
  simp [linSum,price]

theorem obstruction (p : ∀ π, Perfect (relabel ψ π)) : False := by
  have h := certificate_nonneg ψ
  rw [certificate_value p] at h
  have hpos : 0 < unitVal := by
    unfold unitVal
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num)
  exact (not_lt.mpr h) (mul_neg_of_neg_of_pos (by norm_num) hpos)
end Fifteen.Calc

/-- There is no AME(15,3), without any sparsity, real-amplitude or stabilizer restriction. -/
theorem Fifteen.no_ame_15_3 : ¬ OpenQuantumProblem35.ExistsAME 15 3 := by
  intro ex
  obtain ⟨ψ,h⟩ := Fifteen.map_problem ex
  exact Fifteen.Calc.obstruction h
end
