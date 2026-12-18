import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R2
import Mathlib

/-!
Source: Open Quantum Problem 35 (E14), https://openquantumproblems.com/p/E14.
Target: the *paired uniform support* construction, not unrestricted AME existence.
Replace the search over a free abelian subgroup, its parity character and a family of
column permutations by a single array of dyadic phase labels. For each unordered
balanced cut, row weights and half-turn invariance of difference histograms on ONE
orientation suffice. No individual bijections need be included in a certificate.

H1 is the remaining construction. H2 is the transpose step for arbitrary square tables,
proved separately over a rational cyclic group ring, formulated as an equality of natural counts.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1

open OpenQuantumProblem35 Finset

/-- Search for a support and a single dyadic phase per entry. Either side of each
square flattening can be used. The half-turn has order two, even at n = 0. -/
def H1 : Prop :=
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  ∃ (n k : ℕ) (C : Finset (Config 8 4)) (f : Config 8 4 → ZMod (2 * 2^n)),
    0 < k ∧ C.card = 256 * k ∧
    ∀ π,
      let ok := fun P : Config 4 4 → Config 4 4 → Config 8 4 =>
        (∀ a, (univ.filter fun b => P a b ∈ C).card = k) ∧
        ∀ a a', a ≠ a' →
          let hist := fun t : ZMod (2 * 2^n) =>
            (univ.filter fun b => P a b ∈ C ∧ P a' b ∈ C ∧ f (P a b) - f (P a' b) = t).card
          ∀ t, hist t = hist (t + ↑(2^n : ℕ))
      ok (atCut π) ∨ ok (fun a b => atCut π b a)

/-- A one-sided test for cyclic signed weighing matrices of any square size. -/
def H2 : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [DecidableEq X] (n k : ℕ)
    (C : Finset X) (f : X → ZMod (2 * 2^n)) (T : I → I → X), 0 < k →
    let ok := fun P : I → I → X =>
      (∀ a, (univ.filter fun b => P a b ∈ C).card = k) ∧
      ∀ a a', a ≠ a' →
        let hist := fun t : ZMod (2 * 2^n) =>
          (univ.filter fun b => P a b ∈ C ∧ P a' b ∈ C ∧ f (P a b) - f (P a' b) = t).card
        ∀ t, hist t = hist (t + ↑(2^n : ℕ))
    ok T → ok (fun a b => T b a)

theorem turn_facts (n : ℕ) :
    let h := ((2^n : ℕ) : ZMod (2 * 2^n))
    h ≠ 0 ∧ h + h = 0 := by
  dsimp only
  constructor
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro div
    have := Nat.le_of_dvd (by positivity) div
    have hp : 0 < (2:ℕ)^n := by positivity
    omega
  · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- Turn a character of the full lattice into a parity character on the
inverse image of the subgroup consisting of zero and the half-turn. -/
private theorem pull_parity {V G : Type} [AddCommGroup V] [AddCommGroup G]
    (p : V →+ G) (h : G) (hn : h ≠ 0) (hh : h + h = 0) :
    ∃ (L : AddSubgroup V) (g : L →+ ZMod 2), ∀ v : V, p v = h →
        ∃ hv : v ∈ L, g ⟨v, hv⟩ = 1 := by
  classical
  let L : AddSubgroup V := {
    carrier := {v | p v = 0 ∨ p v = h}
    zero_mem' := Or.inl (map_zero p)
    add_mem' := by
      intro a b ha hb
      change p a = 0 ∨ p a = h at ha
      change p b = 0 ∨ p b = h at hb
      change p (a + b) = 0 ∨ p (a + b) = h
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [map_add,ha,hb,hh]
    neg_mem' := by
      intro a ha
      change p a = 0 ∨ p a = h at ha
      change p (-a) = 0 ∨ p (-a) = h
      rcases ha with ha|ha
      · exact Or.inl (by simp [ha])
      · exact Or.inr (by rw [map_neg, ha, neg_eq_iff_add_eq_zero.mpr hh])
  }
  let g : L →+ ZMod 2 := {
    toFun := fun z => if p z.val = 0 then 0 else 1
    map_zero' := by simp
    map_add' := by
      intro x y
      change (if p (x.val + y.val) = 0 then (0 : ZMod 2) else 1) = _
      have two : (1 : ZMod 2) + 1 = 0 := by decide
      rcases (show p x.val = 0 ∨ p x.val = h from x.property) with hx|hx <;>
        rcases (show p y.val = 0 ∨ p y.val = h from y.property) with hy|hy <;>
        simp [hx,hy,hh,hn,two]
  }
  refine ⟨L, g, fun v hv => ⟨Or.inr hv, ?_⟩⟩
  exact if_neg (show p v ≠ 0 by rw [hv]; exact hn)

/-- Match fibres of equal size; include the inactive columns as the none fibre. -/
private theorem from_counts {B G : Type} [Fintype B] [AddCommGroup G] [DecidableEq G]
    (P : B → Prop) [DecidablePred P] (v : B → G) (h : G) (hh : h + h = 0)
    (counts : ∀ t, (univ.filter fun b => P b ∧ v b = t).card =
      (univ.filter fun b => P b ∧ v b = t + h).card) :
    ∃ σ : Equiv.Perm B, ∀ b, (P b ↔ P (σ b)) ∧ (P b → v b - v (σ b) = h) := by
  let f := fun b => if P b then some (v b) else none
  let g := fun b => if P b then some (v b + h) else none
  have card (z : Option G) : Fintype.card {b // f b = z} = Fintype.card {b // g b = z} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases z with
    | none =>
      congr 1
      ext b
      by_cases hb : P b <;> simp [f, g, hb]
    | some t =>
      have key (x : G) : x + h = t ↔ x = t + h := by
        constructor
        · rintro rfl
          rw [add_assoc, hh, add_zero]
        · rintro rfl
          rw [add_assoc, hh, add_zero]
      convert counts t using 2
      · ext b
        by_cases hb : P b <;> simp [f, hb]
      · ext b
        by_cases hb : P b <;> simp [g, hb, key]
  let e := fun z => Fintype.equivOfCardEq (card z)
  let σ := Equiv.ofFiberEquiv e
  refine ⟨σ, ?_⟩
  intro b
  have hs : g (σ b) = f b := Equiv.ofFiberEquiv_map e b
  by_cases hb : P b <;> by_cases hu : P (σ b) <;> simp [f, g, hb, hu] at hs ⊢
  rw [← hs]
  abel

/-- Eliminate the potentially infinite group in the original certificate, not
just for solutions that were already given by quantized phases. The divisible
extension idea follows @MatEE404's proof of the parent R2.H2 at
https://github.com/lefttosolve2/open-math-agents/blob/d9019def4431a6ab9d52506217cfcf759977c4a9/proofs/OpenQuantumProblem35.ame_8_4_open.R2.H2.lean
We use the rational circle, so denominators can be cleared exactly. -/
private theorem extend_half {V : Type} [AddCommGroup V]
    (L : AddSubgroup V) (g : L →+ ZMod 2) :
    ∃ p : V →+ AddCircle (2 : ℚ), ∀ v (hv : v ∈ L), g ⟨v, hv⟩ = 1 →
      p v = ((1 : ℚ) : AddCircle (2 : ℚ)) := by
  let H := AddCircle (2 : ℚ)
  let t : H := ((1 : ℚ) : AddCircle (2 : ℚ))
  have two : zmultiplesHom H t ((2 : ℕ) : ℤ) = 0 := by
    dsimp only [H,t]
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul]
    norm_num [AddCircle.coe_period]
  let u : ZMod 2 →+ H := ZMod.lift 2 ⟨zmultiplesHom H t, two⟩
  have one : u 1 = t := by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by simp]
    simp only [u, ZMod.lift_coe, zmultiplesHom_apply, one_smul]
  have : Fact ((0 : ℚ) < 2) := ⟨by norm_num⟩
  obtain ⟨p, hp⟩ := (Module.Baer.of_divisible (AddCircle (2 : ℚ))).extension_property_addMonoidHom
    L.subtype Subtype.val_injective (u.comp g)
  refine ⟨p, ?_⟩
  intro v hv hg
  have e := DFunLike.congr_fun hp ⟨v,hv⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, one] at e
  exact e

private theorem clear_all {X : Type} [Fintype X] (a : X → ℚ) :
    ∃ (D : ℕ) (z : X → ℤ), D ≠ 0 ∧ ∀ i, (z i : ℚ) = D * a i := by
  let D := ∏ i, (a i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (a i).den_ne_zero
  have hd (i : X) : (a i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
  choose u hu using hd
  refine ⟨D, fun i => (u i : ℤ) * (a i).num, hD, ?_⟩
  intro i
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [hu i, Nat.cast_mul, mul_comm ((a i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- Reduce the common denominator to its power of two. Multiplying by an odd
factor fixes the half-turn. -/
private theorem dyadic_odd (n m : ℕ) (ho : Odd m) (l w : ℤ)
    (hw : w = ((2^n * m : ℕ) : ℤ) * (1 + 2*l)) :
    (w : ZMod (2 * 2^n)) = ↑(2^n : ℕ) := by
  obtain ⟨u, hu⟩ := ho
  let h := ((2^n : ℕ) : ZMod (2 * 2^n))
  have h2 : 2 * h = 0 := by rw [two_mul h]; exact (turn_facts n).2
  rw [hw, hu]
  push_cast
  have step : (2 : ZMod (2 * 2^n)) * 2^n = 0 := by simpa [h] using h2
  linear_combination (2 * (u : ZMod (2 * 2^n)) * (l : ZMod (2 * 2^n)) + u + l) * step

private theorem quantize {X : Type} [Fintype X] (p : X → AddCircle (2 : ℚ)) :
    ∃ (n : ℕ) (f : X → ZMod (2 * 2^n)), ∀ x y u v,
      p x - p y - p u + p v = ((1 : ℚ) : AddCircle (2 : ℚ)) →
      f x - f y - (f u - f v) = ↑(2^n : ℕ) := by
  have reprs (x : X) : ∃ a : ℚ, (a : AddCircle (2 : ℚ)) = p x :=
    QuotientAddGroup.mk_surjective (p x)
  choose a ha using reprs
  obtain ⟨D,z,hD,hz⟩ := clear_all a
  obtain ⟨n,m,ho,hm⟩ := Nat.exists_eq_two_pow_mul_odd hD
  refine ⟨n, fun x => z x, ?_⟩
  intro x y u v he
  have zero : ((a x - a y - a u + a v - 1 : ℚ) : AddCircle (2 : ℚ)) = 0 := by
    simp only [AddCircle.coe_sub, AddCircle.coe_add, ha, he, sub_self]
  obtain ⟨l, hl⟩ := (AddCircle.coe_eq_zero_iff _).mp zero
  rw [zsmul_eq_mul] at hl
  have zrel : z x - z y - (z u - z v) = ((2^n * m : ℕ) : ℤ) * (1 + 2*l) := by
    rw [← hm]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hz, hz, hz, hz]
    linear_combination -(D : ℚ) * hl
  simpa only [Int.cast_sub] using dyadic_odd n m ho _ _ zrel

/-- Completeness with respect to the paired ansatz only. The dyadic search
does not lose a witness by restricting the phase alphabet. -/
theorem necessary : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H1 → H1 := by
  intro old
  obtain ⟨C,k,hk,hcard,hrows,L,g,hg⟩ := old
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  obtain ⟨p,hp⟩ := extend_half L g
  obtain ⟨n,f,hf⟩ := quantize (fun x => p (e x))
  let P := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  let h := ((2^n : ℕ) : ZMod (2 * 2^n))
  refine ⟨n, k, C, f, hk, hcard, ?_⟩
  intro π
  left
  refine ⟨hrows π, ?_⟩
  intro a a' hne hist t
  obtain ⟨σ, hs⟩ := hg π a a' hne
  apply Finset.card_equiv σ
  intro b
  dsimp only [hist]
  simp only [mem_filter, mem_univ, true_and, ← and_assoc]
  let D := fun c => P π a c ∈ C ∧ P π a' c ∈ C
  let v := fun c => f (P π a c) - f (P π a' c)
  change (D b ∧ v b = t) ↔ (D (σ b) ∧ v (σ b) = t + h)
  have hd : D b ↔ D (σ b) := (hs b).1
  rw [← hd]
  apply and_congr_right
  intro hb
  obtain ⟨hu,hu'⟩ := (hs b).2 hb.1 hb.2
  have he : v b - v (σ b) = h := by
    apply hf
    simpa only [map_sub, map_add] using hp _ hu hu'
  have re : v (σ b) = v b + h := by
    have hh : h + h = 0 := (turn_facts n).2
    calc
      _ = v b - h := by rw [← he]; abel
      _ = _ := by rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr hh]
  rw [re, add_left_inj]

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H1 := by
  intro search transpose
  unfold H1 at search
  obtain ⟨n, k, C, f, hk, hcard, test⟩ := search
  let h : ZMod (2 * 2^n) := ↑(2^n : ℕ)
  obtain ⟨hn, hh⟩ := turn_facts n
  let P := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  have rows (π : Equiv.Perm (Fin 8)) :
      (∀ a, (univ.filter fun b => P π a b ∈ C).card = k) ∧
      ∀ a a', a ≠ a' → ∀ t : ZMod (2 * 2^n),
        (univ.filter fun b => P π a b ∈ C ∧ P π a' b ∈ C ∧
          f (P π a b) - f (P π a' b) = t).card =
        (univ.filter fun b => P π a b ∈ C ∧ P π a' b ∈ C ∧
          f (P π a b) - f (P π a' b) = t + h).card := by
    rcases test π with yes|back
    · exact yes
    · exact transpose _ _ n k C f (fun i j => P π j i) hk back
  let p : (Config 8 4 →₀ ℤ) →+ ZMod (2 * 2^n) :=
    Finsupp.liftAddHom fun x => zmultiplesHom _ (f x)
  have ev (x : Config 8 4) : p (Finsupp.single x 1) = f x := by
    simp only [p, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  obtain ⟨L, g, realize⟩ := pull_parity p h hn hh
  refine ⟨C, k, hk, hcard, fun π => (rows π).1, L, g, ?_⟩
  intro π a a' ha
  let D := fun b => P π a b ∈ C ∧ P π a' b ∈ C
  let v := fun b => f (P π a b) - f (P π a' b)
  have counts (t : ZMod (2 * 2^n)) :
      (univ.filter fun b => D b ∧ v b = t).card =
      (univ.filter fun b => D b ∧ v b = t + h).card := by
    simpa only [D, v, and_assoc] using (rows π).2 a a' ha t
  obtain ⟨σ, hσ⟩ := from_counts D v h hh counts
  refine ⟨σ, fun b => ⟨(hσ b).1, ?_⟩⟩
  intro hx hy
  apply realize
  simp only [map_sub, map_add, ev]
  exact (show v b - f (P π a (σ b)) + f (P π a' (σ b)) = h by
    have t := (hσ b).2 ⟨hx,hy⟩
    rw [← t]
    dsimp only [v]
    abel)

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1
