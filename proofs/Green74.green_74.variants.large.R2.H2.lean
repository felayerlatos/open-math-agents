import OMAReductions.R_Green74_green_74_variants_large_R2

-- Credit: @felayerlatos
-- Adapted from the prime case of @bigdegenenergy in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green74.green_74.variants.large.R2.lean
-- Instead of asking for a field with N elements, use three blocks of
-- r digits each. Decoding is affine over the reals, even when N is composite.
namespace BlockCurve
open Filter Green74 Finset

def digit (N a l : ℕ) := a / N^l % N

lemma telescope (N a r : ℕ) :
    (∑ l ∈ range r, digit N a l * N^l) + a / N^r * N^r = a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := congrArg (· * N^r) (Nat.mod_add_div (a / N^r) N)
    unfold digit
    rw [add_mul] at h
    rw [show a / N^r / N * (N^r * N) = N * (a / N^r / N) * N^r by ring, h]
    exact ih

lemma decode {N a r : ℕ} (h : a < N^r) :
    ∑ l ∈ range r, digit N a l * N^l = a := by
  have eq := telescope N a r
  rwa [Nat.div_eq_of_lt h, zero_mul, add_zero] at eq

variable {d N r p : ℕ}

def point (N r : ℕ) (x : ZMod p) (j : Fin d) : ℕ :=
  digit N (x ^ (j.val / r + 1)).val (j.val % r) + 1

def slot (hd : 3*r ≤ d) (k : Fin 3) (l : ℕ) (hl : l < r) : Fin d :=
  ⟨r * k.val + l, by
    have : r * k.val ≤ r*2 := Nat.mul_le_mul_left r (by omega)
    omega⟩

lemma at_slot (hd : 3*r ≤ d) (k : Fin 3) (l : ℕ) (hl : l < r) (x : ZMod p) :
    point N r x (slot hd k l hl) = digit N (x ^ (k.val + 1)).val l + 1 := by
  simp only [point, slot, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt hl,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hl, add_zero]

variable [NeZero p]

lemma inj (hd : 3*r ≤ d) (hp : p ≤ N^r) :
    Function.Injective (point (d := d) N r (p := p)) := by
  intro a b e
  apply ZMod.val_injective p
  rw [← decode ((ZMod.val_lt a).trans_le hp), ← decode ((ZMod.val_lt b).trans_le hp)]
  apply sum_congr rfl
  intro l hl
  have eq := congrFun e (slot hd 0 l (mem_range.mp hl))
  rw [at_slot, at_slot, Fin.val_zero, zero_add, pow_one, pow_one] at eq
  rw [Nat.add_right_cancel eq]

-- All affine relations between the digit vectors also hold after decoding.
lemma recover (hd : 3*r ≤ d) (hp : p ≤ N^r) (t : Fin 4 → ZMod p)
    (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hv : ∀ j : Fin d, ∑ i, w i * (point N r (t i) j : ℝ) = 0) (k : Fin 3) :
    ∑ i, w i * ((t i ^ (k.val+1)).val : ℝ) = 0 := by
  let a i := (t i ^ (k.val+1)).val
  have hr (i : Fin 4) : (a i : ℝ) =
      ∑ l ∈ range r, (digit N (a i) l : ℝ) * (N:ℝ)^l := by
    exact_mod_cast (decode ((ZMod.val_lt (t i ^ (k.val+1))).trans_le hp)).symm
  change ∑ i, w i * (a i : ℝ) = 0
  simp_rw [hr, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l hl
  have h := hv (slot hd k l (mem_range.mp hl))
  simp only [at_slot, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    sum_add_distrib, hw, add_zero] at h
  simp_rw [← mul_assoc, ← sum_mul]
  rw [show ∑ i, w i * (digit N (a i) l : ℝ) = 0 from h, zero_mul]

lemma card_le_grid_max {d N : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : A ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N))
    (hcop : NoFiveCoplanar A) : A.card ≤ maxNoFiveCoplanar d N := by
  unfold maxNoFiveCoplanar
  apply le_csSup
  · refine ⟨(Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N)).card, ?_⟩
    rintro _ ⟨B, hB, rfl, _⟩
    exact Finset.card_le_card hB
  · exact ⟨A, hA, rfl, hcop⟩

set_option maxHeartbeats 900000 in
lemma pack_curve (d N r p : ℕ) (hd : 3*r ≤ d) (hn : 0 < N)
    (hpr : p.Prime) (hp : p ≤ N^r) : p ≤ maxNoFiveCoplanar d N := by
  classical
  let : Fact p.Prime := ⟨hpr⟩
  let A := Finset.univ.map (⟨point N r, inj hd hp⟩ : ZMod p ↪ (Fin d → ℕ))
  have hcard : A.card = p := by simp [A, ZMod.card]
  refine hcard.ge.trans (card_le_grid_max (A := A) (N := N) ?_ ?_)
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    change 1 ≤ point N r t j ∧ point N r t j ≤ N
    exact ⟨Nat.succ_pos _, Nat.mod_lt _ hn⟩
  · intro S hS hS5 hc
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4)
      (s := S) (by simp [hS5])
    have hpre (i : Fin 4) : ∃ t : ZMod p, point N r t = f i := by
      have hi : f i ∈ A := hS (hf (Set.mem_range_self i))
      rcases Finset.mem_map.mp hi with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    choose t ht using hpre
    have htinj : Function.Injective t := by
      intro i j hij
      apply f.injective
      rw [← ht i, ← ht j, hij]
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      fun i ↦ Fin.cases 1 (fun j : Fin 3 ↦ ((t i ^ (j.val + 1)).val : ℤ))
    let modp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hmod : modp.mapMatrix M = Matrix.vandermonde t := by
      ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change modp 1 = t i ^ (0 : ℕ)
        rw [map_one, pow_zero]
      · change ((↑((t i ^ (k.val + 1)).val : ℤ) : ZMod p)) = t i ^ k.succ.val
        simp
    let toReal : ℤ →+* ℝ := Int.castRingHom ℝ
    have hdet : (toReal.mapMatrix M).det ≠ 0 := by
      intro hz
      have hz' : M.det = 0 := by
        rw [← toReal.map_det] at hz
        change (M.det : ℝ) = 0 at hz
        exact_mod_cast hz
      have hzmod := congrArg modp hz'
      rw [modp.map_det, hmod, map_zero] at hzmod
      exact (Matrix.det_vandermonde_ne_zero_iff.mpr htinj) hzmod
    have hli : LinearIndependent ℝ (fun i : Fin 4 ↦ toReal.mapMatrix M i) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    let v : Fin 4 → Fin d → ℝ := fun i ↦ embed (f i)
    have ha : AffineIndependent ℝ v := by
      apply (affineIndependent_iff_of_fintype ℝ v).mpr
      intro w hw hv
      rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
      apply Fintype.linearIndependent_iff.mp hli w
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have hentry (i : Fin 4) : (toReal.mapMatrix M) i 0 = 1 := by
          change toReal 1 = 1
          exact map_one toReal
        simpa only [hentry, smul_eq_mul, mul_one] using hw
      · have hz (j : Fin d) : ∑ i, w i * (point N r (t i) j : ℝ) = 0 := by
          have hh : ∑ i, w i * v i j = 0 := by
            simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
              congrFun hv j
          simp_rw [ht]
          exact hh
        have he (i : Fin 4) : (toReal.mapMatrix M) i k.succ =
            ((t i ^ (k.val+1)).val : ℝ) := by
          change ((↑((t i ^ (k.val + 1)).val : ℤ) : ℝ)) = _
          simp
        simp only [he, smul_eq_mul]
        exact recover hd hp t w hw hz k
    have hspan : vectorSpan ℝ (Set.range v) ≤ vectorSpan ℝ (embed '' (S : Set _)) := by
      apply vectorSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨f i, hf (Set.mem_range_self i), rfl⟩
    have hle := Submodule.finrank_mono hspan
    have hcop := hc.finrank_le_two
    have hfour := ha.finrank_vectorSpan (n := 3) (by simp)
    omega

-- No asymptotic threshold: the bound works from side length two.
lemma grid_bound (d N r : ℕ) (hd : 3*r ≤ d) (hn : 2 ≤ N) (hr : 0 < r) :
    N^r ≤ 2 * maxNoFiveCoplanar d N := by
  have h : N ≤ N^r := Nat.le_self_pow hr.ne' _
  obtain ⟨p, hpr, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (N^r/2) (by omega)
  have hmax := pack_curve d N r p hd (by omega) hpr (by omega)
  omega

lemma all_sides (d N : ℕ) (hd : 6 ≤ d) (hn : 2 ≤ N) :
    N ≤ maxNoFiveCoplanar d N := by
  have h := grid_bound d N 2 hd hn (by decide)
  nlinarith

end BlockCurve

open Filter

theorem OMA.solution : OMA.R_Green74_green_74_variants_large_R2.H2 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro _
  exact BlockCurve.all_sides 101 N (by decide) hN
