import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

-- Credit: @felayerlatos (branch selection, certificate and specialization)
-- Credit: @elitxl (the 512-bit lane verifier, auto-split and endpoint argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/830bc77fb8a8422308cef6fbe3dc71cc86756d7c/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.lean
-- A blue endpoint at 217 is impossible with red at 96, 106, 115 and
-- blue at 102, 104, 108..114, 120, 132. Branch on cells in the shortest
-- uncovered 15-APs, weighting other short constraints and their forced cells.
-- Stop storing branches once 3 automatic splits suffice. Every packet is
-- checked against the masks below by the Lean kernel.

namespace OMA.Endpoint115

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa only [tiles, Nat.pow_zero, Nat.mul_one] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := by decide +kernel
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (by decide +kernel : 1 < 2 ^ 512)
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel : 1 < 2 ^ 512)
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    decide +kernel
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel : 1 < 2 ^ 512)
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel : 1 < 2 ^ 512)
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (by decide +kernel : 1 < 2 ^ 512)
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (by decide +kernel : 1 < 2 ^ 512) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (by decide +kernel : 1 < 2 ^ 512) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))




private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 96) (Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 115))

private def rootB : Nat :=
  Nat.lor (Nat.shiftLeft 1 102) (Nat.lor (Nat.shiftLeft 1 104) (Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 109) (Nat.lor (Nat.shiftLeft 1 110) (Nat.lor (Nat.shiftLeft 1 111) (Nat.lor (Nat.shiftLeft 1 112) (Nat.lor (Nat.shiftLeft 1 113) (Nat.lor (Nat.shiftLeft 1 114) (Nat.lor (Nat.shiftLeft 1 120) (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 217)))))))))))

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {r b : Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState 218 (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState 218 (r, b) :=
  branch p h1 h2

private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro r h108 h115 hgap h102 h104 h106 h132 h120 h96 noRed noBlue
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  · intro x _ hx
    have hbit : Bit rootR x := by simpa [AtBit] using hx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with hb | hs
    · rw [bit_shl_one hb]; rw [hc_lt 96 (by decide)]; exact h96
    ·
      rcases bit_or.mp hs with hb | hs
      · rw [bit_shl_one hb]; rw [hc_lt 106 (by decide)]; exact h106
      · rw [bit_shl_one hs]; rw [hc_lt 115 (by decide)]; exact h115
  · intro x _ hx
    have hbit : Bit rootB x := by simpa [AtBit] using hx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with hb | hs
    · rw [bit_shl_one hb]; rw [hc_lt 102 (by decide)]; exact h102
    ·
      rcases bit_or.mp hs with hb | hs
      · rw [bit_shl_one hb]; rw [hc_lt 104 (by decide)]; exact h104
      ·
        rcases bit_or.mp hs with hb | hs
        · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
        ·
          rcases bit_or.mp hs with hb | hs
          · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 109 < 217)]; exact hgap ⟨109, by decide⟩ (by decide) (by decide)
          ·
            rcases bit_or.mp hs with hb | hs
            · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 110 < 217)]; exact hgap ⟨110, by decide⟩ (by decide) (by decide)
            ·
              rcases bit_or.mp hs with hb | hs
              · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 111 < 217)]; exact hgap ⟨111, by decide⟩ (by decide) (by decide)
              ·
                rcases bit_or.mp hs with hb | hs
                · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 112 < 217)]; exact hgap ⟨112, by decide⟩ (by decide) (by decide)
                ·
                  rcases bit_or.mp hs with hb | hs
                  · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 113 < 217)]; exact hgap ⟨113, by decide⟩ (by decide) (by decide)
                  ·
                    rcases bit_or.mp hs with hb | hs
                    · rw [bit_shl_one hb]; simp only [c, dif_pos (by decide : 114 < 217)]; exact hgap ⟨114, by decide⟩ (by decide) (by decide)
                    ·
                      rcases bit_or.mp hs with hb | hs
                      · rw [bit_shl_one hb]; rw [hc_lt 120 (by decide)]; exact h120
                      ·
                        rcases bit_or.mp hs with hb | hs
                        · rw [bit_shl_one hb]; rw [hc_lt 132 (by decide)]; exact h132
                        · rw [bit_shl_one hs]; simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : ClosedState 218 (rootR, rootB) :=
  (br 128 (br 129 (br 107 (br 93 (chk 9 3 2 2 5 15 0x12b23033a55321bc52a650e106bf51ccc28c519846f9a89ea664628e2317146fb23a28c519dcbd1235ea644d53a52a2e9e11a4caccbd14a870af908995fa2ca3998a37d9230de2dc46a65062fd47333ec7f7308ed253924b355f829afc9d2c445e1e5fa8cee21d2545c91a65665e8bf6545e9845f86f4e88d18547170518a6925ebec57cda5ea671247421e77519334f0b3439473317efbb99544892a2544cae6aa216872bc7ea8cca12b1d04ac8616629b4f212a33d47590cf1bd124a9733d08351afd1a2c4bf0fa9e97e58a4cb59262c6469911a9d16e1668d5f87d67a8c52162309f69511a9d23a49eb220e469916e67841a357ea31f87915e4eafc49ac44688d2657e1f59ea32ad745e8bda98c60de9d2bc4ca951629ebf43d5b21f6b43859afd4646492c44af88cbf6234f9b8fd022f0b5f87cd49096b28e669ac7459c464e47423546454bb590b14a90f2fd3a1f5473512a21d164845fcccba17ec526a8d9ca96760a56784cacd7e832bc2559e2657ea3919ac909fa24c58967234c8cf254bd0b191a643790f4854a1ed0757a2e9e163192e49097a11b192e463650c54597a2e51912b5f444360fb192e4634f2169484ec866b3913d9a97a26a7d4ac8e4a1bc299234fd4f83915255470f16217a17a187d53c31c8e0eaf998588bf3f33df697 (by decide +kernel))
  (br 69 (chk 9 3 2 2 5 16 0xbf26448a7c2fc9f99a8cad887a8cb72b889a4e8ba3a28caf6b9985bafe169d089a955e5b89f264af2dd7ec50bf8ba524fe3a2fe4ecf046a867a3298a08d5198c4493b33b68cf2bcb73244e8fd51e544e89351db4fa3146d1f4226699c933911fa2c8a3369e453e164a4b79dc85223148720f2116e62c4c27542275129284ca858abf8ed74274cf9d8af8584fced0b2e85a98aaf08649976264748a929113338ec4c475195b9fb3d0b715ec533e7615e6585c84f212183abc57adc57912b34a890a66938c92749333c5627caf23bf4444654655e4fa344f82c9d55eb751d1c938995f848bf48a88d222fd48a3abf11e448898e922bd11a4791962a953e0af3b17e67dac8894a8f1269d84ca4c8e31c1d5e2ae83c3c1a444c7532bf04991e0eaf5989090f0a7cee42cf0f29309a9f1589f23bf494929a587d9a9e68d0fd476c254e6a15ec99d864d85f663519ac1e5215788d5991941c5995e8d126c53e92115e950a1299130b16a10b21284955798c484955796a7112ac58e84ab3c909424abf44aa34c552a5c18a917e91a1467d15ec5a78295fa590b5518cf529f67a23c47abc4fa8c2de52649d414aaf2de42c5127486b294b3cca4fc938d6a31219dadcee43c9996f0b49d154489d2dcaf15e5b899bcc67cd4fb519f44f89f4e89da7ca367a9632ef (by decide +kernel))
  (br 125 (chk 8 3 2 2 5 12 0x4657ab10bd6782956289da4da7e88f99a7c27d623bcceb7031a3ebe1ba7e398b14b87ea7c91a959e1277e8b68f5f8a386e9f19d6e9312a162553b8939de8e1272cd3c3f6966d0b23ea551e0b791a4e590fd2ca966d032513331fa557e2dc2263afd1120ba93612862771d7ed2cb08c61324eafca58c8476c3275b89da333349c9dc75fa5904ed246d8c96eb14f828f4da4814259a6d262b2309bd3cea27ab194c45dea3 (by decide +kernel))
  (br 81 (chk 9 3 2 2 5 14 0x19489cf48796a8ba248791d5aa2efd079cce2a4547d246b5496b2ef252475e64d5279290f1fa25dde57ccc9ac94fa0ea8f0ef3aa2479a6a8d5a92344d1d4c887c8c92cd41931da794f4566e87bf429f238a8a7c8c4b87bbe966b12e4562e4544bc942a8cfaec5cc2020cf6ae952ccfa23c2251a7ea1d6a22a9d224879f4468bf5b92f250aa15ccfaec5c06e662fc8f2b99eb52d89f09f4cdec3e8b5a488ec84f327123326329a98c798891f66a8d11e4f852d3cfa29f2100d8ae9ea521ec94c90f2cc46a7d6afd35cec2853a4d51a0db0f2bccf8b86514b191351b61e771729524633e6a27a9ac8eb61e723a5bbc2bcef358af4991124d9f2545cfa4944ad849c9fa591e609d1d67a8ed864e475fa77d6c2cc9e43caf2b94f5bc328f2af29f0f3599f3b24aa19210ef1d7e89ba4aa7c85df4b4c84f99425c998793e7721e59a256a7b (by decide +kernel))
  (chk 9 3 2 2 5 12 0x2fc5797e3e8bf4ccec12a58ccd175786145c955fc2c13b47572b52b7174f923324cf1066798a79579ec4f8ae92e9f929252fc4ba7c478c53f60eaf24a1cd7e2ae3992f254f83eb155f4b3583c92b2515e993d88c97eaf25616930434cd3e0ef91ccd2e2fc5f9d43ac952655c4c99cf32fe43c91db5134688eccd0f7e8469135977d2cd60ef2850e672bca38ef99a5c4e88d3b96f20d3e1df330ed2e5b10e55d074f8973e88d14c779f64a10e9709746a7d6a3bc23b27172ef1cc8c27b25326b9d87ec743f49ebbe772104762719369fb6b11a27dfa24f1d48ed63f6f2b51263b8956bd5b126530d6779e835cee33250af2bc5cf624a24f17233253393327a8cc952f0f24ac189ea644694327a5eae4f44ec94f610f252669299c99957259579a992979d88ca845aa5edaef12e4a8d64984ac9c6b24c8248632af2da27afe16b3 (by decide +kernel))))))
  (br 92 (br 142 (chk 9 3 2 2 5 14 0x5fa3228c2da42ab9a98c4789d9ac8f5fc2c21d76578bf1324798c8c91d562fd46fd08f55b4c958bfbb8f72fe76576262ad1715669ad42ad321faab8b869d556a450d35a96ec61466308e1f48397e4718eba2fcd6fd14223d56d343869aac9a94b17069aac7a0fb5950a649a85d1f5fa2ada6b5909dc564aeca5265d8991e5190797ead42fcbe89e3cb62644d6ba5a888d746b3698c2eeba358bb319431770723bf50e14c50a649a9557ead6429f06715f3328efd498b7698fb2fd760d64b8bfbb97d132d8a5444285fa9945c5dbeec61ac498bf27d76630a11ad2641cbf5dbf4d34385dd44a1857ccd25b48cfa8d6499cf495a3cbf8585790f4f0af95ca517042d65429990a5431489928fd28dda1a68725d6a1fa5aa1c8b8e6952f8991ac8725c484fd4bb14a392b2ad2e3ec9eb7978ed0932643faf8990fedf5d16a8591244d322329942d2a51d1c4ca5d1e133958998c88f0b13f3e86d1c89923bf43b526c5578266b2899b49fa324ae6623250a547241cfb23bf44a850d74eab71194ab153eb3 (by decide +kernel))
  (br 137 (chk 7 3 2 2 5 12 0x4e41ec31489148c2ab8b96a4693b2dc35926af156cf3ed749aa6e908939644cc851e49c594d4a593555c86aa2ba871a683a1e67c868616a5d26a55a353e099679ac5f96ea334d2a27c4d1f44d4c317126991214d51a23da6b559cf4368b3114a5a4e629b6ba284599e8b516aa125628e7628c915b8a309155a7cb350d766aed (by decide +kernel))
  (br 147 (chk 8 3 2 2 5 14 0x2d485a5e53c42c5eb5ba95908f91c86ba7d048e435d3e8b35744eebb215aa3490a222235d3e9112235d0da2cd5d9090c10d6f6105f99f5d90cd51b2510b5c56a45e720a313d33754a84cde62a8931663733d2342a649190b49a7652ad6422548595d18567171de126790875092e8559ad4ba2cc5766b2524210b2191a64126b3166f390a6ab54685592a8f21e90bbc7788d499335b846a4c87adeb62d67e0ef3a91e7b34e46b33ecf43cd2a28cbf17e432ba4ad8477bce522e285a2e591592c89d93de6959e88f3bd4f05dd56b24cd5dbb867bbcb379a643cd565984bacd263bd9eb517f17908286ea858b33bcfb3327a5f887d5456cf6b3ac8b394ad42ed7f179abf42fd7628c948859b64abfbb85dc5c5fc2e6aed (by decide +kernel))
  (chk 9 3 2 2 5 14 0x2d45fc5c2ae1e3bd4221f2b46672156bebbc9097c6992133ddea1ae9f4ae8af2b207755a86435d3e90f575215aa34629a62b29098a24da75d3e89ace49aa176d22e177114389ccd6435d46c9415d5a94735438a39b9232e28ccd6422bc8f41c2ca16bf4a9210ab1917e559768d4f92125467964909ac5acf64652155d5490d0ddf3d22e216a59e6959185da1f2b48c678bf5dc5e6a13d79a56322fccf06b5fa8c4bb4c9a92e2bcfa2ee57c8d32bb90bf445eba1dea59667a21608751b89b64a2ac2a8c5aca732548c4f4bf55c5e6aed242484bf8b94b14f90d74fa2ec5fa435d24245ca7c86ba7d2da45eba90ad51a1a723243352324b93518a6992c90adeba7d12e1aca1c84869a8a5cd6da17659c1c2fe6a3147d5bc86ba8d9283edc41847d1e91742a541862e2343d0ba854ad4416b352dd1a4ccb591923166c4cd62f5d16b574a54c8496e29493d6a16f2517d34a527d252b5b483e9336b0d24cd8647219e84ac8d1705dc1e462b78952e2f3512a2b7338793385ca416733266f34ac645d8ef998b31a62e3145192baea7b2327aa54c8ab09f46acccf5ac85fa2570f14abb28c9285faaca39a9b494bbc97852cda45d5b9aa350e42cb751acddb3b (by decide +kernel)))))
  (br 137 (chk 9 3 2 2 5 14 0x17c55b3c678ee2728d49e9e0fab744a4419e229e4639ae924aa942667b2ad3e3b49faf88ca6b338788f43c87cac28c362b9ecaa0ab769275f0ab469a69fae88d17c9e91a5a8d376c3c8387133a7cd63ec6396f470e2469ac8c946499322dc5b8fc49893afade55ae82f10c4f65f391a65b91a89146b5a3a3c9a96e22cc73585ba268e4541936da38ab5e4c71428735cd56a4d569485db0f3e89a9273d09aad65612735839c4769261f45e45a0e1169395a3490a3a2227b28e9311d4c89338893239ae668bc655eb306d33c49b1d5627217a321ce0e8f59863cbc459db0f5b8c72567d89f45add220ce23e964f92a93051e763f45adcc71264791663aad4a41c46cac3dd3c27cf683bb424cfa8b9dab30fa1f517a6907769173b53e1071712b359f58eab22e5b88eadeba27645e3257119588f3331f8b590a5f156830ed4888ed74ed9094b25449ac66759a394d1f44994b1d11d4a60eed35a2d5ec515615645a356613b4ae668b116889daab578c52345b98b1d488769213b8c563aaca35284f98eab13a8b14a2669145b144756e28d4afb26616f333b45b965562bc52aad8a5351d146a57d8fee628c3ed2626546912bc9d89926676e2c25a84c52ce5609348d25f7890b77ddccaa11619d212d66a8d135479664595727045a851a09d47a2c4ceae93bed6e0b7b98b71fa2d8a9104ae663f459271428d072499dac555abebabf (by decide +kernel))
  (br 142 (br 89 (chk 8 3 2 2 5 17 0xea148bf35a849515daf82ac9595d767e5f889095cfcbf859565d88914839a247f5d1126b7e84fe6645cab94733b98fc9287b999ae32470c94c8b53e85d24c51932b517e2a29dd7dfac924a27cf6494bf95c651242c499d49292699899bf4d62fe172b509542fcfd7692a24abf3b4e61acbb4f96905d128ed36ccc308c98b9dafd4484fb256a7111e42c5727a752ee7e1d4bb4fb4c48e66325da48c32647214b9331db214f919099cacbd3f632592464f9e52a10e3e92b3349494a3292a2e7517e7ebb5421772b464486570b25628d258c92b2fe1628dfa4f00a256bf859a532264959f4a10508be56264a15fc2c5b4f21d5421d4930d743126553ebf46489f1ce563a9c56aaf (by decide +kernel))
  (chk 9 3 2 2 5 17 0x49cfd13eb992f44897bde56b718e678c75ba943b93e27c49a856e19e524768d2a4932a14645a4f28ce641324ea4cab639fb7d3b8f7142994651f2b0f71e58d1e94d524aa257694643ca335912b4aa5f497e9498abec284242ab3b8ab679e6b28cc1d4a129a68c7aca5e2d3252d3337b83533e420f2c70f28ca2d1f2b1693c8bb4a81c516957e9694a6430757b14449422ec5d98eae2d47116455a3c192c59558e5595d07e92f19c3b6d4f4ba6b45a8656116174e2a113a2ad1e32542fd8a836c942deba95314388a18585d5ba2455aaa27455508b72d512154254c59986d254c595d742acdb25079a4d3eb53cd6462862cad3bae8aa98a698b850db4951424fb142adfa35cbc2dcd33b7d89f5556b491421ac5d3cd3e1fafb55850bf4c50a4a592ba49ad26554fb2d455dcc2252a4fd330feb24ee435d5bca4555fa27d8a99488ab55455a3c5dbec3b506c5077558c55d8ab1fa5bbec41956c51fdcc62879a7c50b1c4ce567ddf47d93e63e6526518c55d8c93eced2d499c48c528c62aeee6551f6aa89a2d479464c938927142fd126c53b899a334f41c5a8c999a775f0f221e33274f8f328cab639ad4a3f45587148d54958d6518ed55a3c2ecc51f85aa844cdfb671224197755314d68b0d65543aa3cb22ad421da932ad8ac710b379614c8992ecc51fa555ebf (by decide +kernel)))
  (br 147 (chk 9 3 2 2 5 14 0x121274bd33d4644455cbca78ee95c8542ef1693bda61dc8f24d6e3ed76c51164e62e31434a851a1162aa8b5ace4575168b9a4894e91742c1e499ac93545d0b9ca344c8c5264899ca764a4cd175dc4590e67a2e6f1564ea2eaccd413355ac90b45e9321090d766e26aa1314fba4ca5fabf1561fb2b45825a2c90890bf4d676a8423c8b588654acab90b15de2428d07d90bf48789921e4a2b30b3f6432b24227759242132bdacccd177ec64b685b4aab52590b22cde11ea3254aecdc0f2993d916ef9189abf4bd24a5a92c0b2992090b959bcd622d6d13c264b5359ec264438b54cd7cb5bce172b4985ea2f0f0fa5ea6443a3495a55773d59848ce49c862c2eb3250de42eda2c2432228b9beba1a49ca456d122244d23c9935d9aa3449865348b3466b2154599a51b3d16a4f427d245256b6d2a827b8332e0450db4d21324f08f9ea23835b6b22b3211779089588d24594b5a4ca522fd11a628c70d28b47834a2d42ed5fabc0f67a2b33d4d5fa45c33d161db2155bbd424e49c9df6d13a5a539b6c94495624acef06db2c9642ed137b283becb21a4bf58a18f0b3ec1431142d1e7de243b4b24c99e6b09aced0b479f6a31f64cc888fee64647731cd6465deab0d624a769dd8a7daed7ea5 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x8b116cf19e0e624b2176aac1db2127d1655b3ddea113e494ed3ecef1629f4588c8792548cac47e8b5b81ae2b2f1322e85bbbcf3211213bbdd5611a43c9f13e373bcad075db148ca2a4c96a7d84651e7da8c62aec3ed465de24aa4949a939a6c64a690b315db2107daad1a629dc5d88d51a7cd612139aaddebf20e52d0e1fa6b3b64211958848a94d68b4a84a82c5e697d3d1622a9ba452192cac95a320fa575fb2b45a3c4ae4a52e1e3b42969e468ca3f6568b90bbc22a4ce4b593c92f94a321e476ac5561fa955dc1d8a1a451db44596a4b16a3d81667a79255df2324246546c90da5e87e8799ebbe462d66a2f52510ab52594d1327d16a4cbf5926b11a4f846b2532234411f52abb1214692ac5099909462649093c484694c88d509ee7a21e0eed599232949a85288b25da4ac94a61216a3a69b42cc8b13250b24ea255762ec45666611333485d94d228b62a3494ada2430b3bc7796477a849e29485e0c42cc534a2cef32bb57eaf (by decide +kernel)))))))
  (br 123 (br 99 (chk 6 3 2 2 5 10 0x5baac1931d4cc8fa9695c94d623a7d55b4c122b78994afb022f2b41abde64ac264f32dd071313a2654afb5583baada6c5117132c555862c748b9592663a89a949a98a45dfaaf79862a95f6bf (by decide +kernel))
  (chk 9 3 2 2 5 14 0x5c94ab70b75ca4c4cd062659e3145763afd5fbcc4b8b95b8bbd3d3f0c5a7a7f4b2444c89764bd435a1f1353b4c25ea5132c51f6bf0c9192739182fcfda6a78e899126fb192a78f8fd2bc2e64a4cb14193513189969a9e1ebb1359d84cafc57a9de605b538e629c7b4ba4f3b16e8f99e53d1f398b79385cc1453c752f2b6983c9732b4943150620c9348cf35fa644153229592a75dc843ed4629da6474f52e5764acfbb98fb12b57bcc578a35caec89972d3ae93b0af95bcc2e52751bec2bb2b53b4c4698a2bd7e1943d50e52b254ebb988b13cc4698a53aec5cb4d2e2ec37b4e0b171135f8de17ebb18ad3928f35a8628e28724421c52ce71355bcc5d491899ead3276699e6bb538a1a26d30b75f84cafca77984cb141c4b6a769cec8f935798b51299aa9e26ab05cc8d255f8f306b50e767fc8d4ebb9091d3ec7d9139c932c5052cb588c4d565d8b099448d234d7dae44d6264d5e650cfb5d8a5aaeaf88548c4da6a72be3ee4e28c46aae26122ab2edea3ed730f3391465db254a17657e9a2ee428d176515f6fd5cafe2e2dc5fc9ca50b78f8fd2de3ab904badd72831174199e13b5ecf2a50419cdfab95fbcc9995311f335c85f98c4d62f270c693b162647462d644895f3579aac23493a3b173b9277d84e491ae62e7724efb62845c999d9ff2324d7e2dc5b98d430739d89daddff2353aec2863a6285da26a7488ab31447e0a509234c992a77ab4e569f0d65b9560d644cfb33099ce63f250d69969811eb755a45f62649d96ea30fd4755e4ac1ce56b77f8730897e8895bc8deabb0479f4b78981fe721cd6f137aaad4ebd (by decide +kernel)))
  (br 126 (br 105 (chk 9 3 2 2 5 15 0x85a57071420faa1aec5c50a32950a14862e9f18e1de2eac92b45c4c92b0790b142ed3ea189f9592b85845a176b1bc8f83acc5181f60f570cf39d2cbb9088ba1d3e4a92112194a84bb62a443bc63add4247459c2c9f9df2b166908d25d8b32589f9deb3398c99dc8c2758a2f5434f4589f314ef19291acc41e625663e2f41de9651ace3a2b3230b391c1c9dc7e435d18a246bd50d3d322cc5188ca1d666108caf54262855cec5f1124fa1d669713e1f44fa1d66bb998879075990f465de8721e2663e77a8c21cbca85321599dbbd2b8ca54778839943eaf2a14c89964cbb8cc854ef50b75084cc7d1751847a5cbb12a43d12958a19a984518874b9bc8592191a6421cfa46512465234ca9c4ca3a5393b23e83a773544ad46297647d0f9d9218ec5d66222872644a92e2658a21cd6b30de1ccd64ec1cd3fa5cad0ea70873da8c21e87050d763e83c854e26b114ed6a4f4a326b3b8baaddeb9 (by decide +kernel))
  (br 125 (chk 8 3 2 2 5 13 0x5f9df3122f29093afcbd252959582eed66f252ed8bc745d97e2fc8c932bb4a8bb24f7307927e921e52a978b899c640a38fa2b49349154ccc45fc9dde12a2ad7f2b05f5f943310ab508952c58a5fc9d8ea51762ec978b85da5419d76bf0bba58a349d3f5fc5d3e0aec7e7698a22891464ac6425f1d448a31574ba56331725e23e62a5cbb4acad661663fc9c112b34aa5c4648fcc4e6534b7a788ca864ea377ae488893a8d3e1472709f5f9462fca314d751616ea9c648c9742ed178ea557a2327f25c17a8accd2e830a59e53e4cd4e5ba2c4bd2999a4e49e2a1273fa962e88a8dded7 (by decide +kernel))
  (br 121 (chk 9 3 2 2 5 15 0x14f0b55eccc4854e2e4af1723d55f5d59853e967b09990aed7f2326e26537ae8b31673b16aa79ec5ad665e93390a2daf2715e638af9ce4218a932ccc75f812687ae8bfa7b1e9615e4d6be9fd75334b830660e4293aeace4f2b1de959214ac255219ebbe4e3bca2cac77a576b538b79ccbb06ba2ddf27a785f8d74593f2114e4bdaebd0959da564b8a19397e24e8b6bbbe671914f5a8ef528b357877d3c232a377ccdae2cd1d918488ef490994758ea517e166a72589346a7a05f47166939fa66af9588c94962bbc57acc3d82ce7ab59d879112b513d5ce7616b1d4d69749324a7c6516d793c5422a9d9ecab4c89d9ecab5a8ab1aeb54b84f89f4b890a7d473b2fc9a97aab9989da8c28e76cf16ab318a598ea48542ab938992327aa9c266655385ca66a790a7c90af443aba21c4863264d8d4eb35dc7c2c52e195ae29cbf0af6b8995f865132a153c852a242d75e87acfc7aabc9082be5727238c94486b9eac912649cd73d59247aea644ad5ea5a9c25d726b89590e972572757ad5663d42435d93abc5aafd8f0b0c5578bf255762cc2647d64a6b5d25c456569a992ef05fa549aacd76b9a280d349aea1c5dae49589712e99978959212fc535d10e4ad5e55b59bc5da5e28e962cc4ae2573350afb992ea58e85c923324b35d0b364d242e5715296991a54556920af25d42a717e598654aaed7210ea728453a95933518e5d9352950e48d5e0ab4b976a515f23bb84d6ba7309e3bce74b0990febabbb1c849ba925c8a4cbc29c5d8a6ba264ab6b37853a5d4a1474b2e66b1d077ccd6f398c717255ccd2e17f335dc65ea256b30c54587aa2d6618a7f55bbe4e1de45566a30ad96652a8e967b12757c2ca5a4e314a70a6ba1073324f6b0a7999474b77a2daf17 (by decide +kernel))
  (br 133 (chk 9 3 2 2 5 16 0x49c948c576d749706bd757ebb0a193857a9c508f54895ebfaea8c27f1d83834cc441e62af18a166562c7494a60f1d5381945db164e9112b1464f93976af5f857c1c1ee4ebf0cabb6bc84578bfa583dafe4e11a39abc578af5fc9e5629ca585393afc9a92f175183e91b292e49915e0a28362857a2c995f86553cacae92f175da540ca5dabc4cbd54e0a79a96ea5a55216baf423d8a15e30a962647a95f5d14aed93a4c528286b72757a8d7ec704f1cd423c89316aed4c8524bdb68fab506f47e965fa851245c47a3e99a2f3b21e5fc8f192b195a3f271760ba972ee761925bae699cac64ac4a483da2eb6bf9397c24648e56939bc4ba4e49ed25f9f88bdbd5f47a3e730f2285124ca1dea47c0878791f4b49e7a7a912a308d256539f41d11421cb73e83a2292c839a92b45d2a2352b45cb50993ea9e429712a2889746aed7229c26646474468798ea469583d6464898dd527179274c48250d3f27f3183c844d52e117574fc9f8992546b29e56839cc4c6424aa5eba0de9924625d927515f4ce56939382650e8d255773d0a39f8b516a1e8b5a64b5279d42791e933164e254995dafd5e14e5aa4e17b4b5dc7c2d5339a9354f62f0f11a9a9274d5179e8af9050790abc22ebf9243d97e4e0933dc9d5e0f68d5dafdaeb3 (by decide +kernel))
  (br 93 (chk 9 3 2 2 5 14 0x54c6baf453853cee425ea7c2e66a2647a2885ea24b946888d249dc86323d592b32324697a9a8b90b96bcbd2990c1c6b8a72f4648f514683d845c9770a1931fa8ace6b0f1ae35d221aea38e93544453932c97a8bf314bd2322bc4cbd592b31275f84cb246b9728d59846acd7b892a8992e5154d45c845dacde76889ada0f5509f1633995eb35c8af28dae8d09f5f8890faf52bd66c9ae89da9cb314f7b02f63f3b538f52e5668907159a7d2f170a799e94afc9da9cbd1925785123572b39a8990b30a6aab93242353264c542ce4e1673b3e92752937595557a973191294594e2cd4f13e599cc2fc9e34abd33079084ba54598a752810566a33124ba55733b15e5fc9c486769e8b93266a4d49ae24aa12a64895326f3354f4254995cc86ba2cc5991459df52ef58bc8c117a49337d3283bc7d2f4863245c529ea9f6488cc849f0a20b2af0b225e3ea58ca558a26a4688a9ea1c4cc844c46b439174b83bc5c994f83ea0d5e955c92318b17122464c95286b11b311271f5ca7c839452471f232c51f8af29c8f9948d98a557e0a764a2493a643e846ca5194a88bc9c8d4cabc484b18c89ea1c9ea64b164bd44a8a21178fa56321b49511f24a1f3121f271db3b46ae5672b (by decide +kernel))
  (chk 9 3 2 2 5 14 0x14b3b5334b8a5d74a5bb58e29c62e963074b76a5e0e24e8b23ec723e978b887917b182eb168b31d0e39d2c2f8e647eba18a87c466623f4b14f0f27a88cce2e9721e43d338bc9dea0f2255633386b3150e22f3d93c3c3ca5e45c87a1c8783b3d2972f9a91f08737a24c545d2a16f1f90a5d721212febb1d13264c54998c916b2f8aa4f0f16a193619998a4549553c5d5e15d1931725d8c28eba45c8b28e962652f3b143ab8ef3dc9c5385f9df5d2af4b9993b11f8bd2c62e961853d9dccd2e1124fcfc8f91f9fcec449924cd2d461ac465df33939cc778d62774b49ca596e1e0db6d132a7083258899a85739889939ed4649c3984cc9cd74b11f4fce72b12a9096e4f9333b4bae425dde2348e87ac84bfca9271eb1dbda643beda8ad6cf61f51d12650932f513f20e73aea2a26288cdcef93dac8e9ea8a8574eb3d93d6d162552126a8ba2b3d115539212c2ef998c529e2f1904bccca74ac1e765e51709fbd526538a73993f4bd751595abe46b3 (by decide +kernel)))))))
  (br 135 (br 105 (chk 9 3 2 2 5 14 0x23eb11da4cd46908bd4a98aef09553915918a7d352349c5e96691c564225463a32c51163b8acaac64de56a27267192b5999dab39a8b31da9ca2aa724e273159dc84558b78aa2acd733598ab0aa98cec8aa732b53cd50e2144f92b4e54ec548c4c139769dc3793547905929da89146265733b913449438c9f4908ee2f42ee4b3f4d5128ca1d66ff2665e88b4edde21e6a2633f263692b638d142328b5466a4f50577dbc9e9db81428acdb409d50cac1f542a3ac8599f49d89cd44c87a1ec29cae3d34a7a29cb376c848fa2622d332e83be665d3fd0e216c7518a349566bd9c844c89db57a2672b9e8ef76a8476b144edde95a6a414adcf64ab39389f09921d214a9572dd3ea720e10f0799843a644f90e950be9d9292176acd76f50b7509461569ccd4a30f2939324aada8d22e269173391712a8512abb3688546d349a9279092b25435cd66649c93a364a177430955dcae2f3d598b509647cec21e9a1eeb6a32720b325a1e76a723e9093d939214153d9d93927b2795aaddeb9 (by decide +kernel))
  (br 93 (chk 9 3 2 2 5 13 0x1070f531a9c545072551a15f073d58a2da6d2563221d3b23e4642ea8dae4560f8523e3254e7fd466ab31194d5ea7f84d4c6f53fd6613d4652f2f2dc2e915a78b73fd133f162235222ecd5aebd07ad2c4fd6c57aa3435985e95445513316bc5c18a974a8b1262958b8d720e2554e9f20e8b9174e515198ff107999db3b45ea2b39a827e7683898d34ed1dabcd469ea70a72669e8bb5c1af3d18af58b94376ace4253cff2bc49dea57acc1076b5389914e5d908994a84ba0e7f0fb350832758b5d7b23082a2e9513520b1f7a8a37faf54e127210ca9e9058ba5448d4e5896e2c491a665b9a822d3d25909358baf5ae4c44b8be4652543bd49fbfc242413d55e4ec9dbd448e42afa8d0c3d64b1f1259a89ea3325908a1cd62ed759c2c2548348e7617a8329e41d0f33277237a895086bd5792f2dd3325e5bc8dfe15e8d2320a66b46a7d72273050afa688d76c840a7a7a4b4d3b6421229d2360a9f26a4e853abc3b906b93fe9a956290b2624e49f4c58a871db3b24ab68b9a367b2721622c82c5ced9d8ed18a331da1b5122f52b514384e66a82c944d67a5ec5e4ef512a134fa4a57a20a9546823dec132f592a2f6517a2551a9fc5abc25505929da4952320b332477f2b25869a4963259e6b933d887135a8a8a5964211b7b5cc9421d1aed97bfd672b (by decide +kernel))
  (br 89 (br 137 (chk 8 3 2 2 5 12 0x46482713153a26aa69f49d2f516484bd578cc8c8959a8f535d3a4657b851152bd434692b9388d20f3b129a2cac31c8b3e972ab9a8a1a34b08ac9ae562360f35bcad4555272da9ea0f15a5961116854545bd17399d8449627d3d42dcce639ac3e9725ed1d564d4a5c1c94823ecf4b9ace44d6964d55b9c8b4a3d15afd365733296266850d61f4e262d2c4ae961eac942d166a18a8b0f44ed2b3393d3d6de514f5a5a1642ed (by decide +kernel))
  (br 133 (chk 8 3 2 2 5 15 0x11724245e629dd0c4a91798a76ef0ed8b864a7317a188bcc49092b45779044847d9e8a74392a0d64316b33178a71055ade5172733320cac4ba7225c90ce68b191395b9392f9574389e97c879894d4f55b9d88d4f49e8f64e11a7690424cc50be8d9ca4e25c3dc9f1622e999051f2b1399dc655e113351122691936d348b96a28aef2dcfa1df3345cbb3d3b546b924a4d5271399ac9512287258c8872bc929da2bc29a2e4258ce49996d2f64b271625b876c84b147a5e56ff0fa4694b16f330af8b904265164b94e7a48421c949dc5c2f5629ecce3227a9accc3d9171744b5c254a89b69a46441543395e8d74c5270b14e97b1912e938acc16732b998a1b4a93cac2f48b4b864b5cafa5bbc17a952748e0c26d44d44368954ed149e97b399283ea1d3512a9ab262e28ac29646d4d5daf5 (by decide +kernel))
  (chk 9 3 2 2 5 14 0xff04cabddef51177a9174a91722d7b5b1179387b2f48bd8d277a90749c90ada3be72f55792519283cd411ea28d1434b946ef26a28dde6b0ef928a78b9edaf4b0bd9e838c7e7e52c5397b3d8b9512d48fa0f3352c6b9728acf66a1da6ba9b3d1ea38a4f4390cec4b89cc166649c4e97a979285bc85da11a93a2c24c35d0d2f2fa5d0e3b476a66c71da464b7909624598f3918f270be4a8b5494ed978afa7f2518aed90a5cfa0f4a68d298d2e48673192a69a84ca74bd9289e90d338bc9c4b87a13b2545c495174b98e4e24f25272ed5b939629a44ba724951793823e666731893c944ba72ed5b890a74ed629f445d3317b272a8931ec3b4d6973194d3b58a877a83cce44e6668513d9383ed34ed629253b56e671da21c235da0926676dd5279a824d1b259086b2a64b11b2545d2a975c841666193458ba149a92f3c8b5438c519e9a7d1179393522f273ecf403192e9682b16660da909e49549a342544353af55f2b (by decide +kernel))))
  (chk 8 3 2 2 5 12 0xa731c7696e22a1167d9ca9d7a63cd44f84e56ea7458a6b5c9f2f4459af159d88d0cf5396b2d4ed3f91b351db27a5c848398a53836974ed2b2a3a5276c847683fa1c67a454e0ed8a3b4c523573354f89a9f424f3599932c56383f82c5176b20c5b8891066b313e9eaa75eaac14dae2bca724f2b4a847c3d4af9ca4f2b62a3d8e11ec51eaa720a4e54ebd31c17d1e3d4b918a272c55798e86272f52bd06ef5591f2e44a88fbd44e686af5ea9c12e9c98e4b21dea12ab75c9313d41733d479844c6fa1b57256521235433957bbd470b (by decide +kernel)))))
  (br 138 (br 94 (chk 8 3 2 2 5 14 0x146ff18e8f99e22749225221de8c96ea37fbec0fa098a2cfb3d3faaca38982de0a8caedfe09dc64faf3132bb57a9c08f93cacd3378894f44fa3f35142449744d5462263e46444ad51e7d8989d9f6770a113998c16663ed135aa24496b3190ee988e24487748533829070c289509a428c44a0f3369828f0a3589a1c90932518a322445c1d421f7658c8895a9f5fe21428d1a6911a990276a35387f96d767d4cc655eb30b552d3b4b95e1fe8b14eaf89853cec57acc4655e7b02ea84d2415122249995e7d8ca2de60ef41a5c4487d8ca2df610e8d4644687d274a78cc8c58bed76d7 (by decide +kernel))
  (br 89 (chk 9 3 2 2 5 16 0x3251f133389331c464c5e4e2658b2b29247e4e62bcc27e56192b52425acae0ed326a5396a2d57e0b5accd65e1c4c51374fb4e3a26a4596b591859a9165a9744d6665ab251a2348ead42ac9392e6a233214d6476f1595ad7c958c708b2acc3339acbc5a8b521cb74d45ab1c4696b6144c7cfb1315d0d34cabb1311333292fb8e907224ac8594849a62c153a44d49267350b09dd074597721468a489996a1d9a8752ec4cd749298b4d90a342429ad9e324864a264591255aa0a89ae9493ec8cb148cc969a22499284514b651c6416532b5b6a749aa3e5ae2647d13999497dc74e61122249090544a0f33698a3266d389a345ae271d438bb48c58bec3d85ac9cc7919f62651327e63beec277063d66ba16d99ce66a286921de4ce6b5914749b9851a34b5b0a24699335dc1c1474d4c8b293ab17da6a494a6ab22ed4f2314f1390c64faff091c85324850a104715a923778b51494c8993250a284715ac9cc58e9191de28c6f13b5167b218ca64466723d877a33214ca843cad4fa324648d34922e5a89c9a4c90ecd43cd2ba2850a6450b26623e88b2265ad2c3e8e32b4998a232349c41e4b67d5dc851aaf09d8c8076d7354683be966b1ec9e91a3e94b2ed4e92d3415e53cccb5a493d1627d04495d46a713e0fa1d46ad66a29cb590cec779359d9113264f179187fa2c46abc9391499a4e5914e5a94b11951cec43a2e673508ca1caf9d9192dd1721898a310aaf1126489aa3444bbd4657ad4296a33dc5c2d4e25242bc3b354691777a2de6d7 (by decide +kernel))
  (chk 9 3 2 2 5 15 0x23a3cc8a2ec8e95ef39a9a6a711d3c9622acb14c446abe724cb145251d48862aed5ebf11a20c93a8df60c993a6aa379b5c64850b125aa94a49931d2e88c9a6591a6a14e8a15242dcd334ce40af89dae9a1e6af44e7b193e88d2bd2712b29e462653383aec29e26d362893a76af2724649d9a8b78eaac4753741c98bfe662bc2358a9191aed7e52c4ce325bcec9ca32bb09f9fccf5193353850c9e765240faaf28d42539fe96f36bc84528a52dcbb34d4e24e7da2c49d225254abb5f9392931905948a658a13a8e834d3ac9b896448d32146d764d74146d72ecd364869b24621a71d2287dafcd7314d32cd262e2d410ef36b82c9e4244795ad263a5d0d32250e89899c64893257e2248cbcdae62a7444992112f36b84962845976bf18a366a14b3d2265d9a638a74459567991d0e29d13548dfe52a3576bf15e24c8c838afc6b46ccc5fc8d7621da6c516a26a93d2c5a94f3b79b5e429f20a524b7193198987fadc48a3259518a7a333310a3e9acb5a5e186668322658b4c8e81accf45d3d4a19eaf418ab2562728ca7cafa7a2c41a6626f316211655d3ca4c6626fb6282266a4653125ec5458a54caac899350774cb163af312731522264559474952bed7ec7149292a51332457e1d44ccf74d09d5f96546ff26620d33458509a44f94b5083ecf56a894641f6b20b13ed66ba2e27513391d3517a496546d77d92b2ba46d24c527a4688d3164ea5093a843cb151a14a98a9c1e50e58b14faaf09f998af3d83b9f4998a7a59ac8b917a59ec1dc9f9195d0899ed24b2fb5194728a2be8e9ac9c52e9226b4b4ce731707628e664c6972f45b5de6116264871f696a3315a6ef (by decide +kernel))))
  (br 105 (br 144 (br 92 (chk 8 3 2 2 5 11 0x1070fb275b9171f52ea103da588f9ae4e1ad2ea328e24b278598a538b5314a74d4b7af9174ec9394e4a4995dcf45393299a2f1d9f85aa6495a2e9a9f45bac295a0e8d0999dac295a334d8f9271328f98b3b12f0b12ebb7facc45e6a1e4b50734892b350ab83bd49da2e47d4f157079a9f441d662d5171330522e5acd5568dae8a5a643ba568b80a672998c9f45991755a369a0b33d93555c5c558aba5c1e7aef (by decide +kernel))
  (chk 9 3 2 2 5 15 0x1da1d4778ba841f5622d2b176b1433c95b18a10b295399071fc2eb3c1ccee2ea542873d1ce2e9fa589901ec1d92955d88ba9c7917699628bb0bb4fd0c3b67f0b0bb45e7e47c1d6633c41d9e39d2cbb04994a54959234ae965da7c4a49953b15231d2c626434a2cfa27c4ca54e610e4f12b359cc8b1162af4f33c9139a7e9623c9f9c89f13e175167688f31cfaab272254244e69fb489567a9d8a13a768e7471db3d24e106172b16b5f29b1f09fafa1d67130915188ca8d423b4bb62923076e14b9d363f3b42c8989ba7313b59470b549ca71f9d9dc534fa0793ed1cbb42e4b1921624a99c2d2e24699a5d770759bfc13e24c642adde694e86513a3b4ca233233ebbd3207976a643bc5d459325d89953a758a1245582d9ccea2acfa5905b24e7b47939494591567d459a4bcaf62f4ed9c8799187513a36964c53986d4388cdf5671da276777f95c1de6f919ff273ea6566092af6324747327cf20fa752ed32b308e9cc7d4ca9d2a24648ec7311ec778fe639cc29d3a2748e86cae9744997b2345876d0d2517b07278bd1fcc739d2c918f3958f38f835cac5ea2e0e970edae8ab24c33eba24d2a2acfb1d0731df4b55bb6b2790bd7f95d5a5234594e2766914e9d2f63f39095aeab224cff3e867c8c35bfd7a23f5d1d447ce67d76a640e4995ec6542f5 (by decide +kernel)))
  (chk 9 3 2 2 5 13 0x326971f0c79e90b2f5468f2222730b44656267399ac4c266874f91f0d7136391f5d855c7c4f8d71358b14126b750a2eb90e620a913d894a45622521e8fa4e97a915184ae228724a244b588a2f4b149888778b9fe7aa8d4222c88a0aab628950439f48bcf4f6a30aec456a4f4cf8baad72ef0b54de7a4fe561929f4ae2e05ecccf61ed569f1239e84ead66a8f9f62626e177172570b378bf3f1463398a16a446bf0b95a3c4692b4963a4d49aa245acaebb1f10e4f6962333306f99c5cf611eb555bbd722871d4650b0998e9128c93b42d462671d063c95130b24b1943d643ba329a8bd1928cd664ab108cd6cef3da763be67057f82f4829ca8d4513a274aba54da42d13638859f5461b4919fe64a8d335d17a2231f3be969e8a4c444fcd6264acef1de8b0bd9ca660b3303cd76225c91d64a7a254959df3327e77a8cc782c95eab3 (by decide +kernel)))
  (chk 8 3 2 2 5 14 0x22c46516bf0a50af3c9332b4651e3fc48dac1ad5e7b14a23b2b57a3d7e2bcff284244a649d534ccd61329c9d626bf51c2c629271db651330cb3152832bb55f395f91d22d17272938d633d06c50c58e849a2c994eafe26ab0f59993224e8bc4c1569d7abbd42217133d42d6171d216286267aa757ef30b518de64fd432e22d6769cd8b2b8584ad7f1d21649d0b95ade8f9f6263242d5231bd3216b31649d40aa98ad616930a618b4b42d7e13393c2cc595891c2d3345c9b1d1e62274b0efab87520c2e7a8c82d64e931c4c5959f42d45a93d42afe16ed5783b5de3263e51c9cccd275fa330b16e3b63e4944b897499de7e3149cadd53998bfc949d26626442d327b2ded71d93cadfe117ab9fe8b0c195e2ef311923ac599a4a76cadeab3 (by decide +kernel))))))))
  (br 122 (br 144 (br 105 (br 83 (chk 9 3 2 2 5 15 0x879421767126643a853a7680bd2cf3a4889ccced9c825284ed1e69d28e999db4913a76ce5de2044110744e967d0ab4e9da27672a1599a43ce961414ae3e41de61fb3d33e96753993d5d90723f135041f4e644e724ba0c83aed6643c415e63ce96416724f23e4191f489057989ecac35a44f3a5a727320e82a5dde21c829cc76ce443aed3e9905f5d83598b392ee0a89afa44e5a47ca3a644ee3e419e79329e4ee3ebb7ec644792b4b86d3f532508911074152287cb44e5024ccf421d8a4f51979bf5deb912a0deb30dec529e4fc7cea0de799d43aa563a2653b0eb112c69dad6a78734c49583a272d12d2ccea2a24f3dd8b1d268bcc14888bb3ce0b511727520e2568782b141e7074144da8837acc5cc7cea24c4993c37a668762cb44cd6643d2b41ea31d36862a7a8725675bdc3adee4d50e48d35898a18886f47e0a471ee438a18884090e6d055399c60b652261c60a1dc8f43d2c954e83aa843adee53d2b4394f4ad1f238a1b2c3c48e5a5091fa5c4ddaa9 (by decide +kernel))
  (chk 9 3 2 2 5 16 0xa920e51b3c4e51915733077b1c319c88f11334ce5191e92e0d28754a2d3a0d23c9f45ea65ee25c7788349e1e13a3cd2e0e8b17a99678ef226106a54f95d7791311195a1eef12e9fac9e43bc9f89a1e99106515de20cef8788ea1e261df0f44ef2043a7ebb13b48778f721c6e754eaa5daa112a4b95220c2acb23a9a5161a53223c8c902558f45592a973e84acaceb0699ca327d1634be8e7fa663e0f68b1f4a909a266ff92906990fa2653e43cff43a55761410f53a47d52495770f28221d421443aa8553110993d8a123e9939a9651c870414ecb4a154c4ddab30da598f70ef67a94b31de518932ed5259ccc678da59c94de0ee7ba8c41aec3f4a555bbc4192e43acd32b9166529720a982bbc41552b99982cd392ca329d04b9267963a94fa1df07159a3c4c41d265d8bb9e8a94ec89913acaad05a399f4f1de51e269c8a1226a53ca33411079b905778871025a6b34f152ef89ccd161025c8b3294b98e93420e89cf49eabb1d599f420d7610e4ba0ca52cd0221e7f8d689accfa9d20e8d8b3a5877c1d1b1df4b398ef166b94b87facd76fd4c84791f07917631a1d537f41855ce4a3aa5df0f1de296721d4a2a8553110a15488b2844fa645087947aa5561cca959c4ddac5 (by decide +kernel)))
  (br 117 (br 92 (chk 7 3 2 2 5 10 0x1d623550ea62d042a4a0d0d2737832aa54e2544f9114a9bc315661fd3ea72ecf414eb33a843d264cacd8a31462c1d05ae82cd8a2cd4f0728f05a59430b3b3d1c628b34d68f07415772d0bb41cb319e5d9bc5d98a458b82cd766d065b2934c54c82675d134e6245769f102b309f8b86d79aa54efd (by decide +kernel))
  (chk 9 3 2 2 5 15 0xc71162a58e8fa745e9521faa9579433f488a2ea9639135bbdc226bd27471a19392664e8cb3c938994f84f1ec419450f65b95f5d899d45ba7552ed10609ca3e2683aac27b139c84e67b1341d0aaf2728cadd163f43f53276e0c3a9067b14f2860e4ad1e2564b113769fb3d41abc23f1743d0541aed5245c24e8b45e6f052828e93923b3315747458a98bc4d8ec51322a53a1f4995d847c3c87c7d8a1530f7683b61ec51164c9da1fb83328ed95aa6fe4ccb5c5c5da661fb418bc4413aa95897707a48990e4a90a98fa7479afe41e92b10633e932bb4a849e568fa740fa9d264c6bb3b64a27423e928cac44eb1423d0f5883b15f3351d8a8b24e45e3e3168e9916e316924c947285334ad52ed89acc28234ac4fa4e4a99ea3a0bea6f3393d048fc442dd8b1b1668f98a12a41a8d9e266831524cd7577177e8b30a9598b38fa74418a94a89ed2c5eaa692b13142661d4bda3d24fa4caee0e53d1f2325ce2e2ee9e1774117717bfa0c8f867da62e951765953967c961e254c51325d98b47232286ac9e519a8927a3b3e0ad70ae9cc5ba148293a2dd42bd2cc83907297135b8bd7ed242233d21eed5bce4d214275262b120f4b29e8f851b5e36839cc51aec1d483aed66c54c84d63e850d682aec8990a5ddf45dcb448d3e799ae1c4995dbf6321d4f30f3958f33aa2c3a8de93105628589d5161b51e50a0c0a188c7d130e7074196b23ea315339c1cea4e4238ed9ca0e3d20ebd88e8b879e6b308993a285fa75226bd9e83a97b137b8474eaa176adc13265aea321da8751c5ecc61e1e7352de0e888c547462a7498af60abb2721239ec5e368891f09f9d9e71b1359d9e7177eb5d52a7 (by decide +kernel)))
  (br 121 (chk 8 3 2 2 5 14 0x4f453c7c3c84ce3e57a9d524cc142a72fe677d14e29e66bd8cc14a399e2fc4ad42cf077b3d4259a2e0ac71425c847445922bd67a849d877a6519589195dacc2667ab9a0a2e47d7d28e8fcb43f8bb8c8af54af40a34b07ab94e5df3d0bba399e58c55976bd28f2d8fdac4f5323bd7223e67af6334127b1753c3c2fcbb2771f0bf5d85dafd635d4c854a74b117ebb99896c7c9ed243be6628e3e48e7a99099245762773d77ae428cb999851b5e3ea95385dd1d1f11f8d97611f5dcec47d7747b5a9c5d92767d045663e2875997a460a7588f68224e731572f48c58d64539df41aa8d723e4ba4e29d769f095ade972ed4ebd14e29daea917e5889dc6c971aea95392767bbeca4ec4ed9f2f96cce322649191b25ca4d2eeea70a36b97e5883995eef15245b5d4f3347c47d4e21ca1891d04759ea3e955f91f59aee2efd (by decide +kernel))
  (br 93 (chk 9 3 2 2 5 15 0x53aba22c7ea5a8e8fbfc8e899a0c1c314a782bdc6b94e314d718e862d3532e43c952c541841972c50794ab5d262837d2832d232bd47ca0a233d3b5670f062acca7a9e8e22c83a644a8954c8995cd04a18956bc5c5ba9e7a2cca776845afc14f4114f53d56322a4a599e992e60f47127158506c6992e60e88cf5fa12a8310f95a9c50e2e45d3ebf7bc8c549728894947c3a98548eaa526835d23e978b8968a4a66833d0994a9491234aa657ecf1321329796ae60e29517137506ca29eab238cccc8b8a54c84cc7c8b933074f883c5d523b44c9daa90fe4455e15e83958ac9333783a2d8a2aa511171bcfe4f86f57bf4aa98b0520a22cf73b5fe2bf113fcafab2828f77fd4ce62f5062a47fa16672b18a329634185ccd6664cd4791c1c5ea7e3fcbe2ac7badc7fb189f2a4bd1533fabe27cbe256c6739988758cb1af5060f5471f5380eab7266a67314e529328311720d4a4cccc289433c839bf5329513a4c8993e8994a869464952654ebd05eabd064c89197a9ba0c3f53295998446a27e92a48d8b83246bd8b88b254a3266379068753aa5ae0ef494dc14ecf532772318a3146aa993788ccc246997ecf4238c52324739d443c9230f311414fe41632464b90af3fe467ba65fa951433fce24644a922b905621c8e997e94945d192469962a7d7f1b (by decide +kernel))
  (br 89 (chk 8 3 2 2 5 12 0xa72233327a506670712f444ff4bc7c1334e97c58a54768eb257fb1c24f419e9392721eadc88d3c9ea5b418f93b4e4c508b53aa5db0f14e3e88b2653b62835bbc45d5e2bdde45c995cb144ed0745d522e441ef2a9b189949a9e7a0af54a9c9da9ea1bbdda27c2be0f2b2761528b27eaa8eccdfb2317a2831d628a924a54ac2991324588b26527a0b14929425c8a34e6461734b2a60ea79e862ce4a0a6451a9e3e1de8b16e8510a9913d4d4a14b47a29d6145aa5da1339ca745753da78b71e53d39ac41e4b1499194e53ac5077ccc77cf5620fa9d62a2d8f13 (by decide +kernel))
  (chk 9 3 2 2 5 16 0x13b2771f3b4af33c0778f5168fa74cf50845a757ec716e5491d0b7168f7392a676f707d0aa65152a11aefd0bf9bc4c2a5636b9df0f538ff35c5fb1c379ae732c41cd7e162ff6ba9e6617e6b9f45cc942fcb16ba642f4e620d5203da9a7ea93bdae5fa9e3e18e54aef132e41ea9c27d1739afdee2725495ea776c6c22d3a4952b24a4cc7dee564992a4146752b28554c45da152f75c8a94143b6722f96957c4476876a7d0f13345abd072b04fa64ed41c7c9b97307045dfa3b6236341888bb517a1bbd8a4cc3eabc45d8e315170522e22d5ea58a5a2ce6fd15f075f83f4fa4e5426921f1908fa744ea72a13490f8caf439a724c89aa3e735ca7c8f8b913e2244439a2287d8d06ef5380b4c76bb5945b144d499629353bd4f3d17a18aaf08e51e72bf4589c9522a66a8c932c526aa74fccc5398a4e853cd4a3bbc7c27eb24c8730ea9f548ef13e990833992d2853ea96294eed23a5e88e88b49e82c5272a79e89294f3517b418f94156477b144fa64628c54faa5db0f07f47d3a45d9e08cce5424e4fa8fa74488e647d3eb15f82153e53050c766649d39272174f3699ea2c4756917f77a09621e43c9de8b24d4a4e5194e9f58ac700ff5950bb4f21da992e58a4f49d29245d32ed9383ece49aa9d7a3140fa795f98b356381d50e57bb42571b7683c942ed47b14b954bde26ab (by decide +kernel)))))))
  (br 136 (br 126 (chk 9 3 2 2 5 15 0xbb34ceb1d61665dcaf068733c7784fc9556e3f2b23eeb0873c8b164c2d6627ab31a6efa09f4166c99e86bcad762465264eb335c9e9632b858ef678bb17667c8c256d75493f1f4af0a354993710f2255528759c2c8599eeba78eb31443e56bb12b3af06871d6ab246cfa0a2c5d8b91572b4f8eb2ecab23c28ebe2ed0ed754895a54326167fd24858a92e44a9165ccac85d27068705f152418bb4aa1eb626b5b3ed7ca490f45aad673310b3ac34c85d7c77314ea3ac8ec2d0eb39f8eb1571b0eb5c50e1b4b955accaf9331677143aa66a25442c54c3d662557669d7c2ecc554919162c9152c5598a12c45d92a2c5535b1ff41afae27519227da61d65dcccd3af8bb24c3ad4b2ecba2a58ab3c1a1c3992e4faae5615f232aa56e3e0e76355c6c4ac6b256a5d8e5e33d4618b1b4ad0ed377a9c18b2f23e1932fafcfd662ec4ccbea91332facc4f50b13d549d52b71053a668facdd6254b15dd7c58aae5620c9509f2fdee2563e4761731017d528362cdc216b33a8b155cad8efb14e2ee41b5e6624ebf7b895b142fe668b266315de7d2c6a7558879ec466668b0b16294b544bbcf54e12aa7314b1998c78fcad662fc2f8e66ba9c6b9195897ec5246cf05fcfd4612b3d4dd8f1f25e91bddf63dd1f19eb91522449f67899a7d56a7054b26b653858cae66204a2d7c648ac64aa63eb31461533d538a725eada8d9ed7758b111b4eafc629722e5123dd4e9f087a8cb144827d9289ae8589152eb326a9eb2a148579d4d729cb9ae8a735e36a90a257458a2682514978ca557717 (by decide +kernel))
  (br 117 (chk 9 3 2 2 5 15 0x3b44f844c4d8f5d19e769198b8226bb1d2ba9d639643e91d8c9929512b998babdd2b7d831d067d9d47a12655b1cb74e93d514958624eb5d9e917a2a149d76aa44656e4d49d16e08f82a15a64653d2724663a6d2329d9aa253e26a892aa14689c6c662e0da874141b50743a0b9516282d1c46d1fa8a32770aea54b13a85128489ccced4382867a9d82cac2550f3503693a89255771754a9c4e51244cf70a8c7d467baa6aa1467ba7e8229c9994f2b45c4d62e5d9e889adc1571393c5c7b917518f228c7913e44c5d2b3a86d1e54aa976ae4578b1938bb5b91d4f49ecd53e216c92be17653bee573d26651d4e12abb29e5614f5f9ac755214755325051f49a945545533d8bb5c554c934e3e2a32719282aa57627289326162af0b216b7112d33e90f324256eb515144488142ce4bb12f45f2a30aa48590b172a769974112a70eab15b8a7699f67a34c9f93f9988992c2c509124fd398c84a9d4448da8754a9c10e4718d1214e1cc2c7d98d2a10e8910e9554aee3a2ec4751f939055dc642dd2a46562a906b2889528a598c9052dcab448b1549cca4855966d2288a9828a9509a42894f34912206327d4e8538c68747cc723a474c74911310f9789395d7cc644c44a8cea55adca4a7243c398e56d44b4c998592e45190e29aa88728829d0a8725ea350aa5dab3 (by decide +kernel))
  (br 123 (chk 7 3 2 2 5 13 0x13349455992a7076b143154f0b698abbec8fa46a75d8ab29e438a153c69a1eb62ec5dd6ebea79aaa427d8a1535b17f1b3ed4624f133ec8989f7daa556254c52a428e6a5fc6c48d8afb5dc5c698ab24b1316e51854a2556fb4fc19e6189cd63a24b0b1bc55bed3a0a190a7bb1a2639aa4b711f7688f9cca57daac44c6f998ab76b4d8a44c2bcea1db39519570b22651bed7ec7 (by decide +kernel))
  (br 135 (chk 8 3 2 2 5 14 0x1765993995899ace2e1671992897a1c21e32a315305538b492a82a24a92a2165620bab34a8aaa8a81254fa152a743c66fa2a519166a10b38c8ef50a2ca5a5e2565621ddea7b6a740cf2ea9d72504b92dac94a85cd2c112d72e50a950f2aa87955572a90b99a85c992854a9742544ad65120d34392aa154a76a205222e952eae44ab24254522853aa9a290b4ad554154f04eaa657339ccf4176d7998bb34c9529ea35398e564a93142ee66d348c51851dc4ea11262cc50e28c51d3d4399c2d6642d4b15264864c2d1214f895cd44a5a5f399ac745c8b3a58b95185cd144e50f712c859122b90b9518b397e142e696224b951dc4da08959ce43bd462161ece421d8a9759ae502157452145d93d55ae4599a68b91b2ccd377807a29cdab334d1baace65687091d1542123aaae4da1e54aa3079a2ac552ed (by decide +kernel))
  (chk 9 3 2 2 5 14 0xcf474459de54a7454bb44ea3a2751d9992f0a2aaddf1376b1477ae48597614628e6a893e8bb3163a4cc1f48b3a93f130eaa3089ae95d45c153ab303eafa1f6c5aa933466db4917db5855c4e668bcd53a3149fc2cfb1139a95f1a72b4d485cc67f338e843d642851331768829542ed2a54a1440864a550a5d292448c51448906141a85523bc30cacb6de4184a754ccc63a564ace6fb8ca749a8bb34e562e73f50c699572b99897ad32b7dc740fea15485ccae3aeda891d2443687b27a8777a8c415129e89d4f5df7914e9e8ab44e6a4ad521529d11345b148e93abf63ccc5489d2fc54e26c563bec779522aaa962828eaa95aa427a7955546ef5cbb6720a91850a4152a0bb5c993172e864a2eef3ecf4a48598c89ac64548c78cdf53d309173ea740daa91458a20436aa451152c89e57207551d06226754faa542eda286baa45dab69544c638c76550e2fe0a6f1f442d42216c73bd7e2edae8b17247d2a2dd8e2669d1768eae4d754bec2ed6e22652b4c55cd53e11220abb4a93f51898a3e6bcfcae6d12b449429d5493d2a26523ea134c58a26ab77a9c0faa36b86ba8d4e35c95aae6626b51177a8cf577171de245171a6ef2c8ab1567f23aa35493922e285de890a350aa54e1f62ee56a927b170ea5793d4e556ef5cbb6bb1b (by decide +kernel))))))
  (br 140 (br 126 (chk 9 3 2 2 5 17 0x474c725aef0eb8b8c70c914a998f99ea32fcda33d7522f2f2c5038511f8e8fb1f73f638eb0fc59a062e2cef31665645b69cec99a9b1b77a541d7172af23679178f8ab25e4a99e3ee92bd0ab7992f75c5c17e91bce36ef9991f34c4ce3aeb0c947d46fb09da8e67490954c9f62367dcce9209f51bee7ebd2827db1c6b8fb26697bae3e3ed9f170d31a679d652a55851cce36efb79cc97946166a333c2ce5ec5228b31a659853bbcb37998e2ccf234cb343cbc8b8fb31cef45e3e67a8c4ad8a0bac559ac5020a3539338f83bde6a767cbc4490f1133359ac57a0449bcf353963330f30f37d8acb75993314aa769c7c266ef798f32e5f6cf4aa5c4fcef8f99e29e7d8953be66b313740b145989594d8facd2b755889fa2efb5f877a922cd17a096333156292524de87d6d6663b14116ef79b3e5f2714e0ea3acc25c9594a8fb0ef79b5d46a714e2249d25566b1998302a399cbcb10a758d1412ab3588eb3bcb08eb91cfd4e3ae2f4d11751a5f1d035dd6599f73b9f83ce3646ed6a71673377d663e23b495645262e2cdf7a11e68fe441e6a7409328f8a79988dbacf3aca1c2bcf22bd022ac29a1d53accea52ac58aa91063fd2a6b93312a4ceb2bda482d7518e8a751d2da6c7c3feb6418ff4aac6561725f9454ac8c58a3ec913229333b5a461674497e58acd922fcb10995f9629f2f7125504ad9d4658a5e2ebb (by decide +kernel))
  (br 135 (br 137 (chk 7 3 2 2 5 9 0x1412832b0bd31d2795b3c5e91b0b154dac3150a29d53452765358b399a893d15df47166698d3172ab428b0cec5597a8b2765ea9d5217b5502ad671d4ed86720bd9ce8427673419589acb4bd2c42cca39aa75df33 (by decide +kernel))
  (chk 9 3 2 2 5 16 0x11d2f54ea904fa9d523e8bccd429cdaa996896cd63a6112d9a8b34d4bd4b83cd4e6d26ab30dabd5d8479e6a714ebd54a240abb497b3354854aedae2a42f57634d525f53a742a5a6598b3043dbd0a54b4d4e2cc758f342952d38f843aa492b1c4389d22443dbd0a13a312255226b69184b94bace166784cc7c14e66699174d5e6a70d6c990bab91d2bceba188b947a2cd5e6b35d8b308511b43aa5a6a7077bcceb598992de85132a969c7c24b353bd6629c895bd0a0893196eb34b8a72cb3311da8d3ca3aa296a25530b12ecf23e13b474bd29ccc4ec8795b4c47e6af35392b17aa88b98ed0c259727b26af359aeeb29510b2ee7e3262e18f3f14f17216efc28ef23b3f0979f885c762f9913a45e3b85409271773f0af539671711f7989785bbd2a3acf327234d5b46d4e15b43accd75dccc0b353a1d764d4ef79a364d5d71f1aecf11e0a4952e56677859a04c908959a1d2e0634f22552047b088996acd770bb3896d4c99a8a14f3396cd49990bb384ac2e7e46c96c2c899aa5c2266a8e97a264a2a5aa78f91d1732d85aa42548ea5aa92f67e4cc4ed142a54f2d9aaeeb2a30b32567791d2a29f459a83bcbb0a95a4c2952f8928c4fab31de165664cd52d70494799de92d14b24946f22d2a5f081254627d599253bca96bdf53a2cc2ec4b98c23a1d669527e42e5642ece14a4d21767a68d70b395a9eb2a912a2aa5d538678baa7accd65a13b555349a9520ccd75dd9c3c9525dd64598813fd0e2edae2a4bbb394153525acd440de7faed661febb6b853934952a49292a6baeece2a43e9aebbacd157ab10d72c40a969cfd17ad9aea7998eb13a3ad178e88ea667229cd796aa441b1c2062e185409535b419175c83e93b2b53acd8a4e4a735d9f2f (by decide +kernel)))
  (chk 9 3 2 2 5 15 0x62a9c8f31c4ae7eb311f23c8fcad4e4ad1f5989fa3eb3176a7b3a5421d4e6389fa1d66a30c59d851d672585bfc0efb7ce59e14e9aa14519dea99992b85c4c23ebd1673f05cd163f2b13a2e59eef8292b256cf18e95b16272705ec15763fc4eaa58a4163e1aebd13951bbe1642c408a3c4d3f350957f85da558528abea760b2b1ae534799472d85bbc4fa8e2fca3a474509cbbe3ea37f88f91f315524ecac5da3ebd828af4fc798bb51af4ef85dad4e17e35ea22f60abb1ae639df0b928d73bc77e2477afc5f85fbcddf6718e1375b53a35e5af377d649585fb1ca2caefa17657a9d7b0526a778639474fcd457cad563144d5dea769c4e6609c9029d8292d548bb4acac2dd3a2c57e14b4d3fd0562b1c2ec8f9055d9cd4e25f331febb6baf5f71b18e4d4f316f2f2f855c5cfe08545ce4309f51d2732d5782858f3949d9e16645c59a7eaa506569d26a64827cc9c0cd50b2d1418bc7666040cbc97d458a0c940cbe6628c51cec99cbe7eb31622c6768eb1c475762a447e3abbac88fced235891f33e5f2b28a368a34fc67df53a8e8a4a065b177d8c533c4fd396286ba4f17a8867ad32b25e176d6545031799c744bdf62d355516562ecd72d6818b8cf3140eb33a28bba8a5414f459993f45ea2a9be81af17a8cfc5056995859d45418bcce3a9d8291d28a9d18a579a68f8c527447ef662a671d53cfc99abe4ce9e4ccaf2269cd3c53c7e6a414c94e48f95b47d4e99c767eb3135898c959a4ac71624760a5949a9037d47666415351029a86ba06fa9da284aa14bb96c5e16eb (by decide +kernel))))
  (br 152 (br 135 (br 119 (chk 8 3 2 2 5 13 0xa6a5b411a659ccc96c94414f641559459664e4a925421443aa65b056994b272f3079a1d16d346d46204a925ac907d2f4fd9d9ae4516651d8e3e1f4a5a54bd1a6a90a5a36af799a79713246d6f4b96917abaa64c9a5826accd354df4599a652d1b51d8e7aa712a20d4e63821de6a75594b20b7f1842a62f3d07b968975e8a59537d31e7a8908f3cd5e18412e0a4acb42a6fb3d45a9d6628645c5e8893ed3d666392c2cede870a1102999cabd470b14e27ad75185ebcd56146a39f42eb5c93a2ea39418fbcc47d179e97b0b59ac4368ab2cdfa34c654d49a952879e8a94f454cb60a5a49901e8eb557eaa562c5 (by decide +kernel))
  (chk 9 3 2 2 5 15 0xd32650704accd7675b5c858d342e5a51d0b5444e6174f237338e90b7ea9c5185741a0e4ccb1bac7591f9da8d4e28733286eb6baf462b1c52e165e93b7e93b4cca7139858fda0dc49da664cd0b53aa41a6990e9fa53d52959685dd64d327a29c752e98b0b18b412b27ecce3a1055db4e4ab31063252a3e8951aefd32682142bd2f21671d2f6d20b7b1355ac994bca85fa890fd1e8d71fb1fb58fd48c799427ec769ea911ba88fa9e93d16b9dd463ac95385ed464b350a9628bd2a442d16a0acc5e9522a58a0c30b23f4159dfd06106bd0a91c4ee20499aa506c5091aed7ad72ae5ba0a3f68299885c14b1505332f85bb1d06b3ad8eb152d31d626576d71334399247c5da3f414ce5ab34a869ce42f8c99aaec969fa0ef051132d3f4da20a99ce43152e9c939506e32d3f5021fa893266ab32a234e5a505fa2e32dac85d1772d3f6d2176fd4c83b8979eaed929527a7e9054f45dbf58a47c854f42650a8fa543a9399e98a204db0505b0d28b59ac65aa92721766d176b4bf5122ed0b4c952bd53cac3693d10585af6ea12a12eb340c2cc5968b30a7286d7858df6b09593c8c142859ecd6d24b4bd5f4599467ba0436c8c206162058b790919aebb33e4e4b4a585da5320f4166859ec74538dabd04088142df67a3dc799ee691e682a063a2ecab1b57b5127a29d7b45058d450bb58b340a46166d721691a9ed20da35efe830a3b58b340a46a7c4cb5521aea31e610e34aa6b695aec8583625c5f49428cb154a9cd20959eaed0b75acd9317 (by decide +kernel)))
  (br 126 (chk 8 3 2 2 5 13 0x12b16995aecd31de1774b9e8ef9989aaecc5095cb4a144d463a26a10653d552daca241f73f5e84f576a5e2656991d60f52d5892d2852aa98fc1c12f273dd23548aca46a72a4292b393a64314a993df4ca26567176a714e27a952c656a923a254589274aa642652a49d62a9958fb49e92b331e5a17a691665ea647b8a314ef73a8394aaa5430b18e5e829ea2629a69229c62d24518ef14e639de294acb43483dc6a519f6a7a48d717a085dea7ac99414f352f57934a851218a5dcf46bc2c6b9073bc51b5d160a3acb5cc3331aefb0be28ce608358bac4ceaaf3578f3254778ef8f9339ea8dae095194ef351ff2b5da9d524f4d73148e9fe0a8314533377cb44bcff958204a99ea9c21cbf79b15de5e9941dd2a315de5ea85331b (by decide +kernel))
  (br 123 (chk 7 3 2 2 5 10 0x1358fb4c2a418d4f2b5dc6c1b45399229cfb14e7d8f5431d549253ec9ca4a28e3abf63c2c28b1f95a7a21699aa454ad32b8ec1414eebbe88f0bb54a9c3264e55851a86835dafe1623ac72ac85956a7162348bb4c849d3ebb64afdf717 (by decide +kernel))
  (br 117 (chk 9 3 2 2 5 15 0x8932423e5da8c5eac6a2a91662cd7676c9c538a11753f97853952bb4cc9fa6b1f166ed0892a5253b63a8fd2c629da166ed9fcbc629173b57f4183f9a68927e8b97aa953cf50e23e4b4a99ea9c548996b84c9954ebb4a92b4d4548ed9ac6c54a6a64a5a4d57a2ccc576c5d6307159348919c91729d1d2f5523b4bd1b49fdd411f53bcc5b95ed78da4f5d0a7264c72f50e2cd47390b351e921766bd75122f5537d32876a9cd72044c86f6ba5420e7e2bd393ccca4fcb71621cd32c55395f0c58ecfda6b309534d66c7968af9fc53b3c1e8b75e84ac9cae96b12b07b4a731d59cfc59b1c9ec5d4231cd70959f84795ea32c62e13951bb40de958bcf4ca49ca492b3f31c9e26451bb5a6b364c2c53e7e9282a58b0703789ec1f06b313954b4d4e26ea799c2c4ced23165b2b8e84c8bd549037d037c2ed212a154db0b314814c8bb4748154dae2f05 (by decide +kernel))
  (chk 9 3 2 2 5 13 0x4384ce3f2b10eb33bd2b0710e47d3f4cca9538a5a4a871921fe875d88744a544c91243a8d670b02de577905f99d663e1129592c145487698a8f095959926297f5dace172704ab06c95f8132955faec54a9e7a768d72fc29dde29c44952c5439353156227cef5faac4cd2a48e96545359e858a0c32a5a956b84f95287628648a8b248b3f98b175faec1573d53a464f63ad38389316231c4b5aeef8f9daa31354f84752d4a946a7548a312ad75eaec3b54262b4dfe162ac9a4488bf6397a2cce4918a79caa42fc919c8ef2fd8e10a892a4799ae63d76fa650af538af6b83497479a657e13749672bf6385397f391022dcbf9ca8c224a9be8994cc51a3ea7acbcddf2d1393e85187aa931e3a52c2663f3d5e9daa119553a6a2bcbf22c5faec5385d5fa8e2e0f34984a9d546bf63841afc589f45397f2d14e29d0629d173d77b26171b (by decide +kernel))))))
  (br 156 (br 130 (chk 9 3 2 2 5 15 0x10b59a26aec9c2ef3d87c9444d4e515af1b1061d48e9749d7d842d9eeb8990b3dd7e42d6626f1d17e12293a7cbf7dc6c0b29d1d64ea85162fc50badf7136282c9529d2f4859eebf12585acc2a61e27a75bee360b29d284fb89b16a6c7075d3d667d853e16b33dc24a62ace4e2875d85bae3a2cca929e6b90b4f54f1d1a725878758c55766ea73ec3ed8ac714ebd8dcfc93829da6cf27ac57585b9a6a714e69ccc5ba4ef71d61b4914f8fb63b142dcd3539ef9114e29def718d93353c99a4b271335ea5a10e5eaa5259ed649ecbc5e5850855398aa936d344967a14ed37be445e54f538f70ab3d92dc42258a96d061e13331d672724af7127b2a9a2b2639533d0db4dcc8a72e68a24c6f204a9086bd31f2213a6397b250a7acd0aa7b8c3e172b0c76293d96889acc9592b99a9c34e562a65ac5050a8c50e5a4e97ab392c2e1eef (by decide +kernel))
  (br 142 (chk 9 3 2 2 5 13 0xd367bac47da6f72ccbf141644fa25e9985da3bad162fc8f99eeb0b8a82592a556f77db142d2a7a2c2acf296bed8a5e8147b4dbd8aeb59d242742ae8ec58d8a714e892d267b15d62ad1f2fc0faab448c74ea841567d63b15ef351da14ef31ae89decc635d1615ec547c8f8f762a9e7e1d6d70a3538799aa857a089d265aa32be9e8a3abe262271f9a94325b1f9fbad661d713292c08fbb48899ef5dc89e489cb422d8a146fb7bafc3b65a2aca975acc4966a26eeb2fcf70ab7d93775c4ebaa163c2c09d6390b51ace5a3b49faa46baf45fb1e3644d3f0bf5dd9d1f7bbfc205994194f102ccc7c50af54e6b8a7a9d2529e928eca78538a91dbae3e85a0497092a259247e8399051d3e16ff598f71e7673153f133ac90b4fc42de6b9a5acc85b5c17333ac8a0ace9743075aa43b56663c2c5998e2a493538875ca8eb21428326691a9def1f14ea8a663f94314264ccc57d665ea8eb231c9996e2f616b3a58a77bc948f99e29d71167691ee2ae675923e7bd3d122a43e8bd99acc51cbe97a9d3a5a54f62c4e6b0f (by decide +kernel))
  (chk 9 3 2 2 5 14 0x28d4f1f25628cbb5cbb41b48b11fbca9c9e8a751bb5de3b462afd8e23ea331c7687f9731f51acda626b1f166c775c2c11663cbd354f58a3bcc78f8ff0d69ea16c50a0ae5de2cd3a990cf42d1f9aa562b2c54f45eceb1f77a9da611f9aa9c1ac79579f6c714e15e9eb150ba9acdd7131323bd4eac8ef2e45867a4bca3698a377acdda44c8fa827692e25d46226ff95acc768ed62b1c229133168215f0b27a8704585a8ddaefb8844d8a3169e99256778ef89959216973bd46a7246c4a5e2ad2f5c8d31a69ecac2ce16ef4385992f3f3bd46ed5492f5b4a7a2c85a3e2b31f51a5e5ae26a70eb53d4e2a572166d328eb297bb66b0f0ed18e77d65463bd7e31c5eaedee2849ea9c9ac7c5e8a14ea82274a78d91f96b4c2857aa085ea266aeb1a62766a26abf639350d34d6664ca857af78992d2ca768ed2e66aeb26a1653a3ad66122f73257ec72d22dcff5084f6baa1b2829d429d1ef5d9aaf45f8a11febf51bbe1634c2b2b976cd4769a63fd230b23786b126438f2819ec2e562741b5120da8951bb66ab30594e87d2843ea7566c714e15f5f48e362861652c3b50e57e965a44c93a91a067b0b598b326aa76991342ca728556ef28a0bb4c87944accd7283450f7288591a5429db689d9eaf61f25 (by decide +kernel))))
  (chk 8 3 2 2 5 11 0x76bac1de2256655768eda88950b33ebb68b0f05990f0744dd62cc9ea664ccc61d663a8cd517878b734c7d9a6950c29e912c7089cd53e8ba9c28df689afdef1d047bbc5d8bb43ace0e0a30cd57a5a9e261a6b31622249aa15db137587114e16566471760b28559a7c589da35d0a36a24176a744844acd0a52cd4599262cd622cd4e4ac95c7c43acd769587cb40d32ee575f0d31775f95a1cf387899aec589aeeb0b1598b35dc8c9e976f38b8588b12393e2966b0f09ea25663aca54d5621124bacd77179689a94a71284146b35d8a77ba263afd (by decide +kernel)))))))
  (br 118 (br 98 (br 125 (chk 7 3 2 2 5 10 0x2e5ee938f775c5d0b22e4f4bf0eb694b64f6c6794b6071d093cbc81c4d220a98da072f02ce968981c4d7208b24cf33d07954cbc819671375ca45f9ee3dd22206b32066b22e81bdd7228af70bfb48a7ae49196c0e2711 (by decide +kernel))
  (chk 9 3 2 2 5 15 0x11d1d7210a569c442a5724452d10e4461eb95984f98ea5699210a941b1c54a431775bf44b5668da42ff12129c485d64452147aad522949095258bac52b4c55afd8e484758d3162eb988eb90cb41332175a35670b12b8891f1528f908b30b347c54abe8e8ec85d60b369c85fe34c4495e4ad7212790a648969a7c20d5e29da6042cf63a52a3d5627b21242d388aa5ee23475972a10b9a5d541e5524d4559b4a94497f69156225162bd6615e910b3a58838dae53f5d21ea4a7a5fcb44894a19f59968919a8a514fa6d1c33d4b2b2d267c769243c4b6772b928b483da36abda50b1d11627cbfa592d58a967b212964a6ae4ce7a2248eafed24f6422572512b36923552433d96c46071316e1953d2fd5e0909667a5fabe4e1219eabcbf8982a67aaf21eb90ea1073d2e63608357c861f0b2d28890f566420fb2127a2b3213297f27243135789e8739da0c54a4b0f4454a44427b0f949e49aa23135cc0d561730f21efd0a944d5e4453b4bc27d1288c4d727fc0d662569d92b88a942953f1325698bf44f8912369f90bfda6ef13545e3a055a1c89cb63ab37585caec2fceb8e8b995acc59bbdfa48c4ad672f135598ab54c4c5dbf44cd3e4d443aa67a4d6262569aa7c5ca6a1728754cf5771b161b690f329221e5721735d0f2a98e8b30b41b4a9b8a142e53e2e61e16e57a4d233589c0c489564d445ebb2f0b72bd17138191d2ec21e6b3d1332f06d4290f9ac4d6624cab16621d13559d487932bb54bae522ec4bcbf8e899cf4aada427ab9b89532d89c0e2307 (by decide +kernel)))
  (br 119 (chk 9 3 2 2 5 15 0x3ed1148426539bea83151f6fd14195b4c5190b2569cbee2a7eafc51d7e7f82428d4c9d41328d7fce62a7eacc559a645452c0d7e192ff59885a72a3039c4d561ff3951c6d0f34c42d4640d314c9034f48192987c1e2648490ce481b25feb3051bfe72264834ac265ff398a92b24e7fce42428b4eb2606bf3ec9440c7d0fb1110343ca4c565240e23251f64acb342c48bee2a69cc62615959840c557f3904e4738aa8d7e1469c93f153f567317fa241531346c8397e43e4e2e23d0aca3553750d22744548d7627039484dc246bb1381ca48195ea98882cca38183993a8ac0cfa2270357ca427e06578b48a3aec0e271101accb5922a7d065a3992af0ab11655b3e56116cf4fa9606324a57e8a3a7c1527ec0d6669b252b7fc86925447d8fb452061f71540c1f48d8ad241f6073589ca49390389a9244d492cc44578b34ae2613b2721e33d33958912dec68f49d64c4e062fca322a193035facca3992d37fc864a04d6530789a42ab28c21c9a9172b2be26599fe137a4d1d2b8589114abf2bab089f5fc4df71509f46e4221d478ab4c34dfe0d395a654a57bf662a126a95844a8df68789ec3cb321f270f65b97e22487a7c27cf6678cf00d2c4893f355595d2244f6f644c3c21e8941c6a5ba7d6713818a3146fb028c51ace8b3d85c3c4b513634b241d2b20f13a59234bc4fc4d6625e4b6274b51c0e2227c8dc3c46ca3943274f89ea4f0387aac40e1eb3027e868728e37312962be362249f7d857aa44c6966d3ed03559032070f59c45fab9 (by decide +kernel))
  (br 125 (chk 9 3 2 2 5 16 0x1d6892161922465271929131d69f33d13172a449d1209928e6228dfec724b033eafc17f31518b7818a49625fce4146b144c859cd1211b0b2dcfb317f8a9222b7222fd11d5b9fa15d3ac444e6beb7222fd44cc428d6f2575acc1f69207da4ade768a8b392881d24910852e34513e6490481c7429d66731063a9a5529285ba96219170327c93913818b33987ec0c475fab33e8c43f9144488b1cd3e6487b8c639c74693a87bd1d3aa9a4bae52244292b72a607132b2474191a4959038eacd521662d49f81adcb196658c39accea3dd3aa9a48b8adc5b9664aeb8888999eeb1d6455ee5f824556f72fe2e9f1fe7e851bf5d6b398a84518bf3c93e59893c5e0605190b3ed25257bc5c24a892fd6e29f6d54c0e3a17eab0bfa5a8c8385f85da8c1fafe92fd226eb1faae9432e325368a72872ba4bde2e16f2516f491fa5b8fd2dc5b61089226535b97f4b81a7c1471d0a344c4d6e09f89addd623b4925e16a50d262ea37eacc448a322e1363af73a881c4d1a25a5170a3528a27e5a3dcfd8e9369240d07b6875875caca77bc5c7b946266f79584344c0eaaa99483f53e97bac2972f28dd61d4b32a4fd8ec0c13975a25522ccbf9584f952f73f41fb5db1836a356622552eb8b86797f770fa2a42e21d2c5f9fa54966075512f13ea30bf46aee9e1772b8e85194f5493f177b87ea569f11e4acb622483c5d2bb1aa447d4689acdd6226431565da6e59aa425f5d898b38eadc4ae9628d2f75a3afd81d242cdd610c75a5ab781c96220a35dbdceb1115d9ee0bba1a4ef78ba7c899394ad6e2ed1127ea37eace62b9 (by decide +kernel))
  (br 131 (chk 9 3 2 2 5 14 0x2ec5da7c4fbf4529250fd45a863a11e234b7454fb2515645a86270321e44494c3e261fa45e9206140d261d9a88354ca456469ae8aed665b117587d2dc1b4eb5b875a25519aca45b88ad251a3ad13119282fdfa1528775c748190f081cd61e7d898458d73b5785ba7b5d15d4f5fa22d24a38538fd0e15f4789aa5d7292164755e2a62616e5916f4901d54f554f50ea975c454244c99846ccd76ff21616b0b50abc5d8bb85899a5cbb7f85da64a157bf427a2ea1cb14cc46d144cbf4fa24b4b2d4850a75050f5d10aaeccc588b13994342d0f2d13527d2b8f85596b4b4be3afd449114941fe53c2d0f3f2168891394d145263e264a4a532f8ebf542eb98acc07f8ea1cbb4f9d62ecbf2760bba58bb95c750eb37e8263354f50e89c6c8d8fd98aec16f5d89bac286879ea2627b1b5d8509d48d1763b8f32f1431375aa45d8a94991d44cbf04fade265fddc861d655a848990c5f875ade269f22643aa6c24f4bf0fabb08f54bac27d254895d95c4e6b0323a879d6168de8f895c3c558a95d85da5e7703438a9147576562573555c0c968236069f43cba40d2d256a3c3c9eeb89ace520a957849aa5662969f1574ad0b9eaa4f212d5bcae26eb17e59913218bf1571313dae893278ab3cbad6e5b42ce973d54c0e22b9 (by decide +kernel))
  (chk 8 3 2 2 5 15 0x14657acc5ee4a24b3159c2c4fbdc5a8fa888b311e08336aac8b3edcc3ea4288a064a0a55593d14d7543031277ba3a55d273ac39cac4f95695aa4548a90b77592b5990ca1d2eaa49ca5aa67a4ae6a296929b44961e2853e2247748cd48e91baa847966559eaa6d24d45866a6b46e5a10c46c8d50cd427d43270899b8911b51e508aba7d2f59adebb039482a556f712b2577749c6256f4baa859aa67a166a190d27256b192f598452ceaa1667ab7ae8a917f431525bd2d251d73d96c0e22b9 (by decide +kernel))))))
  (br 126 (br 140 (br 125 (chk 9 3 2 2 5 16 0x2c4a129c20d3e958c779b1447cbf454b195853cf51511651ac5df310935083e9b48a93b492557e05b9438b5f8f32fd242ec59a69490f358eb32d1762cd348a9562c9c5f98516c63977630fb4d09933e075922f2f0c7a492abf62c747988910323512bf4f844a5c790bb2225ba248aa35983cd1d5588940d76bf14e40d76a3368b308909ac5cc8b193359d5531c2c1427e938f353ace3e544818cd76a340859bcc8f8cf799e43152e3152644862a7c6292e44d65312b21eca4ca5552946c142dca72eec62dca72ed66a35482669759b14cf17e6789713f2724c24f2b4bb156645c4fcad771f17e6784bc5d76f34aae44a956146b72ac93948c78f8bb16d40a92712065da0c959050958fcac12b2b8fc753a2da7111f95a556212a9f5d9cc4a8958f90520a954e898a5562255765f028e5e6f5d85b91eb19994926295948b79cc95c9cbb8f9f5661667d15797897ace2e20acf81c745bcac22e838292abb628a313e0ca9f54cfc4f8b5cee3a48d771711e5b9772b53859a54a920a818ce5bcac8f94633e0a9f11740d462a60a4ad2abb5cbac52845666b7266a777833c93a4a948116e16d9ea93c897126b709fa4d2e1643be36f345a9c4ad4e25c99a2dde6b0a9679e65e13ea705da254e3149d2ec2ed124ca9f0a6d20629c4758a9dcc85cc5cefc2a0453898a7c9d29e2a4c4a767853a2576bd8285396494977170bb419721764d22a5da0cb30324e999332668296420e66f3448433cd772953a25f1b09d4096f3353bbd4629293a2e9f0da13aa32ec449324acd693a4c0d7ed7 (by decide +kernel))
  (br 107 (br 93 (chk 8 3 2 2 5 13 0x592771f08fd4d0ebd27683c842a87327a8923ea340c5c47d0e47d4629c08132a649dac926b3909112a4998e64148fa4ea344a062eeb12f4150622444cbe921068b0fa52d041bd16504e73390c6c43d6629d1d1f4590815997a2a49394a2a6f05c99ceba8a371f4394f504599ac2051b7fa1e42166991673729c8bae60a0ff17d32b35fcac564813e8ff4c844c74990c622902276427da09118b8a794682d1ca094145c54a0ada33c88a2ebfa4ccc275164c89eccd6d2a848682ac9029d264fb8d2c8b90ff24d662e42e54689409f45487a274b23145fa263a17e9d3ea2d17b08592049694999a6e43ca1ad74f9ea1ca0875282ff264fa21c45d3d4b211321546b46d3a52afc226828bc14df03 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x52c545654f770990aea7acc7c172a754c849ba66bb8cf454a696f454fb8d22b772c8ff0a4dae5ea74ce3eef1052750f20a97a5e3e25e9743e2ab30fa224b72fd3a15f3b5fc4cd179097f4914b37629331f4a50a9296433b0a5a0c6d9e13d9dccc27b418a8acc84b5afe669d5989999f3b1de526761f499a262a1f42247d9da0c45a36ef679654614999a2c0af479ad7e2e60b2b49c0c03ed04c593d8cc58cf7792114e4b902ef45d07330cfb3a92565de0e30319eef93a2f6b45833e42a7abc2b315b397a77ccc27d2e51c7c1ac4cdbccfa0867bbca399c9c1129f4e8af6289f2bca09ec296428b099116891f506a367c0e761525ca9c5fccc47e0b2711582835a0a935fc0e5631451b3c40d498a8a928c779f4bf6798b411152bdde27c3cabd160b3a5e5eef51ccc116972625caa6422673b0979dc7ca484eede972a6435704092d2e20c40d043590f3345825ecf5951cbddea78dbcc8f84bd1fa8a062e4bd1f2a621e671723e29c99a7e2e1069d22ea759dbce64cd1722e2e6429f0d613349d26521464cd3d338face4e19ea30832ce4229d463f22e1e44498a879985cc5d8d22e6f9e8c6a76b92b31d8fa04838b5a9ca38fa564f6433127a4ccb2222a75663e9593314b4190c6d524f4a94cc8b8a0a6f2121e669d22e486665bb1454841a944cae53e1065cc855e2242c9e68351b3e06eb (by decide +kernel)))
  (br 119 (chk 7 3 2 2 5 12 0x8fbcc45ac4a11e62de7325da6a708355851d3e9591587a9da617ecf2c41cd3b4b88dcbe2aa779cc4679425fc9c46c1dc9de65f82c94a1f43ea2de6955890f192b30b2598974a88b28cfa48c4a66627b3391c6cb4cae621624a5425992c3e92f3d9dbcd4eaf08da8e9f8aa3eff0b334e668b869ccd173ff1a21ca31a63d27c2ad6f3995220a814c53b4bbcd4e0a727e6612ea769bcd9eb9 (by decide +kernel))
  (br 95 (chk 8 3 2 2 5 13 0xf322e32449a2293c7e56bb0a0a4e52253491e6955d99f030a6d652d5d8999581b576a70875dcad3e5058e11f4aa2ebb09562c0e3a2566b2831b28c8eaac628b14aaee4ea522eb78b38a8829054ac5c4aacd762376f2431502c45929eb29590aee6212b62c0c2d2f34aaee3a2ec12a9945d772346c4ad8a247414ad770393abc4ad6653c8aa6424651dad4ea0c6c2a2b32aa0a938a72a2b1a4e372b5d84ad04c51215066f1581bfc23e6d5d85dd262e49c09b5136aee423cc47e564162ebb4a855b3c1f6c22674f79aee06b9 (by decide +kernel))
  (br 98 (br 83 (chk 8 3 2 2 5 11 0x5c9d71f3fc8e88b34c12a7320aa98ebad673f1fe4e972474b9829621fe5caed3e34c34cb21dd2f4163ebb4a97946c8dda4b92d25cbac3ad623ac88abe624452f4163a41572b312a4c51d82aed532b1023ad2a2cc5cb4d2e12eb948cf3099c760aeb548811e7494bc579024ba5475a3b055dc5c0975ccad664ecb96985caa52b7589565477195758b37f9f48f9524ccc412b1f248954c91f3acff2ca943e89f1f5321346d10f590cb0540ae57721 (by decide +kernel))
  (br 139 (chk 7 3 2 2 5 12 0x69944599762ccbbb59bc22d6612ab320d76811761a65da0e9a4befa34cbb91830aec699772f8ea4ea50f6515119591e2ee0e4745d891aee822ee569559abc256a569869a049f081c9882a05532b15e699ed6616697295115584b84b93eb320d02870611b63e2cde695277055dae42468347848d06a95790711f79a955617caf20a474f3b59bc5f541799058ea056608940a1c4cc142d90682a5576eb (by decide +kernel))
  (chk 9 3 2 2 5 14 0xeb12e4fb4c2a4b9498a952aac1732b40d0640e0ebb25613e951767d1a6877f89556c4864e3bc7dd66141950f4906f4f4939d71f32875c7cfb2113e27de637a5572b31071d71f5d8bb958cf0f352aec2c5024ad2aaf818d315ef325679bad8e0f2af043a05215ca5c3fcd69d1279796216eeb9e92b1ec4baeca6bae3e4ad3747652955984bb4c0e70334dfe25d72b31e669869bfc818e6b9599ec23d8e0b949afa7fcac3b92b40d26f359bac254a9418eb40e0e3fcb91ac9512743cff959e68759aed323cd2b2464ad76476062cde6af069c0d061634d3cd3f9590383a9440e560d649acde6eb45d3c11d4aabe5629490a0b2b5d859a46ff256a5698af7992b0bb1cd3ab302d98895c163a52aa5d64ac988f3565058eabc4de4e257312531d54bac41a0e23a8f27655a0e56a5458f34ac4752a2ec4752ad343bfc59a424747321d52eb083aec95908bb5488f63a95320b2bb24e7592b2111e95b1c41937908f33fe921e6af0a6ff4aaccfb41107558a92ec579d6b123a263555cc165634c12ab941a0ebb25625576eb9082bdd737090ae5564765624f2b9ba3c75c1e064ac4b8754580b6813e96445a566f4aabc14190a1d7640e3a414935f4b795bac5493b0f55910f1f4a85492b4aca495c14de24c21d0290a5c918de21e3e953e949123328fb21093338e61ccde954cae56733 (by decide +kernel))))
  (chk 7 3 2 2 5 13 0xbb11794c0cff08d12a4ed8d9e96490c8c5650e4a8958ec0d76af058824e7aa953ccc8bc7c53a069faa894a4c54ac5920a99f92f8bc7e3a1dc324fb3d2623ec8457c0c2bcfa8e89f2c593175dbac3ad666791f5d854cfc47d7721538a73ac908b09f606bba7881881aad3f4743c9487d4a9218faee661a71d105b096b295238faee2eb9 (by decide +kernel)))))))
  (br 119 (br 152 (chk 9 3 2 2 5 15 0x252369334b0d6a9cbdae43c938a12d516d7c2a2429c9f5c84ca2453ae5af3d0cf555224fafc2657e29ca13154a284c557867ad40e69f43e86a75caac2bd114f8a5a6ab987acc998a74ce3e156a514e55ae458845d3d5293abe1e306c527acf1169185fc8eba9917e2bd8a27ad767d046293d67854b155e1cd7f330c5a49234c85f8aecd5567328d7259d6b4d5852c697cf52b6b855ebb3d0e6bf57a9e3614153890a9d421a41037145aa58aaf0a7cbd8a52542a50654ad4e2a58a11ba0a2c51ccc46c6e4fa9d12d78abcc628c514e59a481ad2aa714f8aa0e87b153209153d3244a7dfe3cc9112259956c533c414439cc95a5d2210e494eca123f0579843dc53587a9d72d31155f853cf4b119f1117e50c554a15691222252bf8da9c46d56cf5c9291464acf425516cf2369e99f1107f52d2746c79ccd462a44a6df4b2530550c55aefb (by decide +kernel))
  (chk 9 3 2 2 5 14 0x10f3d2c4a39155f8bf628a714ea1095a7b237991b095b0a7b239d94704acf5e72393b155e1662cd92872372f16e2266aa31663ccb70de648c692234c9237599a959548539f63cc46df779a290440d2b46ef27d4acf49986f14e46d6e8b7d8a72bd4779b15ae3ed171562a4549946d968fb5b48dd254219454c3e0aa715e43cacbcd563cd661574748da6c5236698a3a7d56cf5cca4539ae57c22cb253a64a952893bcc529ae7fa9c648b36b8d348a747f9ae8f859bfd4f5550949065a4b3c4f4ca51e56af17e4ed2b57c9c57ab25ba5282b5cab0af4facc1333d818997fb4d8a06a82899bc9345544d398f34bd447fac234d1b95c7c4888a2684532a932929e1e71b9dcf425d4e29da627d56cf1664ec4ed4e9169b1573211920fb6ba9c46d85448d395c7c17e51c6e4e34dfe22575485af15a483ed9e5656d20cb325646d9f031591bd0645546fb44b5e7a17e6795659c9cff13e5790325c418b781a2df6d7628a4ad4fb077aaa5621f45166d71af499489f53cd79ea9c47ca743d6629da6c513e69b3d7311 (by decide +kernel)))
  (br 125 (br 152 (chk 8 3 2 2 5 12 0x14929c94a4ea1112106b794a4e952f44a89512ac75f89531d42a517a3dd6e041c44b755bdd8e11b9faf429654a7d265dcad4e4a52f2564ad2a4a60b1d05d548a950858aa52928423e668fa24e6177293ec4566eb073126a1519114a92929c890a744aa4888998df1146d4e8594b5da56562564fd13050bb958bb13ecf8d94b85a557ad70f385a362843d949114485d91296a5485a8c4a51f4f90b79cfd6624c52adcbb12641c6b5d84a5271b1514691144aed7e2242ed2b29828a5c751b7ba7c3485bbdc5daba3d14282c76524148fc4496a0b1d44aa494a22253112232f4a91f13b2de3e476168914b4b9772982ace56b9 (by decide +kernel))
  (chk 9 3 2 2 5 14 0xd72962a9ea842dd2d5385ed1c3888b3e92abf09581add421035f96ea19391712a8b84faec4aade071d62845e96126b3236b797854b1d177ba841553e548bb4a9661545bcac819035b841c6d8f4716d208fac950cf420d032362ad06c7a38b7959034ac19f5d82d84a592b97d263a0d72f23e9541576c5758b714f2f09354a8c22e064f821a968b0eafc24e5624d7e51c81adc81a16933791779a545390327c45e064f8c692549030349357e40c63490a7208b734aa54245c8b9f48da068b9bc8da2ef34acf41e6549334fcad03a385f91d4fcac5f9058ac0d2617e22d3f035bb15ae2cc6d25e82aa448ca10deb795a5429e83a3771548549234511d828a98dd74152a1498a95bdc447d2b519595110e076d05a8c52240d1707b127051e5224151245ae88288b5d5991711245ccaa30caf754d848d96625e59cbb1d8189f236a909f2ea3703a38b30b3979ef9312a59d445f8bf4a8d7549662a4b3c785fa7ca9a3a852614b8da7c42deea9216b30b38e98b035bd25732905da5692292c58180bf55cae92c552859952a7065a4814d74810e61ce0a3ecf5669514e4ae3e1234b15659cbe522dac77b90331c63a0c066c659a7c9798e1f5672b0b32c86954b267aa1759032a440eb259153771526f054cae7a45d030a949a2e81d24de9512959d4629e5e4550b5f9032a42a49f95a2f772064a9526f9ea8422c974f8bb8b8a10bf28692a58193725552c56b85652b2d0a95465a20aeb9486794f62cb4219d72981db48b98a12b51059c5d2ac5095a797ecf9685fe244bd8b038ed549487b90c8b9bc4a5d68edcd122062ed672f0cf2ee2e59ca69e0b64a53f035f8b324c3149359829a7d76950bb75849accbba7a3b2f1032ed3ebf95d257311 (by decide +kernel)))
  (br 107 (br 152 (br 98 (chk 6 3 2 2 5 9 0x46ceb099938af7592d52d1f5d8af798eb12aaf0449bd0e4aaed522bc52a7a82a2d3f2b0af5491612a9915d4cce64b52b42e9ea95d853a6429c65ac907a3aa5d721 (by decide +kernel))
  (chk 9 3 2 2 5 15 0x398c25a932b304fa2de62fceb859fc2a65210ea90a354986660d3152a454ca42ce5254a34a5458b34ca4c8a89a958b31d6bd948b310530af5321660d28b2ec843991614ce24f43f85d3994cea8710e328eb3aa8d52a7053a84ea3cc1429395a826f1422ed7a475668b26a1e71d0c257cf45dc4656a700ea5d85acd160652eacc43e82476d2286232b53926524ac3ba571b242196b30b0de42ccf2951610e5d11b0c8cf329d54f3d0a724e5629e6a2668d032751431d398f328495a826f065859412863a8b08232a9e9f2954879c7c95c2c42cc247d775105ddae5690cf42a5d623e835d94619e8b1267faed0e1666f3cd5e2ecf352d3c8d92b217473a8a34747590b599bc0323d3292b3092b257473ac7ea210f2b28f219e895a0f47949cc3299e9f4ca543ac16ce6bb53829e36f3079c6d4eeb0a5a9dd72b4f85b29c8b116f30cf4588fc6d4eeb1e61465d2551611b759e7552846553cd45d89305b53aed0e126a711653aed2b2b5489f12a82a9c8f96e42c194e6954154eeb08eda420ccb352d32b53aed7a12946a5b490bd8292f414a927ce2132bb111379331f4a85b9ff0f53cac4d55f26a94c463eeb22af30a1142a72d66a254a720a5fc9c7fc3e562fc5ad3396a56930b59a243789390842ce7514f45dcad3214e29e36f309329e560e682a9e42eb4f8eb4ac909bc9e851a1c81299124ac51a5a893685d28ccaa75483d9d6991d6b512e8ec2c9489743895309329310e21cde1132d27b210ca3fe5b2b4caec40a7a204a620c50a1c184979ea04ca194b512b87d548292d3696b1d44a9d66b9 (by decide +kernel)))
  (br 131 (chk 8 3 2 2 5 14 0x207150a9a16b35f93345c24d4242d1a6f1433522f5f0bd33e668bcb437d052a2a454ada4ad2d506925f26a54a0c40eb64ac46cfb41a4a841bd172088ba827353cfa959e849bac42d26b31354a8935991754aed7216eeb11f4aa2ebb22f0362ca409b1d4c8a390367a171d3a85050b8eaa53a237411228ecb652504a0d24a4a967a47c2177fa78a54acf4475663f8b34e895c0c99c2c59bad274950885a2d4145c5fc579e65222d52aa941152a59ea558a4ad0b094ccc9949bac3e932b30812962e294b34caed7321 (by decide +kernel))
  (br 143 (chk 8 3 2 2 5 14 0x3ad0b46c16f4ba7a368ba5452535599523aca4893c2e6ab323685a2ea9508990a42de5b4912616eb34ad4e8b8b329eb241117598539ccb345d427d4acf48b8eb4f9175493d414879d652d2b4d69e4d56b0b45d66b90a720b4f95a2ec50591e52252896a967a324264caaccfa52cf4648eb2f494a55222554b49508b28e4858a18bca416b652690b45e534912b2f893508a12dc24d424db282ee6b17a8d54548eb679760f229d434f2d6163ae2f3d5c822f2d4152a2e4a554aec254a9539175dbad8b2115223a9990593a5c9ec3d662cd1720aa746d335d8bb13d87ace160a64492f95d244f8950892e66673ae97645c50a9d533d02056ab91524a9d44843e97295ae952a19edcc14ea9508cf24251c5d72143174ad55d711 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x13d0a7649263c91b9783ea34a3926775f90b2368b9dc52e8a8d4a94703a07543490e6951765ba1e574b3256176d0858c6ba5494920aa7b8885d75174ad167a42d3d2068aa175d5049ea9ea0e3c8a94b0953dbce374713e4ce06b76291b14e2928d5dcd453966b71058588953e1e935cca42a2bb0b34492609381c2cbb4aafe9212aaad8cb1a946490f26f5f99822606592a5424adb67a4f425d66a713d9990553a4c998a912ab32be2e4f52d4154ebb5c8286662fd0506b5fccd17031168189eddd2a25437cbd52bb62c442453a50652111999657614a28da423b031cd26794b61617f414a47914e5da967a0af538a752cf45990b3acb34e93d3ac42d924463ab3538a5099819543cd1675d1c475661e53e9749d254215f4910557a9c54a523e9324a58f14a5b92a99911a7d2452cdd17031224b54a9484aa94a74c87fd044f0ee9d12aa554aec2a6362dcaf81bad8a40c2852d99c2c46dd624d5220479abceb59a9c40dd6c507fa65661cca7ae92929c2fe0699a795510f2d99aed7321 (by decide +kernel)))))
  (br 131 (br 92 (chk 9 3 2 2 5 14 0x315775d4cc5f96a1712054e20a438f4bf4caee569f087558de51e562ed4ea914e18d0211a96aec9ac3c62c750e314276bb43d0f3304ce56bb9692d62a652a47499853d163e8ecae0ab30bb999238b85fcd4416baeb14e29e6a48e2ebb4f9311d66f1d65da9d17548931051c54e832161270b579a71d049cad2e75a7c4cca995c3c4d4934391f22f354aa0abb599332d417e935aa2f1d3ae07290bbac8ac936ca0bb8ea06a2091538fabb159a1a8f1d07d499761229f142a953bae521336519f1d2b2476a227c3e932bbb29340b75394758ca3d3d26a14b5d61438d22e29c9350e163b29a484c952bb0bb82a7c21ccf40891cb53227c13532bbac9220da9505d26a9cb58ed46620730fa97b3aa2bb1762ec9a2ee6b3107d4987d5d917083509754eeb9e84b49ebb1522ed66ff0e65d922eb1693e8b3142a9538eb10bb5c762f6110b47d7675cf4828fa1515da7d4e2cc954ccc58b21 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x25a85a2f2903c896b4c2e3a9e8498de9aabceb26aa286b415d73d94a548a9953fc3fcee12f692bb2b85c7642324af23a24eba32464c7642eb14e2dcc975cf652a10934b89925d7647c4c9173f2ee162eda620a58a248f8bb448bb58a546992a34c4ad3253aed12871339589922444a5ca75d9f5fe26a4d53e4d5764d6571f0a11fe7d4c8509cd53212ba073a59533f12b5d859052d55d1424aaba99a894194c75d64a41cc86992668e9292a49953a8410ea706f96a667a1267592b859bc53a9f3594a555f3113d4a885b3c2ed9f29046e832942d69a4a863a143217f8a125624699252225234ccad76950990ff95a25769f04cd124caedfe2168aa4c4a4994aaed5eb398afc2565a0e6eb4c91d3ac8f962859d6ab11f75a1eb3548950e64f88faec75da52a990de5da8e4f66621620a75b6accbb4a809a329cceab310e32aed4ea99595d0b75d9a6950416832b49a1c859662a4ab27abb0de54ace568b93347606af2ba5487316eb312abb176a99592f81a2eeb9482a63a75a2c4f65223a8b54d051713214ad3455298e8bb7f8508918197729206599769911d3a976a975cdcaa9292a5554f5d62524a69e8b45ca3953558e84ce568b05dbacea554fa9998a5442d5e1bd33125d60699dccf98c74ff04993c733bbad3213e21c655dcc43b99f1d54a9e42c5 (by decide +kernel)))
  (chk 8 3 2 2 5 14 0x3ac75a9c4caac42c2d953055c9d63ccbf455552172da4acc34c67061968ff82aed2a1fe990bb19d3295132b3a48bb1769504ca565a12a40ccd8982acd72166b90b949d666f17621d6699172879d641576a754cacaa8ab2cc8ea92eb1d74f1435d4cb1c1764ac777f9d6a705ddadd7171333ea2e79a481ddfe75cc475834dff054b6635914f4add621648d35597f85da54b592ac752d25323ac5d9662ece642dd7311328ba95522644fa9c5985dacd4e2ec792869f0b1764ae622ecb32a54e49d592aaaccc5330517669a76102bb75c5d7321155598828cab91431d3fc599774f538485fe4f49ea9d73059989ed162f1117249a16244b94f60a28e5ba3b055381270b82a642cd7275a9e9e27aeb4462f29 (by decide +kernel)))))))
  (br 130 (br 140 (br 92 (chk 7 3 2 2 5 11 0x4de7385759de333398185da15454a8a708575c5c8b9e7851393a9034faa4314c242a2e45e8a952ecf42667dd1454d36569087daa52b2ca8598b4d0de1bd118bcf5d610a929333d81a3442cc56b462a2e10c509d447a15f6a91571f65b42a56071d (by decide +kernel))
  (chk 9 3 2 2 5 15 0x474314bf8daec5f97a2cc4ea3ad36286294518b215fc6d77470d39092b14e62c86371f13a2747799e723ec9da8231df7474e53e5dc5477850cac95b16363ccbd13162cac2cc69a9c4f5525ed64ba29c9d2f502ef8a867d642a895acafe061398abbc40c955dafc12b486b29d5db15fe31c1bc5993a99449422ec42cccc7042cad67694ac0e3a8727e90858c0c4f4715388d50c55de14e8111b2128451543286361e610577591265d885a4cbba8c7606955f84951a98d3429d524a91b3d12a598812558f1d62abc53a165d9552ee661339ed54152a745e171d0a94489f21caf4aaee7e28a9d9091d047a57338ea740e29309d8e97d52cf13a4a48ecce562ec89b3e2ea7081a54a99491d29cb127666255762c5331399fa56a711a494a74492abb398a7163332b32911a29d12bb2aacdf6152a0aea2ecf3a68f39e8a8a42bb2a2f3208c740c1bd033cca0ad32b4eaa4a6c84ab590909b69a9ecc44ec9ecce062cca74cc2752b259f829d3b992060c740c5d034ea5459a6614e839bcc79f8b319efb81aa6a22041e90345caaa99cc758aeb04ecac15428d065d448fb469454ebbd0220c7dbbc98a8b2b5e8a2a7429de650af64251445bcc4ec844f8a79f8cf1cc50d151623e4ea16831172b485e6242a7041aca2576bd8d8bea7440cf45daf45464a285f76d1694557a2f4495169d908bd48483590bd4f844aecbd1254f96eae27455d554e93289368a151c76064f48ea75391661bd118b93f42c85ce40e32581a2f51c29b49588598b1d819312624f50b8ea2413b1d81b17324ac98a3b17c2a044c841143454ec85d6d7 (by decide +kernel)))
  (br 152 (br 92 (chk 8 3 2 2 5 15 0x4842a5e6908a2a672d0a754cf429e5a4b58a46aee57070bb0b70fc7d295984754f7d126950855792eb385b5c4b55231457a9d6713096b0aa73cc9995f0b51853c4cf35581767a5c65aa718a1033d53bcc4ca6662881538539955e0bb3d1132d51c2d66ef25a908bb27b2b1414a93321ea754881254998448b65d53aa65623f2b2d70b8bcb42cc5dd9438902c596a3b218382161ea725453aa433ed688a4f17898102a714e5d87cf49e93d4299e6282054e62c3c9a33ca72ecb49698a67a35ded31272231722e45c9557b5c95a2e20495a2c1c538b342e2e4ad172568bd160e1668b8b5c2a04956b9767a13f2109f13e0e7da041ce1662a542cc34e2f714087dcac1bed3174a90b52c62aec85b5e424d1898ba425d9684ad17a287dcad1796a548ba267daa4628995dc851aeb0a6a3454ad28bc75f6f7 (by decide +kernel))
  (br 98 (chk 8 3 2 2 5 12 0x15e6d4542ec9594a2c779024a4c7a8c94990ef2442ad1a48ce41af39879ee891de4e626a936d3435d3e1eeaf226eb5488d077ce55ea98acf45d6422bd521d7210ff08b34abe1ea93a8699bc398bf209d48994f57aa52a1d61d7216ba649a2165fce495a72308d75d8ff245a6226b375a244ac3d6990f2ec4f93337b4dfe0d30f57aa4da2ac92957391024aa242cdfe1feb34aa651b2d21e2649575a3e638f305d9cd4e34ceba082ada70fa7c1d5241d333dc75cb44089997553159588a86fc4aa5398b82ea9d1709a990eb4cb5e431d (by decide +kernel))
  (chk 9 3 2 2 5 19 0x46c845ed441230f5e8bda8ca48e9fe7b8266a98ecac54c5c838732ed525baf5d621e36b4c913fdde4fcef34d0f11a8e976699cc8a92b878d31030f3fdde8722e4745dca4a99f88d2f442e3a229022ec875e82ec748d54cfc549764f6570fb48812a454a6717a891714e5667f4b2ee5a4f51d24e6924e737dbad662dc409748d3dd7e2d4a32171d051cb51db896477946106a32ea3a1175196b3d46a042eeae5aaf4264a73fd6608b5386d5c546ef89853acc5e967173be170f14e43c9ea532b5995127b271664093953c2e2e166bb05d67a7c879433f840c5e1621f2b5ba9d7aeb6ba243beb235c7bc76d20b36bc3c598bd475aeeb1af51428ef22685b5c3fd0e29c49eb2913fdded316e08a733ed6642d271f6bb0a7afa2f7927e29e57596bbae5a2ecd71842caf43de2e3aed61ae4d4986b963217f84857a850eb6bd1435cef5e8bb468651e8eb3acb6f221442c84578bb46834d0aa709abb1ecb6b2190f78b885baed61a635c9b2d499217f875bec5997642dd6d724251cff96bbef221442c845d91a10fa8a9cbb1e86114ebd2ccb6b2410fba8890a14399132d859a71d4c86b90f8e9b43edd6850ea6397a3acd78ed44779f63bc6b90f77d3c75bee7a0c29905dcae1e75add7b459488ebac3fd2143913176af8793d475d6474539cdf6b3159699fe10745c3c53acd5eef54a5430b3922a4e515b8b5c12499a2a5421f0b8a92b4a8eb0e229d66fb549767a1f6545396bbac54a2ef74849e9f642c9cbad156b9344a88bbed5235e425d8e8fb4f499106455de27aeb7daa52146817491778b512ea76bc3c438913fdde19e917d853bcc9e8b544acdaf150b7152cf7d82de5245d2185a9ccf6bbad7aa1 (by decide +kernel))))
  (br 144 (chk 9 3 2 2 5 13 0x1bd3a24d4f2975acc5ba0e20e6967a3ed7081bfc81b5d3aef23a4b63e16514f297583fd76b3255a72d04ab4e531d8392d09745e5a81c2c2aca769b3dde0b794c7445d1aefaaae417685d65d62547fa9e7514f1d75d3aa3572272cf34c93abc4acb1819a6ff7782169d9ca445e841e16b34e8f22168b2652a11f1670b34a75435910b3aae5af251dea0854cb56145a4a3aca73bcd711a36c942a54e4cac292d34778eb35e0e1fe3c895274b299b082ca664b2d2084ec94aa1fe3aa644ca3435cb229d329d0779d7292654d469291075da653b55071234a1ac88d0595da742754f594c90305896481a75af5d9cc9522099c94698b3759bc839de2a61d6b3b59bc59bfcea99aea344c869cadde2641cc934c9d45387f2ec974c9348b8754ca360e2d68117940a9c3fcca3fcea47c9a3fd1a99b085da7cb4a644c859a64ea3ca5456413f59a3bfd4f83a364b2d5c85cc0d4f17240e53552161325cd2c53973436980f29539a65d6037a54bb290eb5486f1c6529daac1e3ac5 (by decide +kernel))
  (br 136 (chk 9 3 2 2 5 14 0x83894c0dde9d15977a368182bb2bac8d21a5f6b3758206ef2e9643bcba468ef2aa05ae1f66badc29dd633cb3275f6a9509030b796a5617639acdf6eb2ba05ba2d6653a265ad72521f6eb54d147d82cdd629daf59448598e6515aefb949052b3d040daebbac85b6ba419483ac3ae57594ed75421de13a9181c4c3bcd217e59cccf7b48efacbfc34881addf6eb44c9424b035788b84495359959232d1592bc53b4e571b25a9e87da4b2d48c0e260ef4ec944ad254ecb492899c9492e353a235691bc4e92b590d3aca465a8911234aa5fe22f1b0a78baec494de1129596892c3e7b036bb148b9de21499a067235c44da62cd13549de75226a111740e2640ddf390a934e2e77d14ba0e72b28275095628ef37cf46782f27581a558b2513d1133bd4e29c3abeeda5e50762dc5021d66f25618b03b6bed2a4d14e3bdf63bc44d02751de951a677a26a99e9765a41cf7089cf65ac514b4a8bb3debb2520e1773d3162e929bc207292723bd0394d542ee067bc96ba15292aec25606c596bec6b8b39293d40ad51ab9 (by decide +kernel))
  (br 148 (br 91 (chk 8 3 2 2 5 12 0x47437ccc77a9c3ed6614e20d651d6b88e91d504aafb1f62cc44badaebd50881becaf0aebad0f959de3ee06d74acf409d50c0df6103aea5440ebaa18989592f81bedd62f4276062cd7aa11034889fbae9e956b8bd0a327dae474da3bcaf206d7aea54f22061b6ba9d2f41f7035fc7440df6eb44c945088d0917d9435524912104912ca92ada2a925594790b181aca8948d7448cb4da40c20a3aaf23aae9de4948e9d6fb81b5c0e23d8e844cb4da3ec4b4e28b2ed3a914ab1462ada1763a1bc59bed1a23b5d1843ae56779bc8e9de4b4f705b4b21606fb4a8a73bc24d1a40e3afb0a7206fb8ed547786314231cac50c4cef53cf552b9 (by decide +kernel))
  (br 163 (chk 8 3 2 2 5 12 0xc72570712b75a06d73bc43cfb59877a3449c5adb51a77af5ae2272708d515f61668d49daebd041c6d1d7daa54218e539662cce6fb20e77abc46d03469ded74acf408d7d8b36bcfdd617aa19c88d34cf711a69baebb251f6778449435d89840cc722a744ea563a4ac93bbc27a8e9c4ac9592ea851653c4d5e12b45932c701be5f038e8c78dbec929524953346e57077588da54ef1764c9f7036bb1444c81bbc6288d1f6c5819de9f069a14ba40ceb46acc69916ba20ed32861d75d629a72b2267dc0c3161eef4a869bbd33113758ef9692b8ea9c46eda968f7257038ebed52b9 (by decide +kernel))
  (br 172 (chk 9 3 2 2 5 14 0x4cc549dea70b375877af5ae23493af4a95094f15235cbea711b50dd6fb4acf435d7a476a217e48c4c59bad121de2748b5d28677af5422744ea255105fb1e363be075d4ac94639d681857cac52e0617ea163c4d072068abbd16284d719eeb7d8a96c454a9e43bac54c548abbd4ec50a92544d969071527bcac7dc0e3a25447d2a548a929becb546ae42a4ef53ac214ed72a42497a3ed52a1107a78a91ae5f5388dbadf6959e8eb4cc475435d0d2474af3ad52a7054a9c54aac4aa35d6fb628af14f3d11427c8fa35f69508ecac87bbd4e09f81c75f6a95c9746b9de0ef5eb5c3ee4e5e952a115e236fb758ef09a991debd5b44c9f68d6ba567a206fb08d50df6eb17a13a451debd509034ab5e4a2bc81925ae92a54c742bcbb81b5c819f64ae0eeb628fb11a236e241e7aa916a268aea54a9468a93de3b2b0a787bbd726f21e21662c1dd63ec8eb141d74f839f73d548c52745c8ba6988b5d18a6d036b15d6b318a34ee234caeb15d65161e9527a7d8af23aeb628999ef1d1f68d5c8b923a9eb17623ec4e9d6c50fb46ae6e2a99588d49c5aa8693952b919ec2a56c518a4c9375854b92b5c5098a27ccf475d611aa36b889cb427327a1c7572fb8182642fd428b89b158e93 (by decide +kernel))
  (chk 8 3 2 2 5 13 0x50a2c9989b14839ae8a8468f35d90b077598e1e68f8dac514f839f73d54cfc69891628a2de52524a2458a12afb5cd751a23646d746b8d71ae414ad1443ceb4a8a754ae67a18a2453a2749e93b2f3a915514911f6b946dc541258a0cf49d438d31618ab142e5526998a750fb2e5522bb1b4558b830fb115524558a34cc50b9549a6629d6e32f42e3b2b143285221533d1531d5c98a4742ed8a910a1c9d2f8eae5f6265411728aa3afb2268591d4f91347673256bc0c35e1e11d2ed8b0710762c95d629c41d1afb25a3acf347e3ac51f73d548629671d18a6d18a474855c93da2a549e9f622b1d62853cf47bc7572a9958ae92a54ae49292d4f562c50bb49d136291312b54a4f1d5c896a2462c75d6fb18a28d16a08a1a6e27e4f13455f65b452d8aa1c4c5749562c764ad7818474759229917e8b89b158f8f (by decide +kernel)))))
  (chk 9 3 2 2 5 15 0x40c1ad022ceb2ef08eaa66e45d1d59bac939278190b26626455de15c8311b41887cac934c9a429c5aa74b241ac83ad0281bee3ad713333e0645c16f03369febf093aedd6b37d8858b340923133fddf252666b90f29ccf77849aba5910b2dc635e88d8a775d754595b5c49c53adcb24cc8d2071d5484fa06596bbee7a474992ba1dd511de6bd744890377a253a451ae3fcb535e3a49cff35c6bd74779553a5910b8185bc2c75b3daebd92a842cc75adc97b4e7a266d38b8a91a7170932064e6995303679170b340bae1642d0301bc2540a367b250b31028d5d85793f3d13e631028d6785bacc40c0e172b6b91740cf701bd135d46d543aa3a2051b257d84ac34e577d9ec3c44da6cf095a5b3d87c2ddeb92367582fd769d16215e508dc4ea6e6b348af1acf25cdc42453a2bcbf36d760645492c0c56c508a64a53a444fae6564dcaea5b2518e274838182d8bf4ec0e4b1d09f2a5ee4b51d81ae48a85da05158b88ed5c8b9b4928818ba2a9181b5c4cc836388d0f64c8b3b59bc53a062e45c20e7a92c0e3aeb7d849ee33d4942656654ae491125208993ecd24888e9e6af24434a3a48b4c2469e2b2699ebaeba19e5f9d65927a92a8442e4a9195b1c4f5d61672712585a7aeb40c5c4b7025c8993ec2a69b33aa896a3b715745745fa9f1db8cce4a2c4285d65c9644693a8119e1563a45c8b579175caa67b0389893ae45c98e48a5b1329e2ddae1175b51c48972276e33389c0c1ae9d15e6bcf4579af81348b74b52244c6b25ab316eab5cc3c174812be7a25afb15ef36bc55dec5 (by decide +kernel)))))))
  (br 119 (chk 9 3 2 2 5 16 0xb318a2ae1e8a90f515720c99ea52a72ba314b99e8a994c8626d31414653515398c56365991f454c569bfc9282fe62234bf50abc98a4aff8a8509192fca1988b55c91917e917fce63629eb90950819cae67a27aa78cabe1e524a946c51c3c1f5424958a041a2cfaa121e92b1662af0915a8a387ae5135585ac4cff063875a5cc6727f9af150419ea324641934f1f54e5acf662262b526a25c5d54e5aa8e7b4f5c84b5934b90d230979ec7daf0f59c2c5899e33c67d2c49d9e7b42c456b63d93585acc67a1621eb99ea2aab27a1af3d588a14546b891b5d473d67d04fa13948c4ccf524225af3d09ca7522314cf32433e3243d8b39b6aba19ed73162a256aa891899aec596890b1451ad685b5e7b4f13d588968938c6a33eb5d9f414582c546d72841467535e7a4f448b4d9eb95a85465622444d4522cf0cf958a58cf95d76531322a22d4317f2b85bfc1d5296289f6783e9630b598cf51b5e4b0319e62923276e633e322527fa74c95f836ae4cf17ec596847e726494b132261fcb70b622592a74188311257506b151b5e7a28431d6647c327393acc45268f2551bfc27c975881d5179ea24a151b5e2a12996883147390cf4fa967b130d65b85b6784ab3d160891f67ab151b5e06fb (by decide +kernel))
  (br 125 (br 129 (chk 8 3 2 2 5 13 0x45c8533c2cd2ac524a3dd255089f2dc5fa858a0936789998e9d55b154a0895bbdc11f574cd52cf07a4650a9ca5ac55cc74418bf3155b33e72928cf1eeb73163a156b728463a5a33e3a418cf4fb154a0aeca4f792adc2364aa11398e94f2fe5ac54882256e2a59e62c746291967cb5731327a12ab72acae92b5767b294e82c6792563aa9678a11775f12aa3831e8f294e962b70a12567aa90bb1f91d40c656616f5d17667cb572eb0de8a9765651d1379ea549ea84aaa3ab95483acf43a85f90e52931591f449a567a126519f64ab12ed6e4b45f946bb0832247d9ea5ab10eb5e48a474528b954e3d792db3e3223a36a669f2dc5b8a15fa2c2465a8e84acb6f21169f9ba4c54aed8ad7 (by decide +kernel))
  (chk 9 3 2 2 5 13 0x1190a71632933daf3d1ae2e495173717f8628cf99854ccd76d79e8ff57c4ccc6afa545f95f33d2ac50f22ec5c9aecf4aaa63b2b26226262cb49199298cf5af170a15189523aa122641b152228455b154ac718e17ec5143315284cd3f5184fd24eab317e09da4a8d4262b1dfe064ccd7e8b051cf542628a118ab195aa42a5464f450aa4c58d87d31577176bc5427b4317e55c4c496bab98b8c52752529e6297f1d18a51a958ef712a2ed1a2553a47c9d33c5197664b5c8c8ba4ea9e7a2e450cf453a32b10bb4691d2451b063b8cb56e950c929d2a2754202259f574acce3aa99593d35c952e5631734527a2e6a28d20e3267aa913a1319c93aa70a540992d79ea5b198b8ab05908355d8c4f906c99e855993498ebdc2a6c6153638eb3c2245d3dd569d638c713f07089408bb4acf4348bb5c9022e493172bb4ad44204bb4a855a9cbb399722741f67b391463b8a34faecc622e811769546c642ed1a2553a0499745aa103a8b662950a1a2840d7c4a9748d989cc539a67a273494ae3aa925e2a6661633363899a54b195add66eb (by decide +kernel)))
  (br 123 (chk 7 3 2 2 5 11 0x246bb17631cea55a2ed30b73e87591a5bcf53e4f5521a634d6b3d13e8ea4325818a7a4b5d0d390cf413f25ae8d39eaae2e46c4a58f0b09f8bab640cc78d8c785a8c474fa2e53e42d8eab5f9251399e9124e55e5ca7c8baa44190e27446a633d474c2c7112156c70f65594a9f9eb4d8b13 (by decide +kernel))
  (br 129 (br 107 (chk 9 3 2 2 5 14 0x2a63acf022d9f1d908cf2cc45a4d7e089aec752b491522d6921269f19e52666a92f821eb3339b82ce16892824d50b99a4c2a52612f0b2a516cf508eb1f4a50a987d0447458d66be23a4ba2d9f334acf48e8b708d5d99f339e96ab90bf2555e58895295764dc26afc4b59e95458b89d52933c7d2422bca15f8894aa2c5f8bf4992ebb99b1422d9e15246a2ceb256922536315246d2421d525f13e2c552830cf459d6a111a2c5295b92d141a4a5aa547552959e89e88d3eaed722573309799a2ebb04b666bfad93345d2a8b62c1c4a8bf50a6612b3d588b928458cfa96c9ca96782057eaf92d3a92d94a2c4f5031762c4c2dd629490b15344e536d46891d2467cd49ba2d4114975c5c6788bb690f0c45c8b99aa04a93291355d0fa0ccc8b8a91528546d445b4871163eb3e6644e2f399e89ccf49cc2c369068b0fa22ca51f59f410abb3e7a2ed7e57ccf419395ca27338e8a7a273345c25e668baa65b1926a46a3a8a8b99089a9b5151153ecf42558aa8c743164227b0b3152b2d26e968de5466a8d3589aa34468b9908c58acf4316a31d4091906f4a89526cb420495a8c742548aa958a7d09537a6a8d4b824c63858948a56f790f22c592592ee58885a44aa1026f46d24166750b2bb3c90b6493f26a7d1234994a5442c4aa4646ca5261f59ea11355b91a49c9aa35764f52767ae6bb25 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x1667d1671d1257f8a89172b0eab38e87fcb467c76b24767a95117529feb112b999464b64e4b492b142752d92c2dfe216a31fe51a2c28d9f41063a06a3250b92753d9a88b4a827706870fa45d7d03338eafc9588b1163eaac9585ba0517771192d9175b27a21c9292d8cd7c1f632ab9592d64ac6664cc4587d04eba8dd6c0fa8b3188b5bac44f922284b72d63693948559f4558ab2707d51c659e11b251662353eb51d68b875cf469c74fa2449f24a96c9cd35ab3d7233cb32ac578af3a9568b2323a937295562ccab2573d059da6331d3e88d2329d2b73d056ebf4b08faf9574f95cb49e9598cc7517332aa2cd1a8ea4252c53e57332573d1168196c94998814953a2065a4845caaa9f19f399ec5d8b1304aa7a8aa1d761172b2743eac62611a6b51c2ac509a47d94a742a67a1f632b112a1f51a54aedd62dcabc64192b1999731275d9491967c4d7e5a5190be122cf4aa2c284afb4c942ad164ac95cb495cf6664cd212964ae7a245032d92a2f136285acf4ab1355abac2a45ab4e56226b555b3c2272595956c52524858a13d9094ceb8b9352ba90cf4599562ac8ca4d5eeb2431d3eaed7307 (by decide +kernel)))
  (br 127 (chk 9 3 2 2 5 13 0xbb3ac89ae45dafc859768ab5c599a6c50d362859c2c59b4c17664a5a95858bb5cbae0e12d95aec90c2c85c548a84a9532b5dc6dae236c544c8a9d70705bcad764861642e2ad7af98c43d7675851976b922e4229cc522a24e3ad754885b5c24b0785c5425d8a83b4c2ee4242d218e92196bad666388585dcb49792590acdd6142b369c1c5da16256bb8d90b8ab5c8784fc95a6c5b88eb172495172111635cc553aa442dae20f0b8a842e43076991f2dc2c67ea775accc7af9d442e2a475337590735c21715216eb839aeb39f88eb158e47c4cceb34e0e89d242e65b2515241e3ac590887aeceb1075d9172114e28c8aaedae2ec6111b5da9d8aa910b6b82ee0f0b8a91317707698954743243dae9772575accc7c18a1176758bb3ae42951ae45827576c535d4ea90bb35e16256d78782ee1707698a775acc2332562b1ebe18a8d9a7130fa23ab38584fe1625d76b36985dc2cd32a5d70712185a2a8d8bb2171d0895dc6cda484b33eb5ee287 (by decide +kernel))
  (chk 9 3 2 2 5 14 0x53a1429d5ea91525889e9053199835a74a796858aaca708f5593a53cf435c94d22a4b52661853e2a54e5d14e8e90b9691d8c8d3929b42ba350e8911f51c694953a524274b2516435d10e21e6229c5391a872bc5a24c9d0baa734aa67a2a429d531f2430b8ea849293a42cea4589d256b1478a9538bb2353e21e6b514ae90442e5a45d1a234ae91b3d216a2cb45a1bc5dc5ca720cc44ae4a48531216c0d754f1d4388b2ae8ec2c929318baec2628754a9d5e951265da522db259985892935a14a1a66bb8c85791ec909557aee163244199293224326174b0af4aaed1a4fc97a1e43d3fc0a1442c9e3244f14f3f39d2c9fa568e9935d5b885a84478b7359629d15d5a4b744889b26858ca9da67d12b45c87ca566558ab13e2156654ca5261520de579d56747858549a73d1b47d069952a127e7a5d1253aa524ac548ba9f9e8b327e5b1353917049abd2a06349a55667d25aa75dae42d6a9598b321c27cb3ae8e611b5d4cd5329498948a957c8490a3e24d5eb38583eade4cd171665d54cf42558142cb56215eb322e5caa4494c20f349059cf51ab93ea5576d7 (by decide +kernel))))))))))))

end OMA.Endpoint115

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 :=
  OMA.Endpoint115.closed_to_case OMA.Endpoint115.closed_root
