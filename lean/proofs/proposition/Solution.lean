import Target

open Finset

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k =
    (∑ m ∈ Finset.range n, f (2 * m)) + (∑ m ∈ Finset.range n, f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private lemma bernoulli_eval_half_odd (m : ℕ) :
    Polynomial.eval (1 / 2 : ℚ) (Polynomial.bernoulli (2 * m + 1)) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub (2 * m + 1) (1 / 2 : ℚ)
  have h1 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, pow_add, pow_mul] at h
  norm_num at h
  linarith

private lemma sum_choose_two_pow_bernoulli_even (d : ℕ) :
    ∑ m ∈ Finset.range (d + 1),
      ((2 * d + 1).choose (2 * m) : ℚ) * (2 : ℚ) ^ (2 * m) * bernoulli (2 * m) =
    (2 * d + 1 : ℚ) := by
  have h0 := bernoulli_eval_half_odd d
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum] at h0
  have hmul : (2 : ℚ) ^ (2 * d + 1) *
      ∑ i ∈ Finset.range (2 * d + 2),
        Polynomial.eval (1 / 2 : ℚ)
          (Polynomial.monomial i (bernoulli (2 * d + 1 - i) * ↑((2 * d + 1).choose i))) = 0 := by
    rw [h0, mul_zero]
  rw [Finset.mul_sum] at hmul
  have hterm : ∀ i ∈ Finset.range (2 * d + 2),
      (2 : ℚ) ^ (2 * d + 1) *
        Polynomial.eval (1 / 2 : ℚ)
          (Polynomial.monomial i (bernoulli (2 * d + 1 - i) * ↑((2 * d + 1).choose i))) =
      ((2 * d + 1).choose (2 * d + 1 - i) : ℚ) * (2 : ℚ) ^ (2 * d + 1 - i) *
        bernoulli (2 * d + 1 - i) := by
    intro i hi
    have hle : i ≤ 2 * d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval_monomial, one_div, inv_pow]
    have hch : (2 * d + 1).choose (2 * d + 1 - i) = (2 * d + 1).choose i :=
      Nat.choose_symm hle
    rw [hch]
    have hpow : (2 : ℚ) ^ (2 * d + 1) = (2 : ℚ) ^ (2 * d + 1 - i) * (2 : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    have h2i : (2 : ℚ) ^ i ≠ 0 := by positivity
    field_simp [h2i]
  rw [Finset.sum_congr rfl hterm] at hmul
  have hrev :
      ∑ i ∈ Finset.range (2 * d + 2),
        ((2 * d + 1).choose (2 * d + 1 - i) : ℚ) * (2 : ℚ) ^ (2 * d + 1 - i) *
          bernoulli (2 * d + 1 - i) =
      ∑ k ∈ Finset.range (2 * d + 2),
        ((2 * d + 1).choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i ≤ 2 * d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hle]
  rw [hrev] at hmul
  have hsplit :
      ∑ k ∈ Finset.range (2 * d + 2),
        ((2 * d + 1).choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k =
      (∑ m ∈ Finset.range (d + 1),
        ((2 * d + 1).choose (2 * m) : ℚ) * (2 : ℚ) ^ (2 * m) * bernoulli (2 * m)) +
      (∑ m ∈ Finset.range (d + 1),
        ((2 * d + 1).choose (2 * m + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1) *
          bernoulli (2 * m + 1)) := by
    have h2 : 2 * d + 2 = 2 * (d + 1) := by ring
    rw [h2, sum_range_two_mul]
  rw [hsplit] at hmul
  have hodd :
      ∑ m ∈ Finset.range (d + 1),
        ((2 * d + 1).choose (2 * m + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1) *
          bernoulli (2 * m + 1) =
      -((2 * d + 1 : ℚ)) := by
    rw [Finset.sum_range_succ']
    have hrest :
        ∑ m ∈ Finset.range d,
          ((2 * d + 1).choose (2 * (m + 1) + 1) : ℚ) * (2 : ℚ) ^ (2 * (m + 1) + 1) *
            bernoulli (2 * (m + 1) + 1) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro m _
      have hb : bernoulli (2 * (m + 1) + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨m + 1, rfl⟩ (by omega)
      rw [hb, mul_zero]
    rw [hrest, zero_add]
    simp [bernoulli_one, Nat.choose_one_right]
    ring
  rw [hodd] at hmul
  linarith

private lemma sum_choose_bernoulli_even_pos (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
      ((2 * n + 1).choose (2 * k + 2) : ℚ) * bernoulli (2 * k + 2) =
    (2 * n + 1 : ℚ) / 2 - 1 := by
  have hs := sum_bernoulli (2 * n + 1)
  have hne : 2 * n + 1 ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hs
  have hsplit2 :
      ∑ j ∈ Finset.range (2 * n + 1), ((2 * n + 1).choose j : ℚ) * bernoulli j =
      (1 : ℚ) - (2 * n + 1 : ℚ) / 2 +
      ∑ k ∈ Finset.range n,
        ((2 * n + 1).choose (2 * k + 2) : ℚ) * bernoulli (2 * k + 2) := by
    rw [Finset.sum_range_succ']
    have hstep :
        ∑ j ∈ Finset.range (2 * n),
          ((2 * n + 1).choose (j + 1) : ℚ) * bernoulli (j + 1) =
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 1) : ℚ) * bernoulli (2 * k + 1)) +
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 2) : ℚ) * bernoulli (2 * k + 2)) := by
      rw [sum_range_two_mul]
    rw [hstep]
    have hodd :
        ∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 1) : ℚ) * bernoulli (2 * k + 1) =
        -((2 * n + 1 : ℚ) / 2) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ']
        have hrest :
            ∑ k ∈ Finset.range m,
              ((2 * (m + 1) + 1).choose (2 * (k + 1) + 1) : ℚ) *
                bernoulli (2 * (k + 1) + 1) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k _
          rw [bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega), mul_zero]
        rw [hrest, zero_add]
        simp [bernoulli_one, Nat.choose_one_right]
        ring
    rw [hodd]
    simp [bernoulli_zero]
    ring
  rw [hsplit2] at hs
  linarith

private lemma monomial_id2_rat (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
      (4 : ℚ) * ((2 * n).choose (2 * k + 1) : ℚ) * (1 / 2 : ℚ) ^ (2 * n - 2 * k - 1) /
        (2 * k + 2 : ℚ) * (1 - 1 / (2 : ℚ) ^ (2 * k + 2)) * bernoulli (2 * k + 2) =
    (1 / 2 : ℚ) ^ (2 * n) := by
  have h1 := sum_choose_two_pow_bernoulli_even n
  rw [Finset.sum_range_succ'] at h1
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, bernoulli_zero, mul_one] at h1
  have h1' :
      ∑ k ∈ Finset.range n,
        ((2 * n + 1).choose (2 * k + 2) : ℚ) * (2 : ℚ) ^ (2 * k + 2) *
          bernoulli (2 * k + 2) = (2 * n : ℚ) := by
    have : ∑ k ∈ Finset.range n,
        ((2 * n + 1).choose (2 * (k + 1)) : ℚ) * (2 : ℚ) ^ (2 * (k + 1)) *
          bernoulli (2 * (k + 1)) = (2 * n : ℚ) := by linarith
    convert this using 2
  have h2 := sum_choose_bernoulli_even_pos n hn
  have hdiff :
      ∑ k ∈ Finset.range n,
        ((2 * n + 1).choose (2 * k + 2) : ℚ) * ((2 : ℚ) ^ (2 * k + 2) - 1) *
          bernoulli (2 * k + 2) = (2 * n + 1 : ℚ) / 2 := by
    have heq :
        ∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 2) : ℚ) * ((2 : ℚ) ^ (2 * k + 2) - 1) *
            bernoulli (2 * k + 2) =
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 2) : ℚ) * (2 : ℚ) ^ (2 * k + 2) *
            bernoulli (2 * k + 2)) -
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * k + 2) : ℚ) * bernoulli (2 * k + 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [heq, h1', h2]
    ring
  have hterm : ∀ k ∈ Finset.range n,
      (4 : ℚ) * ((2 * n).choose (2 * k + 1) : ℚ) * (1 / 2 : ℚ) ^ (2 * n - 2 * k - 1) /
        (2 * k + 2 : ℚ) * (1 - 1 / (2 : ℚ) ^ (2 * k + 2)) * bernoulli (2 * k + 2) =
      (2 : ℚ) / ((2 * n + 1 : ℚ) * (2 : ℚ) ^ (2 * n)) *
        (((2 * n + 1).choose (2 * k + 2) : ℚ) * ((2 : ℚ) ^ (2 * k + 2) - 1) *
          bernoulli (2 * k + 2)) := by
    intro k hk
    have hlt : k < n := Finset.mem_range.mp hk
    have hch_nat : (2 * k + 2) * (2 * n + 1).choose (2 * k + 2) =
        (2 * n + 1) * (2 * n).choose (2 * k + 1) := by
      have hle1 : 2 * k + 2 ≤ 2 * n + 1 := by omega
      have hle2 : 2 * k + 1 ≤ 2 * n := by omega
      have hsub : 2 * n + 1 - (2 * k + 2) = 2 * n - (2 * k + 1) := by omega
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 * k + 1))
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 * n - (2 * k + 1)))
      have hc1 := Nat.choose_mul_factorial_mul_factorial hle1
      rw [hsub] at hc1
      have hc2 := Nat.choose_mul_factorial_mul_factorial hle2
      have hf1 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1).factorial :=
        Nat.factorial_succ (2 * k + 1)
      have hf2 : (2 * n + 1).factorial = (2 * n + 1) * (2 * n).factorial :=
        Nat.factorial_succ (2 * n)
      calc
        (2 * k + 2) * (2 * n + 1).choose (2 * k + 2) * (2 * k + 1).factorial *
            (2 * n - (2 * k + 1)).factorial
          = (2 * n + 1).choose (2 * k + 2) * ((2 * k + 2) * (2 * k + 1).factorial) *
              (2 * n - (2 * k + 1)).factorial := by ring
        _ = (2 * n + 1).factorial := by rw [← hf1, hc1]
        _ = (2 * n + 1) * ((2 * n).choose (2 * k + 1) * (2 * k + 1).factorial *
              (2 * n - (2 * k + 1)).factorial) := by rw [hf2, ← hc2]
        _ = (2 * n + 1) * (2 * n).choose (2 * k + 1) * (2 * k + 1).factorial *
              (2 * n - (2 * k + 1)).factorial := by ring
    have hch : ((2 * n).choose (2 * k + 1) : ℚ) / (2 * k + 2 : ℚ) =
        ((2 * n + 1).choose (2 * k + 2) : ℚ) / (2 * n + 1 : ℚ) := by
      have hch_q : (2 * k + 2 : ℚ) * ((2 * n + 1).choose (2 * k + 2) : ℚ) =
          (2 * n + 1 : ℚ) * ((2 * n).choose (2 * k + 1) : ℚ) := by
        exact_mod_cast hch_nat
      have h2n1 : (2 * n + 1 : ℚ) ≠ 0 := by positivity
      have h2k2 : (2 * k + 2 : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff h2k2 h2n1]
      linarith
    have hpow : (2 : ℚ) ^ (2 * n - 2 * k - 1) * (2 : ℚ) ^ (2 * k + 2) =
        2 * (2 : ℚ) ^ (2 * n) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have h2p1 : (2 : ℚ) ^ (2 * n - 2 * k - 1) ≠ 0 := by positivity
    have h2p2 : (2 : ℚ) ^ (2 * k + 2) ≠ 0 := by positivity
    have h2pn : (2 : ℚ) ^ (2 * n) ≠ 0 := by positivity
    have hpow_div : (4 : ℚ) * (1 / 2 : ℚ) ^ (2 * n - 2 * k - 1) * (1 - 1 / (2 : ℚ) ^ (2 * k + 2)) =
        (2 : ℚ) / (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * k + 2) - 1) := by
      rw [one_div, inv_pow]
      field_simp [h2p1, h2p2, h2pn]
      linear_combination -((2 : ℚ) * ((2 : ℚ) ^ (2 * k + 2) - 1)) * hpow
    calc
      (4 : ℚ) * ((2 * n).choose (2 * k + 1) : ℚ) * (1 / 2 : ℚ) ^ (2 * n - 2 * k - 1) /
          (2 * k + 2 : ℚ) * (1 - 1 / (2 : ℚ) ^ (2 * k + 2)) * bernoulli (2 * k + 2)
        = (((2 * n).choose (2 * k + 1) : ℚ) / (2 * k + 2 : ℚ)) *
            ((4 : ℚ) * (1 / 2 : ℚ) ^ (2 * n - 2 * k - 1) * (1 - 1 / (2 : ℚ) ^ (2 * k + 2))) *
            bernoulli (2 * k + 2) := by ring
      _ = (((2 * n + 1).choose (2 * k + 2) : ℚ) / (2 * n + 1 : ℚ)) *
            ((2 : ℚ) / (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * k + 2) - 1)) *
            bernoulli (2 * k + 2) := by rw [hch, hpow_div]
      _ = (2 : ℚ) / ((2 * n + 1 : ℚ) * (2 : ℚ) ^ (2 * n)) *
            (((2 * n + 1).choose (2 * k + 2) : ℚ) * ((2 : ℚ) ^ (2 * k + 2) - 1) *
              bernoulli (2 * k + 2)) := by
            have h2n1 : (2 * n + 1 : ℚ) ≠ 0 := by positivity
            field_simp [h2n1, h2pn]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hdiff]
  have h2n1 : (2 * n + 1 : ℚ) ≠ 0 := by positivity
  have h2pn : (2 : ℚ) ^ (2 * n) ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp [h2n1, h2pn]

private lemma choose_factorial_rel (n j m : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (hm : m ≤ n - j) :
    ((2 * n).choose (2 * j - 1 + 2 * m)) * (2 * j - 1 + 2 * m).factorial =
    ((2 * n).choose (2 * j - 1)) * ((2 * (n - j) + 1).choose (2 * m)) *
      (2 * m).factorial * (2 * j - 1).factorial := by
  have hle1 : 2 * j - 1 + 2 * m ≤ 2 * n := by omega
  have hle2 : 2 * j - 1 ≤ 2 * n := by omega
  have hle3 : 2 * m ≤ 2 * (n - j) + 1 := by omega
  have hsub1 : 2 * n - (2 * j - 1 + 2 * m) = 2 * (n - j) + 1 - 2 * m := by omega
  have hsub2 : 2 * n - (2 * j - 1) = 2 * (n - j) + 1 := by omega
  have hpos : 0 < (2 * (n - j) + 1 - 2 * m).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hle1
  rw [hsub1] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hle2
  rw [hsub2] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial hle3
  calc
    (2 * n).choose (2 * j - 1 + 2 * m) * (2 * j - 1 + 2 * m).factorial *
        (2 * (n - j) + 1 - 2 * m).factorial
      = (2 * n).factorial := h1
    _ = (2 * n).choose (2 * j - 1) * (2 * j - 1).factorial * (2 * (n - j) + 1).factorial := h2.symm
    _ = (2 * n).choose (2 * j - 1) * (2 * j - 1).factorial *
        ((2 * (n - j) + 1).choose (2 * m) * (2 * m).factorial *
          (2 * (n - j) + 1 - 2 * m).factorial) := by rw [← h3]
    _ = (2 * n).choose (2 * j - 1) * (2 * (n - j) + 1).choose (2 * m) *
        (2 * m).factorial * (2 * j - 1).factorial * (2 * (n - j) + 1 - 2 * m).factorial := by ring

private lemma monomial_id1_rat (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∑ m ∈ Finset.range (n - j + 1),
      bernoulli (2 * m) / ((2 * m).factorial : ℚ) *
        ((2 * j - 1 + 2 * m).factorial : ℚ) *
        (2 : ℚ) * ((2 * n).choose (2 * j - 1 + 2 * m) : ℚ) *
        (1 / 2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m)) =
    ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℚ)) *
      (1 / 2 : ℚ) ^ (2 * n - 2 * j) := by
  have hterm : ∀ m ∈ Finset.range (n - j + 1),
      bernoulli (2 * m) / ((2 * m).factorial : ℚ) *
        ((2 * j - 1 + 2 * m).factorial : ℚ) *
        (2 : ℚ) * ((2 * n).choose (2 * j - 1 + 2 * m) : ℚ) *
        (1 / 2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m)) =
      ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
        (1 / 2 : ℚ) ^ (2 * (n - j)) *
        (((2 * (n - j) + 1).choose (2 * m) : ℚ) * (2 : ℚ) ^ (2 * m) * bernoulli (2 * m)) := by
    intro m hm
    have hml : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcf :
        ((2 * n).choose (2 * j - 1 + 2 * m) : ℚ) * ((2 * j - 1 + 2 * m).factorial : ℚ) =
        ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * (n - j) + 1).choose (2 * m) : ℚ) *
          ((2 * m).factorial : ℚ) * ((2 * j - 1).factorial : ℚ) := by
      exact_mod_cast choose_factorial_rel n j m hj hjn hml
    have hpow : (2 : ℚ) * (1 / 2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m)) =
        (1 / 2 : ℚ) ^ (2 * (n - j)) * (2 : ℚ) ^ (2 * m) := by
      have hexp : 2 * n - (2 * j - 1 + 2 * m) + 2 * m = 2 * (n - j) + 1 := by omega
      rw [one_div, inv_pow, inv_pow]
      have h2a : (2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m)) ≠ 0 := by positivity
      have h2b : (2 : ℚ) ^ (2 * (n - j)) ≠ 0 := by positivity
      field_simp [h2a, h2b]
      rw [← pow_add, hexp, pow_succ']
    have hmf : ((2 * m).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    calc
      bernoulli (2 * m) / ((2 * m).factorial : ℚ) * ((2 * j - 1 + 2 * m).factorial : ℚ) *
          2 * ((2 * n).choose (2 * j - 1 + 2 * m) : ℚ) *
          (1 / 2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m))
        = bernoulli (2 * m) / ((2 * m).factorial : ℚ) *
            (((2 * n).choose (2 * j - 1 + 2 * m) : ℚ) * ((2 * j - 1 + 2 * m).factorial : ℚ)) *
            (2 * (1 / 2 : ℚ) ^ (2 * n - (2 * j - 1 + 2 * m))) := by ring
      _ = bernoulli (2 * m) / ((2 * m).factorial : ℚ) *
            (((2 * n).choose (2 * j - 1) : ℚ) * ((2 * (n - j) + 1).choose (2 * m) : ℚ) *
              ((2 * m).factorial : ℚ) * ((2 * j - 1).factorial : ℚ)) *
            ((1 / 2 : ℚ) ^ (2 * (n - j)) * (2 : ℚ) ^ (2 * m)) := by rw [hcf, hpow]
      _ = ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
            (1 / 2 : ℚ) ^ (2 * (n - j)) *
            (((2 * (n - j) + 1).choose (2 * m) : ℚ) * (2 : ℚ) ^ (2 * m) * bernoulli (2 * m)) := by
          field_simp [hmf]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_two_pow_bernoulli_even (n - j)]
  have hprod :
      ((Finset.range (2 * j)).prod fun t => (2 * (n - j) + 1 + t)) * (2 * (n - j)).factorial =
      (2 * n).factorial := by
    have haux : ∀ k : ℕ,
        ((Finset.range k).prod fun t => (2 * (n - j) + 1 + t)) * (2 * (n - j)).factorial =
        (2 * (n - j) + k).factorial := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, mul_right_comm, ih]
        have : 2 * (n - j) + (k + 1) = (2 * (n - j) + k) + 1 := by omega
        rw [this, Nat.factorial_succ]
        ring
    have h2 : 2 * (n - j) + 2 * j = 2 * n := by omega
    rw [haux (2 * j), h2]
  have hrf :
      ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
        (2 * ((n - j : ℕ) : ℚ) + 1) =
      ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℚ)) := by
    have hnat :
        (2 * n).choose (2 * j - 1) * (2 * j - 1).factorial * (2 * (n - j) + 1) =
        (Finset.range (2 * j)).prod fun t => (2 * (n - j) + 1 + t) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 * (n - j)))
      rw [hprod]
      have hle : 2 * j - 1 ≤ 2 * n := by omega
      have hsub : 2 * n - (2 * j - 1) = 2 * (n - j) + 1 := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub, Nat.factorial_succ] at hch
      linarith
    have hcast : ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℚ)) =
        (((Finset.range (2 * j)).prod fun t => (2 * (n - j) + 1 + t) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
    rw [hcast]
    exact_mod_cast hnat
  have hexp : 2 * (n - j) = 2 * n - 2 * j := by omega
  calc
    ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
        (1 / 2 : ℚ) ^ (2 * (n - j)) * (2 * ((n - j : ℕ) : ℚ) + 1)
      = (((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
          (2 * ((n - j : ℕ) : ℚ) + 1)) * (1 / 2 : ℚ) ^ (2 * (n - j)) := by ring
    _ = ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℚ)) *
          (1 / 2 : ℚ) ^ (2 * n - 2 * j) := by rw [hrf, hexp]

private noncomputable def sp3601 (r : ℕ) : Polynomial ℝ :=
  (Finset.range (r + 1)).prod fun j => Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)

private noncomputable def hp3601 (r : ℕ) : Polynomial ℝ :=
  (Finset.range r).prod fun j => Polynomial.X + Polynomial.C (((j : ℝ) + 1 / 2) ^ 2)

private lemma sp3601_natDegree_le (r : ℕ) : (sp3601 r).natDegree ≤ r + 1 := by
  unfold sp3601
  calc
    ((Finset.range (r + 1)).prod fun j => Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)).natDegree
      ≤ ∑ j ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range (r + 1), 1 := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact Polynomial.natDegree_X_sub_C_le _
    _ = r + 1 := by simp

private lemma sp3601_coeff_zero (r : ℕ) : (sp3601 r).coeff 0 = 0 := by
  have hev : (sp3601 r).eval 0 = 0 := by
    unfold sp3601
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ r)) (by simp)
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hev

private lemma gammaRatio_eq_two_mul_eval (r : ℕ) :
    ((Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) =
    2 * (sp3601 r).eval ((1 / 2 : ℝ) ^ 2) := by
  induction r with
  | zero =>
    simp [sp3601]
    norm_num
  | succ r ih =>
    have hsp : (sp3601 (r + 1)).eval ((1 / 2 : ℝ) ^ 2) =
        (sp3601 r).eval ((1 / 2 : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ 2 - ((r + 1 : ℕ) : ℝ) ^ 2) := by
      unfold sp3601
      rw [Finset.prod_range_succ, Polynomial.eval_mul]
      simp
    have hprod :
        ((Finset.range (2 * (r + 1) + 1)).prod fun j => (1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) + ((r + 1 : ℕ) : ℝ)) *
          ((Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) := by
      have h1 : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
      rw [h1, Finset.prod_range_succ, Finset.prod_range_succ']
      have hmid :
          (Finset.range (2 * r + 1)).prod (fun j => (1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) =
          (Finset.range (2 * r + 1)).prod (fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) := by
        refine Finset.prod_congr rfl ?_
        intro j _
        push_cast
        ring
      rw [hmid]
      push_cast
      ring
    rw [hprod, ih, hsp]
    ring

private lemma sp3601_comp_shift_pos (r : ℕ) :
    ((sp3601 r).comp (Polynomial.X ^ 2)).comp (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) =
    (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) *
      (Polynomial.X + Polynomial.C ((r : ℝ) + 1 / 2)) *
      (Polynomial.C ((-1 : ℝ) ^ r) * (hp3601 r).comp (-Polynomial.X ^ 2)) := by
  induction r with
  | zero =>
    simp [sp3601, hp3601]
    ring
  | succ r ih =>
    have hsp : sp3601 (r + 1) = sp3601 r * (Polynomial.X - Polynomial.C (((r + 1 : ℕ) : ℝ) ^ 2)) := by
      unfold sp3601
      rw [Finset.prod_range_succ]
    have hhp : hp3601 (r + 1) = hp3601 r * (Polynomial.X + Polynomial.C (((r : ℝ) + 1 / 2) ^ 2)) := by
      unfold hp3601
      rw [Finset.prod_range_succ]
    rw [hsp, Polynomial.mul_comp, Polynomial.mul_comp, ih]
    rw [hhp, Polynomial.mul_comp]
    have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ).comp (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) =
        (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
      rw [Polynomial.pow_comp, Polynomial.X_comp]
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, hX2]
    have hfac :
        (Polynomial.X + Polynomial.C ((r : ℝ) + 1 / 2)) *
          ((Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 - Polynomial.C (((r + 1 : ℕ) : ℝ) ^ 2)) =
        (Polynomial.X + Polynomial.C (((r + 1 : ℕ) : ℝ) + 1 / 2)) *
          (Polynomial.C (-1 : ℝ) * (-Polynomial.X ^ 2 + Polynomial.C (((r : ℝ) + 1 / 2) ^ 2))) := by
      have hc1 : Polynomial.C (((r + 1 : ℕ) : ℝ) + 1 / 2) =
          Polynomial.C ((r : ℝ) + 1 / 2) + Polynomial.C 1 := by
        rw [← map_add]; congr 1; push_cast; ring
      have hc2 : Polynomial.C (((r + 1 : ℕ) : ℝ) ^ 2) =
          (Polynomial.C ((r : ℝ) + 1 / 2) + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
        rw [← map_add, ← map_pow]; congr 1; push_cast; ring
      have hc3 : Polynomial.C (((r : ℝ) + 1 / 2) ^ 2) =
          Polynomial.C ((r : ℝ) + 1 / 2) ^ 2 := by
        rw [← map_pow]
      have hc4 : Polynomial.C (1 : ℝ) = 1 := map_one _
      have hc5 : Polynomial.C (-1 : ℝ) = -1 := by rw [map_neg, map_one]
      have hc6 : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
        rw [← map_add]; norm_num
      rw [hc1, hc2, hc3, hc4, hc5]
      linear_combination (Polynomial.X + Polynomial.C ((r : ℝ) + 1 / 2)) *
        (Polynomial.X - Polynomial.C ((r : ℝ) + 1 / 2)) * hc6
    have hcpow : Polynomial.C ((-1 : ℝ) ^ (r + 1)) =
        Polynomial.C ((-1 : ℝ) ^ r) * Polynomial.C (-1 : ℝ) := by
      rw [pow_succ, map_mul]
    rw [hcpow]
    linear_combination
      (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) *
        (Polynomial.C ((-1 : ℝ) ^ r) * (hp3601 r).comp (-Polynomial.X ^ 2)) * hfac

private lemma sp3601_comp_shift_neg (r : ℕ) :
    ((sp3601 r).comp (Polynomial.X ^ 2)).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
    (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
      (Polynomial.X - Polynomial.C ((r : ℝ) + 1 / 2)) *
      (Polynomial.C ((-1 : ℝ) ^ r) * (hp3601 r).comp (-Polynomial.X ^ 2)) := by
  have h := congrArg (fun p => p.comp (-Polynomial.X)) (sp3601_comp_shift_pos r)
  simp only [Polynomial.comp_assoc] at h
  have h1 : (Polynomial.X + Polynomial.C (1 / 2 : ℝ)).comp (-Polynomial.X) =
      -(Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  have h2 : (Polynomial.X ^ 2 : Polynomial ℝ).comp (-(Polynomial.X - Polynomial.C (1 / 2 : ℝ))) =
      (Polynomial.X ^ 2 : Polynomial ℝ).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
    simp only [Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have h3 : (-Polynomial.X ^ 2 : Polynomial ℝ).comp (-Polynomial.X) = -Polynomial.X ^ 2 := by
    simp only [Polynomial.neg_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  rw [h1, h2] at h
  rw [Polynomial.comp_assoc, h]
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.comp_assoc, h3]
  ring

private lemma sp3601_diff_eq_hp3601 (r : ℕ) :
    ((sp3601 r).comp (Polynomial.X ^ 2)).comp (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) -
      ((sp3601 r).comp (Polynomial.X ^ 2)).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
    Polynomial.C (2 * (r : ℝ) + 2) * Polynomial.X *
      (Polynomial.C ((-1 : ℝ) ^ r) * (hp3601 r).comp (-Polynomial.X ^ 2)) := by
  rw [sp3601_comp_shift_pos, sp3601_comp_shift_neg]
  have hc : Polynomial.C (2 * (r : ℝ) + 2) =
      2 * (Polynomial.C (1 / 2 : ℝ) + Polynomial.C ((r : ℝ) + 1 / 2)) := by
    rw [← map_add, ← map_ofNat (Polynomial.C : ℝ →+* Polynomial ℝ) 2, ← map_mul]
    congr 1
    ring
  rw [hc]
  ring

private lemma coeff_X_add_C_sub_X_sub_C_odd (n k : ℕ) :
    ((Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * n) -
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ (2 * n)).coeff (2 * k + 1) =
    if k + 1 ≤ n then
      2 * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - (2 * k + 1))
    else 0 := by
  rw [Polynomial.coeff_sub]
  have hsub : Polynomial.X - Polynomial.C (1 / 2 : ℝ) = Polynomial.X + Polynomial.C (-(1 / 2 : ℝ)) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_add_C_pow]
  split_ifs with hkn
  · have hodd : (-(1 / 2 : ℝ)) ^ (2 * n - (2 * k + 1)) =
        -((1 / 2 : ℝ) ^ (2 * n - (2 * k + 1))) := by
      have h1 : 2 * n - (2 * k + 1) = 2 * (n - k - 1) + 1 := by omega
      rw [h1, pow_succ, pow_succ, pow_mul, pow_mul]
      norm_num
    rw [hodd]
    ring
  · have hlt : 2 * n < 2 * k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma hp3601_coeff_eq_sum_sp3601 (r k : ℕ) :
    (2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + k) * (hp3601 r).coeff k =
    ∑ n ∈ Finset.Icc (k + 1) (r + 1),
      (sp3601 r).coeff n *
        (2 * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - (2 * k + 1))) := by
  have h := congrArg (fun p => p.coeff (2 * k + 1)) (sp3601_diff_eq_hp3601 r)
  have hrhs :
      (Polynomial.C (2 * (r : ℝ) + 2) * Polynomial.X *
        (Polynomial.C ((-1 : ℝ) ^ r) * (hp3601 r).comp (-Polynomial.X ^ 2))).coeff (2 * k + 1) =
      (2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + k) * (hp3601 r).coeff k := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hcomp : ((hp3601 r).comp (-Polynomial.X ^ 2)).coeff (2 * k) =
        (-1 : ℝ) ^ k * (hp3601 r).coeff k := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ (hp3601 r).support,
          (Polynomial.C ((hp3601 r).coeff i) * (-Polynomial.X ^ 2) ^ i).coeff (2 * k) =
          if i = k then (-1 : ℝ) ^ k * (hp3601 r).coeff k else 0 := by
        intro i _
        have hpow : (-Polynomial.X ^ 2 : Polynomial ℝ) ^ i =
            Polynomial.C ((-1 : ℝ) ^ i) * Polynomial.X ^ (2 * i) := by
          have hneg1 : (-1 : Polynomial ℝ) = Polynomial.C (-1 : ℝ) := by rw [map_neg, map_one]
          rw [neg_eq_neg_one_mul, mul_pow, hneg1, ← map_pow, ← pow_mul]
        rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1 h2
        · subst h2; ring
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · simp [Polynomial.notMem_support_iff.mp hk]
    rw [hcomp, pow_add]
    ring
  rw [hrhs] at h
  rw [← h]
  have hsp_sum : sp3601 r =
      ∑ n ∈ Finset.range (r + 2), Polynomial.C ((sp3601 r).coeff n) * Polynomial.X ^ n := by
    exact Polynomial.as_sum_range_C_mul_X_pow' (sp3601 r) (Nat.lt_succ_of_le (sp3601_natDegree_le r))
  have hF_sum : (sp3601 r).comp (Polynomial.X ^ 2) =
      ∑ n ∈ Finset.range (r + 2), Polynomial.C ((sp3601 r).coeff n) * Polynomial.X ^ (2 * n) := by
    conv_lhs => rw [hsp_sum]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  rw [hF_sum, Polynomial.sum_comp, Polynomial.sum_comp, ← Finset.sum_sub_distrib,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ n ∈ Finset.range (r + 2),
      ((Polynomial.C ((sp3601 r).coeff n) * Polynomial.X ^ (2 * n)).comp
          (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) -
        (Polynomial.C ((sp3601 r).coeff n) * Polynomial.X ^ (2 * n)).comp
          (Polynomial.X - Polynomial.C (1 / 2 : ℝ))).coeff (2 * k + 1) =
      if k + 1 ≤ n then
        (sp3601 r).coeff n *
          (2 * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - (2 * k + 1)))
      else 0 := by
    intro n _
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← mul_sub, Polynomial.coeff_C_mul, coeff_X_add_C_sub_X_sub_C_odd]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma zeta_two_mul_re (m : ℕ) (hm : m ≠ 0) :
    (riemannZeta ((2 * m : ℕ) : ℂ)).re =
    (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
  have h := riemannZeta_two_mul_nat hm
  have hcast : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; rfl
  rw [hcast, h]
  have hre :
      ((-1 : ℂ) ^ (m + 1) * 2 ^ (2 * m - 1) * (Real.pi : ℂ) ^ (2 * m) *
        (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ)) =
      (((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, Complex.ofReal_re]


private lemma log2_coeff_eq (r : ℕ) :
    -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ)) *
      (∑ k ∈ Finset.range (r + 1),
        (hp3601 r).coeff k * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2) *
          (2 * (1 - 1 / (2 : ℝ) ^ (2 * (k + 1))) * (riemannZeta (((2 * k + 2 : ℕ) : ℂ))).re)) =
    ((Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) /
      (2 * ((2 * r + 2).factorial : ℝ)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsf : ((2 * r + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hvf : ((2 * r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfact_rel : ((2 * r + 2).factorial : ℝ) = (2 * (r : ℝ) + 2) * ((2 * r + 1).factorial : ℝ) := by
    have h1 : (2 * r + 2).factorial = (2 * r + 2) * (2 * r + 1).factorial :=
      Nat.factorial_succ (2 * r + 1)
    exact_mod_cast h1
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ)) *
        ((hp3601 r).coeff k * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2) *
          (2 * (1 - 1 / (2 : ℝ) ^ (2 * (k + 1))) * (riemannZeta (((2 * k + 2 : ℕ) : ℂ))).re)) =
      (1 / ((2 * r + 2).factorial : ℝ)) *
        ((2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + k) * (hp3601 r).coeff k) *
        ((2 : ℝ) / (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
          (bernoulli (2 * k + 2) : ℝ)) := by
    intro k _
    have hz := zeta_two_mul_re (k + 1) (Nat.succ_ne_zero k)
    have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hk2] at hz
    rw [hz]
    have hkf : ((2 * k + 2).factorial : ℝ) = (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
      have h1 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1).factorial :=
        Nat.factorial_succ (2 * k + 1)
      exact_mod_cast h1
    have hkf_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2k2_ne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h2r2_ne : (2 * (r : ℝ) + 2) ≠ 0 := by positivity
    have h2p : (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ']
    have h2p_ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    have hpip : Real.pi ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ hpi
    have hsign : -(-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ (r + k) := by
      rw [pow_add, pow_add, pow_add]
      ring
    rw [hkf, hfact_rel, mul_pow, h2p]
    have h2k2_eq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2_eq, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    field_simp [hvf, hkf_ne, h2k2_ne, h2r2_ne, h2p_ne, hpip]
    linear_combination
      2 * (hp3601 r).coeff k * (1 - 1 / (2 * 2 ^ (2 * k + 1))) *
        (bernoulli (2 * k + 2) : ℝ) * hsign
  rw [Finset.sum_congr rfl hterm]
  have hsub :
      ∑ k ∈ Finset.range (r + 1),
        (1 / ((2 * r + 2).factorial : ℝ)) *
          ((2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + k) * (hp3601 r).coeff k) *
          ((2 : ℝ) / (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
            (bernoulli (2 * k + 2) : ℝ)) =
      (1 / ((2 * r + 2).factorial : ℝ)) *
        ∑ k ∈ Finset.range (r + 1),
          ∑ n ∈ Finset.Icc (k + 1) (r + 1),
            (sp3601 r).coeff n *
              ((4 : ℝ) * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 2 * k - 1) /
                (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
                (bernoulli (2 * k + 2) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hp3601_coeff_eq_sum_sp3601 r k, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    have hsub_eq : 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 := by omega
    rw [hsub_eq]
    ring
  rw [hsub]
  have hswap :
      ∑ k ∈ Finset.range (r + 1),
        ∑ n ∈ Finset.Icc (k + 1) (r + 1),
          (sp3601 r).coeff n *
            ((4 : ℝ) * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 2 * k - 1) /
              (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
              (bernoulli (2 * k + 2) : ℝ)) =
      ∑ n ∈ Finset.Icc 1 (r + 1),
        ∑ k ∈ Finset.range n,
          (sp3601 r).coeff n *
            ((4 : ℝ) * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 2 * k - 1) /
              (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
              (bernoulli (2 * k + 2) : ℝ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, n⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
      omega
    · intro ⟨k1, n1⟩ _ ⟨k2, n2⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩
      cases h2
      rfl
    · intro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h
      refine ⟨⟨k, n⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro _ _
      rfl
  rw [hswap]
  have hinner : ∀ n ∈ Finset.Icc 1 (r + 1),
      ∑ k ∈ Finset.range n,
        (sp3601 r).coeff n *
          ((4 : ℝ) * ((2 * n).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 2 * k - 1) /
            (2 * (k : ℝ) + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k + 2)) *
            (bernoulli (2 * k + 2) : ℝ)) =
      (sp3601 r).coeff n * ((1 / 2 : ℝ) ^ 2) ^ n := by
    intro n hn
    rw [← Finset.mul_sum]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hq := congrArg (Rat.cast (K := ℝ)) (monomial_id2_rat n hn1)
    push_cast at hq
    rw [hq, ← pow_mul]
  rw [Finset.sum_congr rfl hinner]
  have heval :
      ∑ n ∈ Finset.Icc 1 (r + 1), (sp3601 r).coeff n * ((1 / 2 : ℝ) ^ 2) ^ n =
      (sp3601 r).eval ((1 / 2 : ℝ) ^ 2) := by
    have hsp_sum : sp3601 r =
        ∑ n ∈ Finset.range (r + 2), Polynomial.C ((sp3601 r).coeff n) * Polynomial.X ^ n :=
      Polynomial.as_sum_range_C_mul_X_pow' (sp3601 r) (Nat.lt_succ_of_le (sp3601_natDegree_le r))
    conv_rhs => rw [hsp_sum]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_range_succ', sp3601_coeff_zero, zero_mul, add_zero]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      omega
    · intro n1 hn1 n2 hn2 h
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have : n - 1 + 1 = n := by omega
      rw [this]
  rw [heval, gammaRatio_eq_two_mul_eval]
  ring

private lemma zeta_odd_coeff_eq (r j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r + 1) :
    -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ)) *
      ((hp3601 r).coeff (j - 1) * ((2 * (j - 1) + 1).factorial : ℝ) /
          (2 * Real.pi) ^ (2 * (j - 1) + 2) *
          (-(1 - 1 / (2 : ℝ) ^ (2 * j)) / 2) +
        ∑ m ∈ Finset.Icc 1 (r + 1 - j),
          (hp3601 r).coeff (j - 1 + m) * ((2 * (j - 1 + m) + 1).factorial : ℝ) /
            (2 * Real.pi) ^ (2 * (j - 1 + m) + 2) *
            ((1 - 1 / (2 : ℝ) ^ (2 * j)) * (riemannZeta (((2 * m : ℕ) : ℂ))).re)) =
    ∑ n ∈ Finset.Icc j (r + 1),
      (-1 : ℝ) ^ (j + 1) * (sp3601 r).coeff n * (1 - (2 : ℝ) ^ (2 * j)) *
        ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (2 * j + 2 * n) * Real.pi ^ (2 * j) * ((2 * r + 2).factorial : ℝ)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hvf : ((2 * r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfact_rel : ((2 * r + 2).factorial : ℝ) = (2 * (r : ℝ) + 2) * ((2 * r + 1).factorial : ℝ) := by
    have h1 : (2 * r + 2).factorial = (2 * r + 2) * (2 * r + 1).factorial :=
      Nat.factorial_succ (2 * r + 1)
    exact_mod_cast h1
  have hcomb :
      (hp3601 r).coeff (j - 1) * ((2 * (j - 1) + 1).factorial : ℝ) /
          (2 * Real.pi) ^ (2 * (j - 1) + 2) *
          (-(1 - 1 / (2 : ℝ) ^ (2 * j)) / 2) +
        ∑ m ∈ Finset.Icc 1 (r + 1 - j),
          (hp3601 r).coeff (j - 1 + m) * ((2 * (j - 1 + m) + 1).factorial : ℝ) /
            (2 * Real.pi) ^ (2 * (j - 1 + m) + 2) *
            ((1 - 1 / (2 : ℝ) ^ (2 * j)) * (riemannZeta (((2 * m : ℕ) : ℂ))).re) =
      ∑ m ∈ Finset.range (r + 1 - j + 1),
        (hp3601 r).coeff (j - 1 + m) * ((2 * j - 1 + 2 * m).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j)) *
          ((1 - 1 / (2 : ℝ) ^ (2 * j)) * (-1 : ℝ) ^ (m + 1) *
            (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) := by
    rw [Finset.sum_range_succ']
    have h0 :
        (hp3601 r).coeff (j - 1) * ((2 * (j - 1) + 1).factorial : ℝ) /
            (2 * Real.pi) ^ (2 * (j - 1) + 2) *
            (-(1 - 1 / (2 : ℝ) ^ (2 * j)) / 2) =
        (hp3601 r).coeff (j - 1 + 0) * ((2 * j - 1 + 2 * 0).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j)) *
          ((1 - 1 / (2 : ℝ) ^ (2 * j)) * (-1 : ℝ) ^ (0 + 1) *
            (bernoulli (2 * 0) : ℝ) / ((2 * 0).factorial : ℝ)) := by
      have he1 : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
      have he2 : 2 * (j - 1) + 2 = 2 * j := by omega
      rw [he1, he2, mul_pow, pow_succ]
      simp [bernoulli_zero]
      ring
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_range]
      omega
    · intro m1 hm1 m2 hm2 h
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm_ne : m ≠ 0 := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, zeta_two_mul_re m hm_ne]
      have he1 : 2 * (j - 1 + m) + 1 = 2 * j - 1 + 2 * m := by omega
      have he2 : 2 * (j - 1 + m) + 2 = 2 * j + 2 * m := by omega
      rw [he1, he2, mul_pow, pow_add, pow_add]
      have h2m : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
      rw [h2m, pow_succ]
      have h2m_ne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
      have h2j_ne : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
      have hpim_ne : Real.pi ^ (2 * m) ≠ 0 := pow_ne_zero _ hpi
      have hpij_ne : Real.pi ^ (2 * j) ≠ 0 := pow_ne_zero _ hpi
      have hmf_ne : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp [h2m_ne, h2j_ne, hpim_ne, hpij_ne, hmf_ne]
      rw [pow_succ]
      ring
  rw [hcomb, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (r + 1 - j + 1),
      -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ)) *
        ((hp3601 r).coeff (j - 1 + m) * ((2 * j - 1 + 2 * m).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j)) *
          ((1 - 1 / (2 : ℝ) ^ (2 * j)) * (-1 : ℝ) ^ (m + 1) *
            (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))) =
      ((-1 : ℝ) ^ (j + 1) * (1 - (2 : ℝ) ^ (2 * j)) /
        ((2 : ℝ) ^ (4 * j) * Real.pi ^ (2 * j) * ((2 * r + 2).factorial : ℝ))) *
        ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
          ((2 * j - 1 + 2 * m).factorial : ℝ) *
          ((2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + (j - 1 + m)) * (hp3601 r).coeff (j - 1 + m))) := by
    intro m _
    have h2r2_ne : (2 * (r : ℝ) + 2) ≠ 0 := by positivity
    have h2j_ne : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
    have h4j : (2 : ℝ) ^ (4 * j) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    have h2j1 : (2 : ℝ) ^ (2 * j + 1) = 2 * (2 : ℝ) ^ (2 * j) := by rw [pow_succ']
    have hpij_ne : Real.pi ^ (2 * j) ≠ 0 := pow_ne_zero _ hpi
    have hmf_ne : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hsign : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (m + 1) =
        (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (r + (j - 1 + m)) := by
      have heq : r + (j - 1 + m) + (j + 1) = (r + 1) + (m + 1) + 2 * (j - 1) := by omega
      calc
        (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (m + 1)
          = (-1 : ℝ) ^ ((r + 1) + (m + 1)) * ((-1 : ℝ) ^ 2) ^ (j - 1) := by
              rw [← pow_add]; norm_num
        _ = (-1 : ℝ) ^ ((r + 1) + (m + 1) + 2 * (j - 1)) := by
              rw [← pow_mul, ← pow_add]
        _ = (-1 : ℝ) ^ (r + (j - 1 + m) + (j + 1)) := by rw [← heq]
        _ = (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (r + (j - 1 + m)) := by
              rw [pow_add, mul_comm]
    rw [hfact_rel, h4j, h2j1]
    field_simp [hvf, h2r2_ne, h2j_ne, hpij_ne, hmf_ne]
    linear_combination
      -(hp3601 r).coeff (j - 1 + m) * ((2 : ℝ) ^ (2 * j) - 1) * (bernoulli (2 * m) : ℝ) * hsign
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsub :
      ∑ m ∈ Finset.range (r + 1 - j + 1),
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
          ((2 * j - 1 + 2 * m).factorial : ℝ) *
          ((2 * (r : ℝ) + 2) * (-1 : ℝ) ^ (r + (j - 1 + m)) * (hp3601 r).coeff (j - 1 + m)) =
      ∑ m ∈ Finset.range (r + 1 - j + 1),
        ∑ n ∈ Finset.Icc (j + m) (r + 1),
          (sp3601 r).coeff n *
            ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
              ((2 * j - 1 + 2 * m).factorial : ℝ) *
              (2 : ℝ) * ((2 * n).choose (2 * j - 1 + 2 * m) : ℝ) *
              (1 / 2 : ℝ) ^ (2 * n - (2 * j - 1 + 2 * m))) := by
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [hp3601_coeff_eq_sum_sp3601 r (j - 1 + m)]
    have hidx : j - 1 + m + 1 = j + m := by omega
    have h2k1 : 2 * (j - 1 + m) + 1 = 2 * j - 1 + 2 * m := by omega
    rw [hidx, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [h2k1]
    ring
  rw [hsub]
  have hswap :
      ∑ m ∈ Finset.range (r + 1 - j + 1),
        ∑ n ∈ Finset.Icc (j + m) (r + 1),
          (sp3601 r).coeff n *
            ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
              ((2 * j - 1 + 2 * m).factorial : ℝ) *
              (2 : ℝ) * ((2 * n).choose (2 * j - 1 + 2 * m) : ℝ) *
              (1 / 2 : ℝ) ^ (2 * n - (2 * j - 1 + 2 * m))) =
      ∑ n ∈ Finset.Icc j (r + 1),
        ∑ m ∈ Finset.range (n - j + 1),
          (sp3601 r).coeff n *
            ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
              ((2 * j - 1 + 2 * m).factorial : ℝ) *
              (2 : ℝ) * ((2 * n).choose (2 * j - 1 + 2 * m) : ℝ) *
              (1 / 2 : ℝ) ^ (2 * n - (2 * j - 1 + 2 * m))) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, n⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
      omega
    · intro ⟨m1, n1⟩ _ ⟨m2, n2⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩
      cases h2
      rfl
    · intro ⟨n, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h
      refine ⟨⟨m, n⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro _ _
      rfl
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [← Finset.mul_sum]
  have hjn : j ≤ n := (Finset.mem_Icc.mp hn).1
  have hq := congrArg (Rat.cast (K := ℝ)) (monomial_id1_rat n j hj1 hjn)
  push_cast at hq
  rw [hq]
  have hpow : (2 : ℝ) ^ (2 * j + 2 * n) = (2 : ℝ) ^ (4 * j) * (2 : ℝ) ^ (2 * n - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, one_div, inv_pow]
  have h4j_ne : (2 : ℝ) ^ (4 * j) ≠ 0 := by positivity
  have h2nj_ne : (2 : ℝ) ^ (2 * n - 2 * j) ≠ 0 := by positivity
  have hpij_ne : Real.pi ^ (2 * j) ≠ 0 := pow_ne_zero _ hpi
  have hsf_ne : ((2 * r + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [h4j_ne, h2nj_ne, hpij_ne, hsf_ne]
  push_cast
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro r
  dsimp only
  change
    -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ)) *
      (∑ k ∈ Finset.range (r + 1),
        (hp3601 r).coeff k * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2) *
          ((∑ m ∈ Finset.Icc 1 k,
              (1 - 1 / (2 : ℝ) ^ (2 * (k + 1 - m))) *
                (riemannZeta ((2 * m : ℕ) : ℂ)).re *
                (riemannZeta ((2 * (k - m) + 3 : ℕ) : ℂ)).re) -
            (1 - 1 / (2 : ℝ) ^ (2 * (k + 1))) / 2 *
              (riemannZeta ((2 * k + 3 : ℕ) : ℂ)).re +
            2 * (1 - 1 / (2 : ℝ) ^ (2 * (k + 1))) *
              (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re * Real.log 2)) =
    ((Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) /
      (2 * ((2 * r + 2).factorial : ℝ)) * Real.log 2 +
    ∑ j ∈ Finset.Icc 1 (r + 1),
      (∑ n ∈ Finset.Icc j (r + 1),
        (-1 : ℝ) ^ (j + 1) * (sp3601 r).coeff n * (1 - (2 : ℝ) ^ (2 * j)) *
          ((Finset.range (2 * j)).prod fun t => ((2 * (n - j) + 1 + t : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (2 * j + 2 * n) * Real.pi ^ (2 * j) * ((2 * r + 2).factorial : ℝ))) *
        (riemannZeta ((2 * j + 1 : ℕ) : ℂ)).re
  set vol : ℝ := -2 * ((-1 : ℝ) ^ (r + 1) / ((2 * r + 1).factorial : ℝ))
  set A : ℕ → ℝ := fun k =>
    (hp3601 r).coeff k * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 2)
  set zf : ℕ → ℝ := fun t => 1 - 1 / (2 : ℝ) ^ (2 * t)
  set z : ℕ → ℝ := fun n => (riemannZeta (n : ℂ)).re
  have hsplit :
      vol * ∑ k ∈ Finset.range (r + 1),
        A k * ((∑ m ∈ Finset.Icc 1 k, zf (k + 1 - m) * z (2 * m) * z (2 * (k - m) + 3)) -
          zf (k + 1) / 2 * z (2 * k + 3) +
          2 * zf (k + 1) * z (2 * k + 2) * Real.log 2) =
      (vol * ∑ k ∈ Finset.range (r + 1), A k * (2 * zf (k + 1) * z (2 * k + 2))) * Real.log 2 +
      vol * ((∑ k ∈ Finset.range (r + 1), A k * (-zf (k + 1) / 2) * z (2 * k + 3)) +
        ∑ k ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.Icc 1 k, A k * (zf (k + 1 - m) * z (2 * m)) * z (2 * (k - m) + 3)) := by
    have h1 : ∀ k ∈ Finset.range (r + 1),
        A k * ((∑ m ∈ Finset.Icc 1 k, zf (k + 1 - m) * z (2 * m) * z (2 * (k - m) + 3)) -
          zf (k + 1) / 2 * z (2 * k + 3) +
          2 * zf (k + 1) * z (2 * k + 2) * Real.log 2) =
        A k * (2 * zf (k + 1) * z (2 * k + 2)) * Real.log 2 +
        (A k * (-zf (k + 1) / 2) * z (2 * k + 3) +
          ∑ m ∈ Finset.Icc 1 k, A k * (zf (k + 1 - m) * z (2 * m)) * z (2 * (k - m) + 3)) := by
      intro k _
      rw [mul_add, mul_sub, Finset.mul_sum]
      have hcongr :
          ∑ m ∈ Finset.Icc 1 k, A k * (zf (k + 1 - m) * z (2 * m) * z (2 * (k - m) + 3)) =
          ∑ m ∈ Finset.Icc 1 k, A k * (zf (k + 1 - m) * z (2 * m)) * z (2 * (k - m) + 3) := by
        refine Finset.sum_congr rfl ?_
        intro m _
        ring
      rw [hcongr]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    ring
  rw [hsplit]
  have hlog :
      vol * ∑ k ∈ Finset.range (r + 1), A k * (2 * zf (k + 1) * z (2 * k + 2)) =
      ((Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)) /
        (2 * ((2 * r + 2).factorial : ℝ)) := log2_coeff_eq r
  rw [hlog]
  congr 1
  have hterm1 :
      ∑ k ∈ Finset.range (r + 1), A k * (-zf (k + 1) / 2) * z (2 * k + 3) =
      ∑ j ∈ Finset.Icc 1 (r + 1), A (j - 1) * (-zf j / 2) * z (2 * j + 1) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ h; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have h1 : k + 1 - 1 = k := by omega
      have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [h1, h2]
  have hterm2 :
      ∑ k ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.Icc 1 k, A k * (zf (k + 1 - m) * z (2 * m)) * z (2 * (k - m) + 3) =
      ∑ j ∈ Finset.Icc 1 (r + 1),
        (∑ m ∈ Finset.Icc 1 (r + 1 - j), A (j - 1 + m) * (zf j * z (2 * m))) * z (2 * j + 1) := by
    have hpull :
        ∑ j ∈ Finset.Icc 1 (r + 1),
          (∑ m ∈ Finset.Icc 1 (r + 1 - j), A (j - 1 + m) * (zf j * z (2 * m))) * z (2 * j + 1) =
        ∑ j ∈ Finset.Icc 1 (r + 1),
          ∑ m ∈ Finset.Icc 1 (r + 1 - j), A (j - 1 + m) * (zf j * z (2 * m)) * z (2 * j + 1) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_mul]
    rw [hpull, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 + 1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
      omega
    · intro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h1 h2
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨hj, hm⟩
      have hm' : m1 = m2 := eq_of_heq hm
      subst hm'
      have hk' : k1 = k2 := by omega
      subst hk'
      rfl
    · intro ⟨j, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      refine ⟨⟨j - 1 + m, m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        omega
      · refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro ⟨k, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h
      have h1 : k + 1 - m - 1 + m = k := by omega
      have h2 : 2 * (k + 1 - m) + 1 = 2 * (k - m) + 3 := by omega
      rw [h1, h2]
  rw [hterm1, hterm2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have hfac :
      vol * (A (j - 1) * (-zf j / 2) * z (2 * j + 1) +
        (∑ m ∈ Finset.Icc 1 (r + 1 - j), A (j - 1 + m) * (zf j * z (2 * m))) * z (2 * j + 1)) =
      (vol * (A (j - 1) * (-zf j / 2) +
        ∑ m ∈ Finset.Icc 1 (r + 1 - j), A (j - 1 + m) * (zf j * z (2 * m)))) * z (2 * j + 1) := by
    ring
  rw [hfac, zeta_odd_coeff_eq r j hj.1 hj.2]
