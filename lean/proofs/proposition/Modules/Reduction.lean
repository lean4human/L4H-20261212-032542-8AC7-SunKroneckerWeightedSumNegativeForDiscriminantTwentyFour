import Target
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open ArithmeticFunction Finset

def SunDiscriminant24.character (n : ℕ) : ℤ :=
  let r := n % 24
  if r = 1 ∨ r = 5 ∨ r = 19 ∨ r = 23 then 1
  else if r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 then -1
  else 0

theorem SunDiscriminant24.character_mul (m n : ℕ) :
    character (m * n) = character m * character n := by
  have small : ∀ m n : Fin 24, character (m.val * n.val) = character m.val * character n.val := by
    decide
  have hm (k : ℕ) : character (k % 24) = character k := by
    simp [character]
  have hmn : character (m*n) = character ((m%24)*(n%24)) := by
    conv_lhs => rw [← hm (m*n)]
    conv_rhs => rw [← hm ((m%24)*(n%24))]
    rw [Nat.mul_mod]
  rw [hmn, ← hm m, ← hm n]
  simpa only [Nat.mod_mod] using
    small ⟨m % 24, Nat.mod_lt _ (by decide)⟩ ⟨n % 24, Nat.mod_lt _ (by decide)⟩

def SunDiscriminant24.weight : ArithmeticFunction ℤ where
  toFun n := liouville n * character n
  map_zero' := by simp

theorem SunDiscriminant24.weight_mul (m n : ℕ) :
    weight (m * n) = weight m * weight n := by
  change liouville (m * n) * character (m * n) =
    (liouville m * character m) * (liouville n * character n)
  rw [liouville_apply_mul, character_mul]
  ring

def SunDiscriminant24.twist : ArithmeticFunction ℤ where
  toFun := character
  map_zero' := by decide

theorem SunDiscriminant24.weight_prime_power (p e : ℕ) (hp : p.Prime) :
    weight (p ^ e) = (-1 : ℤ)^e * character (p^e) := by
  change liouville (p ^ e) * character (p ^ e) = _
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

theorem SunDiscriminant24.weighted_sum_eq (N : ℕ) :
    (∑ n ∈ Icc 1 N, (-1 : ℤ)^(n + cardFactors n) * character n) =
      -∑ n ∈ Ioc 0 N, weight n := by
  -- The even positive terms have weight zero because the discriminant is even.
  have h2 : weight 2 = 0 := by
    change liouville 2 * character 2 = 0
    rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two]
    decide
  have intervals : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have weighted (n : ℕ) (hn : 0 < n) :
      (-1 : ℤ)^(n + cardFactors n) * character n =
        if Even n then 2 * weight n - weight n else -weight n := by
    change _ = ite (Even n) (2 * (liouville n * character n) -
      (liouville n * character n)) (-(liouville n * character n))
    rw [liouville_apply hn.ne', pow_add]
    rcases Nat.even_or_odd n with even | odd
    · simp only [even, even.neg_one_pow, one_mul, ite_true]
      ring
    · simp only [Nat.not_even_iff_odd.mpr odd, odd.neg_one_pow, neg_mul, one_mul, ite_false]
  rw [intervals]
  calc
    _ = ∑ n ∈ Ioc 0 N, ((if Even n then 2 * weight n else 0) - weight n) := by
      apply sum_congr rfl
      intro n hn
      rw [weighted n (mem_Ioc.mp hn).1]
      split <;> simp_all
    _ = -∑ n ∈ Ioc 0 N, weight n := by
      rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, ← mul_sum]
      have heven : (∑ n ∈ (Ioc 0 N).filter Even, weight n) = 0 := by
        apply sum_eq_zero
        intro n hn
        obtain ⟨k, hk⟩ := (mem_filter.mp hn).2
        rw [show n = 2 * k by omega, weight_mul, h2, zero_mul]
      rw [heven, mul_zero, zero_sub]

def SunDiscriminant24.squareIndicator : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ IsSquare n then 1 else 0
  map_zero' := by simp

theorem SunDiscriminant24.square_mul_iff (a b : ℕ) (h : a.Coprime b) :
    IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  simp only [Nat.isSquare_iff_even_factorization]
  constructor
  · intro hab
    constructor
    · intro p hp
      have e := hab p hp
      rw [Nat.factorization_mul_apply_of_coprime h] at e
      by_cases hz : b.factorization p = 0
      · simpa [hz] using e
      · have hd : p ∣ b := by_contra fun h => hz (Nat.factorization_eq_zero_of_not_dvd h)
        have ha : ¬p ∣ a := by
          intro hd'
          exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd' hd)
        simp [Nat.factorization_eq_zero_of_not_dvd ha]
    · intro p hp
      have e := hab p hp
      rw [Nat.factorization_mul_apply_of_coprime h] at e
      by_cases hz : a.factorization p = 0
      · simpa [hz] using e
      · have hd : p ∣ a := by_contra fun h => hz (Nat.factorization_eq_zero_of_not_dvd h)
        have hb : ¬p ∣ b := by
          intro hd'
          exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd hd')
        simp [Nat.factorization_eq_zero_of_not_dvd hb]
  · rintro ⟨ha, hb⟩ p hp
    rw [Nat.factorization_mul_apply_of_coprime h]
    exact (ha p hp).add (hb p hp)

theorem SunDiscriminant24.liouville_convolution :
    liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = squareIndicator := by
  have hm : squareIndicator.IsMultiplicative := by
    constructor
    · change (if (1 : ℕ) ≠ 0 ∧ IsSquare (1 : ℕ) then (1 : ℤ) else 0) = 1
      simp
    · intro a b h
      change (if a*b ≠ 0 ∧ IsSquare (a*b) then (1 : ℤ) else 0) =
        (if a ≠ 0 ∧ IsSquare a then 1 else 0) * (if b ≠ 0 ∧ IsSquare b then 1 else 0)
      have hprod :
          (a*b ≠ 0 ∧ IsSquare (a*b)) ↔ (a ≠ 0 ∧ IsSquare a) ∧ (b ≠ 0 ∧ IsSquare b) := by
        simp only [square_mul_iff a b h, mul_ne_zero_iff]
        tauto
      simp only [hprod]
      split <;> split <;> split <;> simp_all
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) _ hm).mpr ?_
  intro p e hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  have sq : IsSquare (p ^ e) ↔ Even e := by
    rw [Nat.isSquare_iff_even_factorization, hp.factorization_pow]
    constructor
    · intro h
      simpa using h p hp
    · intro h q _
      by_cases hq : q = p <;> simp_all
  change (∑ i ∈ range (e+1), (-1 : ℤ)^i) =
    if p^e ≠ 0 ∧ IsSquare (p^e) then 1 else 0
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
  rcases Nat.even_or_odd e with he | ho
  · simp [hp.ne_zero, sq, he, Nat.even_add_one]
  · simp [hp.ne_zero, sq, ho, Nat.not_even_iff_odd.mpr ho]

theorem SunDiscriminant24.twisted_convolution (n : ℕ) :
    (twist * weight) n = if IsSquare n then character n else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [character]
  rw [mul_comm, mul_apply]
  have sum_eq := congrArg (fun f : ArithmeticFunction ℤ => f n) liouville_convolution
  change (liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
    (if n ≠ 0 ∧ IsSquare n then 1 else 0) at sum_eq
  have weighted : (∑ x ∈ n.divisorsAntidiagonal, weight x.1 * twist x.2) =
      character n * (liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
    rw [mul_apply, mul_sum]
    apply sum_congr rfl
    intro x hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx2 : x.2 ≠ 0 := by
      intro h
      exact hn (by simpa [h] using hprod.symm)
    change (liouville x.1 * character x.1) * character x.2 =
      character n * (liouville x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2))
    rw [natCoe_apply, zeta_apply, ite_eq_right hx2, Nat.cast_one, mul_one, ← hprod, character_mul]
    ring
  rw [weighted, sum_eq]
  by_cases h : IsSquare n <;> simp [hn, h]

theorem SunDiscriminant24.sum_convolution (N : ℕ) :
    (∑ n ∈ Ioc 0 N, twist n * ∑ m ∈ Ioc 0 (N / n), weight m) =
      ∑ k ∈ Ioc 0 N.sqrt, character (k^2) := by
  classical
  rw [← sum_Ioc_mul_eq_sum_sum]
  simp_rw [twisted_convolution]
  rw [sum_ite, sum_const_zero, add_zero]
  symm
  refine sum_bij (fun k _ => k^2) ?_ ?_ ?_ ?_
  · intro k hk
    have h := mem_Ioc.mp hk
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos h.1 _, Nat.le_sqrt'.mp h.2⟩, ?_⟩
    exact ⟨k, by rw [pow_two]⟩
  · intro a _ b _ h
    nlinarith
  · intro n hn
    obtain ⟨hn, k, hk⟩ := mem_filter.mp hn
    have h := mem_Ioc.mp hn
    refine ⟨k, mem_Ioc.mpr ⟨?_, Nat.le_sqrt'.mpr (by simpa [pow_two, ← hk] using h.2)⟩,
      by simpa [pow_two] using hk.symm⟩
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
    omega
  · simp
