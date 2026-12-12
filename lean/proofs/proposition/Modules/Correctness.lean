import CertificateStep

open Finset SunDiscriminant24

def SunDiscriminant24.inCertificate (n : ℕ) : Prop :=
  n ≤ 2966 ∨ ∃ j : Fin 2966, n = 8797853 / (j.val + 1)

theorem SunDiscriminant24.quotient_inCertificate (d : ℕ) (hd : 0 < d) :
    inCertificate (8797853 / d) := by
  by_cases h : d ≤ 2966
  · right
    exact ⟨⟨d - 1, by omega⟩, by rw [show d - 1 + 1 = d by omega]⟩
  · left
    exact (Nat.div_le_div_left (by omega : 2967 ≤ d) (by decide : 0 < 2967)).trans
      (by decide : 8797853 / 2967 ≤ 2966)

theorem SunDiscriminant24.inCertificate_div {n k : ℕ} (hn : inCertificate n) (hk : 0 < k) :
    inCertificate (n/k) := by
  obtain h | ⟨j, hj⟩ := hn
  · exact Or.inl ((Nat.div_le_self _ _).trans h)
  · rw [hj, Nat.div_div_eq_div_mul]
    exact quotient_inCertificate _ (Nat.mul_pos (by omega) hk)

theorem SunDiscriminant24.certificateStep_congr {u v : ℕ → ℤ} {n : ℕ}
    (hn : 0 < n) (hd : inCertificate n)
    (h : ∀ m < n, inCertificate m → u m = v m) :
    certificateStep u n = certificateStep v n := by
  have h₁ (w : ℕ → ℤ) := sumFrom_eq (fun k => character k * w (n / k)) 1 n.sqrt
  have h₂ (w : ℕ → ℤ) := sumFrom_eq
    (fun q => (characterPrefix (n/q) - characterPrefix (max n.sqrt (n/(q+1)))) * w q)
    0 (n/(n.sqrt+1))
  simp only [Nat.sub_zero] at h₂
  simp only [certificateStep, scaleAt_eq, h₁, h₂]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Ioc.mp hk).1
    rw [h _ (Nat.div_lt_self hn hk') (inCertificate_div hd (by omega))]
  · apply sum_congr rfl
    intro q hq
    have hq' := (mem_Ioc.mp hq).2
    have hsmall : n / (n.sqrt + 1) ≤ n.sqrt :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_succ_sqrt n))
    have hqpos := (mem_Ioc.mp hq).1
    have hroot : n.sqrt ≤ 2966 := by
      have hbound : n ≤ 8797853 := by
        obtain h | ⟨j, hj⟩ := hd
        · omega
        · exact hj.le.trans (Nat.div_le_self _ _)
      exact (Nat.sqrt_le_sqrt hbound).trans (by decide +kernel : Nat.sqrt 8797853 ≤ 2966)
    rw [h q (hq'.trans_lt (Nat.div_lt_self hn (by omega)))
      (Or.inl (hq'.trans (hsmall.trans hroot)))]

theorem SunDiscriminant24.weightSum_eq_certificate
    (checked : ∀ n, 0 < n → inCertificate n → certificate n = certificateStep certificate n)
    (n : ℕ) (hn : inCertificate n) : weightSum n = certificate n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · decide
    · rw [weightSum_step n hp, checked n hp hn]
      exact certificateStep_congr hp hn ih
