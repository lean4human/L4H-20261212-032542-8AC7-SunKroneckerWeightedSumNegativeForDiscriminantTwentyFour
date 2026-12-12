import Reduction

open ArithmeticFunction Finset SunDiscriminant24

def SunDiscriminant24.weightSum (n : ℕ) : ℤ := ∑ i ∈ Ioc 0 n, weight i

def SunDiscriminant24.characterPrefix (n : ℕ) : ℤ :=
  match n % 24 with
  | 1 | 2 | 3 | 4 | 7 | 8 | 9 | 10 => 1
  | 5 | 6 => 2
  | 13 | 14 | 15 | 16 | 19 | 20 | 21 | 22 => -1
  | 17 | 18 => -2
  | _ => 0

theorem SunDiscriminant24.characterPrefix_succ (n : ℕ) :
    characterPrefix (n+1) = characterPrefix n + character (n+1) := by
  have h : ∀ r : Fin 24,
      characterPrefix (r.val+1) = characterPrefix r.val + character (r.val+1) := by
    decide
  have hc (k : ℕ) : characterPrefix (k%24) = characterPrefix k := by
    simp [characterPrefix]
  have hm (k : ℕ) : character (k%24) = character k := by
    simp [character]
  have e : (n+1)%24 = (n%24+1)%24 := by
    rw [Nat.add_mod n 1 24]
  rw [← hc (n+1), ← hm (n+1), e, hc, hm, ← hc n]
  exact h ⟨n % 24, Nat.mod_lt _ (by decide)⟩

theorem SunDiscriminant24.characterPrefix_eq (n : ℕ) :
    characterPrefix n = ∑ i ∈ Ioc 0 n, character i := by
  induction n with
  | zero => simp [characterPrefix]
  | succ n ih =>
      rw [characterPrefix_succ, ih, sum_Ioc_succ_top (Nat.zero_le _)]

theorem SunDiscriminant24.characterInterval (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Ioc a b, character i) = characterPrefix b - characterPrefix a := by
  rw [characterPrefix_eq, characterPrefix_eq, ← sum_Ioc_consecutive character (Nat.zero_le a) h]
  ring

theorem SunDiscriminant24.div_fiber (N a q : ℕ) (hq : 0 < q) :
    (Ioc a N).filter (fun k => N / k = q) = Ioc (max a (N / (q+1))) (N / q) := by
  ext k
  simp only [mem_filter, mem_Ioc, max_lt_iff]
  constructor
  · intro ⟨⟨ha, _⟩, h⟩
    have hk : 0 < k := Nat.zero_le a |>.trans_lt ha
    have hlo : q*k ≤ N := (Nat.le_div_iff_mul_le hk).mp (by rw [h])
    have hhi : N < (q+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by rw [h]; omega)
    exact ⟨⟨ha, (Nat.div_lt_iff_lt_mul (by omega : 0 < q+1)).mpr (by rwa [mul_comm])⟩,
      (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])⟩
  · intro ⟨⟨ha, hhi⟩, hlo⟩
    have hk : 0 < k := Nat.zero_le a |>.trans_lt ha
    refine ⟨⟨ha, hlo.trans (Nat.div_le_self _ _)⟩, ?_⟩
    have hlow : q ≤ N/k := (Nat.le_div_iff_mul_le hk).mpr
      (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hlo)
    have hhigh : N/k < q+1 := (Nat.div_lt_iff_lt_mul hk).mpr
      (by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0 < q+1)).mp hhi)
    omega

theorem SunDiscriminant24.grouped (N a : ℕ) :
    (∑ i ∈ Ioc a N, character i * weightSum (N/i)) =
      ∑ q ∈ Ioc 0 (N/(a+1)),
        (characterPrefix (N/q) - characterPrefix (max a (N/(q+1)))) * weightSum q := by
  have maps (i : ℕ) (hi : i ∈ Ioc a N) : N/i ∈ Ioc 0 (N/(a+1)) := by
    have h := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨Nat.div_pos h.2 (by omega), Nat.div_le_div_left (by omega) (by omega)⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro q hq
  have fibers := div_fiber N a q (mem_Ioc.mp hq).1
  calc
    _ = ∑ i ∈ (Ioc a N).filter (fun k => N/k = q), character i * weightSum q := by
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [fibers, ← sum_mul, characterInterval]
      apply max_le
      · exact (Nat.le_div_iff_mul_le (mem_Ioc.mp hq).1).mpr
          (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ a))
            (by simpa [mul_comm] using
              (Nat.le_div_iff_mul_le (by omega : 0 < a+1)).mp (mem_Ioc.mp hq).2))
      · exact Nat.div_le_div_left (Nat.le_succ _) (mem_Ioc.mp hq).1

theorem SunDiscriminant24.character_square (n : ℕ) :
    character (n^2) = if n % 6 = 1 ∨ n % 6 = 5 then 1 else 0 := by
  rw [pow_two, character_mul]
  have h : ∀ r : Fin 24, character r.val * character r.val =
      if r.val % 6 = 1 ∨ r.val % 6 = 5 then 1 else 0 := by
    decide
  have hmod : character (n % 24) = character n := by simp [character]
  have hres : n % 24 % 6 = n % 6 := by omega
  simpa only [hmod, hres] using h ⟨n % 24, Nat.mod_lt _ (by decide)⟩

theorem SunDiscriminant24.sum_square (n : ℕ) :
    (∑ k ∈ Ioc 0 n, character (k^2)) =
      (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) + (n / 6 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, character_square]
    have hr : (n + 1) % 6 = 0 ∨ (n + 1) % 6 = 1 ∨ (n + 1) % 6 = 2 ∨
        (n + 1) % 6 = 3 ∨ (n + 1) % 6 = 4 ∨ (n + 1) % 6 = 5 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr <;>
      norm_num [hr] <;> omega

theorem SunDiscriminant24.weightSum_recurrence (n : ℕ) (hn : 0 < n) :
    weightSum n = (n.sqrt : ℤ) - (n.sqrt / 2 : ℕ) - (n.sqrt / 3 : ℕ) + (n.sqrt / 6 : ℕ) -
      (∑ k ∈ Ioc 1 n.sqrt, character k * weightSum (n/k)) -
      (∑ q ∈ Ioc 0 (n/(n.sqrt+1)),
        (characterPrefix (n/q) - characterPrefix (max n.sqrt (n/(q+1)))) * weightSum q) := by
  have hn' : 1 ≤ n := hn
  have hsq : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hbase (k : ℕ) : twist k = character k := rfl
  have hid : (∑ i ∈ Ioc 0 n, character i * weightSum (n/i)) =
      (n.sqrt : ℤ) - (n.sqrt / 2 : ℕ) - (n.sqrt / 3 : ℕ) + (n.sqrt / 6 : ℕ) := by
    have h := sum_convolution n
    rw [sum_square] at h
    exact h
  rw [← sum_Ioc_consecutive _ (Nat.zero_le 1) hn', Nat.Ioc_succ_singleton, sum_singleton,
    show character 1 = 1 by decide, Nat.div_one, one_mul,
    ← sum_Ioc_consecutive _ hsq (Nat.sqrt_le_self n), grouped n n.sqrt] at hid
  omega
