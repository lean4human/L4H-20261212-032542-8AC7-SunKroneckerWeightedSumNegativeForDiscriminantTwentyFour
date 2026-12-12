import Table

open ArithmeticFunction Finset SunDiscriminant24

def SunDiscriminant24.sumFrom (f : ℕ → ℤ) (a len : ℕ) : ℤ :=
  (List.range' a len).foldl (fun total i => total + f i) 0

theorem SunDiscriminant24.sumFrom_eq (f : ℕ → ℤ) (a b : ℕ) :
    sumFrom f (a+1) (b-a) = ∑ i ∈ Ioc a b, f i := by
  rw [Nat.Ioc_eq_range']
  change ((List.range' (a+1) (b-a)).foldl (fun total i => total + f i) 0) =
    ((List.range' (a+1) (b-a)).map f).sum
  have aux (xs : List ℕ) (z : ℤ) :
      xs.foldl (fun acc k => acc + f k) z = z + (xs.map f).sum := by
    induction xs generalizing z with
    | nil => simp
    | cons x xs ih => simp [ih, add_assoc]
  simpa only [zero_add] using aux (List.range' (a+1) (b-a)) 0

def SunDiscriminant24.scaleAt (c : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  if c = 0 then 0 else c * v i

theorem SunDiscriminant24.scaleAt_eq (c : ℤ) (v : ℕ → ℤ) (i : ℕ) :
    scaleAt c v i = c * v i := by
  by_cases h : c = 0 <;> simp [scaleAt, h]

def SunDiscriminant24.certificateStep (v : ℕ → ℤ) (n : ℕ) : ℤ :=
  let a := n.sqrt
  (a : ℤ) - (a / 2 : ℕ) - (a / 3 : ℕ) + (a / 6 : ℕ) -
    sumFrom (fun k => scaleAt (character k) v (n/k)) 2 (a-1) -
    sumFrom (fun q => scaleAt (characterPrefix (n/q) -
      characterPrefix (max a (n/(q+1)))) v q)
      1 (n/(a+1))

theorem SunDiscriminant24.weightSum_step (n : ℕ) (hn : 0 < n) :
    weightSum n = certificateStep weightSum n := by
  have h₁ := sumFrom_eq (fun k => character k * weightSum (n/k)) 1 n.sqrt
  have h₂ := sumFrom_eq (fun q => (characterPrefix (n/q) -
      characterPrefix (max n.sqrt (n/(q+1)))) * weightSum q) 0 (n/(n.sqrt+1))
  simp only [Nat.sub_zero] at h₂
  simp only [certificateStep, scaleAt_eq]
  rw [h₁, h₂]
  exact weightSum_recurrence n hn
