import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

def KimotoWakayamaOdd.normalizedOdd (s j : ℕ) : ℚ :=
  (Nat.rec (motive := fun _ => (ℕ → ℚ) × (ℕ → ℚ))
    (fun _ => 0, fun t => if t = 0 then 1 else 0)
    (fun k rows =>
      let index : ℚ := ((k + 1 : ℕ) : ℚ)
      (rows.2, fun t =>
        if t = 0 then
          2 * index / (2 * index + 1) * rows.2 0
        else if k = 0 then
          if t = 1 then 1 else 0
        else
          ((8 * index ^ 2 - 8 * index + 3) * rows.2 t -
            4 * (k : ℚ) ^ 2 * rows.1 t + 4 * rows.2 (t - 1)) /
            (4 * index ^ 2))) j).2 s

def KimotoWakayamaOdd.RatCongr (p n : ℕ) (x y : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ (x - y) * (b : ℚ) = (p : ℚ) ^ n * (a : ℚ)

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ m n s : ℕ,
    0 < m → 0 < n → 0 < s → s ≤ m * p → s ≤ m * p ^ (n - 1) →
    let weight := 2 * s + 1
    let denominator := (p : ℚ) ^ weight * KimotoWakayamaOdd.normalizedOdd s (m * p)
    let leftRatio :=
      (p : ℚ) ^ (weight * n) * KimotoWakayamaOdd.normalizedOdd s (m * p ^ n) / denominator
    let rightRatio :=
      (p : ℚ) ^ (weight * (n - 1)) *
        KimotoWakayamaOdd.normalizedOdd s (m * p ^ (n - 1)) / denominator
    denominator ≠ 0 ∧
      KimotoWakayamaOdd.RatCongr p n leftRatio rightRatio ∧
      ¬ KimotoWakayamaOdd.RatCongr p n rightRatio 0
