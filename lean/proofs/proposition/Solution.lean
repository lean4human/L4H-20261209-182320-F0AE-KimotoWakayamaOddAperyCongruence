import Target

open KimotoWakayamaOdd

theorem OddWeight.baseStep (k : ℕ) :
    normalizedOdd 0 (k + 1) =
      2 * ((k : ℚ) + 1) / (2 * ((k : ℚ) + 1) + 1) * normalizedOdd 0 k := by
  rw [← Nat.cast_add_one]
  rfl

theorem OddWeight.step (k : ℕ) :
    normalizedOdd 1 (k + 2) =
      ((8 * (((k + 2 : ℕ) : ℚ)) ^ 2 - 8 * ((k + 2 : ℕ) : ℚ) + 3) *
        normalizedOdd 1 (k + 1) - 4 * ((k + 1 : ℕ) : ℚ) ^ 2 * normalizedOdd 1 k +
        4 * normalizedOdd 0 (k + 1)) / (4 * ((k + 2 : ℕ) : ℚ) ^ 2) := by
  rfl

theorem OddWeight.values :
    normalizedOdd 1 4 = 704707 / 430080 ∧
    normalizedOdd 1 12 = 723464275788899734058353751 / 392672720782121594624409600 := by
  have u0 : normalizedOdd 0 0 = 1 := rfl
  have v0 : normalizedOdd 1 0 = 0 := rfl
  have v1 : normalizedOdd 1 1 = 1 := rfl
  have u1 : normalizedOdd 0 1 = 2 / 3 := by
    rw [OddWeight.baseStep 0, u0]
    norm_num
  have v2 : normalizedOdd 1 2 = 65 / 48 := by
    rw [OddWeight.step 0, v1, v0, u1]
    norm_num
  have u2 : normalizedOdd 0 2 = 8 / 15 := by
    rw [OddWeight.baseStep 1, u1]
    norm_num
  have v3 : normalizedOdd 1 3 = 13247 / 8640 := by
    rw [OddWeight.step 1, v2, v1, u2]
    norm_num
  have u3 : normalizedOdd 0 3 = 16 / 35 := by
    rw [OddWeight.baseStep 2, u2]
    norm_num
  have v4 : normalizedOdd 1 4 = 704707 / 430080 := by
    rw [OddWeight.step 2, v3, v2, u3]
    norm_num
  have u4 : normalizedOdd 0 4 = 128 / 315 := by
    rw [OddWeight.baseStep 3, u3]
    norm_num
  have v5 : normalizedOdd 1 5 = 660278641 / 387072000 := by
    rw [OddWeight.step 3, v4, v3, u4]
    norm_num
  have u5 : normalizedOdd 0 5 = 256 / 693 := by
    rw [OddWeight.baseStep 4, u4]
    norm_num
  have v6 : normalizedOdd 1 6 = 357852111131 / 204374016000 := by
    rw [OddWeight.step 4, v5, v4, u5]
    norm_num
  have u6 : normalizedOdd 0 6 = 1024 / 3003 := by
    rw [OddWeight.baseStep 5, u5]
    norm_num
  have v7 : normalizedOdd 1 7 = 309349386395887 / 173581664256000 := by
    rw [OddWeight.step 5, v6, v5, u6]
    norm_num
  have u7 : normalizedOdd 0 7 = 2048 / 6435 := by
    rw [OddWeight.baseStep 6, u6]
    norm_num
  have v8 : normalizedOdd 1 8 = 240498440880062263 / 133310718148608000 := by
    rw [OddWeight.step 6, v7, v6, u7]
    norm_num
  have u8 : normalizedOdd 0 8 = 32768 / 109395 := by
    rw [OddWeight.baseStep 7, u7]
    norm_num
  have v9 : normalizedOdd 1 9 = 148443546307725010253 / 81586159506948096000 := by
    rw [OddWeight.step 7, v8, v7, u8]
    norm_num
  have u9 : normalizedOdd 0 9 = 65536 / 230945 := by
    rw [OddWeight.baseStep 8, u8]
    norm_num
  have v10 : normalizedOdd 1 10 = 61760947097005048531 / 33744479578383974400 := by
    rw [OddWeight.step 8, v9, v8, u9]
    norm_num
  have u10 : normalizedOdd 0 10 = 262144 / 969969 := by
    rw [OddWeight.baseStep 9, u9]
    norm_num
  have v11 : normalizedOdd 1 11 = 13658972396318235617977 / 7432979049668306534400 := by
    rw [OddWeight.step 9, v10, v9, u10]
    norm_num
  have u11 : normalizedOdd 0 11 = 524288 / 2028117 := by
    rw [OddWeight.baseStep 10, u10]
    norm_num
  have v12 : normalizedOdd 1 12 = 723464275788899734058353751 / 392672720782121594624409600 := by
    rw [OddWeight.step 10, v11, v10, u11]
    norm_num
  exact ⟨v4, v12⟩

theorem wishpool_solution : ¬ wishpool_target_prop := by
  intro claim
  have h := (claim 3 (by decide) (by decide) 4 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  obtain ⟨a, b, hb, eq⟩ := h
  norm_num [OddWeight.values.1, OddWeight.values.2] at eq
  rw [div_mul_eq_mul_div, div_eq_iff (by norm_num)] at eq
  have hz : (699634151587699736591647831 : ℤ) * b =
      3 * a * 723464275788899734058353751 := by exact_mod_cast eq
  apply hb
  change (3 : ℤ) ∣ b
  refine ⟨a * 723464275788899734058353751 - 233211383862566578863882610 * b, ?_⟩
  rw [mul_sub, ← mul_assoc, ← hz, ← mul_assoc, ← sub_mul]
  norm_num
