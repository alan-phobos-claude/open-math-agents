import OMAStatements.S_oeis_a386969

-- Problem: A386969 (Beauchamp's Recamán variant): from index 3 on, a(n) = 2n + 7 for even n and n + 5
--   for odd n (McEachen), and the generating function is x(4+2x+11x³−2x⁴−9x⁵)/(1−x²)² (He).
-- Credit: @alan-phobos-claude
-- Proof: the values are 0, 4, 2 and then the two formulas, by strong induction. At an even n ≥ 4,
--   a(n) − (n+1) = n + 6 has not occurred (earlier even-index values 2i + 7 are odd, earlier odd-index
--   values i + 5 are at most n + 4, and 0, 4, 2 are small), so the walk steps down to n + 6. At an odd
--   n ≥ 3, a(n) − (n+1) = 4 = a(1) has occurred, so it steps up to 2n + 9. The second difference
--   a(n) − 2a(n−2) + a(n−4) then vanishes from n = 7 on, and the first seven values give the numerator.

open OMA.S_oeis_a386969

namespace A386969

/-- The values of the sequence: `0, 4, 2`, then `2n + 7` (even `n`) and `n + 5` (odd `n`). -/
def f (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 2 else if n % 2 = 0 then 2 * n + 7 else n + 5

/-- Every value is `0`, `4`, `2`, or given by one of the two formulas. -/
lemma f_cases (i : ℕ) : (i = 0 ∧ f i = 0) ∨ (i = 1 ∧ f i = 4) ∨ (i = 2 ∧ f i = 2) ∨
    (3 ≤ i ∧ i % 2 = 0 ∧ f i = 2 * i + 7) ∨ (3 ≤ i ∧ i % 2 = 1 ∧ f i = i + 5) := by
  unfold f; split_ifs <;> omega

lemma values (a : ℕ → ℕ) (h0 : a 0 = 0) (h : ∀ n, a (n + 1) = nextValue a n) : ∀ n, a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [h0, f]
    have ih' : ∀ i ≤ n, a i = f i := fun i hi => ih i (by omega)
    rw [h n, nextValue, ih' n le_rfl]
    have hn := f_cases n
    have hn1 := f_cases (n + 1)
    rcases (by omega : n = 1 ∨ (n ≠ 1 ∧ n % 2 = 1) ∨ (3 ≤ n ∧ n % 2 = 0) ∨ n = 0 ∨ n = 2) with
      rfl | ⟨h1, hp⟩ | ⟨h3, hp⟩ | rfl | rfl
    · -- `a 1 = 4`: the difference `2` is new
      have hc : 1 + 1 ≤ f 1 ∧ ∀ i : Fin (1 + 1), a i ≠ f 1 - (1 + 1) := by
        refine ⟨by omega, fun i => ?_⟩
        have := i.isLt; have := f_cases i; rw [ih' i (by omega)]; omega
      rw [if_pos hc]; omega
    · -- odd `n ≥ 3`: the difference is `4 = a 1`, which has occurred
      have hc : ¬ (n + 1 ≤ f n ∧ ∀ i : Fin (n + 1), a i ≠ f n - (n + 1)) := by
        rintro ⟨-, hne⟩
        have := f_cases 1
        exact hne ⟨1, by omega⟩ (by rw [ih' 1 (by omega)]; omega)
      rw [if_neg hc]; omega
    · -- even `n ≥ 4`: the difference `n + 6` is new
      have hc : n + 1 ≤ f n ∧ ∀ i : Fin (n + 1), a i ≠ f n - (n + 1) := by
        refine ⟨by omega, fun i => ?_⟩
        have := i.isLt; have := f_cases i; rw [ih' i (by omega)]; omega
      rw [if_pos hc]; omega
    · -- `a 0 = 0`: no step down
      rw [if_neg (by omega)]; omega
    · -- `a 2 = 2`: no step down
      rw [if_neg (by omega)]; omega

end A386969

theorem OMA.solution : type_of% @OMA.S_oeis_a386969.main := by
  intro a h0 h
  have hv := A386969.values a h0 h
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · rw [hv]; have := A386969.f_cases n; split_ifs <;> omega
  · simp only [lag]
    rw [hv n, hv (n - 2), hv (n - 4)]
    rcases (by omega : n ≤ 6 ∨ 7 ≤ n) with hn | hn
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      rw [show numerator (m + 7) = 0 from rfl, if_pos (by omega), if_pos (by omega)]
      have := A386969.f_cases (m + 7); have := A386969.f_cases (m + 7 - 2); have := A386969.f_cases (m + 7 - 4)
      omega
