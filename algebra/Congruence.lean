import Mathlib

/-!
# Abstract Algebra · Set 03 · Congruence of Integers

For integers a, b, and n, a ≡ b [ZMOD n] is equivalent to n ∣ b - a.
The proofs below construct divisibility witnesses directly.
-/

namespace AlgebraStudy.Set03

/-- 01. Two is congruent to seventeen modulo five. -/
theorem congruent_example : (2 : ℤ) ≡ 17 [ZMOD 5] := by
  rw [Int.modEq_iff_dvd]
  use 3 <;> ring

/-- 02. Congruence is reflexive. -/
theorem congruent_refl (n a : ℤ) : a ≡ a [ZMOD n] := by
  rw [Int.modEq_iff_dvd]
  use 0 <;> ring

/-- 03. Congruence is symmetric. -/
theorem congruent_symm (n a b : ℤ) :
    a ≡ b [ZMOD n] → b ≡ a [ZMOD n] := by
  intro h
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  use -k
  linarith [hk]

/-- 04. Congruence is preserved by addition. -/
theorem congruent_add (n a b c d : ℤ)
    (hab : a ≡ b [ZMOD n]) (hcd : c ≡ d [ZMOD n]) :
    a + c ≡ b + d [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at hab hcd ⊢
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hcd
  use k + l
  linarith [hk, hl]

/-- 05. Multiplying both sides by the same integer preserves congruence. -/
theorem congruent_scale (n a b k : ℤ) (hab : a ≡ b [ZMOD n]) :
    k * a ≡ k * b [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at hab ⊢
  obtain ⟨l, hl⟩ := hab
  use l * k
  have step := congrArg (fun x => k * x) hl
  linarith

/-- 06. Congruence is transitive. -/
theorem congruent_trans (n a b c : ℤ) :
    a ≡ b [ZMOD n] → b ≡ c [ZMOD n] → a ≡ c [ZMOD n] := by
  intro hab hbc
  rw [Int.modEq_iff_dvd] at hab hbc ⊢
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  use l + k
  linarith

/-- 07. Congruence is preserved by multiplication. -/
theorem congruent_mul (n a b c d : ℤ)
    (hab : a ≡ b [ZMOD n]) (hcd : c ≡ d [ZMOD n]) :
    a * c ≡ b * d [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at hab hcd ⊢
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hcd
  use l * k * n + a * l + c * k
  have h1 : b = a + n * k := by linarith
  have h2 : d = c + n * l := by linarith
  rw [h1, h2]
  ring

/-- 08. Congruence is equivalent to congruence of all affine expressions. -/
theorem congruent_affine_iff (n a b c : ℤ) :
    a ≡ b [ZMOD n] ↔ ∀ x : ℤ, a * x + c ≡ b * x + c [ZMOD n] := by
  constructor
  · intro h x
    rw [Int.modEq_iff_dvd] at h ⊢
    obtain ⟨k, hk⟩ := h
    use x * k
    have step1 : b = a + n * k := by linarith
    rw [step1]
    ring
  · intro h
    -- Specialize the universal hypothesis at x = 1.
    have step := h 1
    rw [Int.modEq_iff_dvd] at step ⊢
    obtain ⟨k, hk⟩ := step
    use k
    linarith

end AlgebraStudy.Set03
