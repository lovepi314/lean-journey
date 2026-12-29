import Mathlib

/-!
# Abstract Algebra · Set 02 · Divisibility in the Integers

For integers a and b, a ∣ b means that b = a * k for some integer k.
The proofs below construct such witnesses directly, including when a = 0.
-/

namespace AlgebraStudy.Set02

/-- 01. Three divides negative twelve. -/
theorem divides_neg_twelve : (3 : ℤ) ∣ -12 := by
  use -4 <;> ring

/-- 02. Every integer divides itself. -/
theorem divides_self (a : ℤ) : a ∣ a := by
  use 1
  ring

/-- 03. Every integer divides zero. -/
theorem divides_zero (a : ℤ) : a ∣ 0 := by
  use 0
  ring

/-- 04. A divisor of b also divides b * c. -/
theorem divides_product (a b c : ℤ) (hab : a ∣ b) :
    a ∣ b * c := by
  obtain ⟨k, hk⟩ := hab
  use k * c
  rw [hk]
  ring

/-- 05. A common divisor of two integers divides their sum. -/
theorem divides_sum (a b c : ℤ) (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hac
  use k + l
  rw [hk, hl]
  ring

/-- 06. Divisibility is transitive. -/
theorem divides_transitive (a b c : ℤ) :
    a ∣ b → b ∣ c → a ∣ c := by
  intro hab hbc
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  -- Substituting b = a * k into c = b * l gives the witness k * l.
  use k * l
  rw [hl, hk]
  ring

/-- 07. A common divisor divides every integer linear combination. -/
theorem divides_linear_combination (a b c m n : ℤ)
    (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ m * b + n * c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hac
  use n * l + m * k
  rw [hk, hl]
  ring

/-- 08. Subtracting a multiple of a preserves divisibility by a. -/
theorem divides_sub_multiple_iff (a b q : ℤ) :
    a ∣ b ↔ a ∣ b - q * a := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    use k - q
    rw [hk]
    ring
  · intro h
    obtain ⟨k, hk⟩ := h
    use k + q
    -- Here hk is b - q * a = a * k, but the goal has b alone on the left.
    linarith

end AlgebraStudy.Set02
