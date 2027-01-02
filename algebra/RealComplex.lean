import Mathlib

/-!
# Abstract Algebra · Set 04 · Real and Complex Numbers

Field operations, complex numbers, roots of unity, and surjective functions.
Exercise 10 remains unfinished for review.
-/

namespace AlgebraStudy.Set04

/-- 01. Every nonzero real number has a multiplicative inverse. -/
theorem real_inverse (a : ℝ) (ha : a ≠ 0) :
    a * (1 / a) = 1 := by
  field_simp [ha]

/-- 02. Complex numbers are determined by their real and imaginary parts. -/
theorem complex_eq (z w : ℂ)
    (hr : z.re = w.re) (hi : z.im = w.im) :
    z = w := by
  apply Complex.ext
  · exact hr
  · exact hi

/-- 03. Compute the fourth power of 1 + i. -/
theorem complex_fourth_power :
    (1 + Complex.I)^4 = (-4 : ℂ) := by
  have three : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq] <;> ring
  have four : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2)^2 := by ring
      _ = 1 := by rw [Complex.I_sq] <;> norm_num
  ring_nf
  rw [three, four, Complex.I_sq] <;> ring

/-- 04. A complex number multiplied by its conjugate. -/
theorem complex_conjugate_product (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I) *
    ((a : ℂ) - (b : ℂ) * Complex.I) =
    (a : ℂ)^2 + (b : ℂ)^2 := by
  ring_nf
  rw [Complex.I_sq] <;> ring

/-- 05. Roots of unity are closed under multiplication. -/
theorem roots_mul (n : ℕ) (z w : ℂ)
    (hz : z ^ n = 1) (hw : w ^ n = 1) :
    (z * w)^n = 1 := by
  rw [mul_pow, hz, hw] <;> ring

/-- 06. A real affine function with nonzero slope is surjective. -/
theorem affine_surjective (a b : ℝ) (ha : a ≠ 0) :
    Function.Surjective (fun x : ℝ => a * x + b) := by
  intro h
  use (h - b) / a
  field_simp [ha] <;> ring

/-- 07. A composition of surjective functions is surjective. -/
theorem comp_surjective {A B C : Type}
    (f : A → B) (g : B → C)
    (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro h
  obtain ⟨k, hk⟩ := hg h
  have step := hf k
  obtain ⟨a, ha⟩ := step
  use a
  change g (f a) = h
  rw [ha, hk]

/-- 08. If a composition is surjective, its outer function is surjective. -/
theorem outer_surjective {A B C : Type}
    (f : A → B) (g : B → C)
    (hgf : Function.Surjective (g ∘ f)) :
    Function.Surjective g := by
  intro h
  obtain ⟨k, hk⟩ := hgf h
  let step := f k
  exact ⟨step, hk⟩

/-! ## Challenge problems -/

/-- cos θ + i sin θ. -/
def unitPolar (θ : ℝ) : ℂ :=
  ⟨Real.cos θ, Real.sin θ⟩

/-- 09. Multiplication on the unit circle adds arguments. -/
theorem polar_mul (θ φ : ℝ) :
    unitPolar θ * unitPolar φ =
    unitPolar (θ + φ) := by
  unfold unitPolar
  apply Complex.ext
  · simp [Complex.mul_re, Real.cos_add]
  · simp [Complex.mul_im, Real.sin_add] <;> ring

/-- 10. De Moivre's theorem on the unit circle (unfinished). -/
theorem de_moivre (θ : ℝ) (n : ℕ) :
    (unitPolar θ)^n =
    unitPolar ((n : ℝ) * θ) := by
  induction n with
  | zero =>
      apply Complex.ext <;> simp [unitPolar]
  | succ n hd =>
      sorry

end AlgebraStudy.Set04
