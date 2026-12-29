import Std

/-!
# Abstract Algebra · Set 01 · Sets and Maps

The composition of two injective maps is injective. Conversely, if g ∘ f
is injective, then f is injective. What can we conclude about g?

Exercises 01–07 are complete. Exercise 08 is a work in progress.
-/

namespace AlgebraStudy.Set01

variable {A B C : Type}

/-- 01. Use the explicit definition of injectivity. -/
theorem use_definition (f : A → B)
    (hf : ∀ a b : A, f a = f b → a = b)
    (x y : A) (h : f x = f y) : x = y := by
  apply hf
  exact h

/-- 02. Lean infers the two inputs from the equality h. -/
theorem use_injective (f : A → B) (hf : Function.Injective f)
    (x y : A) (h : f x = f y) : x = y := by
  exact hf h

/-- 03. The identity map is injective. -/
theorem identity_injective (A : Type) :
    Function.Injective (fun x : A => x) := by
  intro x y h
  exact h

/-- 04. In g ∘ f, apply f first. -/
theorem comp_value (f : A → B) (g : B → C) (x : A) :
    (g ∘ f) x = g (f x) := by
  rfl

/-- 05. Injectivity of g alone gives f x = f y. -/
theorem cancel_outer (f : A → B) (g : B → C)
    (hg : Function.Injective g) (x y : A)
    (h : (g ∘ f) x = (g ∘ f) y) : f x = f y := by
  exact hg h

/-- 06. The composition of two injective maps is injective. -/
theorem comp_injective (f : A → B) (g : B → C)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro x y h
  -- First use hg to get f x = f y, then use hf to get x = y.
  exact hf (hg h)

/-- 07. If g ∘ f is injective, so is f. -/
theorem inner_injective (f : A → B) (g : B → C)
    (hgf : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro x y h
  -- Applying g to both sides does not require injectivity of g.
  have step1 := congrArg g h
  exact hgf step1

/-!
## 08. Does injectivity of the composition imply injectivity of g?

Which element of Bool is missing from the image of f₀?
Resume the proof below at the second goal.
-/

def f₀ : Unit → Bool := fun _ => true
def g₀ : Bool → Unit := fun _ => ()

/-
theorem outer_counterexample :
    Function.Injective (g₀ ∘ f₀) ∧ ¬ Function.Injective g₀ := by
  constructor
  · intro x y h
    exact h
  · intro hg
    -- The remaining goal is False.
-/

end AlgebraStudy.Set01
