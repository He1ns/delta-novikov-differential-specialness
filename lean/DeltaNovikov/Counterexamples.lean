import Mathlib
import DeltaNovikov.Defs
import DeltaNovikov.Necessity
import DeltaNovikov.Branch2

/-!
# Explicit counterexamples

* `N04` is a two-dimensional left `δ`-Novikov algebra at `2 δ = 1` which is not
  differentially special.
* `A06` is a three-dimensional commutative associative algebra; for `δ ≠ 1` and
  `2 δ ≠ 1` it is not differentially special.
* `M_delta` is a four-dimensional left `δ`-Novikov algebra; for `δ ≠ 0, 1` it is not
  differentially special.

All algebras are defined over an arbitrary field, with no characteristic assumption.
-/

universe u

namespace DeltaNovikov

variable {F : Type u} [Field F]
variable {δ : F}

/-- Multiplication for the two-dimensional example `N04`: `e₀ * e₁ = e₁`. -/
def n04Mul : (F × F) →ₗ[F] (F × F) →ₗ[F] (F × F) :=
  LinearMap.mk₂ F
    (fun x y ↦ (0, x.1 * y.2))
    (by intro x₁ x₂ y; ext <;> simp [add_mul])
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      ring)
    (by intro x y₁ y₂; ext <;> simp [mul_add])
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      ring)

@[simp]
lemma n04Mul_apply (x y : F × F) : n04Mul x y = (0, x.1 * y.2) := rfl

/-- The two-dimensional counterexample at `2 δ = 1`. -/
def N04 (δ : F) (_h2 : 2 * δ = 1) : LeftDeltaNovikov F δ (F × F) where
  mul := n04Mul
  delta_left_symm := by
    intro x y z
    ext <;> simp [n04Mul_apply]
    ring
  right_comm := by
    intro x y z
    ext <;> simp [n04Mul_apply]

/-- Multiplication for the three-dimensional example `A06`. -/
def a06Mul : (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) :=
  LinearMap.mk₂ F
    (fun x y ↦ (0, x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1))
    (by intro x₁ x₂ y; ext <;> simp [add_mul]; ring)
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      · ring
      · ring)
    (by intro x y₁ y₂; ext <;> simp [mul_add]; ring)
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      · ring
      · ring)

@[simp]
lemma a06Mul_apply (x y : F × F × F) :
    a06Mul x y = (0, x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1) := rfl

/-- The three-dimensional example `A06`. -/
def A06 (δ : F) : LeftDeltaNovikov F δ (F × F × F) where
  mul := a06Mul
  delta_left_symm := by
    intro x y z
    ext <;> simp [a06Mul_apply]
    ring
  right_comm := by
    intro x y z
    ext <;> simp [a06Mul_apply]
    ring

/-- Multiplication for the four-dimensional example `M_delta`. -/
def mDeltaMul (δ : F) :
    (F × F × F × F) →ₗ[F] (F × F × F × F) →ₗ[F] (F × F × F × F) :=
  LinearMap.mk₂ F
    (fun x y ↦ (0, 0, x.2.1 * y.1, x.2.2.1 * y.1 - δ * x.1 * y.2.2.1))
    (by intro x₁ x₂ y; ext <;> simp [add_mul]; ring)
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      · ring
      · ring)
    (by intro x y₁ y₂; ext <;> simp [mul_add]; ring)
    (by
      intro c x y
      ext <;> simp [smul_eq_mul]
      · ring
      · ring)

@[simp]
lemma mDeltaMul_apply (δ : F) (x y : F × F × F × F) :
    mDeltaMul δ x y = (0, 0, x.2.1 * y.1, x.2.2.1 * y.1 - δ * x.1 * y.2.2.1) := rfl

/-- The four-dimensional example `M_delta`. -/
def M_delta (δ : F) : LeftDeltaNovikov F δ (F × F × F × F) where
  mul := mDeltaMul δ
  delta_left_symm := by
    intro x y z
    ext <;> simp [mDeltaMul_apply]
    ring
  right_comm := by
    intro x y z
    ext <;> simp [mDeltaMul_apply]
    ring

/-- `N04` is not differentially special at `2 δ = 1`. -/
theorem N04_not_special (h2 : 2 * δ = 1) : ¬ DiffSpecial (N04 δ h2) := by
  intro hsp
  have h1 : δ ≠ 1 := delta_ne_one_of_two_delta_eq_one h2
  have hc := special_implies_cubic h1 (N04 δ h2) hsp
  let e0 : F × F := (1, 0)
  let e1 : F × F := (0, 1)
  have h := hc e0 e0 e1
  have hcoord : (1 : F) = 0 := by
    have h' := congrArg (fun v : F × F => v.2) h
    simp [N04, n04Mul_apply, e0, e1] at h'
  exact one_ne_zero hcoord

/-- `A06` is not differentially special when `δ ≠ 1` and `2 δ ≠ 1`. -/
theorem A06_not_special (h1 : δ ≠ 1) (h2 : 2 * δ ≠ 1) :
    ¬ DiffSpecial (A06 δ) := by
  intro hsp
  have hc := special_implies_cubic h1 (A06 δ) hsp
  let e0 : F × F × F := (1, 0, 0)
  have h := hc e0 e0 e0
  have hcoord : (1 : F) = 2 * δ := by
    have := congrArg (fun v : F × F × F => v.2.2) h
    simpa [A06, a06Mul_apply, e0] using this
  exact h2 hcoord.symm

/-- `M_delta` is not differentially special when `δ ≠ 0` and `δ ≠ 1`. -/
theorem M_delta_not_special (h0 : δ ≠ 0) (h1 : δ ≠ 1) :
    ¬ DiffSpecial (M_delta δ) := by
  intro hsp
  have hc := special_implies_cubic h1 (M_delta δ) hsp
  let e0 : F × F × F × F := (1, 0, 0, 0)
  let e1 : F × F × F × F := (0, 1, 0, 0)
  have h := hc e0 e1 e0
  have hcoord : -δ = 0 := by
    have := congrArg (fun v : F × F × F × F => v.2.2.2) h
    simpa [M_delta, mDeltaMul_apply, e0, e1] using this
  exact h0 (neg_eq_zero.mp hcoord)

theorem N04_in_V0 (h2 : 2 * δ = 1) :
    (∀ x y z : F × F, (N04 δ h2).mul ((N04 δ h2).mul x y) z = 0) ∧
    (∀ x y z : F × F, (N04 δ h2).mul x ((N04 δ h2).mul y z) =
      (N04 δ h2).mul y ((N04 δ h2).mul x z)) := by
  constructor
  · intro x y z
    ext <;> simp [N04, n04Mul_apply]
  · intro x y z
    ext <;> simp [N04, n04Mul_apply]
    ring

theorem A06_comm_assoc_nilp4 (δ : F) :
    (∀ x y : F × F × F, (A06 δ).mul x y = (A06 δ).mul y x) ∧
    (∀ x y z : F × F × F, (A06 δ).mul ((A06 δ).mul x y) z =
      (A06 δ).mul x ((A06 δ).mul y z)) ∧
    (∀ x y z t : F × F × F,
      (A06 δ).mul ((A06 δ).mul ((A06 δ).mul x y) z) t = 0) := by
  constructor
  · intro x y
    ext <;> simp [A06, a06Mul_apply]
    all_goals ring
  · constructor
    · intro x y z
      ext <;> simp [A06, a06Mul_apply]
      ring
    · intro x y z t
      ext <;> simp [A06, a06Mul_apply]

theorem M_delta_nilp4 (δ : F) :
    (∀ x y z t : F × F × F × F,
      (M_delta δ).mul ((M_delta δ).mul ((M_delta δ).mul x y) z) t = 0) ∧
    (∀ x y z t : F × F × F × F,
      (M_delta δ).mul ((M_delta δ).mul x ((M_delta δ).mul y z)) t = 0) ∧
    (∀ x y z t : F × F × F × F,
      (M_delta δ).mul ((M_delta δ).mul x y) ((M_delta δ).mul z t) = 0) ∧
    (∀ x y z t : F × F × F × F,
      (M_delta δ).mul x ((M_delta δ).mul ((M_delta δ).mul y z) t) = 0) ∧
    (∀ x y z t : F × F × F × F,
      (M_delta δ).mul x ((M_delta δ).mul y ((M_delta δ).mul z t)) = 0) := by
  constructor
  · intro x y z t
    ext <;> simp [M_delta, mDeltaMul_apply]
  · constructor
    · intro x y z t
      ext <;> simp [M_delta, mDeltaMul_apply]
    · constructor
      · intro x y z t
        ext <;> simp [M_delta, mDeltaMul_apply]
      · constructor
        · intro x y z t
          ext <;> simp [M_delta, mDeltaMul_apply]
        · intro x y z t
          ext <;> simp [M_delta, mDeltaMul_apply]

theorem M_delta_not_left_two_comm (δ : F) :
    ∃ x y z : F × F × F × F,
      (M_delta δ).mul ((M_delta δ).mul x y) z ≠
        (M_delta δ).mul ((M_delta δ).mul y x) z := by
  refine ⟨(0, 1, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), ?_⟩
  intro h
  have hcoord : (1 : F) = 0 := by
    have h' := congrArg (fun v : F × F × F × F => v.2.2.2) h
    simp [M_delta, mDeltaMul_apply] at h'
  exact one_ne_zero hcoord

end DeltaNovikov
