import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Definitions for differentially special left δ-Novikov algebras

This file avoids the non-unital algebra typeclass hierarchy entirely.  An algebra is
represented by a bilinear multiplication map, and all definitions are universe-polymorphic
and work over an arbitrary field of arbitrary characteristic.
-/

universe u

namespace DeltaNovikov

/-- A left δ-Novikov algebra over an arbitrary field. -/
structure LeftDeltaNovikov (F : Type u) [Field F] (δ : F) (α : Type u)
    [AddCommGroup α] [Module F α] where
  mul : α →ₗ[F] α →ₗ[F] α
  delta_left_symm : ∀ x y z : α,
    δ • mul (mul x y) z - mul x (mul y z) =
      δ • mul (mul y x) z - mul y (mul x z)
  right_comm : ∀ x y z : α, mul (mul x y) z = mul (mul x z) y

/-- A commutative associative (not necessarily unital) algebra. -/
structure CommAssocAlg (F : Type u) [Field F] (α : Type u)
    [AddCommGroup α] [Module F α] where
  mul : α →ₗ[F] α →ₗ[F] α
  mul_comm : ∀ x y : α, mul x y = mul y x
  mul_assoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z)

@[simp]
theorem CommAssocAlg.mul_left_comm {F : Type u} [Field F] {α : Type u}
    [AddCommGroup α] [Module F α] (A : CommAssocAlg F α) (x y z : α) :
    A.mul x (A.mul y z) = A.mul y (A.mul x z) := by
  rw [← A.mul_assoc, A.mul_comm x y, A.mul_assoc]

/-- A δ-derivation of a commutative associative algebra. -/
structure DeltaDer {F : Type u} [Field F] {α : Type u} [AddCommGroup α] [Module F α]
    (A : CommAssocAlg F α) (δ : F) where
  φ : α →ₗ[F] α
  map_mul : ∀ x y : α,
    φ (A.mul x y) = δ • (A.mul (φ x) y + A.mul x (φ y))

/-- The bilinear multiplication obtained from a δ-derivation. -/
def derivedMul {F : Type u} [Field F] {δ : F} {α : Type u} [AddCommGroup α] [Module F α]
    (A : CommAssocAlg F α) (D : DeltaDer A δ) : α →ₗ[F] α →ₗ[F] α :=
  LinearMap.mk₂ F (fun x y ↦ A.mul x (D.φ y))
    (by intro x₁ x₂ y; simp)
    (by intro c x y; simp)
    (by intro x y₁ y₂; simp)
    (by intro c x y; simp)

@[simp]
theorem derivedMul_apply {F : Type u} [Field F] {α : Type u} [AddCommGroup α] [Module F α]
    {δ : F} (A : CommAssocAlg F α) (D : DeltaDer A δ) (x y : α) :
    derivedMul A D x y = A.mul x (D.φ y) := by
  simp [derivedMul]

/-- The derived left δ-Novikov algebra of a commutative associative δ-differential algebra. -/
def derivedAlg {F : Type u} [Field F] {δ : F} {α : Type u} [AddCommGroup α] [Module F α]
    (A : CommAssocAlg F α) (D : DeltaDer A δ) : LeftDeltaNovikov F δ α where
  mul := derivedMul A D
  delta_left_symm := by
    intro x y z
    simp only [derivedMul_apply, D.map_mul, map_smul, map_add, A.mul_assoc]
    simp [smul_add]
  right_comm := by
    intro x y z
    simp only [derivedMul_apply, A.mul_assoc, A.mul_comm]

/-- Differential specialness: an injective embedding into a derived algebra. -/
def DiffSpecial {F : Type u} [Field F] {δ : F} {α : Type u} [AddCommGroup α] [Module F α]
    (N : LeftDeltaNovikov F δ α) : Prop :=
  ∃ (β : Type u) (_ : AddCommGroup β) (_ : Module F β),
    ∃ (A : CommAssocAlg F β) (D : DeltaDer A δ) (ι : α →ₗ[F] β),
      Function.Injective ι ∧
        ∀ x y : α, ι (N.mul x y) = A.mul (ι x) (D.φ (ι y))

/-- The single cubic identity characterizing differential specialness. -/
def SatisfiesCubic {F : Type u} [Field F] {δ : F} {α : Type u} [AddCommGroup α] [Module F α]
    (N : LeftDeltaNovikov F δ α) : Prop :=
  ∀ x y z : α, N.mul x (N.mul y z) = (2 * δ) • N.mul (N.mul x y) z

end DeltaNovikov
