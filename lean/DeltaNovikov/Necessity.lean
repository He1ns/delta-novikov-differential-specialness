import Mathlib
import DeltaNovikov.Defs

/-!
# Necessity and structural reductions

All statements in this file are valid over an arbitrary field and for vector spaces of
arbitrary dimension.  No characteristic assumption is used.
-/

universe u

namespace DeltaNovikov

/-- The fundamental transfer identity for a commutative associative algebra with a
δ-derivation, for δ ≠ 0, 1. -/
lemma transfer_identity {F : Type u} [Field F] {α : Type u} [AddCommGroup α] [Module F α]
    {δ : F} (h0 : δ ≠ 0) (h1 : δ ≠ 1)
    (A : CommAssocAlg F α) (D : DeltaDer A δ) (x y z : α) :
    A.mul (D.φ x) (A.mul y z) = A.mul (A.mul x y) (D.φ z) := by
  let p : α := A.mul (D.φ x) (A.mul y z)
  let m : α := A.mul x (A.mul (D.φ y) z)
  let q : α := A.mul x (A.mul y (D.φ z))
  have hL : D.φ (A.mul (A.mul x y) z) = δ • (δ • (p + m) + q) := by
    rw [D.map_mul, D.map_mul x y]
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_smul, p, m, q, A.mul_assoc]
  have hR : D.φ (A.mul x (A.mul y z)) = δ • (p + δ • (m + q)) := by
    rw [D.map_mul, D.map_mul y z]
    simp only [map_smul, map_add, smul_add, smul_smul, p, m, q]
  have h : δ • (δ • (p + m) + q) = δ • (p + δ • (m + q)) := by
    rw [← hL, ← hR, A.mul_assoc]
  have hExp : δ ^ 2 • p + (δ ^ 2 • m + δ • q) =
      δ • p + (δ ^ 2 • m + δ ^ 2 • q) := by
    calc
      δ ^ 2 • p + (δ ^ 2 • m + δ • q) = δ • (δ • (p + m) + q) := by module
      _ = δ • (p + δ • (m + q)) := h
      _ = δ • p + (δ ^ 2 • m + δ ^ 2 • q) := by module
  have hH1 : δ ^ 2 • m + (δ ^ 2 • p + δ • q) =
      δ ^ 2 • m + (δ • p + δ ^ 2 • q) := by
    calc
      δ ^ 2 • m + (δ ^ 2 • p + δ • q) = δ ^ 2 • p + (δ ^ 2 • m + δ • q) := by abel
      _ = δ • p + (δ ^ 2 • m + δ ^ 2 • q) := hExp
      _ = δ ^ 2 • m + (δ • p + δ ^ 2 • q) := by abel
  have hH2 : δ ^ 2 • p + δ • q = δ • p + δ ^ 2 • q := add_left_cancel hH1
  have hH3 : δ ^ 2 • p - δ • p = δ ^ 2 • q - δ • q := by
    calc
      δ ^ 2 • p - δ • p = (δ ^ 2 • p + δ • q) - (δ • p + δ • q) := by abel
      _ = (δ • p + δ ^ 2 • q) - (δ • p + δ • q) := by rw [hH2]
      _ = δ ^ 2 • q - δ • q := by abel
  have hH4 : (δ * (δ - 1)) • p = (δ * (δ - 1)) • q := by
    calc
      (δ * (δ - 1)) • p = δ ^ 2 • p - δ • p := by module
      _ = δ ^ 2 • q - δ • q := hH3
      _ = (δ * (δ - 1)) • q := by module
  have hH5 : (δ * (δ - 1)) • (p - q) = 0 := by
    rw [smul_sub, hH4, sub_self]
  have hpq : p = q := by
    have hzero : p - q = 0 :=
      (smul_eq_zero.mp hH5).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    exact sub_eq_zero.mp hzero
  simpa [p, q, A.mul_assoc] using hpq

/-- The derived algebra of a commutative associative δ-differential algebra satisfies the
cubic identity whenever δ ≠ 1. -/
theorem derived_satisfies_cubic {F : Type u} [Field F] {α : Type u}
    [AddCommGroup α] [Module F α] {δ : F} (h1 : δ ≠ 1)
    (A : CommAssocAlg F α) (D : DeltaDer A δ) :
    SatisfiesCubic (derivedAlg A D) := by
  intro x y z
  by_cases h0 : δ = 0
  · subst δ
    simp [derivedAlg, derivedMul_apply, D.map_mul]
  · let P : α := A.mul x (A.mul (D.φ y) (D.φ z))
    let M : α := A.mul x (A.mul y (D.φ (D.φ z)))
    have hT := transfer_identity h0 h1 A D y x (D.φ z)
    have hPM : P = M := by
      calc
        P = A.mul (D.φ y) (A.mul x (D.φ z)) := by simp [P]
        _ = A.mul (A.mul y x) (D.φ (D.φ z)) := hT
        _ = A.mul x (A.mul y (D.φ (D.φ z))) := by
          rw [A.mul_comm y x, A.mul_assoc]
        _ = M := by simp [M]
    calc
      derivedMul A D x (derivedMul A D y z)
          = A.mul x (D.φ (A.mul y (D.φ z))) := by simp [derivedMul_apply]
      _ = A.mul x (δ • (A.mul (D.φ y) (D.φ z) + A.mul y (D.φ (D.φ z)))) := by
        rw [D.map_mul]
      _ = δ • (P + M) := by simp [P, M, map_smul, map_add]
      _ = δ • (P + P) := by rw [hPM]
      _ = (2 * δ) • P := by module
      _ = (2 * δ) • A.mul (A.mul x (D.φ y)) (D.φ z) := by
        congr 1
        dsimp [P]
        rw [← A.mul_assoc]
      _ = (2 * δ) • derivedMul A D (derivedMul A D x y) z := by
        simp [derivedMul_apply]

/-- Differential specialness implies the cubic identity, for δ ≠ 1. -/
theorem special_implies_cubic {F : Type u} [Field F] {δ : F} {α : Type u}
    [AddCommGroup α] [Module F α] (h1 : δ ≠ 1)
    (N : LeftDeltaNovikov F δ α) : DiffSpecial N → SatisfiesCubic N := by
  rintro ⟨β, instA, instM, A, D, ι, hι, hemb⟩
  intro x y z
  apply hι
  have hD := derived_satisfies_cubic h1 A D
  have h := hD (ι x) (ι y) (ι z)
  simp only [derivedAlg, derivedMul_apply] at h
  rw [hemb x (N.mul y z), hemb y z, h, map_smul, hemb (N.mul x y) z, hemb x y]

/-- Left 2-commutativity follows from the cubic identity when δ ≠ 0. -/
lemma left_two_comm {F : Type u} [Field F] {δ : F} {α : Type u}
    [AddCommGroup α] [Module F α] (h0 : δ ≠ 0) (N : LeftDeltaNovikov F δ α)
    (hc : SatisfiesCubic N) (x y z : α) :
    N.mul (N.mul x y) z = N.mul (N.mul y x) z := by
  let A : α := N.mul (N.mul x y) z
  let C : α := N.mul (N.mul y x) z
  have h := N.delta_left_symm x y z
  rw [hc x y z, hc y x z] at h
  change δ • A - (2 * δ) • A = δ • C - (2 * δ) • C at h
  module_nf at h
  have hneg : (-δ) ≠ 0 := neg_ne_zero.mpr h0
  exact (smul_right_inj hneg).mp h

/-- Total symmetry of left-normed triple products when δ ≠ 0. -/
lemma total_symm_left {F : Type u} [Field F] {δ : F} {α : Type u}
    [AddCommGroup α] [Module F α] (h0 : δ ≠ 0) (N : LeftDeltaNovikov F δ α)
    (hc : SatisfiesCubic N) (x y z : α) :
    (N.mul (N.mul x y) z = N.mul (N.mul y x) z) ∧
    (N.mul (N.mul x y) z = N.mul (N.mul x z) y) ∧
    (N.mul (N.mul x y) z = N.mul (N.mul y z) x) ∧
    (N.mul (N.mul x y) z = N.mul (N.mul z y) x) ∧
    (N.mul (N.mul x y) z = N.mul (N.mul z x) y) := by
  have h1 := left_two_comm h0 N hc x y z
  have h2 := N.right_comm x y z
  have h3 : N.mul (N.mul x y) z = N.mul (N.mul y z) x := by
    calc
      N.mul (N.mul x y) z = N.mul (N.mul y x) z := h1
      _ = N.mul (N.mul y z) x := N.right_comm y x z
  have h4 : N.mul (N.mul x y) z = N.mul (N.mul z y) x := by
    calc
      N.mul (N.mul x y) z = N.mul (N.mul y z) x := h3
      _ = N.mul (N.mul z y) x := left_two_comm h0 N hc y z x
  have h5 : N.mul (N.mul x y) z = N.mul (N.mul z x) y := by
    calc
      N.mul (N.mul x y) z = N.mul (N.mul x z) y := h2
      _ = N.mul (N.mul z x) y := left_two_comm h0 N hc x z y
  exact ⟨h1, h2, h3, h4, h5⟩

/-- In branch III, all five fourfold products vanish. -/
theorem nilpotent4_of_branch3 {F : Type u} [Field F] {δ : F} {α : Type u}
    [AddCommGroup α] [Module F α] (h0 : δ ≠ 0) (h2 : 2 * δ ≠ 1)
    (N : LeftDeltaNovikov F δ α) (hc : SatisfiesCubic N) (x y z t : α) :
    N.mul (N.mul (N.mul x y) z) t = 0 ∧
    N.mul (N.mul x (N.mul y z)) t = 0 ∧
    N.mul (N.mul x y) (N.mul z t) = 0 ∧
    N.mul x (N.mul (N.mul y z) t) = 0 ∧
    N.mul x (N.mul y (N.mul z t)) = 0 := by
  let A : α := N.mul (N.mul (N.mul x y) z) t
  have hsym := (total_symm_left h0 N hc x y z).2.2.1
  have hsym_t := congrArg (fun u : α => N.mul u t) hsym
  have hltc := left_two_comm h0 N hc (N.mul y z) x t
  have hstep : A = N.mul (N.mul x (N.mul y z)) t := by
    dsimp [A]
    exact hsym_t.trans hltc
  have hc1 : N.mul (N.mul x (N.mul y z)) t = (2 * δ) • A := by
    have h := congrArg (fun u : α => N.mul u t) (hc x y z)
    dsimp [A]
    simpa [map_smul] using h
  have hAeq : A = (2 * δ) • A := hstep.trans hc1
  have h2' : (2 * δ - 1) ≠ 0 := sub_ne_zero.mpr h2
  have hA0 : A = 0 := by
    have hscaled : (2 * δ - 1) • A = 0 := by
      calc
        (2 * δ - 1) • A = (2 * δ) • A - A := by module
        _ = A - A := by rw [← hAeq]
        _ = 0 := by abel
    exact (smul_eq_zero.mp hscaled).resolve_left h2'
  have h1 : N.mul (N.mul (N.mul x y) z) t = 0 := hA0
  have h2prod : N.mul (N.mul x (N.mul y z)) t = 0 := by
    rw [hc1, hA0, smul_zero]
  have h3 : N.mul (N.mul x y) (N.mul z t) = 0 := by
    have h := hc (N.mul x y) z t
    rw [h]
    have h' := congrArg (fun u : α => (2 * δ) • u)
      (show N.mul (N.mul (N.mul x y) z) t = 0 from hA0)
    simpa using h'
  have h4 : N.mul x (N.mul (N.mul y z) t) = 0 := by
    have h := hc x (N.mul y z) t
    rw [h]
    have h' := congrArg (fun u : α => (2 * δ) • u) h2prod
    simpa using h'
  have h5 : N.mul x (N.mul y (N.mul z t)) = 0 := by
    have h := hc x y (N.mul z t)
    rw [h]
    have h' := congrArg (fun u : α => (2 * δ) • u) h3
    simpa using h'
  exact ⟨h1, h2prod, h3, h4, h5⟩

end DeltaNovikov
