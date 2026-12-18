import Mathlib
import DeltaNovikov.Defs
import DeltaNovikov.Necessity

/-!
# Branch II: `2 δ = 1`

No inverse of `2` is introduced anywhere.  The symmetric and skew-symmetric parts are
defined directly using `δ`, and the quotient by the Lie centre is used to build the
commutative associative envelope.
-/

universe u

namespace DeltaNovikov

variable {F : Type u} [Field F] {δ : F} {α : Type u} [AddCommGroup α] [Module F α]

/-- The symmetric part `δ (xy + yx)` of the product when `2 δ = 1`. -/
def symMul (N : LeftDeltaNovikov F δ α) : α →ₗ[F] α →ₗ[F] α :=
  δ • (N.mul + N.mul.flip)

/-- The skew-symmetric part `δ (xy - yx)` of the product when `2 δ = 1`. -/
def skewMul (N : LeftDeltaNovikov F δ α) : α →ₗ[F] α →ₗ[F] α :=
  δ • (N.mul - N.mul.flip)

@[simp]
lemma symMul_apply (N : LeftDeltaNovikov F δ α) (x y : α) :
    symMul N x y = δ • (N.mul x y + N.mul y x) := by
  simp [symMul]

@[simp]
lemma skewMul_apply (N : LeftDeltaNovikov F δ α) (x y : α) :
    skewMul N x y = δ • (N.mul x y - N.mul y x) := by
  simp [skewMul]

lemma delta_ne_zero_of_two_delta_eq_one (h2 : 2 * δ = 1) : δ ≠ 0 := by
  intro h
  subst h
  simp at h2

lemma delta_ne_one_of_two_delta_eq_one (h2 : 2 * δ = 1) : δ ≠ 1 := by
  intro h
  subst h
  have h21 : (2 : F) = 1 := by simpa using h2
  have h10 : (1 : F) = 0 := by
    have := congrArg (fun t : F => t - 1) h21
    rw [show (2 : F) - 1 = 1 by ring] at this
    simp only [sub_self] at this
    exact this
  exact one_ne_zero h10

/-- Under `2 δ = 1`, the cubic identity says that the product is associative. -/
lemma assoc_of_two_delta_eq_one (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y z : α) :
    N.mul x (N.mul y z) = N.mul (N.mul x y) z := by
  simpa [h2] using hc x y z

lemma symMul_comm (N : LeftDeltaNovikov F δ α) (x y : α) :
    symMul N x y = symMul N y x := by
  simp [symMul, add_comm]

lemma symMul_add_skewMul (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1) (x y : α) :
    symMul N x y + skewMul N x y = N.mul x y := by
  rw [symMul_apply, skewMul_apply]
  rw [← smul_add]
  have h : N.mul x y + N.mul y x + (N.mul x y - N.mul y x) = (2 : F) • N.mul x y := by
    module
  rw [h, smul_smul, mul_comm δ 2, h2, one_smul]

lemma skewMul_antisymm (N : LeftDeltaNovikov F δ α) (x y : α) :
    skewMul N x y = - skewMul N y x := by
  rw [skewMul_apply, skewMul_apply]
  rw [← smul_neg]
  congr 1
  abel

lemma symMul_assoc_of_two_delta_eq_one (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y z : α) :
    symMul N (symMul N x y) z = N.mul (N.mul x y) z := by
  have h0 := delta_ne_zero_of_two_delta_eq_one h2
  have hsym := total_symm_left h0 N hc x y z
  have hassoc := assoc_of_two_delta_eq_one N h2 hc
  let A : α := N.mul (N.mul x y) z
  have hzx : N.mul z (N.mul x y) = A := by
    rw [hassoc z x y, ← hsym.2.2.2.2]
  have hzy : N.mul z (N.mul y x) = A := by
    rw [hassoc z y x, ← hsym.2.2.2.1]
  have hyx : N.mul (N.mul y x) z = A := by
    rw [← hsym.1]
  have hAA : A + A = (2 : F) • A := by module
  have hfirst : N.mul (symMul N x y) z = A := by
    rw [symMul_apply]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
    rw [hyx]
    change δ • (A + A) = A
    rw [hAA, smul_smul, mul_comm δ 2, h2, one_smul]
  have hsecond : N.mul z (symMul N x y) = A := by
    rw [symMul_apply]
    simp only [map_smul, map_add]
    rw [hzx, hzy]
    rw [hAA, smul_smul, mul_comm δ 2, h2, one_smul]
  rw [symMul_apply, hfirst, hsecond]
  change δ • (A + A) = A
  rw [hAA, smul_smul, mul_comm δ 2, h2, one_smul]

lemma skewMul_mul_left (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y z : α) :
    skewMul N (N.mul x y) z = 0 := by
  have h0 := delta_ne_zero_of_two_delta_eq_one h2
  have hsym := total_symm_left h0 N hc x y z
  have hassoc := assoc_of_two_delta_eq_one N h2 hc
  have hz : N.mul z (N.mul x y) = N.mul (N.mul x y) z := by
    rw [hassoc z x y, ← hsym.2.2.2.2]
  rw [skewMul_apply, hz, sub_self, smul_zero]

lemma symMul_skewMul_zero (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y z : α) :
    symMul N (skewMul N x y) z = 0 := by
  have h0 := delta_ne_zero_of_two_delta_eq_one h2
  have hsym := total_symm_left h0 N hc x y z
  have hassoc := assoc_of_two_delta_eq_one N h2 hc
  have hleft : N.mul (skewMul N x y) z = 0 := by
    rw [skewMul_apply]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    rw [left_two_comm h0 N hc x y z, sub_self, smul_zero]
  have hzx : N.mul z (N.mul x y) = N.mul (N.mul x y) z := by
    rw [hassoc z x y, ← hsym.2.2.2.2]
  have hzy : N.mul z (N.mul y x) = N.mul (N.mul x y) z := by
    rw [hassoc z y x, ← hsym.2.2.2.1]
  have hright : N.mul z (skewMul N x y) = 0 := by
    rw [skewMul_apply]
    simp only [map_smul, map_sub]
    rw [hzx, hzy, sub_self, smul_zero]
  rw [symMul_apply, hleft, hright, add_zero, smul_zero]

/-- The Lie centre `{a | ∀ y, skewMul a y = 0}`. -/
def ZLie (N : LeftDeltaNovikov F δ α) : Submodule F α :=
  LinearMap.ker (skewMul N)

lemma mem_ZLie_iff (N : LeftDeltaNovikov F δ α) (a : α) :
    a ∈ ZLie N ↔ ∀ y : α, skewMul N a y = 0 := by
  rw [ZLie, LinearMap.mem_ker]
  constructor
  · intro h y
    rw [h]
    rfl
  · intro h
    ext y
    exact h y

lemma skewMul_mem_ZLie (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y : α) : skewMul N x y ∈ ZLie N := by
  rw [mem_ZLie_iff]
  intro z
  have hident : skewMul N (skewMul N x y) z =
      δ • (skewMul N (N.mul x y) z - skewMul N (N.mul y x) z) := by
    simp only [skewMul_apply, map_smul, map_sub, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_sub, smul_smul]
  rw [hident, skewMul_mul_left N h2 hc x y, skewMul_mul_left N h2 hc y x]
  simp

lemma symMul_mem_ZLie (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y : α) : symMul N x y ∈ ZLie N := by
  rw [mem_ZLie_iff]
  intro z
  have hident : skewMul N (symMul N x y) z =
      δ • (skewMul N (N.mul x y) z + skewMul N (N.mul y x) z) := by
    simp only [symMul_apply, skewMul_apply, map_smul, map_add,
      LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_sub, smul_smul]
  rw [hident, skewMul_mul_left N h2 hc x y, skewMul_mul_left N h2 hc y x]
  simp

/-- The quotient space `V = α / ZLie`. -/
abbrev V (N : LeftDeltaNovikov F δ α) : Type u := α ⧸ ZLie N

/-- The canonical quotient map `π : α → V`. -/
def pi (N : LeftDeltaNovikov F δ α) : α →ₗ[F] V N := (ZLie N).mkQ

lemma ZLie_le_ker_skew (N : LeftDeltaNovikov F δ α) (x : α) :
    ZLie N ≤ (skewMul N x).ker := by
  intro z hz
  rw [ZLie, LinearMap.mem_ker] at hz
  rw [LinearMap.mem_ker]
  have hzx : skewMul N z x = 0 := congrArg (fun f : α →ₗ[F] α => f x) hz
  rw [skewMul_antisymm, hzx, neg_zero]

/-- `x ↦ (π y ↦ skewMul x y)`, descending the second variable. -/
noncomputable def omegaRight (N : LeftDeltaNovikov F δ α) :
    α →ₗ[F] (V N →ₗ[F] α) where
  toFun x := Submodule.liftQ (ZLie N) (skewMul N x) (ZLie_le_ker_skew N x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on (ZLie N) v ?_
    intro z
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on (ZLie N) v ?_
    intro z
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- The descended bilinear form `ωBar : V → V → α`. -/
noncomputable def omegaBar (N : LeftDeltaNovikov F δ α) :
    V N →ₗ[F] V N →ₗ[F] α :=
  Submodule.liftQ (ZLie N) (omegaRight N) (by
    intro z hz
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on (ZLie N) v ?_
    intro y
    change (Submodule.liftQ (ZLie N) (skewMul N z) (ZLie_le_ker_skew N z))
      (Submodule.Quotient.mk y) = 0
    rw [Submodule.liftQ_apply]
    exact (mem_ZLie_iff N z).mp hz y)

@[simp]
lemma omegaBar_apply (N : LeftDeltaNovikov F δ α) (x y : α) :
    omegaBar N (pi N x) (pi N y) = skewMul N x y := by
  simp [omegaBar, omegaRight, pi, Submodule.liftQ_apply]

lemma pi_eq_zero_of_mem (N : LeftDeltaNovikov F δ α) {x : α} (hx : x ∈ ZLie N) :
    pi N x = 0 := by
  rw [pi, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hx

lemma omegaBar_mem_ZLie (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (u v : V N) : omegaBar N u v ∈ ZLie N := by
  refine Submodule.Quotient.induction_on (ZLie N) u ?_
  intro x
  refine Submodule.Quotient.induction_on (ZLie N) v ?_
  intro y
  change omegaBar N (pi N x) (pi N y) ∈ ZLie N
  rw [omegaBar_apply]
  exact skewMul_mem_ZLie N h2 hc x y

lemma pi_symMul (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y : α) : pi N (symMul N x y) = 0 :=
  pi_eq_zero_of_mem N (symMul_mem_ZLie N h2 hc x y)

lemma pi_skewMul (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y : α) : pi N (skewMul N x y) = 0 :=
  pi_eq_zero_of_mem N (skewMul_mem_ZLie N h2 hc x y)

lemma pi_omegaBar (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (u v : V N) : pi N (omegaBar N u v) = 0 :=
  pi_eq_zero_of_mem N (omegaBar_mem_ZLie N h2 hc u v)

lemma omegaBar_antisymm (N : LeftDeltaNovikov F δ α) (u v : V N) :
    omegaBar N u v = - omegaBar N v u := by
  refine Submodule.Quotient.induction_on (ZLie N) u ?_
  intro x
  refine Submodule.Quotient.induction_on (ZLie N) v ?_
  intro y
  change omegaBar N (pi N x) (pi N y) = - omegaBar N (pi N y) (pi N x)
  rw [omegaBar_apply, omegaBar_apply, skewMul_antisymm]

lemma symMul_omegaBar_zero (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (u v : V N) (z : α) :
    symMul N (omegaBar N u v) z = 0 := by
  refine Submodule.Quotient.induction_on (ZLie N) u ?_
  intro x
  refine Submodule.Quotient.induction_on (ZLie N) v ?_
  intro y
  change symMul N (omegaBar N (pi N x) (pi N y)) z = 0
  rw [omegaBar_apply]
  exact symMul_skewMul_zero N h2 hc x y z

lemma symMul_omegaBar_zero_right (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (z : α) (u v : V N) :
    symMul N z (omegaBar N u v) = 0 := by
  rw [symMul_comm]
  exact symMul_omegaBar_zero N h2 hc u v z

lemma symMul_assoc (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (x y z : α) :
    symMul N (symMul N x y) z = symMul N x (symMul N y z) := by
  have h0 := delta_ne_zero_of_two_delta_eq_one h2
  have hleft := symMul_assoc_of_two_delta_eq_one N h2 hc x y z
  have hright := symMul_assoc_of_two_delta_eq_one N h2 hc y z x
  rw [hleft, symMul_comm N x (symMul N y z), hright]
  exact (total_symm_left h0 N hc x y z).2.2.1

/-- The multiplication on the polarised extension `α × V`. -/
noncomputable def branch2Mul (N : LeftDeltaNovikov F δ α) :
    (α × V N) →ₗ[F] (α × V N) →ₗ[F] (α × V N) :=
  LinearMap.mk₂ F
    (fun a b ↦
      (symMul N a.1 b.1 + omegaBar N (pi N a.1) b.2 + omegaBar N (pi N b.1) a.2, 0))
    (by
      intro a₁ a₂ b
      ext <;> simp [map_add]
      abel)
    (by intro c a b; ext <;> simp)
    (by
      intro a b₁ b₂
      ext <;> simp [map_add]
      abel)
    (by intro c a b; ext <;> simp)

@[simp]
lemma branch2Mul_apply (N : LeftDeltaNovikov F δ α) (a b : α × V N) :
    branch2Mul N a b =
      (symMul N a.1 b.1 + omegaBar N (pi N a.1) b.2 + omegaBar N (pi N b.1) a.2, 0) := rfl

lemma pi_branch2Mul_fst (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) (a b : α × V N) :
    pi N (branch2Mul N a b).1 = 0 := by
  have hmem : symMul N a.1 b.1 + omegaBar N (pi N a.1) b.2 + omegaBar N (pi N b.1) a.2 ∈ ZLie N := by
    exact Submodule.add_mem (ZLie N)
      (Submodule.add_mem (ZLie N) (symMul_mem_ZLie N h2 hc a.1 b.1)
        (omegaBar_mem_ZLie N h2 hc (pi N a.1) b.2))
      (omegaBar_mem_ZLie N h2 hc (pi N b.1) a.2)
  rw [branch2Mul_apply]
  exact pi_eq_zero_of_mem N hmem

/-- The polarised commutative associative envelope on `α × V`. -/
noncomputable def branch2Alg (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) : CommAssocAlg F (α × V N) where
  mul := branch2Mul N
  mul_comm := by
    intro a b
    apply Prod.ext
    · simp [add_comm, add_assoc, add_left_comm]
    · simp
  mul_assoc := by
    intro a b c
    have hp := pi_branch2Mul_fst N h2 hc a b
    have hq := pi_branch2Mul_fst N h2 hc b c
    have hp' : pi N (symMul N a.1 b.1 + omegaBar N (pi N a.1) b.2 +
        omegaBar N (pi N b.1) a.2) = 0 := by
      simpa [branch2Mul_apply] using hp
    have hq' : pi N (symMul N b.1 c.1 + omegaBar N (pi N b.1) c.2 +
        omegaBar N (pi N c.1) b.2) = 0 := by
      simpa [branch2Mul_apply] using hq
    apply Prod.ext
    · simp only [branch2Mul_apply, hp', hq', map_zero, LinearMap.zero_apply,
        add_zero]
      simp only [map_add, LinearMap.add_apply]
      rw [symMul_omegaBar_zero N h2 hc (pi N a.1) b.2 c.1,
        symMul_omegaBar_zero N h2 hc (pi N b.1) a.2 c.1,
        symMul_omegaBar_zero_right N h2 hc a.1 (pi N b.1) c.2,
        symMul_omegaBar_zero_right N h2 hc a.1 (pi N c.1) b.2,
        symMul_assoc N h2 hc a.1 b.1 c.1]
    · simp

/-- The polarised linear map `φ(x,u) = (x, π x + u)`. -/
def branch2Phi (N : LeftDeltaNovikov F δ α) :
    (α × V N) →ₗ[F] (α × V N) where
  toFun p := (p.1, pi N p.1 + p.2)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      abel
  map_smul' c p := by
    apply Prod.ext
    · simp
    · simp [map_smul]

@[simp]
lemma branch2Phi_apply (N : LeftDeltaNovikov F δ α) (p : α × V N) :
    branch2Phi N p = (p.1, pi N p.1 + p.2) := rfl

/-- The δ-derivation of the polarised envelope. -/
noncomputable def branch2DeltaDer (N : LeftDeltaNovikov F δ α) (h2 : 2 * δ = 1)
    (hc : SatisfiesCubic N) : DeltaDer (branch2Alg N h2 hc) δ where
  φ := branch2Phi N
  map_mul := by
    intro a b
    change branch2Phi N (branch2Mul N a b) =
      δ • (branch2Mul N (branch2Phi N a) b + branch2Mul N a (branch2Phi N b))
    apply Prod.ext
    · simp only [branch2Mul_apply, branch2Phi_apply]
      rw [Prod.smul_fst, Prod.fst_add]
      simp only [map_add, smul_add, add_assoc]
      rw [omegaBar_antisymm N (pi N a.1) (pi N b.1)]
      module_nf
      rw [mul_comm δ 2, h2]
      simp
    · simp only [branch2Phi_apply]
      rw [pi_branch2Mul_fst N h2 hc a b]
      simp

/-- The embedding `x ↦ (x,0)` of `N` into the polarised envelope. -/
def branch2Embedding (N : LeftDeltaNovikov F δ α) :
    α →ₗ[F] α × V N := LinearMap.inl F α (V N)

/-- Branch II: if `2 δ = 1`, every algebra satisfying the cubic identity is
differentially special. -/
theorem branch2_special {F : Type u} [Field F] {δ : F} {α : Type u}
    [AddCommGroup α] [Module F α] (h2 : 2 * δ = 1)
    (N : LeftDeltaNovikov F δ α) (hc : SatisfiesCubic N) : DiffSpecial N := by
  let A : CommAssocAlg F (α × V N) := branch2Alg N h2 hc
  let D : DeltaDer A δ := branch2DeltaDer N h2 hc
  let ι : α →ₗ[F] α × V N := branch2Embedding N
  refine ⟨α × V N, inferInstance, inferInstance, A, D, ι, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.fst h
  · intro x y
    apply Prod.ext
    · change (N.mul x) y = (branch2Mul N (x, 0) (branch2Phi N (y, 0))).1
      simp only [branch2Mul_apply, branch2Phi_apply, omegaBar_apply, map_zero,
        add_zero]
      rw [← symMul_add_skewMul N h2 x y]
    · change (0 : V N) = (branch2Mul N (x, 0) (branch2Phi N (y, 0))).2
      simp [branch2Mul_apply, branch2Phi_apply]

end DeltaNovikov
