import Mathlib

open Finset
open scoped BigOperators

abbrev OlairezCoordinates (n : ℕ) := ZMod n → ℝ

noncomputable def olairezLabel {n : ℕ} (i : ZMod n) : ℕ := (i - 1).val + 1

noncomputable def OlairezLabels (n : ℕ) := {a : ℕ // 1 ≤ a ∧ a ≤ n}

noncomputable def olairezReflection {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n) where
  toFun i := a - i
  invFun i := a - i
  left_inv i := sub_sub_cancel a i
  right_inv i := sub_sub_cancel a i

noncomputable def olairezS1 (n : ℕ) : Equiv.Perm (ZMod n) := olairezReflection 3

noncomputable def olairezS2 (n : ℕ) : Equiv.Perm (ZMod n) := olairezReflection 2

noncomputable def olairezGroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  Subgroup.closure {olairezS1 n, olairezS2 n}

noncomputable def olairezAct {n : ℕ} (g : Equiv.Perm (ZMod n))
    (x : OlairezCoordinates n) : OlairezCoordinates n :=
  fun i => x (g.symm i)

noncomputable def olairezRho (n : ℕ) : OlairezCoordinates n :=
  fun i => olairezLabel i

noncomputable def olairezCenter (n : ℕ) : OlairezCoordinates n :=
  fun _ => ((n : ℝ) + 1) / 2

noncomputable def olairezR {n : ℕ} (j : ZMod n) : OlairezCoordinates n :=
  fun i => olairezRho n (i + j - 1)

noncomputable def olairezF {n : ℕ} (j : ZMod n) : OlairezCoordinates n :=
  fun i => (n : ℝ) + 1 - olairezR j i

noncomputable def olairezOrbit (n : ℕ) : Set (OlairezCoordinates n) :=
  {x | ∃ g ∈ olairezGroup n, olairezAct g (olairezRho n) = x}

noncomputable def olairezQ (n : ℕ) : Set (OlairezCoordinates n) :=
  convexHull ℝ (olairezOrbit n)

noncomputable def olairezSumZero (n : ℕ) [NeZero n] : Submodule ℝ (OlairezCoordinates n) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x i + y i) = 0
    rw [sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, c * x i = 0
    rw [← mul_sum, hx, mul_zero]

noncomputable def olairezPlane (n : ℕ) [NeZero n] :
    AffineSubspace ℝ (OlairezCoordinates n) :=
  AffineSubspace.mk' (olairezCenter n) (olairezSumZero n)

noncomputable def olairezCenterPoint (n : ℕ) [NeZero n] : olairezPlane n :=
  ⟨olairezCenter n, AffineSubspace.self_mem_mk' _ _⟩

instance (n : ℕ) [NeZero n] : Nonempty (olairezPlane n) :=
  ⟨olairezCenterPoint n⟩

noncomputable def olairezHull (n : ℕ) [NeZero n] : Set (olairezPlane n) :=
  (olairezPlane n).subtype ⁻¹' olairezQ n

/-- Real affine bijections preserving the indicated subset, with composition. -/
noncomputable def olairezStabilizer {P V : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (s : Set P) : Subgroup (P ≃ᵃ[ℝ] P) where
  carrier := {f | f '' s = s}
  one_mem' := Set.image_id s
  mul_mem' {f g} hf hg := by
    change f '' s = s at hf
    change g '' s = s at hg
    change (f ∘ g) '' s = s
    calc
      (f ∘ g) '' s = f '' (g '' s) := (Set.image_image (⇑f) (⇑g) s).symm
      _ = s := by rw [hg, hf]
  inv_mem' {f} hf := by
    change f '' s = s at hf
    change f.symm '' s = s
    calc
      f.symm '' s = f.symm '' (f '' s) := congrArg _ hf.symm
      _ = s := by
        rw [Set.image_image]
        simp

/-- The two real unit scalars with square one. -/
noncomputable def OlairezSigns : Subgroup ℝˣ := (powMonoidHom 2 : ℝˣ →* ℝˣ).ker

noncomputable def olairezSignScalar (e : OlairezSigns) : ℝ := ((e : ℝˣ) : ℝ)

noncomputable def olairezNegativeSign : OlairezSigns := ⟨-1, by
  change (-1 : ℝˣ) ^ 2 = 1
  apply Units.ext
  norm_num⟩

/-- Question 6.2 for the intrinsic affine hull of the original dihedral orbit. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    letI : NeZero n := ⟨by omega⟩
    affineSpan ℝ (olairezQ n) = olairezPlane n ∧
    (∀ x : OlairezCoordinates n,
      x ∈ olairezPlane n ↔ ∑ i, x i = (n : ℝ) * ((n : ℝ) + 1) / 2) ∧
    (∃ E : (Equiv.Perm (OlairezLabels n) × OlairezSigns) ≃*
        olairezStabilizer (olairezHull n),
      (∀ (g : Equiv.Perm (OlairezLabels n) × OlairezSigns) (a : OlairezLabels n),
        ∃ x y : olairezPlane n,
          x.val = olairezR (a.val : ZMod n) ∧
          y.val = olairezF (a.val : ZMod n) ∧
          ((E g).val x).val = olairezCenter n +
            olairezSignScalar g.2 • (olairezR ((g.1 a).val : ZMod n) - olairezCenter n) ∧
          ((E g).val y).val = olairezCenter n +
            olairezSignScalar g.2 • (olairezF ((g.1 a).val : ZMod n) - olairezCenter n)) ∧
      (∀ x : olairezPlane n,
        ((E (1, olairezNegativeSign)).val x).val = (2 : ℝ) • olairezCenter n - x.val)) ∧
    (∀ T : olairezStabilizer (olairezHull n),
      T.val (olairezCenterPoint n) = olairezCenterPoint n) ∧
    Nat.card (olairezStabilizer (olairezHull n)) = 2 * Nat.factorial n
