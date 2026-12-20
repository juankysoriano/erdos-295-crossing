/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Transfer

/-! Integer linear form transfer.

The inputs amount to a lower bound P on the denominator of H and
one small positive value uH−v with an explicit size comparison.
The construction of u and v is in the article.
-/

namespace Crossing
open Finset
noncomputable section

def DenAtLeast (H P : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ w : ℤ, (d : ℝ)*H = (w : ℝ) → P ≤ d

/-- The signed rational perturbation in Lemma 2 with arbitrary real cutoffs. -/
theorem signed_transfer {H P K C : ℝ} (u v : ℤ)
    (hp : 0 < P) (hd : DenAtLeast H P)
    (lo : |(u : ℝ)| * C / P < (u : ℝ)*H - v)
    (hi : K * ((u : ℝ)*H - v + |(u : ℝ)| * C / P) < 1) :
    ∀ D Y : ℕ, ∀ A : ℤ, 0 < D → (D : ℝ) ≤ K → |(A : ℝ)| * D ≤ C → 0 < Y →
      ∀ z : ℤ, (D : ℝ) * (H + (A : ℝ) / Y) ≠ (z : ℝ) := by
  intro D Y A hD hK hA hY z heq
  have hk : 0 ≤ K := le_trans (by positivity) hK
  have hd' : (0 : ℝ) < D := by positivity
  have hy : (0 : ℝ) < Y := by positivity
  have hp' : P ≤ (Y : ℝ)*D := by
    have hc : ((Y * D : ℕ) : ℝ) * H = (((Y : ℤ)*z - (D : ℤ)*A : ℤ) : ℝ) := by
      push_cast
      have aux := congrArg (fun x : ℝ => (Y : ℝ) * x) heq
      field_simp at aux
      linarith
    simpa using hd _ (Nat.mul_pos hY hD) _ hc
  have he : |(u : ℝ) * ((A : ℝ) / Y)| ≤ |(u : ℝ)| * C / P := by
    rw [abs_mul,abs_div,abs_of_pos hy,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [div_le_div_iff₀ hy hp]
    calc
      _ ≤ |(A : ℝ)| * (Y * D : ℝ) := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
      _ = |(A : ℝ)| * D * Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hy.le
  have he' := abs_le.mp he
  let j := u*z - D*v
  have jeq : (j : ℝ) = D * ((u : ℝ)*H - v + (u : ℝ)*((A : ℝ) / Y)) := by
    dsimp [j]
    push_cast
    rw [← heq]
    ring
  have pos : (0 : ℝ) < j := jeq ▸ by
    exact mul_pos hd' (by linarith only [lo,he'.1])
  have small : (j : ℝ) < 1 := by
    rw [jeq]
    exact lt_of_le_of_lt (mul_le_mul hK
      (add_le_add_right he'.2 _) (by linarith only [lo,he'.1]) hk) hi
  have jpos : (0 : ℤ) < j := by exact_mod_cast pos
  have jsmall : j < (1 : ℤ) := by exact_mod_cast small
  omega

theorem form_transfer {H P : ℝ} {K : ℕ} (u v : ℤ)
    (hp : 0 < P) (hd : DenAtLeast H P)
    (lo : |(u : ℝ)| * K / P < (u : ℝ)*H - v)
    (hi : (K : ℝ) * ((u : ℝ)*H - v + |(u : ℝ)| * K / P) < 1) :
    Separated H K := by
  intro D A Y hD hK hA hY z heq
  have bound : |(((A : ℤ) : ℝ))| * D ≤ (K : ℝ) := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (A : ℝ))]
    exact (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hA)).trans
      (Nat.cast_le.mpr hK)
  apply signed_transfer u v hp hd lo hi D Y A hD (Nat.cast_le.mpr hK) bound hY z
  simpa using heq

/-- This is the complete finite implication used for a large start N. -/
theorem exclude_via_form {N b K : ℕ} {S : Finset ℕ} {P : ℝ}
    (h : FirstAt N b) (r : Represents N S) (u v : ℤ)
    (hp : 0 < P) (hd : DenAtLeast (mass (Icc N b)) P)
    (lo : |(u : ℝ)| * K / P < (u : ℝ)*mass (Icc N b) - v)
    (hi : (K : ℝ) * ((u : ℝ)*mass (Icc N b) - v + |(u : ℝ)| * K / P) < 1)
    (cut : ∀ t : ℕ, t*(t-1) < 2*b → (2*b)^(2*t) ≤ K) :
    S.card ≠ (Icc N b).card := by
  apply exclude_first h _ r
  intro t ht D A Y pos low
  exact form_transfer u v hp hd lo hi D A Y pos (low.trans (cut t ht))

end
end Crossing
