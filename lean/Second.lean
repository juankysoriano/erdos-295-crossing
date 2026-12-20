/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Linear

/-! The second possible length.

A lower bound on the deficit at b−1 and the linear form bounds are
separate analytic inputs. The finite argument does not require the
original list to agree with the consecutive block at any index.
-/
namespace Crossing
open Finset
noncomputable section

variable {N b U K : ℕ} {S T : Finset ℕ}

/-- The consecutive prefix maximizes the sum at its length. -/
theorem prefix_bound (h : FirstAt N b) (ht : ∀ i ∈ T, N ≤ i)
    (len : T.card ≤ (Icc N (b-1)).card) :
    mass T ≤ mass (Icc N (b-1)) := by
  let I := Icc N (b-1)
  have hn := h.1
  have hb : 0 < b := hn.trans_le h.2.1
  have hb' : (0 : ℝ) < b := by positivity
  have count : (T \ I).card ≤ (I \ T).card := by
    have u := card_sdiff_add_card_inter I T
    have v := card_sdiff_add_card_inter T I
    rw [inter_comm T I] at v
    change T.card ≤ I.card at len
    omega
  have cmp : mass (T \ I) ≤ mass (I \ T) := by
    calc
      _ ≤ ∑ _ ∈ T \ I, 1 / (b : ℝ) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hit,hii⟩ := mem_sdiff.mp hi
        have hmin := ht i hit
        have hib : b ≤ i := by
          by_contra! hsmall
          exact hii (mem_Icc.mpr ⟨hmin,by omega⟩)
        exact one_div_le_one_div_of_le hb' (by exact_mod_cast hib)
      _ ≤ ∑ _ ∈ I \ T, 1 / (b : ℝ) := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hlo,hup⟩ := mem_Icc.mp (mem_sdiff.mp hi).1
        exact one_div_le_one_div_of_le
          (by exact_mod_cast (hn.trans_le hlo))
          (by exact_mod_cast (show i ≤ b by omega))
  change mass T ≤ mass I
  linarith only [cmp,difference I T]

/-- If the removed terms cost less than the deficit, the rest must have
at least the crossing length. -/
theorem after_removing (h : FirstAt N b) (r : Represents N S)
    (sub : T ⊆ S) (small : mass (Icc N (b-1)) + mass T < 1) :
    (Icc N b).card + T.card ≤ S.card := by
  have hn := h.1
  have hnb := h.2.1
  have eq : mass (S \ T) + mass T = 1 :=
    (sum_sdiff (f := fun i : ℕ => 1 / (i : ℝ)) sub).trans r.2
  have cnt := card_sdiff_add_card_eq_card sub
  by_contra! hyp
  have size : (S \ T).card ≤ (Icc N (b-1)).card := by
    rw [Nat.card_Icc] at hyp ⊢
    omega
  have upper := prefix_bound h (T := S \ T)
    (fun i hi => r.1 i (mem_sdiff.mp hi).1) size
  linarith only [eq,upper,small]

/-- Separation for the edited sum forces two large terms, while a
deficit bound prevents them from completing a shorter prefix. -/
theorem two_extra (h : FirstAt N b) (r : Represents N S)
    (hu : b ≤ U) (deficit : mass (Icc N (b-1)) + 2 / (U : ℝ) < 1)
    (sep : Separated (mass (Icc N b)) K)
    (low : (∏ i ∈ Icc N b \ S, i) *
      (∏ i ∈ (S \ Icc N b).filter (fun j => j ≤ U), i) ≤ K) :
    (Icc N b).card + 2 ≤ S.card := by
  obtain ⟨i,hi,j,hj,dij⟩ := one_lt_card.mp (two_large h r hu sep low)
  obtain ⟨his,hui⟩ := mem_filter.mp hi
  obtain ⟨hjs,huj⟩ := mem_filter.mp hj
  have sub : ({i,j} : Finset ℕ) ⊆ S := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact (mem_sdiff.mp his).1
    · exact (mem_sdiff.mp hjs).1
  have hu' : 0 < U := (h.1.trans_le h.2.1).trans_le hu
  have hur : (0 : ℝ) < U := by positivity
  have hi' : 1 / (i : ℝ) ≤ 1 / (U : ℝ) :=
    one_div_le_one_div_of_le hur (by exact_mod_cast hui.le)
  have hj' : 1 / (j : ℝ) ≤ 1 / (U : ℝ) :=
    one_div_le_one_div_of_le hur (by exact_mod_cast huj.le)
  have small : mass (Icc N (b-1)) + mass {i,j} < 1 := by
    rw [show mass {i,j} = 1 / (i : ℝ) + 1 / (j : ℝ) from sum_pair dij]
    rw [show 2 / (U : ℝ) = 1 / (U : ℝ) + 1 / (U : ℝ) by ring] at deficit
    exact lt_of_le_of_lt (add_le_add_right (add_le_add hi' hj') _) deficit
  simpa [dij] using after_removing h r sub small

/-- Finite implication at a given start. The cut is polynomial in the
application. Its power below comes from the quadratic edit budget. -/
theorem exclude_second (h : FirstAt N b) (r : Represents N S)
    (hu : b ≤ U) (deficit : mass (Icc N (b-1)) + 2 / (U : ℝ) < 1)
    (sep : Separated (mass (Icc N b)) K)
    (cut : ∀ t : ℕ, t*(t-1) < 2*b*(1+1) → U^(2*t+1) ≤ K) :
    S.card ≠ (Icc N b).card + 1 := by
  intro len
  let E := Icc N b \ S
  let F := S \ Icc N b
  let T := F.filter (fun i => i ≤ U)
  have hp : 0 < U := (h.1.trans_le h.2.1).trans_le hu
  have hcount : F.card = E.card + 1 := edit_count (c := 1) _ len
  have hec := edit_budget (c := 1) h r len
  have cap : (∏ i ∈ E, i) * (∏ i ∈ T, i) ≤ K := by
    calc
      _ ≤ U^E.card * U^T.card := by
        apply Nat.mul_le_mul
        · exact prod_le_pow_card E id _ fun i hi => (omitted h i hi).2.trans hu
        · exact prod_le_pow_card T id _ fun i hi => (mem_filter.mp hi).2
      _ = U^(E.card+T.card) := (pow_add _ _ _).symm
      _ ≤ U^(2*E.card+1) := by
        have htf : T.card ≤ F.card := card_le_card (filter_subset _ _)
        exact pow_le_pow_right₀ hp (by omega)
      _ ≤ _ := cut E.card hec
  have bound := two_extra h r hu deficit sep cap
  omega

end
end Crossing
