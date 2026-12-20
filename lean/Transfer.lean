/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Crossing
open Finset
noncomputable section

/-!
A finite implication used in the proof. The analytic input is the predicate
'Separated'. No estimate on primes or on a contour integral is assumed by
the definitions of a representation and a crossing.
-/

def mass (S : Finset ℕ) : ℝ := ∑ d ∈ S, 1 / (d : ℝ)

def Represents (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, N ≤ i) ∧ mass S = 1

def FirstAt (N b : ℕ) : Prop :=
  0 < N ∧ N ≤ b ∧ 1 ≤ mass (Icc N b) ∧ mass (Icc N b) < 1 + 1 / (b : ℝ)

/-- No denominator D up to K clears the block with zero or one extra term. -/
def Separated (H : ℝ) (K : ℕ) : Prop :=
  ∀ D A Y : ℕ, 0 < D → D ≤ K → A ≤ 1 → 0 < Y →
    ∀ z : ℤ, (D : ℝ) * (H + (A : ℝ) / (Y : ℝ)) ≠ (z : ℝ)

variable {N b U K c : ℕ} {S : Finset ℕ}

theorem difference (I S : Finset ℕ) :
    mass I + mass (S \ I) = mass S + mass (I \ S) := by
  have h : mass (I \ S) + mass (I ∩ S) = mass I := by
    unfold mass
    simpa using sum_sdiff (f := fun i : ℕ => 1 / (i : ℝ)) (inter_subset_left (s₁ := I) (s₂ := S))
  have g : mass (S \ I) + mass (I ∩ S) = mass S := by
    unfold mass
    simpa using sum_sdiff (f := fun i : ℕ => 1 / (i : ℝ)) (inter_subset_right (s₁ := I) (s₂ := S))
  linarith

theorem edit_count (I : Finset ℕ) (h : S.card = I.card+c) :
    (S \ I).card = (I \ S).card+c := by
  have u := card_sdiff_add_card_inter I S
  have v := card_sdiff_add_card_inter S I
  rw [inter_comm S I] at v
  omega

theorem omitted (h : FirstAt N b) (i : ℕ) (hi : i ∈ Icc N b \ S) :
    0 < i ∧ i ≤ b :=
  let v := mem_Icc.mp (mem_sdiff.mp hi).1
  ⟨h.1.trans_le v.1,v.2⟩

theorem inserted (r : Represents N S) (i : ℕ) (hi : i ∈ S \ Icc N b) : b < i := by
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hi
  exact lt_of_not_ge (fun h => ho (mem_Icc.mpr ⟨r.1 i hs,h⟩))

theorem charge (h : FirstAt N b) (r : Represents N S)
    (len : S.card = (Icc N b).card+c) :
    (∑ i ∈ Icc N b \ S, (1 / (i : ℝ) - 1 / (b : ℝ))) +
    (∑ i ∈ S \ Icc N b, (1 / (b : ℝ) - 1 / (i : ℝ))) <
      ((c : ℝ) + 1) / (b : ℝ) := by
  have hs := difference (Icc N b) S
  rw [r.2] at hs
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,edit_count _ len,Nat.cast_add]
  unfold mass at hs
  have hc := h.2.2.2
  unfold mass at hc
  rw [add_div,(show (c : ℝ) / b = c * (1 / (b : ℝ)) by ring)]
  linarith

/-- Distinct integers under b lose at least the sum of the first t gaps. -/
theorem sum_gaps (E : Finset ℕ) (h : ∀ i ∈ E, i ≤ b) :
    (E.card : ℝ) * (E.card - 1 : ℝ) ≤ 2 * ∑ i ∈ E, ((b : ℝ) - i) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · let i := E.min' ne
      have hi : i ∈ E := E.min'_mem ne
      have sub : E.erase i ⊆ Icc (i+1) b := by
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hmin : i ≤ j := E.min'_le j hj'
        exact mem_Icc.mpr ⟨by omega,h j hj'⟩
      have hw := card_le_card sub
      rw [Nat.card_Icc] at hw
      have hx := h i hi
      have he : (E.erase i).card + 1 = E.card := card_erase_add_one hi
      have hgap : ((E.erase i).card : ℝ) + i ≤ (b : ℝ) := by
        exact_mod_cast (show (E.erase i).card + i ≤ b by omega)
      have hrec := ih (E.erase i) (erase_ssubset hi) (fun j hj => h j (mem_erase.mp hj).2)
      rw [← sum_erase_add _ _ hi,← he,Nat.cast_add,Nat.cast_one]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

theorem gap_inequality {i : ℕ} (hi : 0 < i) (hib : i ≤ b) :
    (b : ℝ) - i ≤ (b : ℝ)^2 * (1 / (i : ℝ) - 1 / (b : ℝ)) := by
  have hb : 0 < b := hi.trans_le hib
  have hr : (0 : ℝ) < i := by positivity
  have hb' : (0 : ℝ) < b := by positivity
  field_simp
  nlinarith [sq_nonneg ((b : ℝ) - i)]

/-- The omitted count t satisfies t(t−1) < 2b(c+1). -/
theorem edit_budget (h : FirstAt N b) (r : Represents N S)
    (len : S.card = (Icc N b).card+c) :
    (Icc N b \ S).card * ((Icc N b \ S).card - 1) < 2*b*(c+1) := by
  let E := Icc N b \ S
  have hb : 0 < b := h.1.trans_le h.2.1
  have hb' : (0 : ℝ) < b := by positivity
  have ins : 0 ≤ ∑ i ∈ S \ Icc N b, (1 / (b : ℝ) - 1 / (i : ℝ)) := by
    refine sum_nonneg fun i hi => sub_nonneg.mpr (one_div_le_one_div_of_le hb' ?_)
    exact_mod_cast (inserted r i hi).le
  have hc := lt_of_le_of_lt (le_add_of_nonneg_right ins) (charge h r len)
  have gaps := sum_gaps E (fun i hi => (omitted h i hi).2)
  have weighted : (∑ i ∈ E, ((b : ℝ) - i)) ≤
      (b : ℝ)^2 * ∑ i ∈ E, (1 / (i : ℝ) - 1 / (b : ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => gap_inequality (omitted h i hi).1 (omitted h i hi).2)
  have last : (b : ℝ)^2 * (∑ i ∈ E, (1 / (i : ℝ) - 1 / (b : ℝ))) <
      b * ((c : ℝ)+1) := by
    have hu := mul_lt_mul_of_pos_left hc (sq_pos_of_pos hb')
    rwa [show (b : ℝ)^2 * ((↑c + 1) / ↑b) = b * ((c : ℝ) + 1) by field_simp] at hu
  by_cases pos : 1 ≤ E.card
  · have zz : (E.card : ℝ) * (↑(E.card-1) : ℝ) < 2*b*((c : ℝ)+1) := by
      rw [Nat.cast_sub pos,Nat.cast_one]
      linarith
    exact_mod_cast zz
  · change E.card * (E.card - 1) < 2*b*(c+1)
    rw [show E.card-1 = 0 by omega, mul_zero]
    positivity

/-- Two terms above 2b already use up the entire budget when c = 0. -/
theorem one_large (h : FirstAt N b) (r : Represents N S)
    (len : S.card = (Icc N b).card) :
    ((S \ Icc N b).filter (fun i => 2*b < i)).card ≤ 1 := by
  have hb : 0 < b := h.1.trans_le h.2.1
  have hb' : (0 : ℝ) < b := by positivity
  have loss : 0 ≤ ∑ i ∈ Icc N b \ S, (1 / (i : ℝ) - 1 / (b : ℝ)) := by
    refine sum_nonneg fun i hi => ?_
    have he := omitted h i hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast he.1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hi' (by exact_mod_cast he.2))
  have small := lt_of_le_of_lt (le_add_of_nonneg_left loss) (charge (c := 0) h r len)
  rw [Nat.cast_zero,zero_add] at small
  by_contra! hmany
  obtain ⟨i,hi,j,hj,dij⟩ := one_lt_card.mp hmany
  obtain ⟨hi',hii⟩ := mem_filter.mp hi
  obtain ⟨hj',hjj⟩ := mem_filter.mp hj
  have sub : ({i,j} : Finset ℕ) ⊆ S \ Icc N b := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi'
    · exact hj'
  have upper := sum_le_sum_of_subset_of_nonneg
      (f := fun k : ℕ => 1 / (b : ℝ) - 1 / (k : ℝ)) sub (by
        intro k hk _
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hb' (by exact_mod_cast (inserted r k hk).le)))
  rw [sum_pair dij] at upper
  have hi2 : 1 / (i : ℝ) ≤ 1 / (2 * b : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hii.le)
  have hj2 : 1 / (j : ℝ) ≤ 1 / (2 * b : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjj.le)
  have heq : 2 * (1 / (2 * b : ℝ)) = 1 / (b : ℝ) := by ring
  linarith only [heq,hi2,hj2,upper,small]

/-- A common multiple clears the entire reciprocal sum. -/
theorem clear_mass (E : Finset ℕ) {D : ℕ} (h : ∀ i ∈ E, 0 < i)
    (divs : ∀ i ∈ E, i ∣ D) :
    (D : ℝ) * mass E = ↑(∑ i ∈ E, D / i) := by
  unfold mass
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : 0 < (i : ℝ) := by exact_mod_cast h i hi
  rw [mul_one_div,div_eq_iff hi'.ne']
  exact_mod_cast (Nat.div_mul_cancel (divs i hi)).symm

/-- Any rational expression for the far terms gives a denominator from
just the omissions and the bounded insertions. -/
theorem tail_product (h : FirstAt N b) (r : Represents N S)
    (T : Finset ℕ) (ht : T ⊆ S \ Icc N b) :
    ∃ D : ℕ, 0 < D ∧ D = (∏ i ∈ Icc N b \ S, i) * (∏ i ∈ T, i) ∧
      ∃ z : ℤ, (D : ℝ) * (mass (Icc N b) + mass ((S \ Icc N b) \ T)) = (z : ℝ) := by
  let E := Icc N b \ S
  let D := (∏ i ∈ E, i) * (∏ i ∈ T, i)
  have he : ∀ i ∈ E, 0 < i := fun i hi => (omitted h i hi).1
  have hu : ∀ i ∈ T, 0 < i := fun i hi => (h.1.trans_le h.2.1).trans (inserted r i (ht hi))
  have ce := clear_mass E (D := D) he (fun i hi =>
    dvd_mul_of_dvd_left (dvd_prod_of_mem id hi) _)
  have ct := clear_mass T (D := D) hu (fun i hi =>
    dvd_mul_of_dvd_right (dvd_prod_of_mem id hi) _)
  have hdiff := difference (Icc N b) S
  rw [r.2] at hdiff
  have hsum : mass ((S \ Icc N b) \ T) + mass T = mass (S \ Icc N b) :=
    sum_sdiff (f := fun i : ℕ => 1 / (i : ℝ)) ht
  have bal : mass (Icc N b) + mass ((S \ Icc N b) \ T) = 1 + mass E - mass T := by
    dsimp [E]
    linarith
  refine ⟨D,mul_pos (prod_pos he) (prod_pos hu),rfl,
    (D : ℤ) + ↑(∑ i ∈ E, D / i) - ↑(∑ i ∈ T, D / i),?_⟩
  rw [bal,mul_sub,mul_add,mul_one,ce,ct]
  push_cast
  rfl

theorem one_term (T : Finset ℕ) (hp : ∀ i ∈ T, 0 < i) (hs : T.card ≤ 1) :
    ∃ A Y : ℕ, A ≤ 1 ∧ 0 < Y ∧ mass T = (A : ℝ) / (Y : ℝ) := by
  by_cases ne : T.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have eq : T = {i} := by
      ext k
      exact ⟨fun hk => mem_singleton.mpr (card_le_one.mp hs k hk i hi),
        fun hk => (mem_singleton.mp hk).symm ▸ hi⟩
    exact ⟨1,i,le_rfl,hp i hi,by simp [mass,eq]⟩
  · exact ⟨0,1,by decide,by decide,by simp [mass,not_nonempty_iff_eq_empty.mp ne]⟩

/-- If the cost of all edits of size at most U is below the denominator
threshold, the far part contains at least two distinct integers. -/
theorem two_large (h : FirstAt N b) (r : Represents N S)
    (hu : b ≤ U) (sep : Separated (mass (Icc N b)) K)
    (low : (∏ i ∈ Icc N b \ S, i) *
      (∏ i ∈ (S \ Icc N b).filter (fun j => j ≤ U), i) ≤ K) :
    1 < ((S \ Icc N b).filter (fun i => U < i)).card := by
  let T := (S \ Icc N b).filter (fun j => j ≤ U)
  have ht : T ⊆ S \ Icc N b := filter_subset _ _
  obtain ⟨D,hd,eq,z,hz⟩ := tail_product h r T ht
  have far : (S \ Icc N b) \ T = (S \ Icc N b).filter (fun i => U < i) := by
    ext i
    simp only [T,mem_sdiff,mem_filter]
    grind
  have hp : ∀ i ∈ (S \ Icc N b).filter (fun i => U < i), 0 < i := by
    intro i hi
    exact (h.1.trans_le (h.2.1.trans hu)).trans (mem_filter.mp hi).2
  by_contra! hsmall
  obtain ⟨A,Y,ha,hy,hs⟩ := one_term _ hp hsmall
  rw [far,hs] at hz
  exact sep D A Y hd (eq.trans_le low) ha hy z hz

/-- Finite form of the first-length exclusion. The only analytic
hypothesis is separation against denominators up to an explicit power.
The quantifier uses the quadratic edit budget proved above. -/
theorem exclude_first (h : FirstAt N b)
    (sep : ∀ t : ℕ, t*(t-1) < 2*b →
      Separated (mass (Icc N b)) ((2*b)^(2*t)))
    (r : Represents N S) : S.card ≠ (Icc N b).card := by
  intro len
  let E := Icc N b \ S
  let F := S \ Icc N b
  let T := F.filter (fun i => i ≤ 2*b)
  have hb : 0 < b := h.1.trans_le h.2.1
  have hcount : F.card = E.card := edit_count (c := 0) _ len
  have hec : E.card * (E.card-1) < 2*b := by
    simpa [E] using edit_budget (c := 0) h r len
  have cap : (∏ i ∈ E, i) * (∏ i ∈ T, i) ≤ (2*b)^(2*E.card) := by
    calc
      _ ≤ (2*b)^E.card * (2*b)^T.card := by
        apply Nat.mul_le_mul
        · exact prod_le_pow_card E id _ fun i hi => (omitted h i hi).2.trans (by omega)
        · exact prod_le_pow_card T id _ fun i hi => (mem_filter.mp hi).2
      _ = (2*b)^(E.card+T.card) := (pow_add _ _ _).symm
      _ ≤ _ := by
        have htf : T.card ≤ F.card := card_le_card (filter_subset _ _)
        exact pow_le_pow_right₀ (by omega) (by omega)
  exact (not_lt.mpr (one_large h r len)) (two_large (U := 2*b) h r
    (by omega) (sep E.card hec) cap)

end
end Crossing
