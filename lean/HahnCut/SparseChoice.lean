import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Choosing one generator in each prescribed infinite subset of an Archimedean
component, and protecting bounded-length sums on cofinite sets of indices. -/

open Finset
open scoped Classical

namespace SparseChoice

noncomputable def weight (x : ℕ → ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (a i : ℝ) * x i

def Separated (x : ℕ → ℝ) : Prop :=
  ∀ n (a b : ℕ → ℕ), (∀ i ≤ n, a i ≤ n) → (∀ i ≤ n, b i ≤ n) →
    weight x a (n+1) = weight x b (n+1) → a n = b n

abbrev Row (n : ℕ) := Fin (n+1) → Fin (n+1)

noncomputable def partWeight (n : ℕ) (x : Fin n → ℝ) (v : Row n) : ℝ :=
  ∑ i ∈ range n, if h : i < n then
    ((v ⟨i,Nat.lt_succ_of_lt h⟩).val : ℝ) * x ⟨i,h⟩ else 0

noncomputable def badValue (n : ℕ) (x : Fin n → ℝ) (w : Row n × Row n) : ℝ :=
  (partWeight n x w.2 - partWeight n x w.1) /
    (((w.1 (Fin.last n)).val : ℝ) - ((w.2 (Fin.last n)).val : ℝ))

def rowOf {n : ℕ} (a : ℕ → ℕ) (h : ∀ i ≤ n, a i ≤ n) : Row n :=
  fun i => ⟨a i.val, Nat.lt_succ_of_le (h i.val (Nat.le_of_lt_succ i.isLt))⟩

theorem partWeight_row (x : ℕ → ℝ) (a : ℕ → ℕ) {n : ℕ} (h : ∀ i ≤ n, a i ≤ n) :
    partWeight n (fun i => x i.val) (rowOf a h) = weight x a n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]
  rfl

theorem separated_of_avoids (x : ℕ → ℝ) (hx : ∀ n,
    x n ∉ univ.image (badValue n (fun i => x i.val))) : Separated x := by
  intro n a b ha hb e
  by_contra h
  apply hx n
  refine mem_image.mpr ⟨(rowOf a ha, rowOf b hb), mem_univ _, ?_⟩
  unfold badValue
  change (partWeight n (fun i => x i.val) (rowOf b hb) -
    partWeight n (fun i => x i.val) (rowOf a ha)) / ((a n : ℝ) - (b n : ℝ)) = x n
  rw [partWeight_row, partWeight_row, div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast h))]
  have he : weight x a n + (a n : ℝ) * x n = weight x b n + (b n : ℝ) * x n := by
    simpa only [weight,sum_range_succ] using e
  rw [mul_sub, mul_comm (x n), mul_comm (x n)]
  linarith

/-- At each index one may choose from any set surviving every finite deletion. -/
theorem choose_separated (T : ℕ → Set ℝ)
    (hT : ∀ n (s : Finset ℝ), ∃ t ∈ T n, t ∉ s) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ T n) ∧ Separated x := by
  let pick (n : ℕ) (x : Fin n → ℝ) :=
    Classical.choose (hT n (univ.image (badValue n x)))
  let y (n : ℕ) : ℝ := Nat.strongRecOn' (P := fun _ => ℝ) n
    (fun k f => pick k (fun i => f i.val i.isLt))
  have hy (n : ℕ) : y n = pick n (fun i => y i.val) := by
    unfold y
    rw [Nat.strongRecOn'_beta]
  refine ⟨y, ?_, separated_of_avoids y ?_⟩
  · intro n
    rw [hy n]
    exact (Classical.choose_spec (hT n _)).1
  · intro n
    rw [hy n]
    exact (Classical.choose_spec (hT n _)).2

theorem size_bounds {x : ℕ → ℝ} (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2)
    (a : ℕ → ℕ) (n : ℕ) :
    ((∑ i ∈ range n, a i : ℕ) : ℝ) ≤ weight x a n ∧
      weight x a n ≤ 2 * ((∑ i ∈ range n, a i : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  constructor
  · exact sum_le_sum fun i _ => le_mul_of_one_le_right (Nat.cast_nonneg _) (hx i).1
  · apply sum_le_sum
    intro i _
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hx i).2 (Nat.cast_nonneg _)

theorem strip {x : ℕ → ℝ} (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) (hs : Separated x)
    (a b : ℕ → ℕ) (L : ℕ) (ha : ∀ i ≤ L, a i = 0)
    (n : ℕ) (ba : ∀ i < n, a i ≤ L) (bb : ∀ i < n, b i ≤ L)
    (he : weight x a n = weight x b n) : ∀ i < n, a i = b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : L ≤ n
    · have s := hs n a b (fun i hi => le_trans (ba i (by omega)) hn)
        (fun i hi => le_trans (bb i (by omega)) hn) he
      have e : weight x a n = weight x b n := by
        simp only [weight,sum_range_succ,s,add_left_inj] at he
        exact he
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact ih (fun j hj => ba j (by omega)) (fun j hj => bb j (by omega)) e i h
      · exact s
    · have z : weight x a (n+1) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [ha i (by have := mem_range.mp hi; omega)]
        simp
      have q := (size_bounds hx b (n+1)).1
      rw [← he,z] at q
      have zz : (∑ j ∈ range (n+1), b j) ≤ 0 := by exact_mod_cast q
      intro i hi
      have bi : b i ≤ ∑ j ∈ range (n+1), b j :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      rw [ha i (by omega)]
      omega

theorem protected_sum {x : ℕ → ℝ} (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) (hs : Separated x)
    (a b : ℕ → ℕ) (n M : ℕ) (hm : (∑ i ∈ range n, a i) ≤ M)
    (ha : ∀ i ≤ 2*M, a i = 0) (he : weight x a n = weight x b n) :
    ∀ i < n, a i = b i := by
  have h : ((∑ i ∈ range n, b i : ℕ) : ℝ) ≤ 2 * ((∑ i ∈ range n, a i : ℕ) : ℝ) :=
    (size_bounds hx b n).1.trans (he.ge.trans (size_bounds hx a n).2)
  have hb : (∑ i ∈ range n, b i) ≤ 2 * (∑ i ∈ range n, a i) := by exact_mod_cast h
  apply strip hx hs a b (2*M) ha n _ _ he
  · intro i hi
    have ai : a i ≤ ∑ j ∈ range n, a j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  · intro i hi
    have bi : b i ≤ ∑ j ∈ range n, b j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega

end SparseChoice
