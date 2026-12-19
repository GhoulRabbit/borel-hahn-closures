import HahnCut.CutTest
import Mathlib.SetTheory.Ordinal.NaturalOps

/-! Ordinary addition at block boundaries, and natural addition across the
two kinds of pieces in the mixed-rank estimate. -/

open Order Ordinal
open scoped Ordinal NaturalOps

namespace MixedRank

theorem small_remainder {k : Ordinal} (hk : k ≠ 0) (h : Principal (· ♯ ·) k)
    (t : Ordinal) : ∀ u < k, (k*t) ♯ u = k*t + u := by
  induction t using Ordinal.induction with
  | _ t iht =>
    intro u
    induction u using Ordinal.induction with
    | _ u ihu =>
      intro hu
      refine le_antisymm (nadd_le_iff.2 ⟨?_,?_⟩) (add_le_nadd _ _)
      · intro z hz
        have hq := (Ordinal.div_lt hk).2 hz
        have hr := Ordinal.mod_lt z hk
        calc
          z ♯ u = (k * (z/k) + z%k) ♯ u := by rw [Ordinal.div_add_mod]
          _ = k * (z/k) + (z%k ♯ u) := by
            rw [← iht _ hq _ hr, nadd_assoc, iht _ hq _ (h hr hu)]
          _ < k * succ (z/k) := by
            rw [mul_succ]
            exact (add_lt_add_iff_left _).2 (h hr hu)
          _ ≤ k*t := mul_le_mul_left' (succ_le_of_lt hq) k
          _ ≤ k*t+u := Ordinal.le_add_right _ _
      · intro z hz
        rw [ihu z hz (hz.trans hu)]
        exact (add_lt_add_iff_left _).2 hz

theorem next_block {k : Ordinal} (hk : k ≠ 0) (h : Principal (· ♯ ·) k)
    (t : Ordinal) : (k*t) ♯ k = k * succ t := by
  induction t using Ordinal.induction with
  | _ t ih =>
    rw [mul_succ]
    refine le_antisymm (nadd_le_iff.2 ⟨?_,?_⟩) (add_le_nadd _ _)
    · intro z hz
      have hq := (Ordinal.div_lt hk).2 hz
      have hr := Ordinal.mod_lt z hk
      calc
        z ♯ k = (k * (z/k) + z%k) ♯ k := by rw [Ordinal.div_add_mod]
        _ = k * succ (z/k) ♯ (z%k) := by
          rw [← small_remainder hk h _ _ hr,nadd_right_comm,ih _ hq]
        _ ≤ (k*t) ♯ (z%k) := nadd_le_nadd_right (mul_le_mul_left' (succ_le_of_lt hq) _) _
        _ = k*t + z%k := small_remainder hk h _ _ hr
        _ < k*t + k := (add_lt_add_iff_left _).2 hr
    · intro u hu
      rw [small_remainder hk h _ _ hu]
      exact (add_lt_add_iff_left _).2 hu

theorem finite_blocks {k : Ordinal} (hk : k ≠ 0) (h : Principal (· ♯ ·) k)
    (m n : ℕ) : (k*m) ♯ (k*n) = k*(↑(m+n : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, Nat.cast_succ, add_one_eq_succ,
        add_one_eq_succ, ← next_block hk h n, ← nadd_assoc,ih, next_block hk h]

theorem principal_power (a : Ordinal) : Principal (· ♯ ·) (ω ^ a) := by
  induction a using limitRecOn with
  | zero =>
    intro x y hx hy
    rw [opow_zero] at hx hy ⊢
    change x ♯ y < 1
    rw [Ordinal.lt_one_iff_zero.1 hx,Ordinal.lt_one_iff_zero.1 hy,nadd_zero]
    exact zero_lt_one
  | succ a ih =>
    intro x y hx hy
    obtain ⟨m,hm⟩ := lt_omega0_opow_succ.mp hx
    obtain ⟨n,hn⟩ := lt_omega0_opow_succ.mp hy
    have s := nadd_lt_nadd hm hn
    rw [finite_blocks (opow_pos _ omega0_pos).ne' ih] at s
    exact lt_trans s (omega0_opow_mul_nat_lt (lt_succ _) _)
  | isLimit a ha ih =>
    intro x y hx hy
    obtain ⟨i,hi,xi⟩ := (lt_opow_of_limit omega0_pos.ne' ha).1 hx
    obtain ⟨j,hj,yj⟩ := (lt_opow_of_limit omega0_pos.ne' ha).1 hy
    have h := max_lt hi hj
    have tx := xi.trans_le (opow_le_opow_right omega0_pos (le_max_left i j))
    have ty := yj.trans_le (opow_le_opow_right omega0_pos (le_max_right i j))
    exact (ih _ h tx ty).trans ((opow_lt_opow_iff_right one_lt_omega0).2 h)

theorem append_right (a b d : Ordinal) : (a ♯ b) + d ≤ a ♯ (b + d) := by
  induction d using limitRecOn with
  | zero => simp
  | succ d ih =>
    rw [add_succ, add_succ, nadd_succ]
    exact succ_le_succ ih
  | isLimit d hd ih =>
    apply ((isNormal_add_right _).limit_le hd).2
    exact fun i hi => (ih i hi).trans (nadd_le_nadd_left ((add_lt_add_iff_left _).2 hi).le _)

theorem mixed_step (a i b d : Ordinal) :
    ((ω ^ a * i ♯ b) ♯ ω ^ a) + d ≤ ω ^ a * succ i ♯ (b+d) := by
  rw [nadd_right_comm,next_block (opow_pos _ omega0_pos).ne' (principal_power a)]
  exact append_right _ _ _

/-- The lengths of successive discrete pieces are added in their original order. -/
theorem mixed_induction (a : Ordinal) (E D d : Ordinal → Ordinal)
    (zero : E 0 = 0) (inc : Monotone D)
    (ds : ∀ i, D (succ i) = D i + d i)
    (step : ∀ i, E (succ i) ≤ (E i ♯ ω ^ a) + d i)
    (lim : ∀ i, IsLimit i → ∀ u, (∀ j < i, E j ≤ u) → E i ≤ u)
    (t : Ordinal) : E t ≤ ω ^ a * t ♯ D t := by
  induction t using limitRecOn with
  | zero => rw [zero]; exact Ordinal.zero_le _
  | succ i ih =>
    rw [ds]
    exact (step i).trans ((add_le_add_right (nadd_le_nadd_right ih _) _).trans
      (mixed_step a i (D i) (d i)))
  | isLimit i hi ih =>
    apply lim i hi
    intro j hj
    exact (ih j hj).trans (nadd_le_nadd (mul_le_mul_left' hj.le _) (inc hj.le))

open HahnScales

theorem mixed_strict {a b i t d : Ordinal} (hi : i ≠ 0) (ha : a < b + ω ^ i)
    (ht : t < scale i) (hd : d < ω ^ (b + ω ^ i)) :
    ω ^ (ω ^ a * t ♯ d) < scale (b + ω ^ i) := by
  exact (opow_lt_opow_iff_right one_lt_omega0).2
    (principal_power _ (block_lt_iff.1 (below_tail hi ha ht)) hd)

theorem separated_runs {r i : Ordinal} (hr : r < scale i) :
    2 * r + 1 < scale i := by
  have two : (2 : Ordinal) < scale i := by
    have h : (2 : Ordinal) < ω := by
      simpa [← add_one_eq_succ,one_add_one_eq_two] using
        (succ_lt_of_isLimit isLimit_omega0).2 one_lt_omega0
    exact h.trans_le (scale_ge _)
  have one := one_lt_omega0.trans_le (scale_ge i)
  exact principal_add_omega0_opow _ (principal_mul_omega0_opow_opow _ two hr) one

end MixedRank
