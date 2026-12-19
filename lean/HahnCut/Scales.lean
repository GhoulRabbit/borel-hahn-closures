import Mathlib.SetTheory.Ordinal.Principal

/-! Ordinal parameters for support cutoffs. Products are ordinary ordinal products. -/

open Order Ordinal
open scoped Ordinal

namespace HahnScales

noncomputable def scale (a : Ordinal) : Ordinal := ω ^ (ω ^ a)

noncomputable def block (a t : Ordinal) : Ordinal := ω ^ (ω ^ a * t)

def JumpClosed (d : Ordinal) : Prop :=
  ω < d ∧ ∀ a, scale a < d → scale (succ a) < d

theorem scale_zero : scale 0 = ω := by simp [scale]

theorem scale_lt {a b : Ordinal} : scale a < scale b ↔ a < b := by
  unfold scale
  rw [opow_lt_opow_iff_right one_lt_omega0, opow_lt_opow_iff_right one_lt_omega0]

theorem scale_ge (a : Ordinal) : ω ≤ scale a :=
  left_le_opow _ (opow_pos _ omega0_pos)

theorem scale_limit (a : Ordinal) : IsLimit (scale a) :=
  isLimit_opow_left isLimit_omega0 (opow_pos _ omega0_pos).ne'

theorem scale_bounds {d : Ordinal} (hd : ω ≤ d) :
    scale (log ω (log ω d)) ≤ d ∧ d < scale (succ (log ω (log ω d))) := by
  have hp : (1 : Ordinal) ≤ log ω d := by
    apply le_log_of_opow_le one_lt_omega0
    simpa using hd
  constructor
  · apply (opow_le_iff_le_log one_lt_omega0 (omega0_pos.trans_le hd).ne').2
    exact opow_log_le_self ω (zero_lt_one.trans_le hp).ne'
  · apply lt_of_not_ge
    intro h
    exact not_le_of_gt (lt_opow_succ_log_self one_lt_omega0 (log ω d))
      (le_log_of_opow_le one_lt_omega0 h)

theorem jump_iff {d : Ordinal} (hd : ω ≤ d) :
    JumpClosed d ↔ ∃ l, IsLimit l ∧ d = scale l := by
  constructor
  · rintro ⟨big, step⟩
    let l := log ω (log ω d)
    have b := scale_bounds hd
    have eq : d = scale l := by
      apply le_antisymm _ b.1
      exact le_of_not_gt (fun h => not_le_of_gt b.2 (step l h).le)
    refine ⟨l, ?_, eq⟩
    apply isLimit_of_not_succ_of_ne_zero
    · rintro ⟨a, h⟩
      rw [h] at eq
      have s : scale a < d := by rw [eq, scale_lt]; exact lt_succ a
      exact (step a s).ne eq.symm
    · intro h
      rw [h, scale_zero] at eq
      exact big.ne eq.symm
  · rintro ⟨l, hl, rfl⟩
    constructor
    · rw [← scale_zero, scale_lt]
      exact (omega0_pos.trans_le (omega0_le_of_isLimit hl))
    · intro a ha
      exact scale_lt.2 ((succ_lt_of_isLimit hl).2 (scale_lt.1 ha))

theorem scale_cofinal {l x : Ordinal} (hl : IsLimit l) (hx : x < scale l) :
    ∃ a < l, x < scale a := by
  obtain ⟨b,hb,hxb⟩ := (lt_opow_of_limit omega0_pos.ne'
    (isLimit_opow one_lt_omega0 hl)).1 hx
  obtain ⟨a,ha,hba⟩ := (lt_opow_of_limit omega0_pos.ne' hl).1 hb
  exact ⟨a,ha,hxb.trans ((opow_lt_opow_iff_right one_lt_omega0).2 hba)⟩

theorem single_jump {a d : Ordinal} (h : ∀ n : ℕ, block a n ≤ d) :
    scale (succ a) ≤ d := by
  unfold scale
  rw [opow_succ]
  apply ((isNormal_opow one_lt_omega0).limit_le
    (isLimit_mul (opow_pos _ omega0_pos) isLimit_omega0)).2
  intro b hb
  obtain ⟨n,hn⟩ := (lt_omega0_opow_succ.1 (show b < ω ^ succ a by
    rw [opow_succ]; exact hb))
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 hn).le.trans (h n)

theorem block_limit {a t d : Ordinal} (ht : IsLimit t) (h : ∀ i < t, block a i ≤ d) :
    block a t ≤ d := by
  apply ((isNormal_opow one_lt_omega0).limit_le
    (isLimit_mul (opow_pos _ omega0_pos) ht)).2
  intro b hb
  obtain ⟨i, hi, hbi⟩ := (lt_mul_of_limit ht).1 hb
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 hbi).le.trans (h i hi)

theorem block_succ (a t : Ordinal) :
    block a (succ t) = block a t * scale a := by
  unfold block scale
  rw [mul_succ, opow_add]

theorem block_zero (a : Ordinal) : block a 0 = 1 := by simp [block]

theorem block_induction {a : Ordinal} (g : Ordinal → Ordinal)
    (h0 : 1 ≤ g 0) (hs : ∀ i, g i * scale a ≤ g (succ i))
    (hl : ∀ i, IsLimit i → ∀ j < i, g j ≤ g i) (t : Ordinal) :
    block a t ≤ g t := by
  induction t using limitRecOn with
  | zero => rw [block_zero]; exact h0
  | succ i ih =>
    rw [block_succ]
    exact (mul_le_mul_right' ih _).trans (hs i)
  | isLimit i hi ih => exact block_limit hi (fun j hj => (ih j hj).trans (hl i hi j hj))

end HahnScales
