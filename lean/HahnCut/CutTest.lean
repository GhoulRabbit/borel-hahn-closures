import HahnCut.Scales

/-!
The numerical test is indexed by a hereditary collection of lengths.
Its intended interpretation consists of the well-ordered subsets of the rank.
The variables below are ordinals. All field-theoretic assertions are in the paper.
-/

open Order Ordinal
open scoped Ordinal

namespace HahnScales

def RankTest (R : Ordinal → Prop) (l : Ordinal) : Prop :=
  ∀ a < l, ∀ t < scale l, R t → block a t < scale l

def Initial (R : Ordinal → Prop) : Prop := ∀ ⦃u v⦄, u ≤ v → R v → R u

def Stable (R : Ordinal → Prop) (d : Ordinal) : Prop :=
  JumpClosed d ∧ ∀ a, scale a < d → ∀ t < d, R t → block a t < d

theorem block_lt_iff {a t l : Ordinal} :
    block a t < scale l ↔ ω ^ a * t < ω ^ l :=
  opow_lt_opow_iff_right one_lt_omega0

theorem smaller_input {a t l : Ordinal} (ha : a < l) (ht : t < scale l) :
    scale a * t < scale l :=
  principal_mul_omega0_opow_opow l (scale_lt.2 ha) ht

theorem translate_tail {b i a v : Ordinal} (ha : a < b + ω ^ i) (hv : v < ω ^ i) :
    a + v < b + ω ^ i := by
  obtain ⟨u,hu,hu'⟩ := (lt_add_iff (opow_pos i omega0_pos).ne').1 ha
  calc
    a + v ≤ (b + u) + v := add_le_add_right hu' v
    _ = b + (u + v) := add_assoc _ _ _
    _ < b + ω ^ i := (add_lt_add_iff_left _).2 (principal_add_omega0_opow i hu hv)

theorem below_tail {b i a t : Ordinal} (hi : i ≠ 0)
    (ha : a < b + ω ^ i) (ht : t < scale i) :
    block a t < scale (b + ω ^ i) := by
  obtain ⟨v,hv,hv'⟩ := (lt_opow_of_limit omega0_pos.ne'
    (isLimit_opow_left isLimit_omega0 hi)).1 ht
  apply block_lt_iff.2
  calc
    ω ^ a * t < ω ^ a * ω ^ v :=
      Ordinal.mul_lt_mul_of_pos_left hv' (opow_pos _ omega0_pos)
    _ = ω ^ (a + v) := (opow_add _ _ _).symm
    _ < ω ^ (b + ω ^ i) := (opow_lt_opow_iff_right one_lt_omega0).2 (translate_tail ha hv)

theorem at_tail (b i : Ordinal) : block b (scale i) = scale (b + ω ^ i) := by
  unfold block scale
  rw [opow_add]

theorem rank_iff {R : Ordinal → Prop} (hR : Initial R) (b : Ordinal) {i : Ordinal}
    (hi : i ≠ 0) :
    RankTest R (b + ω ^ i) ↔ (scale i < scale (b + ω ^ i) → ¬ R (scale i)) := by
  constructor
  · intro ok lt yes
    have hb : b < b + ω ^ i := by
      simpa using (add_lt_add_iff_left b).2 (opow_pos i omega0_pos)
    exact (ok b hb _ lt yes).ne (at_tail b i)
  · intro no a ha t ht yes
    apply below_tail hi ha
    by_contra! h
    exact no (h.trans_lt ht) (hR h yes)

theorem exact_cut {R : Ordinal → Prop} {d : Ordinal} (hd : ω ≤ d) :
    Stable R d ↔ ∃ l, IsLimit l ∧ d = scale l ∧ RankTest R l := by
  constructor
  · rintro ⟨h, ok⟩
    obtain ⟨l,hl,rfl⟩ := (jump_iff hd).1 h
    exact ⟨l,hl,rfl,fun _ ha => ok _ (scale_lt.2 ha)⟩
  · rintro ⟨l,hl,rfl,ok⟩
    exact ⟨(jump_iff hd).2 ⟨l,hl,rfl⟩,fun _ ha => ok _ (scale_lt.1 ha)⟩

theorem test_nonfixed {R : Ordinal → Prop} (hR : Initial R) {b i : Ordinal} (hi : i ≠ 0)
    (hne : ω ^ (b + ω ^ i) ≠ b + ω ^ i) :
    RankTest R (b + ω ^ i) ↔ ¬ R (scale i) := by
  rw [rank_iff hR b hi]
  have u : i ≤ b + ω ^ i := (right_le_opow i one_lt_omega0).trans
    (Ordinal.le_add_left _ _)
  have v : i < b + ω ^ i := by
    refine lt_of_le_of_ne u ?_
    intro h
    apply hne
    apply le_antisymm _ (right_le_opow _ one_lt_omega0)
    exact le_trans ((opow_le_opow_iff_right one_lt_omega0).2 h.ge) (Ordinal.le_add_left _ _)
  exact imp_iff_right (scale_lt.2 v)

theorem epsilon_suffices {R : Ordinal → Prop} {e : Ordinal} (he : ω ^ e = e) :
    Stable R e := by
  have el : IsLimit e := by
    have ep : e ≠ 0 := by simpa [he] using (opow_pos e omega0_pos).ne'
    exact he ▸ isLimit_opow_left isLimit_omega0 ep
  have eq : scale e = e := by simp [scale, he]
  apply (exact_cut (omega0_le_of_isLimit el)).2
  refine ⟨e, el, eq.symm, ?_⟩
  have r := (rank_iff (R := fun _ => True) (fun _ _ _ _ => trivial) 0
    (show e ≠ 0 from (isLimit_iff.1 el).1)).2 (by simp [he])
  simp only [he,zero_add] at r
  exact fun a ha t ht _ => r a ha t ht trivial

end HahnScales
