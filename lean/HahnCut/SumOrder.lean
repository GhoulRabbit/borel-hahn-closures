import HahnCut.Scales
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Order Ordinal
open scoped Ordinal

/-! The order type lower bound for sums in a real Archimedean component.
Every tail below the limiting value contains a long increasing sequence. -/

namespace HahnTails

def Long (a : Ordinal.{0}) (X : Set ℝ) (z : ℝ) : Prop :=
  ∀ r : ℝ, r < z → ∃ f : Ordinal.{0} → ℝ,
    StrictMonoOn f (Set.Iio a) ∧ ∀ i < a, f i ∈ X ∧ r < f i ∧ f i < z

theorem long_of_cofinal {u : Ordinal.{0}} {z : ℝ} {X : Set ℝ} (f : Ordinal.{0} → ℝ)
    (hs : StrictMonoOn f (Set.Iio (ω ^ u))) (hx : ∀ i < ω ^ u, f i ∈ X ∧ f i < z)
    (hc : ∀ r < z, ∃ i < ω ^ u, r < f i) : Long (ω ^ u) X z := by
  intro r hr
  obtain ⟨i,hi,hri⟩ := hc r hr
  have unit : ∀ j < ω ^ u, i + j < ω ^ u :=
    fun _ h => principal_add_omega0_opow u hi h
  refine ⟨fun j => f (i+j), ?_, ?_⟩
  · intro j hj k hk hjk
    exact hs (unit j hj) (unit k hk) ((add_lt_add_iff_left i).2 hjk)
  · intro j hj
    obtain ⟨mem,lt⟩ := hx _ (unit j hj)
    exact ⟨mem, hri.trans_le (hs.monotoneOn hi (unit j hj) (Ordinal.le_add_right i j)),lt⟩

theorem positive_scale {a : Ordinal.{0}} {X : Set ℝ} {z c : ℝ} (hc : 0 < c)
    (h : Long a X z) : Long a ((fun x => c*x) '' X) (c*z) := by
  intro r hr
  obtain ⟨f,hf,inX⟩ := h (r/c) ((div_lt_iff₀' hc).2 hr)
  refine ⟨fun i => c * f i, ?_, ?_⟩
  · intro i hi j hj hij
    exact mul_lt_mul_of_pos_left (hf hi hj hij) hc
  · intro i hi
    obtain ⟨mem,lo,up⟩ := inX i hi
    exact ⟨⟨f i,mem,rfl⟩,(div_lt_iff₀' hc).1 lo,mul_lt_mul_of_pos_left up hc⟩

theorem concatenate {a b : Ordinal.{0}} {X Y Z : Set ℝ} {s t : ℝ}
    (ha : a ≠ 0) (hb : IsLimit b) (hx : Long a X s) (hy : Long b Y t)
    (hz : ∀ x ∈ X, ∀ y ∈ Y, x+y ∈ Z) : Long (a*b) Z (s+t) := by
  intro r hr
  obtain ⟨y,hy',yin⟩ := hy (r-s) (by linarith)
  have sp {i} (hi : i < b) : succ i < b := (succ_lt_of_isLimit hb).2 hi
  have rows : ∀ i : Ordinal.{0}, ∃ x : Ordinal.{0} → ℝ, i < b →
      StrictMonoOn x (Set.Iio a) ∧ ∀ j < a, x j ∈ X ∧ s + y i - y (succ i) < x j ∧ x j < s := by
    intro i
    by_cases hi : i < b
    · have hgap := hy' hi (sp hi) (lt_succ i)
      obtain ⟨x,hx'⟩ := hx (s + y i - y (succ i)) (by linarith)
      exact ⟨x,fun _ => hx'⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hi h)⟩
  obtain ⟨x,xx⟩ := Classical.axiomOfChoice rows
  let g (i : Ordinal.{0}) := x (i/a) (i%a) + y (succ (i/a))
  have bounds {i} (hi : i < a*b) :
      g i ∈ Z ∧ s + y (i/a) < g i ∧ g i < s + y (succ (i/a)) := by
    have h := (Ordinal.div_lt ha).2 hi
    obtain ⟨mem,lo,up⟩ := (xx _ h).2 _ (Ordinal.mod_lt i ha)
    exact ⟨hz _ mem _ (yin _ (sp h)).1,by unfold g; linarith,add_lt_add_right up _⟩
  refine ⟨g, ?_, ?_⟩
  · intro i hi j hj hij
    have pi := (Ordinal.div_lt ha).2 (show i < a*b from hi)
    have pj := (Ordinal.div_lt ha).2 (show j < a*b from hj)
    rcases (Ordinal.div_le_left hij.le a).lt_or_eq with h | h
    · have hstep := hy'.monotoneOn (sp pi) pj (succ_le_of_lt h)
      exact (bounds hi).2.2.trans_le ((add_le_add_left hstep s).trans (bounds hj).2.1.le)
    · have rem : i%a < j%a := by
        apply (add_lt_add_iff_left (a*(i/a))).mp
        rw [Ordinal.div_add_mod, h, Ordinal.div_add_mod]
        exact hij
      unfold g
      rw [h]
      exact add_lt_add_right ((xx _ pj).1 (Ordinal.mod_lt _ ha) (Ordinal.mod_lt _ ha) rem) _
  · intro i hi
    have h := (Ordinal.div_lt ha).2 hi
    obtain ⟨mem,lo,up⟩ := bounds hi
    have rl := (yin _ h).2.1
    have tu := (yin _ (sp h)).2.2
    exact ⟨mem, lt_trans ((sub_lt_iff_lt_add'.mp rl)) lo, lt_trans up (add_lt_add_left tu s)⟩

open HahnScales

def weighted (X : Set ℝ) (c : ℝ) : List ℝ → Set ℝ
  | [] => (fun x => c*x) '' X
  | d :: ds => {z | ∃ u ∈ weighted X c ds, ∃ y ∈ X, z = u + d*y}

theorem weighted_order {X : Set ℝ} {a : Ordinal.{0}} {z c : ℝ}
    (hx : Long (scale a) X z) (hc : 0 < c)
    (ds : List ℝ) (hds : ∀ d ∈ ds, 0 < d) :
    ∃ r, Long (block a (succ (ds.length : Ordinal))) (weighted X c ds) r := by
  induction ds with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,block_succ,block_zero,one_mul]
    exact ⟨_,positive_scale hc hx⟩
  | cons d ds ih =>
    obtain ⟨r,h⟩ := ih (fun e he => hds e (List.mem_cons_of_mem d he))
    have hd := hds d List.mem_cons_self
    have pos : block a (succ (ds.length : Ordinal)) ≠ 0 :=
      (opow_pos _ omega0_pos).ne'
    simp only [List.length_cons, Nat.cast_succ, add_one_eq_succ]
    rw [block_succ a (succ _)]
    refine ⟨r + d*z, concatenate pos (scale_limit a) h (positive_scale hd hx) ?_⟩
    rintro x mx _ ⟨y,my,rfl⟩
    exact ⟨x,mx,y,my,rfl⟩

end HahnTails
