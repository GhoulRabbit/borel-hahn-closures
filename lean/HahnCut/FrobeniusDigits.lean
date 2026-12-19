import HahnCut.NoCarries
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
open Finset MvPolynomial
open scoped Classical

/-! Coefficients of the actual finite polynomial, before applying the exponent map. -/

namespace HahnDigits

variable {α : Type*} [DecidableEq α] {D : Finset ℕ}

noncomputable def vector (p : ℕ) (f : D → α) : α →₀ ℕ :=
  ∑ j : D, Finsupp.single (f j) (p^j.val)

def extend (f : D → α) (j : ℕ) : Option α :=
  if h : j ∈ D then some (f ⟨j,h⟩) else none

theorem vector_apply (p n : ℕ) (f : D → α) (x : α) (hs : D ⊆ range n) :
    vector p f x = mult p n (extend f) x := by
  rw [mult_expansion, vector, Finsupp.finset_sum_apply]
  let w (j : ℕ) : ℕ := if extend f j = some x then p^j else 0
  change _ = ∑ j ∈ range n, w j
  rw [← sum_subset hs (show ∀ j ∈ range n, j ∉ D → w j = 0 from by
    intro j _ hj
    simp [w,extend,hj])]
  rw [sum_subtype D (p := (· ∈ D)) (fun _ => Iff.rfl) w]
  apply sum_congr rfl
  intro j _
  simp [w,extend,j.property,Finsupp.single_apply]

theorem vector_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (vector (α := α) (D := D) p) := by
  intro f g eq
  let n := D.sup id + 1
  have s : D ⊆ range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  have e := assignment_unique (n := n) hp (extend f) (extend g) (by
    intro x
    rw [← vector_apply p n f x s, ← vector_apply p n g x s, eq])
  funext j
  simpa [extend,j.property] using e j.val (mem_range.mp (s j.property))

theorem degree_identity (p : ℕ) (f : D → α) [Fintype α] :
    ∑ x, vector p f x = ∑ j : D, p^j.val := by
  simp only [vector,Finsupp.finset_sum_apply,Finsupp.single_apply]
  rw [sum_comm]
  simp

variable {K : Type*} [Field K] [Fintype α]

omit [DecidableEq α] in
theorem frobenius_expansion (p : ℕ) [ExpChar K p] (D : Finset ℕ) :
    (∑ i : α, (X i : MvPolynomial α K)) ^ (∑ j : D, p^j.val) =
      ∑ f : D → α, monomial (vector p f) (1 : K) := by
  letI : ExpChar (MvPolynomial α K) p :=
    expChar_of_injective_ringHom (MvPolynomial.C_injective (R := K) (σ := α)) p
  rw [← prod_pow_eq_pow_sum]
  simp only [sum_pow_char_pow]
  rw [Fintype.prod_sum (κ := fun _ : D => α)
    (fun (j : D) (i : α) => (X i : MvPolynomial α K) ^ (p^j.val))]
  apply sum_congr rfl
  intro f _
  simp only [X_pow_eq_monomial,vector,monomial_sum_one]

theorem frobenius_coefficient (p : ℕ) [ExpChar K p] (hp : 2 ≤ p) (f : D → α) :
    coeff (vector p f)
      ((∑ i : α, (X i : MvPolynomial α K)) ^ (∑ j : D, p^j.val)) = 1 := by
  rw [frobenius_expansion,coeff_sum,sum_eq_single_of_mem f (mem_univ _)]
  · simp
  intro g _ h
  rw [coeff_monomial]
  exact if_neg (fun e => h (vector_injective hp e))

end HahnDigits
