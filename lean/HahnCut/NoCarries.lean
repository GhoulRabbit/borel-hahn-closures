import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Finite digit assignments in the characteristic-p geometric series. -/

open Finset
open scoped Classical

namespace HahnDigits

/-- The digits at positions strictly below n, each either zero or one. -/
def readBits (p n : ℕ) (b : ℕ → Bool) : ℕ :=
  ∑ j ∈ range n, if b j then p ^ j else 0

theorem read_succ (p n : ℕ) (b : ℕ → Bool) :
    readBits p (n+1) b = readBits p n b + if b n then p^n else 0 := by
  simp [readBits, sum_range_succ]

theorem read_bound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (b : ℕ → Bool) :
    readBits p n b < p^n := by
  induction n with
  | zero => simp [readBits]
  | succ n ih =>
    rw [read_succ, pow_succ]
    have prod := Nat.mul_le_mul_left (p^n) hp
    split <;> omega

theorem read_injective {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (b c : ℕ → Bool)
    (h : readBits p n b = readBits p n c) :
    ∀ i < n, b i = c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [read_succ, read_succ] at h
    have hb := read_bound hp n b
    have hc := read_bound hp n c
    have eq : b n = c n := by
      cases u : b n <;> cases v : c n <;> simp [u,v] at h ⊢ <;> omega
    rw [eq] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih (Nat.add_right_cancel h) i lt
    · exact eq

variable {α : Type*} [DecidableEq α]

/-- A digit can be unused (none), or assigned to exactly one generator (some x). -/
def mult (p n : ℕ) (f : ℕ → Option α) (x : α) : ℕ :=
  readBits p n (fun j => decide (f j = some x))

theorem mult_expansion (p n : ℕ) (f : ℕ → Option α) (x : α) :
    mult p n f x = ∑ j ∈ range n, if f j = some x then p^j else 0 := by
  simp [mult,readBits]

theorem assignment_unique {p n : ℕ} (hp : 2 ≤ p) (f g : ℕ → Option α)
    (h : ∀ x, mult p n f x = mult p n g x) :
    ∀ j < n, f j = g j := by
  intro j hj
  have test (x : α) : f j = some x ↔ g j = some x := by
    have eq := read_injective hp n (fun k => decide (f k = some x))
      (fun k => decide (g k = some x)) (h x) j hj
    simpa using eq
  cases u : f j with
  | some x => exact ((test x).mp u).symm
  | none =>
    cases v : g j with
    | none => rfl
    | some y => exact (by have e := (test y).mpr v; rw [u] at e; contradiction)

end HahnDigits
