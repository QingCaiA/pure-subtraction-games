import PureGame.Basic

namespace PureGame
namespace Quaternary

/-- Each base-four digit is 0 or 1. -/
def small (n : Nat) : Prop :=
  if n = 0 then True else n%4 ≤ 1 ∧ small (n/4)
termination_by n
decreasing_by omega

/-- The least significant nonzero base-four digit exists and is 2. -/
def jump (n : Nat) : Prop :=
  if n = 0 then False else n%4 = 2 ∨ (n%4 = 0 ∧ jump (n/4))
termination_by n
decreasing_by omega

theorem digits (n : Nat) : small n ↔ n%4 ≤ 1 ∧ small (n/4) := by
  by_cases h : n = 0
  · subst n
    exact ⟨fun p => ⟨by decide, p⟩, fun p => p.2⟩
  · rw [small, ite_eq_right h]

theorem min_step (s : Nat) (hs : jump s) : 2 ≤ s := by
  rw [jump] at hs
  split at hs
  · contradiction
  · omega

/- At the first digit where a subtraction changes anything, two small
   digits cannot differ by two modulo four. Conversely, a bad low digit
   can be repaired by removing a number congruent to two modulo four. -/
theorem loss : IsLoss jump small := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · rintro pn ⟨s, hs, hsn, pns⟩
      have hmin := min_step s hs
      obtain ⟨d, p⟩ := (digits n).mp pn
      obtain ⟨e, q⟩ := (digits (n-s)).mp pns
      rw [jump, ite_eq_right (by omega : s ≠ 0)] at hs
      rcases hs with h | ⟨h, hj⟩
      · omega
      · rw [show (n-s)/4 = n/4 - s/4 by omega] at q
        exact (ih (n/4) (by omega)).mp p ⟨s/4, hj, by omega, q⟩
    · intro no
      have low : n%4 ≤ 1 := by
        by_cases h : n%4 ≤ 1
        · exact h
        · have hj : jump (4*(n/4)+2) := by
            rw [jump, ite_eq_right (by omega : 4*(n/4)+2 ≠ 0)]
            exact Or.inl (by omega)
          have hp : small (n-(4*(n/4)+2)) := by
            apply (digits _).mpr
            rw [show (n-(4*(n/4)+2))/4 = 0 by omega]
            exact ⟨by omega, by rw [small, ite_eq_left rfl]; trivial⟩
          exact False.elim (no ⟨_, hj, by omega, hp⟩)
      refine (digits n).mpr ⟨low, ?_⟩
      by_cases hn : n = 0
      · subst n
        change small 0
        rw [small, ite_eq_left rfl]
        trivial
      · apply (ih (n/4) (by omega)).mpr
        rintro ⟨t, ht, htn, p⟩
        have hmin := min_step t ht
        have hj : jump (4*t) := by
          rw [jump, ite_eq_right (by omega : 4*t ≠ 0), show 4*t/4 = t by omega]
          exact Or.inr ⟨by omega, ht⟩
        apply no
        refine ⟨4*t, hj, by omega, (digits _).mpr ⟨by omega, ?_⟩⟩
        rwa [show (n-4*t)/4 = n/4-t by omega]

private theorem large (N : Nat) : ∃ n, N < n ∧ small n := by
  induction N with
  | zero =>
    refine ⟨1, by decide, (digits 1).mpr ⟨by decide, ?_⟩⟩
    change small 0
    rw [small, ite_eq_left rfl]
    trivial
  | succ N ih =>
    obtain ⟨n, hn, h⟩ := ih
    refine ⟨4*n, by omega, (digits _).mpr ⟨by omega, ?_⟩⟩
    rwa [show 4*n/4 = n by omega]

/- Every sufficiently late adjacent pair of small numbers must remain a
   pair after shifting. Such a pair starts at a multiple of four. Reading
   only the multiples of four then divides the purported period by four. -/
theorem no_period (d : Nat) : ¬ Tail small d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro ⟨hd, N, shift⟩
    obtain ⟨n, hn, h⟩ := large N
    have pair (r : Nat) (hr : r ≤ 1) : (4*n+r+d)%4 ≤ 1 := by
      apply ((digits _).mp _).1
      rw [shift (4*n+r) (by omega)]
      refine (digits _).mpr ⟨by omega, ?_⟩
      rwa [show (4*n+r)/4 = n by omega]
    have p0 := pair 0 (by decide)
    have p1 := pair 1 (by decide)
    have dv : d%4 = 0 := by omega
    apply ih (d/4) (by omega)
    refine ⟨by omega, N, ?_⟩
    intro i hi
    have e := shift (4*i) (by omega)
    rw [propext (digits (4*i+d)), propext (digits (4*i)),
      show (4*i+d)/4 = i+d/4 by omega, show 4*i/4 = i by omega] at e
    simpa only [show (4*i+d)%4 ≤ 1 by omega, show (4*i)%4 ≤ 1 by omega, true_and] using e

end Quaternary

open Quaternary

theorem aperiodic_source :
    ∃ T P, Positive T ∧ T 2 ∧ (∀ s, T s → 2 ≤ s) ∧ ¬ Bounded T ∧
      IsLoss T P ∧ ¬ ∃ d, Tail P d := by
  refine ⟨jump, small, fun s hs => Nat.lt_of_lt_of_le (by decide : 0 < 2) (min_step s hs),
    ?_, min_step, ?_, loss, ?_⟩
  · rw [jump, ite_eq_right (by decide : 2 ≠ 0)]
    exact Or.inl rfl
  · rintro ⟨M, hM⟩
    have hj : jump (4*M+2) := by
      rw [jump, ite_eq_right (by omega : 4*M+2 ≠ 0)]
      exact Or.inl (by omega)
    have := hM _ hj
    omega
  · rintro ⟨d, hd⟩
    exact no_period d hd

end PureGame
