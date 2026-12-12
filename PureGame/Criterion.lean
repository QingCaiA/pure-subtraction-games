import PureGame.Basic

namespace PureGame
open scoped Classical

namespace Criterion

/- An odd multiple of m swaps the halves of a 2m-cycle. -/
private theorem swap {i t m : Nat} (hm : 0 < m) (hti : t ≤ i)
    (ht : t % (2*m) = m) :
    (i-t) % (2*m) < m ↔ ¬ i % (2*m) < m := by
  have h := Nat.add_mod (i-t) t (2*m)
  rw [Nat.sub_add_cancel hti, ht] at h
  have hl := Nat.mod_lt (i-t) (show 0 < 2*m by omega)
  by_cases hd : (i-t) % (2*m) < m
  · rw [Nat.mod_eq_of_lt (show (i-t) % (2*m) + m < 2*m by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*m ≤ (i-t) % (2*m) + m),
        Nat.mod_eq_of_lt (show (i-t) % (2*m) + m - 2*m < 2*m by omega)] at h
    omega

/- If t is not an odd multiple, some shift j within the initial half
   leaves t+j in the initial half as well. -/
private theorem overlap {m t : Nat} (hm : 0 < m) (ht : t % (2*m) ≠ m) :
    ∃ j, j < m ∧ (t+j) % (2*m) < m := by
  by_cases hl : t % (2*m) < m
  · exact ⟨0, hm, hl⟩
  · have lt := Nat.mod_lt t (show 0 < 2*m by omega)
    let j := 2*m - t % (2*m)
    have hj : j < m := by unfold j; omega
    refine ⟨j, hj, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : j < 2*m),
        show t % (2*m) + j = 2*m by unfold j; omega, Nat.mod_self]
    exact hm

private theorem far {b : Nat → Nat} {p : Nat} (hp : Pure b p) (m : Nat) :
    ∃ k, m ≤ k ∧ ∀ j, b (k+j) = b j := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, fun j => by rw [Nat.zero_add]⟩
  | succ m ih =>
    obtain ⟨k, hk, h⟩ := ih
    have pos := hp.1
    refine ⟨k+p, by omega, fun j => ?_⟩
    rw [show k+p+j = k+j+p by omega, hp.2, h]

variable {T : Nat → Prop} {m : Nat} {b : Nat → Nat}

/- Only legal moves up to i matter. This gives a prefix theorem even
   in the presence of later moves outside the required residue class. -/
private theorem initial (ht : Positive T) (hm : T m)
    (hb : ∀ i, b i = if Hit T (fun j => b j ≠ 1) i then
      (if Hit T (fun j => b j = 1) i then 2 else 1) else 0)
    (i : Nat) (ha : ∀ t, T t → t ≤ i → t % (2*m) = m) :
    b i = if i % (2*m) < m then 0 else 1 := by
  have pos := ht m hm
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have earlier (s : Nat) (hs : T s) (hsi : s ≤ i) :
        b (i-s) = if ¬ i % (2*m) < m then 0 else 1 := by
      have p := ht s hs
      rw [ih (i-s) (by omega) (fun t h hti => ha t h (by omega))]
      simp only [swap pos hsi (ha s hs hsi)]
    rw [hb i]
    by_cases h : i % (2*m) < m
    · have no : ¬ Hit T (fun j => b j ≠ 1) i := by
        rintro ⟨s, hs, hsi, he⟩
        exact he (by simpa [h] using earlier s hs hsi)
      rw [ite_eq_right no, ite_eq_left h]
    · have hmi : m ≤ i := by
        have := Nat.mod_le i (2*m)
        omega
      have yes : Hit T (fun j => b j ≠ 1) i := by
        refine ⟨m, hm, hmi, ?_⟩
        simp [earlier m hm hmi, h]
      have no : ¬ Hit T (fun j => b j = 1) i := by
        rintro ⟨s, hs, hsi, he⟩
        simp [earlier s hs hsi, h] at he
      rw [ite_eq_left yes, ite_eq_right no, ite_eq_right h]

end Criterion

open Criterion

theorem blocks {T : Nat → Prop} {m : Nat} {b : Nat → Nat}
    (ht : Positive T) (hm : T m) (hmin : ∀ t, T t → m ≤ t)
    (hb : ∀ i, b i = if Hit T (fun j => b j ≠ 1) i then
      (if Hit T (fun j => b j = 1) i then 2 else 1) else 0)
    (ha : ∀ t, T t → t % (2*m) = m) :
    ∀ i, b i = if i % (2*m) < m then 0 else 1 := by
  intro i
  exact initial (fun t h => Nat.lt_of_lt_of_le (ht m hm) (hmin t h)) hm hb i
    (fun t h _ => ha t h)

/-- Pure periodicity of the block sequence forces all moves to be odd
    multiples of the minimum. This includes infinite source games. -/
theorem criterion {T : Nat → Prop} {m : Nat} {b : Nat → Nat}
    (ht : Positive T) (hm : T m) (hmin : ∀ t, T t → m ≤ t)
    (hb : ∀ i, b i = if Hit T (fun j => b j ≠ 1) i then
      (if Hit T (fun j => b j = 1) i then 2 else 1) else 0) :
    (∃ p, Pure b p) ↔ ∀ t, T t → t % (2*m) = m := by
  have pos := ht m hm
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨k, hk, repeatAt⟩ := far hp m
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro hT
      have hmt := hmin t hT
      apply Classical.byContradiction
      intro bad
      obtain ⟨j, hj, low⟩ := overlap pos bad
      -- The first m symbols are A. A late copy forces B at its m-predecessors.
      have a : b (k+j) = 0 := by
        rw [repeatAt, initial ht hm hb j (by
          intro s hs hsj
          have := hmin s hs
          omega), ite_eq_left (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj)]
      have prev : b (k+j-m) = 1 := by
        apply Classical.byContradiction
        intro notB
        have hit : Hit T (fun i => b i ≠ 1) (k+j) := ⟨m, hm, by omega, notB⟩
        rw [hb (k+j), ite_eq_left hit] at a
        split at a <;> contradiction
      -- The target t+j-m lies strictly before t, in a B interval.
      have high : ¬ (t+j-m) % (2*m) < m := by
        intro lo
        exact (swap pos (show m ≤ t+j by omega)
          (Nat.mod_eq_of_lt (by omega : m < 2*m))).mp lo low
      have later : b (k+(t+j-m)) = 1 := by
        rw [repeatAt, initial ht hm hb (t+j-m)
          (fun s hs hst => ih s (by omega) hs), ite_eq_right high]
      -- Two B blocks cannot be separated by a legal move.
      have hit : Hit T (fun i => b i = 1) (k+(t+j-m)) := by
        refine ⟨t, hT, by omega, ?_⟩
        rwa [show k+(t+j-m)-t = k+j-m by omega]
      rw [hb _, ite_eq_left hit] at later
      split at later <;> contradiction
  · intro ha
    refine ⟨2*m, by omega, fun i => ?_⟩
    rw [blocks ht hm hmin hb ha (i+2*m), blocks ht hm hmin hb ha i, Nat.add_mod_right]

end PureGame
