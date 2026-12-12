import PureGame.Basic

namespace PureGame

/-- The three length-thirteen words. The state is 0 for A, 1 for B, 2 for C. -/
def word (a : Nat) : Nat → Nat
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 | 5 => 2
  | 6 => 3 + a
  | 7 => 0
  | 8 => if a = 1 then 3 else if a = 2 then 6 else 4
  | 9 => 1
  | 10 => if a = 1 then 4 else 3
  | 11 => 2
  | 12 => if a = 1 then 3 else 4
  | _ => 0

namespace Encoding

private abbrev short (s : Nat) : Prop :=
  s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 8 ∨ s = 10

/- A short move stays within its block or reads the preceding block. A move
   13t−4 reads column r+4 of block i−t, or wraps into the first four columns. -/
private theorem short_safe : ∀ a : Fin 3, ∀ r : Fin 13, ∀ s : Fin 11,
    short s.val →
    (s.val ≤ r.val → word a.val (r.val - s.val) ≠ word a.val r.val) ∧
    (r.val < s.val → ∀ c : Fin 3, word c.val (13+r.val-s.val) ≠ word a.val r.val) := by
  decide +kernel

private theorem long_safe : ∀ a c : Fin 3, ∀ r : Fin 13,
    (r.val < 9 → (a.val = 0 → c.val = 1) → (a.val = 1 → c.val ≠ 1) →
      word c.val (r.val+4) ≠ word a.val r.val) ∧
    (9 ≤ r.val → word c.val (r.val-9) ≠ word a.val r.val) := by
  decide +kernel

private theorem bound : ∀ a : Fin 3, ∀ r : Fin 13, word a.val r.val ≤ 6 := by
  decide +kernel

/- A lower value can be reached within the block, from any non-B option
   of the source game, or from a B option. The latter two cases only
   occur in columns 6 and 8. No move to the preceding block is needed. -/
private theorem cover : ∀ a : Fin 3, ∀ r : Fin 13, ∀ v : Fin 6,
    v.val < word a.val r.val →
    (∃ s : Fin 11, short s.val ∧ s.val ≤ r.val ∧ word a.val (r.val-s.val) = v.val) ∨
    (a.val ≠ 0 ∧ r.val < 9 ∧ word 0 (r.val+4) = v.val ∧ word 2 (r.val+4) = v.val) ∨
    (a.val = 2 ∧ r.val < 9 ∧ word 1 (r.val+4) = v.val) := by
  decide +kernel

private theorem short_or_long {T s} :
    liftMoves T s ↔ short s ∨ ∃ t, T t ∧ s = 13*t-4 := by
  simp only [liftMoves, short, or_assoc]

open scoped Classical

private theorem states {T : Nat → Prop} {b : Nat → Nat}
    (hb : ∀ i, b i = if Hit T (fun j => b j ≠ 1) i then
      (if Hit T (fun j => b j = 1) i then 2 else 1) else 0) (i : Nat) :
    b i < 3 ∧
    (b i ≠ 0 ↔ Hit T (fun j => b j ≠ 1) i) ∧
    (b i = 1 → ¬ Hit T (fun j => b j = 1) i) ∧
    (b i = 2 → Hit T (fun j => b j = 1) i) := by
  have h := hb i
  split at h
  · split at h <;> grind
  · grind

end Encoding

open Encoding
open scoped Classical

/-- Every positive source game has an exact mex realization in the three words.
    This direction uses no upper bound on its moves. -/
theorem encode {T : Nat → Prop} {b : Nat → Nat} (ht : Positive T)
    (hb : ∀ i, b i = if Hit T (fun j => b j ≠ 1) i then
      (if Hit T (fun j => b j = 1) i then 2 else 1) else 0) :
    IsSG (liftMoves T) (fun n => word (b (n/13)) (n%13)) := by
  intro n
  have lim (i : Nat) := (states hb i).1
  have info := (states hb (n/13)).2
  have hr : n % 13 < 13 := by omega
  constructor
  · intro s hs hsn
    dsimp only
    rcases short_or_long.mp hs with hs | ⟨t, htT, hst⟩
    · have hs' : s < 11 := by unfold short at hs; omega
      have q := short_safe ⟨_, lim (n/13)⟩ ⟨_, hr⟩ ⟨_, hs'⟩ hs
      by_cases h : s ≤ n % 13
      · rw [show (n - s) / 13 = n / 13 by omega,
            show (n - s) % 13 = n % 13 - s by omega]
        exact q.1 h
      · rw [show (n - s) % 13 = 13 + n % 13 - s by omega]
        exact q.2 (by exact Nat.lt_of_not_le h) ⟨_, lim _⟩
    · have htpos := ht t htT
      by_cases h : n % 13 < 9
      · have hti : t ≤ n / 13 := by omega
        rw [show (n-s)/13 = n/13 - t by omega,
            show (n-s)%13 = n%13 + 4 by omega]
        apply (long_safe ⟨_, lim _⟩ ⟨_, lim _⟩ ⟨_, hr⟩).1 h
        · intro hzero
          apply Classical.byContradiction
          intro hne
          exact info.1.mpr ⟨t, htT, hti, hne⟩ hzero
        · intro hone heq
          exact info.2.1 hone ⟨t, htT, hti, heq⟩
      · rw [show (n-s)%13 = n%13 - 9 by omega]
        exact (long_safe ⟨_, lim _⟩ ⟨_, lim _⟩ ⟨_, hr⟩).2 (Nat.le_of_not_gt h)
  · intro v hv
    dsimp only at hv ⊢
    have hv6 := Nat.lt_of_lt_of_le hv (bound ⟨_, lim _⟩ ⟨_, hr⟩)
    rcases cover ⟨_, lim _⟩ ⟨_, hr⟩ ⟨_, hv6⟩ hv with
        ⟨⟨s, _⟩, hs, hsr, he⟩ | ⟨hne, hr9, e0, e2⟩ | ⟨hc, hr9, e1⟩
    · change s ≤ n%13 at hsr
      refine ⟨s, short_or_long.mpr (.inl hs), by omega, ?_⟩
      rw [show (n - s) / 13 = n / 13 by omega,
          show (n - s) % 13 = n % 13 - s by omega]
      exact he
    · obtain ⟨t, htT, hti, hne1⟩ := info.1.mp hne
      have htpos := ht t htT
      change n%13 < 9 at hr9
      refine ⟨13*t-4, short_or_long.mpr (.inr ⟨t, htT, rfl⟩), by omega, ?_⟩
      rw [show (n-(13*t-4))/13 = n/13 - t by omega,
          show (n-(13*t-4))%13 = n%13 + 4 by omega]
      have := lim (n/13-t)
      rcases (show b (n/13-t) = 0 ∨ b (n/13-t) = 2 by omega) with h | h
      · rw [h]
        exact e0
      · rw [h]
        exact e2
    · obtain ⟨t, htT, hti, heq⟩ := info.2.2 hc
      have htpos := ht t htT
      change n%13 < 9 at hr9
      refine ⟨13*t-4, short_or_long.mpr (.inr ⟨t, htT, rfl⟩), by omega, ?_⟩
      rw [show (n-(13*t-4))/13 = n/13 - t by omega,
          show (n-(13*t-4))%13 = n%13 + 4 by omega, heq]
      exact e1

end PureGame
