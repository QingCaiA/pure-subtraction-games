import PureGame.Basic

namespace PureGame

def other (k s : Nat) : Prop :=
  s = 2 ∨ s = 5 ∨ s = 6 ∨ s = 8 ∨ s = 11 ∨ s = 13*k-6

def second (n : Nat) : Prop := n%13 = 0 ∨ n%13 = 1 ∨ n%13 = 4

theorem second_divides {p : Nat} (hp : Tail second p) : 13 ∣ p := by
  obtain ⟨_, N, h⟩ := hp
  have a : second (13*N+p) := (h _ (by omega)).mpr (by unfold second; omega)
  have b : second (13*N+1+p) := (h _ (by omega)).mpr (by unfold second; omega)
  unfold second at a b
  omega

theorem second_profile : Pure second 13 ∧ Least second 13 := by
  have h : Pure second 13 := by
    refine ⟨by decide, fun n => ?_⟩
    simp only [second, Nat.add_mod_right]
  exact ⟨h, ⟨h.1, 0, fun n _ => h.2 n⟩, fun _ hp => Nat.le_of_dvd hp.1 (second_divides hp)⟩

namespace Other

/- f flags the first block of the k-cycle, l the last. -/
def row (f l : Bool) : Nat → Nat
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 0
  | 5 => if f then 2 else 4
  | 6 => 1
  | 7 => 3
  | 8 | 9 => 2
  | 10 | 11 => 3
  | 12 => if l then 4 else 2
  | _ => 0

def flag (k i : Nat) : Bool := decide (i%k = 0)

def value (k n : Nat) : Nat :=
  row (flag k (n/13)) (flag k (n/13+1)) (n%13)

private abbrev short (s : Nat) : Prop := s = 2 ∨ s = 5 ∨ s = 6 ∨ s = 8 ∨ s = 11

private theorem moves {k s} : other k s ↔ short s ∨ s = 13*k-6 := by
  simp only [other, short, or_assoc]

/- Every short move crossing a block boundary reads the previous block,
   whose last flag is precisely the current first flag. The long move
   reads the current row or the next one, depending on the column. -/
private theorem short_safe : ∀ f l : Bool, ∀ r : Fin 13, ∀ s : Fin 12,
    short s.val →
    (s.val ≤ r.val → row f l (r.val-s.val) ≠ row f l r.val) ∧
    (r.val < s.val → ∀ c : Bool, row c f (13+r.val-s.val) ≠ row f l r.val) := by
  decide +kernel

private theorem long_safe : ∀ f l : Bool, ∀ r : Fin 13,
    (r.val < 7 → row f l (r.val+6) ≠ row f l r.val) ∧
    (7 ≤ r.val → ∀ c : Bool, row l c (r.val-7) ≠ row f l r.val) := by
  decide +kernel

private theorem features : ∀ f l : Bool, ∀ r : Fin 13, row f l r.val ≤ 4 ∧
    (row f l r.val = 0 ↔ r.val = 0 ∨ r.val = 1 ∨ r.val = 4) := by
  decide +kernel

private theorem lower : ∀ f l : Bool, ∀ r : Fin 13, ∀ v : Fin 4,
    v.val < row f l r.val →
    (∃ s : Fin 12, short s.val ∧ s.val ≤ r.val ∧ row f l (r.val-s.val) = v.val) ∨
    (f = false ∧ ∃ s : Fin 12, short s.val ∧ r.val < s.val ∧
      ∀ c : Bool, row c f (13+r.val-s.val) = v.val) ∨
    (l = true ∧ 7 ≤ r.val ∧ ∀ c : Bool, row l c (r.val-7) = v.val) := by
  decide +kernel

private theorem wrap {k i j : Nat} (e : i+k = j) : flag k i = flag k j := by
  subst j
  simp only [flag, Nat.add_mod_right]

theorem mex {k : Nat} (hk : 0 < k) : IsSG (other k) (value k) := by
  intro n
  have hr : n%13 < 13 := by omega
  constructor
  · intro s hs hsn
    unfold value
    rcases moves.mp hs with hs | hs
    · have hs' : s < 12 := by unfold short at hs; omega
      have h := short_safe (flag k (n/13)) (flag k (n/13+1)) ⟨_, hr⟩ ⟨_, hs'⟩ hs
      by_cases hsr : s ≤ n%13
      · rw [show (n-s)/13 = n/13 by omega, show (n-s)%13 = n%13-s by omega]
        exact h.1 hsr
      · rw [show (n-s)/13+1 = n/13 by omega, show (n-s)%13 = 13+n%13-s by omega]
        exact h.2 (Nat.lt_of_not_le hsr) _
    · have h := long_safe (flag k (n/13)) (flag k (n/13+1)) ⟨_, hr⟩
      by_cases ht : n%13 < 7
      · rw [wrap (show (n-s)/13+k = n/13 by omega),
            wrap (show (n-s)/13+1+k = n/13+1 by omega),
            show (n-s)%13 = n%13+6 by omega]
        exact h.1 ht
      · rw [wrap (show (n-s)/13+k = n/13+1 by omega),
            show (n-s)%13 = n%13-7 by omega]
        exact h.2 (Nat.le_of_not_gt ht) _
  · intro v hv
    unfold value at hv ⊢
    have hv4 := Nat.lt_of_lt_of_le hv (features _ _ ⟨_, hr⟩).1
    rcases lower _ _ ⟨_, hr⟩ ⟨_, hv4⟩ hv with
        ⟨⟨s, _⟩, hs, hsr, he⟩ | ⟨hf, ⟨s, _⟩, hs, hrs, he⟩ | ⟨hl, hr7, he⟩
    · change s ≤ n%13 at hsr
      refine ⟨s, moves.mpr (.inl hs), by omega, ?_⟩
      rw [show (n-s)/13 = n/13 by omega, show (n-s)%13 = n%13-s by omega]
      exact he
    · have hi : n/13 ≠ 0 := by
        intro h
        simp [flag, h] at hf
      have hs' : s < 12 := by unfold short at hs; omega
      change n%13 < s at hrs
      refine ⟨s, moves.mpr (.inl hs), by omega, ?_⟩
      rw [show (n-s)/13+1 = n/13 by omega, show (n-s)%13 = 13+n%13-s by omega]
      exact he _
    · have hi : k ≤ n/13+1 := by
        apply Nat.le_of_dvd (by omega)
        exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true hl)
      change 7 ≤ n%13 at hr7
      refine ⟨13*k-6, moves.mpr (.inr rfl), by omega, ?_⟩
      rw [wrap (show (n-(13*k-6))/13+k = n/13+1 by omega),
          show (n-(13*k-6))%13 = n%13-7 by omega]
      exact he _

theorem outcome (k : Nat) : (fun n => value k n = 0) = second := by
  funext n
  exact propext (features _ _ ⟨n%13, by omega⟩).2

theorem periodic {k : Nat} (hk : 0 < k) : Pure (value k) (13*k) := by
  refine ⟨by omega, fun n => ?_⟩
  unfold value
  rw [show (n+13*k)/13 = n/13+k by omega, show (n+13*k)%13 = n%13 by omega,
      show n/13+k+1 = n/13+1+k by omega]
  simp only [flag, Nat.add_mod_right]

/- Column five is 2 precisely in first blocks. Once the outcome profile
   forces a whole number of blocks, this column determines the period. -/
private theorem marker (k i : Nat) : value k (13*i+5) = 2 ↔ i%k = 0 := by
  unfold value
  rw [show (13*i+5)/13 = i by omega, show (13*i+5)%13 = 5 by omega]
  simp [row, flag]

theorem minimal {k : Nat} (hk : 0 < k) : Least (value k) (13*k) := by
  have pureG := periodic hk
  refine ⟨⟨pureG.1, 0, fun n _ => pureG.2 n⟩, ?_⟩
  rintro p ⟨hp, N, h⟩
  have h13 : Tail second p := by
    rw [← outcome k]
    exact ⟨hp, N, fun n hn => congrArg (fun x => x = 0) (h n hn)⟩
  obtain ⟨q, rfl⟩ := second_divides h13
  have hN := Nat.le_mul_of_pos_left N (by omega : 0 < k)
  have e := h (13*(k*N)+5) (by omega)
  rw [show 13*(k*N)+5+13*q = 13*(k*N+q)+5 by omega] at e
  have hq : (k*N+q)%k = 0 :=
    (marker _ _).mp (e.trans ((marker _ _).mpr (by simp)))
  rw [Nat.mul_add_mod] at hq
  have := Nat.le_of_dvd (by omega : 0 < q) (Nat.dvd_of_mod_eq_zero hq)
  omega

end Other

theorem other_realization {k : Nat} (hk : 0 < k) :
    ∃ g, Positive (other k) ∧ Bounded (other k) ∧ IsSG (other k) g ∧
      (fun n => g n = 0) = second ∧ Pure g (13*k) ∧ Least g (13*k) ∧
      (∀ n, g n ≤ 4) := by
  refine ⟨Other.value k, ?_, ⟨13*k, ?_⟩, Other.mex hk, Other.outcome k,
    Other.periodic hk, Other.minimal hk, ?_⟩
  · intro s hs
    unfold other at hs
    omega
  · intro s hs
    unfold other at hs
    omega
  · intro n
    exact (Other.features _ _ ⟨n%13, by omega⟩).1

end PureGame
