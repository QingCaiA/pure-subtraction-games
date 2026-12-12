import PureGame.Basic

/-! Periodic losing words for two families of source games. -/

namespace PureGame

/-- A nonempty initial block shorter than its modulus has that least
    eventual period. For a shorter candidate shift, test just before the
    end of a block, far enough beyond the proposed preperiod. -/
theorem block_period {w m : Nat} (hw : 0 < w) (hm : w < m) :
    Least (fun n => n % m < w) m ∧ Pure (fun n => n % m < w) m := by
  have pos : 0 < m := by omega
  have per : Pure (fun n => n % m < w) m := by
    refine ⟨pos, fun n => ?_⟩
    simp only [Nat.add_mod_right]
  refine ⟨⟨⟨pos, 0, fun n _ => per.2 n⟩, ?_⟩, per⟩
  rintro p ⟨hp, N, hN⟩
  by_cases h : m ≤ p
  · exact h
  let t := w - p
  have ht : t < w := by omega
  have lo : w ≤ t + p := by omega
  have hi : t + p < m := by omega
  have enough : N ≤ m * N + t := by
    have := Nat.le_mul_of_pos_right N pos
    rw [Nat.mul_comm] at this
    omega
  have eq := hN _ enough
  change ((m * N + t + p) % m < w) = ((m * N + t) % m < w) at eq
  rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (Nat.lt_trans ht hm)] at eq
  exact (Nat.not_lt.mpr lo (eq.mpr ht)).elim

/-- With all moves from one through k−1, the losing heaps are exactly
    the multiples of k. -/
theorem interval_source {k : Nat} (h : 2 ≤ k) :
    IsLoss (fun t => 0 < t ∧ t < k) (fun n => n % k = 0) ∧
    Least (fun n => n % k = 0) k := by
  constructor
  · intro n
    constructor
    · rintro hn ⟨t, ⟨ht, htk⟩, htn, he⟩
      change (n - t) % k = 0 at he
      change n % k = 0 at hn
      rw [← Nat.sub_add_cancel htn, ← Nat.mod_add_mod, he, Nat.zero_add,
        Nat.mod_eq_of_lt htk] at hn
      exact Nat.ne_of_gt ht hn
    · intro no
      by_cases hn : n % k = 0
      · exact hn
      refine False.elim (no ⟨n % k, ⟨Nat.pos_of_ne_zero hn,
        Nat.mod_lt n (by omega)⟩, Nat.mod_le n k, ?_⟩)
      have e : n - n % k = k * (n / k) := by
        have := Nat.mod_add_div n k
        omega
      change (n - n % k) % k = 0
      simp [e]
  · simpa only [Nat.lt_one_iff] using
      (block_period (w := 1) (m := k) (by decide) (by omega)).1

/-- Adding one legal move toggles the losing status for a singleton set. -/
private theorem shift_block {k : Nat} (h : 0 < k) (x : Nat) :
    (x + k) % (2*k) < k ↔ ¬ x % (2*k) < k := by
  have hr := Nat.mod_lt x (show 0 < 2*k by omega)
  rw [← Nat.mod_add_mod]
  by_cases hsmall : x % (2*k) < k
  · rw [Nat.mod_eq_of_lt (show x % (2*k) + k < 2*k by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (show x % (2*k) + k ≥ 2*k by omega),
      Nat.mod_eq_of_lt (show x % (2*k) + k - 2*k < 2*k by omega)]
    omega

/-- With the single move k, the losing and winning blocks alternate,
    each with length k. -/
theorem single_source {k : Nat} (h : 0 < k) :
    IsLoss (fun t => t = k) (fun n => n % (2*k) < k) ∧
    Least (fun n => n % (2*k) < k) (2*k) ∧
    Pure (fun n => n % (2*k) < k) (2*k) := by
  refine ⟨?_, block_period h (by omega)⟩
  intro n
  by_cases hk : k ≤ n
  · have e := shift_block h (n-k)
    rw [Nat.sub_add_cancel hk] at e
    constructor
    · rintro hn ⟨t, rfl, _, hw⟩
      exact e.mp hn hw
    · exact fun no => e.mpr (fun hw => no ⟨k, rfl, hk, hw⟩)
  · constructor
    · rintro _ ⟨t, rfl, ht, _⟩
      exact hk ht
    · intro _
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end PureGame
