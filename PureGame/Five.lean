import PureGame.Basic

/-! The five-move exception has a transient at heap 5. -/

namespace PureGame

/-- First block 0011021322332, followed by repetitions of 0011041322332. -/
def fiveValue (n : Nat) : Nat :=
  if n = 5 then 2
  else [0,0,1,1,0,4,1,3,2,2,3,3,2][n % 13]?.getD 0

private theorem five_eq {n m : Nat} (hn : 6 ≤ n) (hm : 6 ≤ m)
    (he : n % 13 = m % 13) : fiveValue n = fiveValue m := by
  simp only [fiveValue, ite_eq_right (show n ≠ 5 by omega),
    ite_eq_right (show m ≠ 5 by omega), he]

/- For n ≥ 17 every option is beyond the transient. The interval [17,29]
   represents all thirteen residues, with all five moves legal. -/
private theorem five_window (n : Nat) :
    ∃ i : Fin 30, ∀ t, t ≤ 11 → (t ≤ n ↔ t ≤ i.val) ∧
      fiveValue (n-t) = fiveValue (i.val-t) := by
  by_cases h : n < 17
  · exact ⟨⟨n, by omega⟩, fun _ _ => ⟨Iff.rfl, rfl⟩⟩
  let j := 17 + (n - 17) % 13
  refine ⟨⟨j, by omega⟩, ?_⟩
  intro t ht
  change (t ≤ n ↔ t ≤ j) ∧ fiveValue (n-t) = fiveValue (j-t)
  exact ⟨by omega, five_eq (by omega) (by omega) (by omega)⟩

private theorem five_check : ∀ i : Fin 30,
    fiveValue i.val ≤ 4 ∧
    (∀ s : Fin 12, s.val ∈ [11,8,6,5,2] → s.val ≤ i.val →
      fiveValue (i.val-s.val) ≠ fiveValue i.val) ∧
    (∀ v : Fin 4, v.val < fiveValue i.val → ∃ s : Fin 12,
      s.val ∈ [11,8,6,5,2] ∧ s.val ≤ i.val ∧ fiveValue (i.val-s.val) = v.val) := by
  decide +kernel

/-- The block formula satisfies both parts of the mex rule at every heap. -/
theorem five_isSG {S : Nat → Prop} (hs : ∀ s, S s ↔ s ∈ [11,8,6,5,2]) :
    IsSG S fiveValue := by
  intro n
  obtain ⟨i, h⟩ := five_window n
  have hn : fiveValue n = fiveValue i.val := (h 0 (by decide)).2
  obtain ⟨bound, avoid, cover⟩ := five_check i
  constructor
  · intro s hs' hsn
    have sm := (hs s).mp hs'
    have sl : s ≤ 11 := by simp at sm; omega
    rw [hn, (h s sl).2]
    exact avoid ⟨s, by omega⟩ sm ((h s sl).1.mp hsn)
  · intro v hv
    rw [hn] at hv
    obtain ⟨s, sm, si, e⟩ := cover ⟨v, by omega⟩ hv
    have he := h s.val (by omega)
    exact ⟨s.val, (hs _).mpr sm, he.1.mpr si, he.2.trans e⟩

theorem five_formula {S : Nat → Prop} {g : Nat → Nat}
    (hs : ∀ s, S s ↔ s ∈ [11,8,6,5,2]) (hg : IsSG S g) : g = fiveValue := by
  refine unique ?_ hg (five_isSG hs)
  intro s h
  have := (hs s).mp h
  simp at this
  omega

theorem five_tail {S : Nat → Prop} {g : Nat → Nat}
    (hs : ∀ s, S s ↔ s ∈ [11,8,6,5,2]) (hg : IsSG S g) : Tail g 13 := by
  rw [five_formula hs hg]
  exact ⟨by decide, 6, fun n hn => five_eq (by omega) hn (Nat.add_mod_right n 13)⟩

end PureGame
