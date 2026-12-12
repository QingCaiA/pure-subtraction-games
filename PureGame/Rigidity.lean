import PureGame.RigidityTree

/-! Failure of cyclic extension, including both exceptional initial
words and all compatible lists of small moves. -/

namespace PureGame

open Rigidity

/-- The move set can be infinite. -/
theorem rigidity {S g d} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) d) (hd : d ≤ 12) : Pure g d := by
  rcases small_cases hs hg hp (by omega) checked with h|⟨w, A, _, _, he⟩
  · exact h
  · simp only [exception, Bool.and_eq_true, beq_iff_eq] at he
    have heq : d = 13 := he.1
    omega

namespace Rigidity

theorem pure_mod {g : Nat → Nat} {d} (hp : Pure g d) (n : Nat) : g (n%d) = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd := hp.1
    by_cases h : n < d
    · rw [Nat.mod_eq_of_lt h]
    have hl : d ≤ n := by omega
    rw [Nat.mod_eq_sub_mod hl, ih (n-d) (by omega)]
    have he := hp.2 (n-d)
    rw [Nat.sub_add_cancel hl] at he
    exact he.symm

/-- Coverage of all smaller values comes from the first copy.
Only separation needs a test across copies. -/
theorem pure_iff {S g d w} (hs : Positive S) (hg : IsSG S g) (hd : 0 < d)
    (hw : Word w g d) :
    Pure g d ↔ ∀ s, S s → proper d w (s%d) = true := by
  constructor
  · intro hp s ss
    unfold proper
    apply every_spec.mpr
    intro i hi
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, Nat.add_mod_mod,
      hw.2 i hi, hw.2 _ (Nat.mod_lt _ hd), pure_mod hp]
    have he := (hg (i+s)).1 s ss (by omega)
    rw [Nat.add_sub_cancel] at he
    exact he
  · intro ht
    apply cyclic_pure hs hg hd
    intro i s ss
    have he := every_spec.mp (ht s ss) (i%d) (Nat.mod_lt _ hd)
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, Nat.add_mod_mod,
      Nat.mod_add_mod, hw.2 _ (Nat.mod_lt _ hd)] at he
    exact he

def block7 : List Nat := [0,0,1,1,2,2,3,0,4,1,3,2,4]
def block4 : List Nat := [0,0,1,1,0,2,1,3,2,2,3,3,2]

def choices7 : List (List Nat) :=
  [[10,8,5,3,2], [10,9,8,5,3,2], [11,8,5,3,2], [11,9,8,5,3,2],
   [11,10,8,5,3,2], [11,10,9,8,5,3,2]]

def choice4 : List Nat := [11,8,6,5,2]

def Prefix (S : Nat → Prop) (A : List Nat) : Prop :=
  ∀ s, s < 13 → (S s ↔ s ∈ A)

def Losses (g : Nat → Nat) (j : Nat) : Prop :=
  ∀ n, g n = 0 ↔ n%13 = 0 ∨ n%13 = 1 ∨ n%13 = j

theorem exception_cases {w A} (he : exception 13 w A = true) :
    (w = block7 ∧ A ∈ choices7) ∨ (w = block4 ∧ A = choice4) := by
  simp only [exception, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at he
  simp only [block7, block4, choices7, choice4, List.mem_cons, List.not_mem_nil, or_false]
  exact he.2

theorem prefix_of_moves {S A} (ha : Moves A S (13-1)) : Prefix S A := by
  intro s h
  rw [ha]
  exact ⟨fun ss => ⟨ss, by omega⟩, fun ht => ht.1⟩

theorem losses_of_word {g : Nat → Nat} {w j} (hp : Pure (fun n => g n = 0) 13)
    (hw : Word w g 13)
    (hz : ∀ i : Fin 13, get w i.val = 0 ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = j) :
    Losses g j := by
  intro n
  have h := Nat.mod_lt n (show 0 < 13 by decide)
  rw [← zero_mod hp, ← hw.2 _ h]
  exact hz ⟨_, h⟩

theorem conflicts {S g w} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (hw : Word w g 13)
    (P : Nat → Prop)
    (hc : ∀ r : Fin 13, safe 13 w r.val = true →
      (proper 13 w r.val = false ↔ P r.val)) :
    ¬ Pure g 13 ↔ ∃ s, S s ∧ P (s%13) := by
  have ht (s : Nat) (ss : S s) : proper 13 w (s%13) = false ↔ P (s%13) := by
    apply hc ⟨s%13, Nat.mod_lt _ hp.1⟩
    simp only [safe, Nat.add_mod_mod]
    exact safe_of_move hg hp hw ss
  rw [pure_iff hs hg hp.1 hw]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro s ss
    cases hf : proper 13 w (s%13) with
    | true => rfl
    | false => exact False.elim (hn ⟨s, ss, (ht s ss).mp hf⟩)
  · rintro ⟨s, ss, ps⟩ h
    have hf := (ht s ss).mpr ps
    rw [h s ss] at hf
    contradiction

theorem conflicts7 {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (hw : Word block7 g 13) :
    ¬ Pure g 13 ↔ ∃ s, S s ∧ (s%13 = 4 ∨ s%13 = 9) :=
  conflicts hs hg hp hw (fun r => r = 4 ∨ r = 9) (by decide +kernel)

theorem conflicts4 {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (hw : Word block4 g 13) :
    ¬ Pure g 13 ↔ ∃ s, S s ∧ (s%13 = 6 ∨ s%13 = 7) :=
  conflicts hs hg hp hw (fun r => r = 6 ∨ r = 7) (by decide +kernel)

end Rigidity

/-- The second block already has the conflicting move 6 among its
initial moves, whereas the first may need a later move. -/
theorem boundary13_iff {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) :
    ¬ Pure g 13 ↔
      (Losses g 7 ∧ Word block7 g 13 ∧ (∃ A ∈ choices7, Prefix S A) ∧
        ∃ s, S s ∧ (s%13 = 4 ∨ s%13 = 9)) ∨
      (Losses g 4 ∧ Word block4 g 13 ∧ Prefix S choice4) := by
  constructor
  · intro hne
    rcases small_cases hs hg hp (by decide) checked with h|⟨w, A, hw, ha, he⟩
    · exact False.elim (hne h)
    rcases exception_cases he with ⟨rfl, hx⟩|⟨rfl, rfl⟩
    · exact Or.inl ⟨losses_of_word hp hw (by decide +kernel), hw,
        ⟨A, hx, prefix_of_moves ha⟩, (conflicts7 hs hg hp hw).mp hne⟩
    · exact Or.inr ⟨losses_of_word hp hw (by decide +kernel), hw, prefix_of_moves ha⟩
  · rintro (⟨_, hw, _, ht⟩|⟨_, hw, ha⟩)
    · exact (conflicts7 hs hg hp hw).mpr ht
    · exact (conflicts4 hs hg hp hw).mpr
        ⟨6, (ha 6 (by decide)).mpr (by decide), Or.inl (by decide)⟩

theorem boundary13 {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (hne : ¬ Pure g 13) :
    ((∀ n, g n = 0 ↔ n%13 = 0 ∨ n%13 = 1 ∨ n%13 = 7) ∧
      ∃ A ∈ choices7, ∀ s, s < 13 → (S s ↔ s ∈ A)) ∨
    ((∀ n, g n = 0 ↔ n%13 = 0 ∨ n%13 = 1 ∨ n%13 = 4) ∧
      ∀ s, s < 13 → (S s ↔ s ∈ [11,8,6,5,2])) := by
  rcases (boundary13_iff hs hg hp).mp hne with ⟨hl, _, ha, _⟩|⟨hl, _, ha⟩
  · exact Or.inl ⟨hl, ha⟩
  · exact Or.inr ⟨hl, ha⟩


namespace Rigidity

/-- A finite check for a proposed mex prefix. -/
def Verifies (A w : List Nat) : Prop :=
  w.length = 13 ∧ ∀ i : Fin 13,
    get w i.val < 13 ∧
    (∀ s ∈ A, s ≤ i.val → get w (i.val-s) ≠ get w i.val) ∧
    ∀ v : Fin 13, v.val < get w i.val → ∃ s ∈ A, s ≤ i.val ∧ get w (i.val-s) = v.val

noncomputable instance (A w : List Nat) : Decidable (Verifies A w) := by
  unfold Verifies
  infer_instance

theorem verify7 : ∀ A ∈ choices7, Verifies A block7 := by decide +kernel

theorem verify4 : Verifies choice4 block4 := by decide +kernel

theorem word_of_prefix {S g A w} (hs : Positive S) (hg : IsSG S g)
    (ha : Prefix S A) (hv : Verifies A w) : Word w g 13 := by
  refine ⟨hv.1, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨h13, hsep, hcov⟩ := hv.2 ⟨n, hn⟩
    change get w n < 13 at h13
    rcases Nat.lt_trichotomy (get w n) (g n) with l|e|l
    · obtain ⟨s, ss, sl, se⟩ := (hg n).2 _ l
      have := hs s ss
      exact False.elim (hsep s ((ha s (by omega)).mp ss) sl
        ((ih (n-s) (by omega) (by omega)).trans se))
    · exact e
    · obtain ⟨s, sm, sl, se⟩ := hcov ⟨g n, by omega⟩ l
      change s ≤ n at sl
      have ss := (ha s (by omega)).mpr sm
      have := hs s ss
      exact False.elim ((hg n).1 s ss sl
        ((ih (n-s) (by omega) (by omega)).symm.trans se))

/-- A cyclic zero set extends as the outcome sequence exactly when
the moves avoid the cyclic differences of its positions. -/
theorem pure_outcome_iff {S g w d} (hs : Positive S) (hg : IsSG S g)
    (hd : 0 < d) (hw : Word w g d) :
    Pure (fun n => g n = 0) d ↔ ∀ s, S s → safe d w (s%d) = true := by
  constructor
  · intro hp s ss
    simp only [safe, Nat.add_mod_mod]
    exact safe_of_move hg hp hw ss
  · intro ha
    have hz (n : Nat) : g (n%d) = 0 ↔ g n = 0 := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        constructor
        · intro he
          apply Classical.byContradiction
          intro hne
          obtain ⟨s, ss, sl, se⟩ := (hg n).2 0 (Nat.pos_of_ne_zero hne)
          have := hs s ss
          have ht := every_spec.mp (ha s ss) ((n-s)%d) (Nat.mod_lt _ hd)
          simp only [Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq,
            beq_eq_false_iff_ne, Nat.add_mod_mod, Nat.mod_add_mod,
            Nat.sub_add_cancel sl, hw.2 _ (Nat.mod_lt _ hd)] at ht
          exact ht ((ih _ (by omega)).mpr se) he
        · intro he
          apply Classical.byContradiction
          intro hne
          obtain ⟨s, ss, sl, se⟩ := (hg (n%d)).2 0 (Nat.pos_of_ne_zero hne)
          have := hs s ss
          have hle := Nat.mod_le n d
          have hl := Nat.mod_lt n hd
          have ee : (n-s)%d = n%d-s := by
            calc
              (n-s)%d = (n%d-s + d * (n/d))%d := by
                have := Nat.mod_add_div n d
                congr 1
                omega
              _ = (n%d-s)%d := Nat.add_mul_mod_self_left _ _ _
              _ = n%d-s := Nat.mod_eq_of_lt (by omega)
          apply (hg n).1 s ss (by omega)
          rw [he, ← ih (n-s) (by omega), ee]
          exact se
    refine ⟨hd, fun n => propext ?_⟩
    change g (n+d) = 0 ↔ g n = 0
    rw [← hz (n+d), ← hz n, Nat.add_mod_right]

def Avoids (S : Nat → Prop) (F : List Nat) : Prop :=
  ∀ s, S s → s%13 ∉ F

theorem avoids_iff {S g w F} (hs : Positive S) (hg : IsSG S g) (hw : Word w g 13)
    (hf : ∀ i : Fin 13, safe 13 w i.val = true ↔ i.val ∉ F) :
    Pure (fun n => g n = 0) 13 ↔ Avoids S F := by
  rw [pure_outcome_iff hs hg (by decide : 0 < 13) hw]
  exact ⟨fun h s ss => (hf ⟨s%13, by omega⟩).mp (h s ss),
    fun h s ss => (hf ⟨s%13, by omega⟩).mpr (h s ss)⟩

end Rigidity

/-- A move-only classification. The right side tests no outcomes or SG values. -/
theorem classify13 {S g} (hs : Positive S) (hg : IsSG S g) :
    (Pure (fun n => g n = 0) 13 ∧ ¬ Pure g 13) ↔
      ((∃ A ∈ choices7, Prefix S A) ∧ Avoids S [0,1,6,7,12] ∧
        ∃ s, S s ∧ (s%13 = 4 ∨ s%13 = 9)) ∨
      (Prefix S choice4 ∧ Avoids S [0,1,3,4,9,10,12]) := by
  have a7 (hw : Word block7 g 13) :
      Pure (fun n => g n = 0) 13 ↔ Avoids S [0,1,6,7,12] :=
    avoids_iff hs hg hw (by decide +kernel)
  have a4 (hw : Word block4 g 13) :
      Pure (fun n => g n = 0) 13 ↔ Avoids S [0,1,3,4,9,10,12] :=
    avoids_iff hs hg hw (by decide +kernel)
  constructor
  · rintro ⟨hp, hne⟩
    rcases (boundary13_iff hs hg hp).mp hne with ⟨_, hw, ha, hc⟩|⟨_, hw, ha⟩
    · exact Or.inl ⟨ha, (a7 hw).mp hp, hc⟩
    · exact Or.inr ⟨ha, (a4 hw).mp hp⟩
  · rintro (⟨⟨A, hm, ha⟩, hf, hc⟩|⟨ha, hf⟩)
    · have hw := word_of_prefix hs hg ha (verify7 A hm)
      have hp := (a7 hw).mpr hf
      exact ⟨hp, (conflicts7 hs hg hp hw).mpr hc⟩
    · have hw := word_of_prefix hs hg ha verify4
      have hp := (a4 hw).mpr hf
      exact ⟨hp, (conflicts4 hs hg hp hw).mpr
        ⟨6, (ha 6 (by decide)).mpr (by decide), Or.inl (by decide)⟩⟩

end PureGame
