import PureGame.Basic

/-!
A reflected binary tree of prefixes. At level n we've fixed membership
for exactly the moves 1,...,n. We compute the next mex once for both
children. Every node tests a cyclic criterion for its current word.
-/

namespace PureGame.Rigidity

-- Direct recursors avoid the overhead of course-of-values recursion
-- when the kernel normalizes all 8191 nonempty nodes of the tree.
noncomputable section

def get (w : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ recGet i => Nat.casesOn i x (fun j => recGet j)) w

def has (x : Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ h => x == y || h)

def opts (n : Nat) (w : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun s _ os => get w (n-s) :: os)

def seek (xs : List Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun v => v)
    (fun _ h v => if has v xs then h (v+1) else v)

def every (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k a => f k && a)

def allMoves (f : Nat → Bool) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) true (fun s _ a => f s && a)

def safe (d : Nat) (w : List Nat) (s : Nat) : Bool :=
  every (fun i => !(get w i == 0 && get w ((i+s)%d) == 0)) d

def proper (d : Nat) (w : List Nat) (s : Nat) : Bool :=
  every (fun i => !(get w i == get w ((i+s)%d))) d

def criterion (d : Nat) (w A : List Nat) : Bool :=
  !(allMoves (safe d w) A) ||
    every (fun s => !(safe d w s) || proper d w s) d

def exception (d : Nat) (w A : List Nat) : Bool :=
  d == 13 &&
   ((w == [0,0,1,1,2,2,3,0,4,1,3,2,4] &&
    (A == [10,8,5,3,2] || A == [10,9,8,5,3,2] ||
     A == [11,8,5,3,2] || A == [11,9,8,5,3,2] ||
     A == [11,10,8,5,3,2] || A == [11,10,9,8,5,3,2])) ||
   (w == [0,0,1,1,0,2,1,3,2,2,3,3,2] && A == [11,8,6,5,2]))

def visit : Nat → Nat → List Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat → Bool)
    (fun _ _ _ => true) (fun _ go n w A =>
      let xs := opts n w A
      let m := seek xs 13 0
      let u := w ++ [m]
      !has m xs && (criterion (n+1) u A || exception (n+1) u A) &&
        go (n+1) u ((n+1)::A) && go (n+1) u A)

end

theorem get_step (x j : Nat) (w : List Nat) : get (x::w) (j+1) = get w j := rfl

theorem has_step (x y : Nat) (xs : List Nat) : has x (y::xs) = (x == y || has x xs) := rfl

theorem opts_step (n s : Nat) (w ss : List Nat) :
    opts n w (s::ss) = get w (n-s) :: opts n w ss := rfl

theorem seek_step (xs : List Nat) (k v : Nat) :
    seek xs (k+1) v = (if has v xs then seek xs k (v+1) else v) := rfl

theorem every_step (f : Nat → Bool) (k : Nat) :
    every f (k+1) = (f k && every f k) := rfl

theorem allMoves_step (f : Nat → Bool) (s : Nat) (ss : List Nat) :
    allMoves f (s::ss) = (f s && allMoves f ss) := rfl

theorem visit_step (k n : Nat) (w A : List Nat) :
    visit (k+1) n w A =
      (let xs := opts n w A
       let m := seek xs 13 0
       let u := w ++ [m]
       !has m xs && (criterion (n+1) u A || exception (n+1) u A) &&
        visit k (n+1) u ((n+1)::A) && visit k (n+1) u A) := rfl

def Word (w : List Nat) (g : Nat → Nat) (n : Nat) : Prop :=
  w.length = n ∧ ∀ i, i < n → get w i = g i

def Moves (A : List Nat) (S : Nat → Prop) (n : Nat) : Prop :=
  ∀ s, s ∈ A ↔ S s ∧ s ≤ n

theorem get_append {w : List Nat} (v i : Nat) (h : i < w.length) :
    get (w ++ [v]) i = get w i := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, get_step]
      exact ih _ (by simpa using h)

theorem get_last (w : List Nat) (v : Nat) : get (w ++ [v]) w.length = v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, List.length_cons, get_step]
    exact ih

theorem word_extend {w g n v} (hw : Word w g n) (hv : v = g n) :
    Word (w ++ [v]) g (n+1) := by
  refine ⟨by simp [hw.1], ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
  · rw [e, ← hw.1, get_last, hw.1, hv]
  · rw [get_append _ _ (by rw [hw.1]; exact l), hw.2 _ l]

theorem has_opts {n w A v} :
    has v (opts n w A) = true ↔ ∃ s ∈ A, get w (n-s) = v := by
  induction A with
  | nil => simp [has, opts]
  | cons s A ih =>
    simp only [opts_step, has_step, Bool.or_eq_true, beq_iff_eq, ih]
    simp [eq_comm]

theorem seek_min {xs k v y} (hv : v ≤ y) (hy : has y xs = false) :
    seek xs k v ≤ y := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih =>
    rw [seek_step]
    split
    · next h =>
      exact ih (by
        rcases Nat.eq_or_lt_of_le hv with e|l
        · rw [e, hy] at h
          contradiction
        · exact l)
    · exact hv

theorem computed_mex {S g n w A}
    (hs : Positive S) (hg : IsSG S g) (hw : Word w g n) (ha : Moves A S n)
    (hm : has (seek (opts n w A) 13 0) (opts n w A) = false) :
    seek (opts n w A) 13 0 = g n := by
  have ht : has (g n) (opts n w A) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne, has_opts]
    rintro ⟨s, sm, he⟩
    obtain ⟨st, sl⟩ := (ha s).mp sm
    have := hs s st
    rw [hw.2 _ (by omega)] at he
    exact (hg n).1 s st sl he
  rcases Nat.eq_or_lt_of_le (seek_min (k := 13) (Nat.zero_le _) ht) with e|l
  · exact e
  · obtain ⟨s, st, sl, he⟩ := (hg n).2 _ l
    have := hs s st
    have h : has (seek (opts n w A) 13 0) (opts n w A) = true :=
      has_opts.mpr ⟨s, (ha s).mpr ⟨st, sl⟩, (hw.2 _ (by omega)).trans he⟩
    rw [hm] at h
    contradiction

theorem extract {S g d k n w A}
    (hs : Positive S) (hg : IsSG S g)
    (hw : Word w g n) (ha : Moves A S n)
    (lo : n < d) (hi : d ≤ n+k) (h : visit k n w A = true) :
    ∃ u B, Word u g d ∧ Moves B S (d-1) ∧
      (criterion d u B = true ∨ exception d u B = true) := by
  induction k generalizing n w A with
  | zero => omega
  | succ k ih =>
    rw [visit_step] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨hm, hc⟩, h1⟩, h0⟩ := h
    have hwu := word_extend hw (computed_mex hs hg hw ha hm)
    by_cases he : d = n+1
    · subst d
      exact ⟨_, A, hwu, ha, hc⟩
    by_cases si : S (n+1)
    · apply ih hwu _ (by omega) (by omega) h1
      intro s
      rw [List.mem_cons, ha]
      constructor
      · rintro (rfl|⟨ss, le⟩)
        · exact ⟨si, Nat.le_refl _⟩
        · exact ⟨ss, by omega⟩
      · rintro ⟨ss, le⟩
        by_cases eq : s = n+1
        · exact .inl eq
        · exact .inr ⟨ss, by omega⟩
    · apply ih hwu _ (by omega) (by omega) h0
      intro s
      rw [ha]
      constructor
      · exact fun ⟨ss, le⟩ => ⟨ss, by omega⟩
      · rintro ⟨ss, le⟩
        have : s ≠ n+1 := by rintro rfl; exact si ss
        exact ⟨ss, by omega⟩

theorem every_spec {f k} : every f k = true ↔ ∀ i, i < k → f i = true := by
  induction k with
  | zero => exact ⟨fun _ _ h => by omega, fun _ => rfl⟩
  | succ k ih =>
    rw [every_step, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, ht⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
      · exact e.symm ▸ h
      · exact ht i l
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

theorem moves_spec {f A} : allMoves f A = true ↔ ∀ s ∈ A, f s = true := by
  induction A with
  | nil => simp [allMoves]
  | cons s A ih => simp [allMoves_step, ih]

theorem zero_mod {g : Nat → Nat} {d} (hp : Pure (fun i => g i = 0) d) (n : Nat) :
    g (n%d) = 0 ↔ g n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd := hp.1
    by_cases h : n < d
    · rw [Nat.mod_eq_of_lt h]
    have hl : d ≤ n := by omega
    rw [Nat.mod_eq_sub_mod hl, ih (n-d) (by omega)]
    have he : (g (n-d+d) = 0) = (g (n-d) = 0) := hp.2 (n-d)
    rw [Nat.sub_add_cancel hl] at he
    exact Iff.of_eq he.symm

theorem safe_of_move {S g d w s} (hg : IsSG S g) (hp : Pure (fun i => g i = 0) d)
    (hw : Word w g d) (ss : S s) : safe d w s = true := by
  unfold safe
  apply every_spec.mpr
  intro i hi
  simp only [Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq,
    beq_eq_false_iff_ne, Ne]
  rw [hw.2 i hi, hw.2 _ (Nat.mod_lt _ hp.1), zero_mod hp]
  intro h0 he
  apply (hg (i+s)).1 s ss (by omega)
  rw [Nat.add_sub_cancel, h0, he]

theorem cyclic_separation {S g d w A} (hg : IsSG S g) (hp : Pure (fun i => g i = 0) d)
    (hw : Word w g d) (ha : Moves A S (d-1)) (hc : criterion d w A = true)
    (i s : Nat) (ss : S s) : g (i%d) ≠ g ((i+s)%d) := by
  have hall : allMoves (safe d w) A = true :=
    moves_spec.mpr fun t ht => safe_of_move hg hp hw ((ha t).mp ht).1
  have hs : safe d w (s%d) = true := by
    simp only [safe, Nat.add_mod_mod]
    exact safe_of_move hg hp hw ss
  simp only [criterion, hall, Bool.not_true, Bool.false_or] at hc
  have hr := every_spec.mp hc (s%d) (Nat.mod_lt _ hp.1)
  simp only [hs, Bool.not_true, Bool.false_or] at hr
  have he := every_spec.mp hr (i%d) (Nat.mod_lt _ hp.1)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, Nat.add_mod_mod,
    Nat.mod_add_mod, hw.2 _ (Nat.mod_lt _ hp.1)] at he
  exact he

theorem cyclic_pure {S g d} (hs : Positive S) (hg : IsSG S g) (hd : 0 < d)
    (he : ∀ i s, S s → g (i%d) ≠ g ((i+s)%d)) : Pure g d := by
  let f := fun n => g (n%d)
  have hf : IsSG S f := by
    intro n
    constructor
    · intro s ss sn
      have hv := he (n-s) s ss
      rw [Nat.sub_add_cancel sn] at hv
      exact hv
    · intro v hv
      obtain ⟨s, ss, sn, eq⟩ := (hg (n%d)).2 v hv
      have hl := Nat.mod_le n d
      refine ⟨s, ss, by omega, ?_⟩
      have h : (n-s)%d = (n%d-s)%d := by
        calc
          (n-s)%d = (n%d-s + d * (n/d))%d := by
            have := Nat.mod_add_div n d
            congr 1
            omega
          _ = (n%d-s)%d := Nat.add_mul_mod_self_left _ _ _
      have := Nat.mod_lt n hd
      exact ((congrArg g (h.trans (Nat.mod_eq_of_lt (by omega)))).trans eq)
  have h := unique hs hg hf
  rw [h]
  exact ⟨hd, fun n => congrArg g (Nat.add_mod_right n d)⟩

theorem small_cases {S g d} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun i => g i = 0) d) (hd : d ≤ 13)
    (checked : visit 13 0 [] [] = true) :
    Pure g d ∨ ∃ w A, Word w g d ∧ Moves A S (d-1) ∧ exception d w A = true := by
  have hw : Word [] g 0 := ⟨rfl, fun _ h => by omega⟩
  have ha : Moves [] S 0 := by
    intro s
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨st, sl⟩
    have := hs s st
    omega
  obtain ⟨w, A, wu, au, hc | he⟩ := extract hs hg hw ha hp.1 hd checked
  · exact Or.inl (cyclic_pure hs hg hp.1 (cyclic_separation hg hp wu au hc))
  · exact Or.inr ⟨w, A, wu, au, he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 2048 in
theorem checked : visit 13 0 [] [] = true := by decide +kernel

end PureGame.Rigidity
