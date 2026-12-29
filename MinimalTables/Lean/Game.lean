import Std

namespace Liu

abbrev Rule := Nat → Prop
abbrev Word := Nat → Nat
def Tri (a b c : Nat) : Rule := fun d => d = a ∨ d = b ∨ d = c
def Z (g : Word) (x : Nat) := g x = 0
def Period (g : Word) (p : Nat) := ∀ n, g (n+p) = g n
def Pure (g : Word) := ∃ p, 0 < p ∧ Period g p
def Sub (U T : Rule) := ∀ ⦃d⦄, U d → T d
def Tab (l : List Nat) : Rule := fun x => x ∈ l
def AtMost (k : Nat) (U : Rule) := ∃ l : List Nat, l.length ≤ k ∧ Sub U (Tab l)

structure SG (T : Rule) (g : Word) : Prop where
  pos : ∀ ⦃d⦄, T d → 0 < d
  avoid : ∀ ⦃d⦄, T d → ∀ x, g (x+d) ≠ g x
  cover : ∀ n k, k < g n → ∃ d, T d ∧ d ≤ n ∧ g (n-d) = k

def Minimal (T : Rule) (g : Word) := SG T g ∧ ∀ U, Sub U T → SG U g → Sub T U
def Shortest3 (g : Word) :=
  (∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ SG (Tri a b c) g) ∧
  ∀ T, SG T g → ¬ AtMost 2 T

variable {a b c d n x y p k : Nat} {g f : Word} {U T : Rule}

theorem unique (s : SG T g) (t : SG T f) : g = f := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_trichotomy (g n) (f n) with h|h|h
    · obtain ⟨d,hd,le,hf⟩ := t.cover n _ h
      have := s.pos hd
      rw [← ih (n-d) (by omega)] at hf
      exact False.elim (s.avoid hd (n-d) (by rw [Nat.sub_add_cancel le, hf]))
    · exact h
    · obtain ⟨d,hd,le,hg⟩ := s.cover n _ h
      have := s.pos hd
      rw [ih (n-d) (by omega)] at hg
      exact False.elim (t.avoid hd (n-d) (by rw [Nat.sub_add_cancel le, hg]))

theorem SG.block (s : SG T g) (h : T d) (hx : Z g x) (e : x+d = y) : ¬ Z g y := by
  subst y
  exact fun hy => s.avoid h x (hy.trans hx.symm)

theorem SG.down (s : SG T g) (h : T d) (hx : Z g x) (e : y+d = x) : ¬ Z g y :=
  fun hy => s.block h hy e hx

theorem SG.win (s : SG T g) (h : ¬ Z g n) : ∃ d, T d ∧ d ≤ n ∧ Z g (n-d) :=
  s.cover n 0 (by unfold Z at h; omega)

theorem SG.lost (s : SG T g) (h : ∀ d, T d → d ≤ n → ¬ Z g (n-d)) : Z g n := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨d,hd,le,z⟩ := s.win hn
  exact h _ hd le z

theorem shift (hp : Period g p) (hx : Z g x) (h : x+p=y) : Z g y := by
  subst y
  exact (hp x).trans hx

theorem SG.rebuild (s : SG T g) (hp : Period g p) (pp : 0 < p) (sub : Sub U T)
    (h : ∀ n, n < p → ∀ k, k < g n → ∃ d, U d ∧ d ≤ n ∧ g (n-d) = k) : SG U g := by
  refine ⟨fun _ hd => s.pos (sub hd), fun _ hd => s.avoid (sub hd), ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < p
    · exact h n hn
    have e := hp (n-p)
    rw [Nat.sub_add_cancel (by omega)] at e
    intro k hk
    obtain ⟨d,hd,le,z⟩ := ih (n-p) (by omega) k (by omega)
    exact ⟨d,hd,by omega,by rw [show n-d=n-p-d+p by omega, hp,z]⟩

theorem truncate (s : SG T g) (hp : Period g p) (pp : 0 < p) :
    SG (fun d => T d ∧ d < p) g := by
  apply s.rebuild hp pp (fun _ h => h.1)
  intro n hn k hk
  obtain ⟨d,hd,le,z⟩ := s.cover _ _ hk
  exact ⟨d,⟨hd,by omega⟩,le,z⟩

theorem cutoff (s : Minimal T g) (hp : Period g p) (pp : 0 < p) (hd : T d) : d < p :=
  (s.2 _ (fun _ h => h.1) (truncate s.1 hp pp) hd).2

theorem fromSub (s : Minimal T g) (u : SG U g) (h : Sub U T) (size : AtMost k U) : AtMost k T := by
  obtain ⟨l,hl,b⟩ := size
  exact ⟨l,hl,fun _ hd => b (s.2 U h u hd)⟩

theorem forced (s : Minimal T g) (u : SG (Tri a b c) g) (ha : T a) (hb : T b) (hc : T c) :
    AtMost 5 T := by
  apply fromSub s u
  · rintro d (rfl|rfl|rfl) <;> assumption
  · exact ⟨[a,b,c], by simp, fun d hd => by simpa [Tab, Tri] using hd⟩

theorem first (s : SG (Tri a b c) g) (ab : a < b) (bc : b < c) (h : x < a) : Z g x := by
  apply s.lost
  rintro d (rfl|rfl|rfl) le <;> omega

theorem minStep (s : SG (Tri a b c) g) (ab : a < b) (bc : b < c) (u : SG T g) : T a := by
  have pa := s.pos (d:=a) (.inl rfl)
  obtain ⟨d,hd,h,_⟩ := u.win (s.block (.inl rfl) (first s ab bc (x:=0) pa) (y:=a) (by omega))
  have : a ≤ d := by
    apply Classical.byContradiction
    intro lt
    exact u.block hd (first s ab bc (x:=0) pa) (by omega : 0+d=d) (first s ab bc (by omega))
  exact (show d=a by omega) ▸ hd

end Liu
