import Compress

namespace Liu
variable {g : Word} {T : Rule} {M p n k d x : Nat}

theorem listLower (N : List Nat) (nd : N.Nodup) (hs : Sub (Tab N) T) (h : AtMost k T) :
    N.length ≤ k := by
  obtain ⟨l,le,sub⟩ := h
  exact Nat.le_trans (nd.length_le_of_subset (l₂:=l) (fun _ hd => sub (hs hd))) le

theorem height3 (h : SG T g) (v : g n=3) : ¬ AtMost 2 T := by
  obtain ⟨u,hu,_,zu⟩ := h.cover n 0 (by omega)
  obtain ⟨w,hw,_,zw⟩ := h.cover n 1 (by omega)
  obtain ⟨t,ht,_,zt⟩ := h.cover n 2 (by omega)
  have uw : u ≠ w := by intro e; subst u; omega
  have ut : u ≠ t := by intro e; subst u; omega
  have wt : w ≠ t := by intro e; subst w; omega
  intro h2
  have sub : Sub (Tab [u,w,t]) T := by
    intro d hd
    simp [Tab] at hd
    rcases hd with rfl|rfl|rfl <;> assumption
  have := listLower [u,w,t] (by simp [uw,ut,wt]) sub h2
  simp at this

def cyclic (p : Nat) (f : Word) (n : Nat) := f (n%p)

theorem cyclicPeriod (f : Word) (p : Nat) : Period (cyclic p f) p := by
  intro n
  simp [cyclic]

theorem cyclicSG (pp : 0<p) (f : Word) (pos : ∀ d, T d → 0<d ∧ d<p)
    (avoid : ∀ d, T d → ∀ x, x<p → ∀ y, y<p → (y=x+d ∨ y+p=x+d) → f y ≠ f x)
    (cover : ∀ x, x<p → ∀ k, k<f x → ∃ d, T d ∧ d≤x ∧ f (x-d)=k) : SG T (cyclic p f) := by
  refine ⟨fun d hd => (pos d hd).1,?_,?_⟩
  · intro d hd x
    unfold cyclic
    rw [← Nat.mod_add_mod]
    have h := Nat.mod_lt x pp
    have := pos d hd
    apply avoid d hd _ h _ (Nat.mod_lt _ pp)
    by_cases le : x%p+d<p
    · exact .inl (Nat.mod_eq_of_lt le)
    · exact .inr (by rw [Nat.mod_eq_sub_mod (by omega : x%p+d≥p),
        Nat.mod_eq_of_lt (by omega : x%p+d-p<p)]; omega)
  · intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      by_cases lt : n<p
      · unfold cyclic at hk
        rw [Nat.mod_eq_of_lt lt] at hk
        obtain ⟨d,hd,l,v⟩ := cover n lt k hk
        exact ⟨d,hd,l,by unfold cyclic; rwa [Nat.mod_eq_of_lt (by omega : n-d<p)]⟩
      have eq := cyclicPeriod f p (n-p)
      rw [Nat.sub_add_cancel (by omega)] at eq
      obtain ⟨d,hd,l,v⟩ := ih (n-p) (by omega) k (by omega)
      exact ⟨d,hd,by omega,by rw [show n-d=n-p-d+p by omega,cyclicPeriod f p,v]⟩

def cell (M n : Nat) := (if n<M then 0 else 2) + (n%4)/2
def seq (M : Nat) := cyclic (2*M-1) (cell M)
def shortRule (M : Nat) := Tri 2 (M-1) (M+1)
def longRule (M : Nat) := Five 2 6 (M-1) M (M+5)

theorem noEqual (m : Nat) (big : 3≤m) (d : Nat) (hd : shortRule (4*m) d ∨ longRule (4*m) d)
    (x : Nat) (hx : x<2*(4*m)-1) (y : Nat) (hy : y<2*(4*m)-1)
    (eq : y=x+d ∨ y+(2*(4*m)-1)=x+d) : cell (4*m) y ≠ cell (4*m) x := by
  unfold shortRule longRule Tri Five at hd
  unfold cell
  split <;> split <;> omega

theorem commonCover (m : Nat) (big : 3≤m) (x : Nat) (hx : x<2*(4*m)-1) (k : Nat)
    (hk : k<cell (4*m) x) :
    (2≤x ∧ cell (4*m) (x-2)=k) ∨ (4*m-1≤x ∧ cell (4*m) (x-(4*m-1))=k) ∨
    ((4*m+1≤x ∧ cell (4*m) (x-(4*m+1))=k) ∧
    ((6≤x ∧ cell (4*m) (x-6)=k) ∨ (4*m≤x ∧ cell (4*m) (x-4*m)=k) ∨
      (4*m+5≤x ∧ cell (4*m) (x-(4*m+5))=k))) := by
  unfold cell at *
  split at hk
  · left; split <;> omega
  by_cases high : k≥2 ∨ x=4*m ∧ k=1
  · left; split <;> omega
  by_cases h : ((x-(4*m-1))%4)/2=k
  · right; left; split <;> omega
  right; right
  constructor
  · split <;> omega
  by_cases l : x<4*m+5
  · by_cases v : x=4*m+2 ∨ x=4*m+4
    · left; split <;> omega
    · right; left; split <;> omega
  · right; right; split <;> omega

theorem realizes (m : Nat) (big : 3≤m) :
    SG (shortRule (4*m)) (seq (4*m)) ∧ SG (longRule (4*m)) (seq (4*m)) := by
  constructor
  · apply cyclicSG (by omega)
    · intro d hd; unfold shortRule Tri at hd; omega
    · exact fun d hd => noEqual m big d (.inl hd)
    intro x hx k hk
    rcases commonCover m big x hx k hk with h|h|⟨h,_⟩
    · exact ⟨2,.inl rfl,h⟩
    · exact ⟨4*m-1,.inr (.inl rfl),h⟩
    · exact ⟨4*m+1,.inr (.inr rfl),h⟩
  · apply cyclicSG (by omega)
    · intro d hd; unfold longRule Five at hd; omega
    · exact fun d hd => noEqual m big d (.inr hd)
    intro x hx k hk
    rcases commonCover m big x hx k hk with h|h|⟨_,h|h|h⟩
    · exact ⟨2,by simp [longRule,Five],h⟩
    · exact ⟨4*m-1,by simp [longRule,Five],h⟩
    · exact ⟨6,by simp [longRule,Five],h⟩
    · exact ⟨4*m,by simp [longRule,Five],h⟩
    · exact ⟨4*m+5,by simp [longRule,Five],h⟩

theorem seqStart (l : n<2*M-1) : seq M n=cell M n := by
  unfold seq cyclic
  rw [Nat.mod_eq_of_lt l]

theorem indispensable (m : Nat) (big : 3≤m) (U : Rule) (sub : Sub U (longRule (4*m)))
    (s : SG U (seq (4*m))) (dn : (d=2 ∧ n=2) ∨ (d=6 ∧ n=4*m+2) ∨
      (d=4*m-1 ∧ n=4*m+7) ∨ (d=4*m ∧ n=4*m+1) ∨ (d=4*m+5 ∧ n=4*m+6)) : U d := by
  have hn : n<2*(4*m)-1 := by omega
  have pos : 0<seq (4*m) n := by
    rw [seqStart hn]
    unfold cell; split <;> omega
  obtain ⟨t,ht,le,z⟩ := s.cover n 0 pos
  rw [seqStart (by omega : n-t<2*(4*m)-1)] at z
  have alt := sub ht
  unfold longRule Five at alt
  unfold cell at z
  have : d=t := by split at z <;> omega
  rwa [this]

theorem minFive (m : Nat) (big : 3≤m) : Minimal (longRule (4*m)) (seq (4*m)) := by
  refine ⟨(realizes m big).2,?_⟩
  intro U sub s d hd
  unfold longRule Five at hd
  rcases hd with h|h|h|h|h
  · exact indispensable m big U sub s (n:=2) (by omega)
  · exact indispensable m big U sub s (n:=4*m+2) (by omega)
  · exact indispensable m big U sub s (n:=4*m+7) (by omega)
  · exact indispensable m big U sub s (n:=4*m+1) (by omega)
  · exact indispensable m big U sub s (n:=4*m+6) (by omega)

theorem cardFive (m : Nat) (big : 3≤m) : ¬AtMost 4 (longRule (4*m)) := by
  intro h
  have sub : Sub (Tab [2,6,4*m-1,4*m,4*m+5]) (longRule (4*m)) := by
    intro d hd
    simpa [Tab,longRule,Five] using hd
  have := listLower _ (by simp; omega) sub h
  simp at this

theorem minThree (m : Nat) (big : 3≤m) : Shortest3 (seq (4*m)) := by
  refine ⟨⟨2,4*m-1,4*m+1,by omega,by omega,by omega,(realizes m big).1⟩,?_⟩
  intro T s
  apply height3 (n:=4*m+2) s
  rw [seqStart (by omega)]
  unfold cell
  split <;> omega

theorem exactPeriod (m : Nat) (big : 3≤m) :
    Period (seq (4*m)) (8*m-1) ∧ ∀ p, 0<p → Period (seq (4*m)) p → 8*m-1≤p := by
  have hp : Period (seq (4*m)) (8*m-1) := by
    rw [show 8*m-1=2*(4*m)-1 by omega]
    exact cyclicPeriod _ _
  refine ⟨hp,?_⟩
  intro p pos h
  by_cases lt : p<8*m-1
  · have h1 := h 0
    have h2 := h (8*m-1-p)
    rw [Nat.sub_add_cancel (by omega)] at h2
    have h3 := hp 0
    rw [Nat.zero_add] at h3 h1
    rw [seqStart (by omega : p<2*(4*m)-1),seqStart (by omega : 0<2*(4*m)-1)] at h1
    rw [h3,seqStart (by omega : 0<2*(4*m)-1),seqStart (by omega : 8*m-1-p<2*(4*m)-1)] at h2
    unfold cell at h1 h2
    simp only [ite_eq_left (show 0<4*m by omega)] at h1 h2
    split at h1 <;> split at h2 <;> omega
  · omega

theorem sharp (m : Nat) (big : 3≤m) :
    Pure (seq (4*m)) ∧ Shortest3 (seq (4*m)) ∧
    Minimal (longRule (4*m)) (seq (4*m)) ∧ AtMost 5 (longRule (4*m)) ∧ ¬AtMost 4 (longRule (4*m)) :=
  ⟨⟨8*m-1,by omega,(exactPeriod m big).1⟩,minThree m big,minFive m big,fiveSize,cardFive m big⟩

end Liu
