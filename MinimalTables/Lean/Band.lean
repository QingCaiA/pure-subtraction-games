import Base
namespace Liu

/- The short part has length B, the final run of zeros ends at L-1, and p=c+L. -/
structure Band (a b c B L : Nat) (g : Word) : Prop where
  pa : 0<a
  ab : a<b
  bc : b<c
  grid : Grid a B
  len : B=L+a
  big : a≤L
  bl : L<b
  br : b≤B
  cl : B<c
  cr : c≤b+a
  side : L=a ∨ c=b+a
  per : Period g (c+L)
  s : SG (Tri a b c) g

def Touch (a B n d : Nat) := ∃ j, Grid a j ∧ j<B ∧ d+j≤n ∧ n<d+j+a
def Pack (a c B L : Nat) (T : Rule) :=
  ∃ U, Sub U T ∧ AtMost 5 U ∧ U a ∧
    ∀ n, L≤n → n<c+L → ∃ d, U d ∧ Touch a B n d

variable {a b c B L i j n d x y z t : Nat} {g : Word} {T U : Rule}

theorem leftRoom (hb : Grid a B) (hj : Grid a j) (h : j<B) : j+2*a≤B := hj.gap hb h

variable (w : Band a b c B L g)
include w

theorem bandLow (lt : n<B) : Z g n ↔ Low a n := by
  have q : Setup a b c g (Tri a b c) := ⟨w.pa,w.ab,w.bc,w.s,w.s⟩
  by_cases h : n<b
  · exact early q h
  have len := w.len
  have big := w.big
  have bl := w.bl
  exact iff_of_false (afterB q (by omega) (by omega))
    (alt (w.grid.minus grid2 rfl) (by omega) (by omega))

theorem bandValue (lt : n<B) : g n<2 := by
  have cl := w.cl
  have bl := w.bl
  have len := w.len
  have big := w.big
  by_cases l : n<b
  · by_cases h : 2≤g n
    · obtain ⟨d,hd,le,hd0⟩ := w.s.cover n 0 (by omega)
      obtain ⟨e,he,le',he1⟩ := w.s.cover n 1 (by omega)
      unfold Tri at hd he
      have : d=e := by omega
      subst e
      omega
    · omega
  have prev : Z g (n-a) := (bandLow w (by omega)).mpr
    ⟨_,w.grid.minus grid2 rfl,by omega,by omega⟩
  have prev' := first w.s w.ab w.bc (x:=n-b) (by omega)
  unfold Z at prev prev'
  by_cases h : 2≤g n
  · obtain ⟨d,hd,le,z⟩ := w.s.cover n 1 (by omega)
    rcases hd with hd|hd|hd <;> subst d <;> omega
  · omega

theorem bandWin (ln : L≤n) (lt : n<c+L) : ¬Z g n := by
  have pa := w.pa
  have len := w.len
  have big := w.big
  have bl := w.bl
  have br := w.br
  have cr := w.cr
  have q : Setup a b c g (Tri a b c) := ⟨pa,w.ab,w.bc,w.s,w.s⟩
  by_cases l : n<B
  · rw [bandLow w l]
    exact alt (w.grid.minus grid2 rfl) (by omega) (by omega)
  by_cases h : n<c
  · exact afterB q (by omega) (by omega)
  by_cases z : Low a (n-c)
  · exact w.s.block (.inr (.inr rfl)) ((bandLow w (by omega)).mpr z) (by omega)
  rcases w.side with e|e
  · exact False.elim (z ⟨_,grid0,by omega,by omega⟩)
  have zl : Low a (n-b) := by
    rw [toggle pa (by omega),show n-b-a=n-c by omega]
    exact z
  exact w.s.block (.inr (.inl rfl)) ((bandLow w (by omega)).mpr zl) (by omega)

theorem touchIff (hn : n<c+L) : Touch a B n d ↔ d≤n ∧ Z g (n-d) := by
  have len := w.len
  constructor
  · rintro ⟨j,hj,lj,l,r⟩
    have := hj.gap w.grid lj
    exact ⟨by omega, (bandLow w (by omega)).mpr ⟨_,hj,by omega,by omega⟩⟩
  · rintro ⟨le,z⟩
    have nb : n-d<B := by
      by_cases h : L≤n-d
      · exact False.elim (bandWin w h (by omega) z)
      · omega
    obtain ⟨j,hj,l,r⟩ := (bandLow w nb).mp z
    exact ⟨_,hj,by omega,by omega,by omega⟩

theorem touchAny (s : SG T g) (ln : L≤n) (hn : n<c+L) : ∃ d, T d ∧ Touch a B n d := by
  obtain ⟨d,hd,le,z⟩ := s.win (bandWin w ln hn)
  exact ⟨d,hd,(touchIff w hn).mpr ⟨le,z⟩⟩

theorem bandOne (z : Z g x) (l : x<B) : g (x+a) = 1 := by
  have len := w.len
  have cl := w.cl
  have lx : x<L := by
    by_cases h : x<L
    · exact h
    · exact False.elim (bandWin w (by omega) (by omega) z)
  have := bandValue w (n:=x+a) (by omega)
  have nz := w.s.avoid (d:=a) (.inl rfl) x
  unfold Z at z
  omega

theorem fromPack (h : Minimal T g) (pk : Pack a c B L T) : AtMost 5 T := by
  obtain ⟨U,sub,sz,ua,cov⟩ := pk
  have len := w.len
  have cr := w.cr
  have bc := w.bc
  have pa := w.pa
  have big := w.big
  refine fromSub h ?_ sub sz
  apply h.1.rebuild w.per (by omega) sub
  intro n hn k hk
  by_cases l : n<B
  · have := bandValue w l
    have lo : ¬ Low a n := fun hl => by
      have zz := (bandLow w l).mpr hl
      unfold Z at zz
      omega
    have na : a≤n := by
      by_cases lt : n<a
      · exact False.elim (lo ⟨_,grid0,by omega,by omega⟩)
      · omega
    have zl : Low a (n-a) := by
      by_cases hg : Low a (n-a)
      · exact hg
      · exact False.elim (lo ((toggle pa na).mpr hg))
    have z := (bandLow w (by omega)).mpr zl
    unfold Z at z
    exact ⟨a,ua,na,by omega⟩
  by_cases k0 : k=0
  · obtain ⟨d,hd,t⟩ := cov n (by omega) hn
    rw [k0]
    exact ⟨d,hd,(touchIff w hn).mp t⟩
  by_cases k1 : k=1
  · obtain ⟨d,hd,t⟩ := cov (n-a) (by omega) (by omega)
    obtain ⟨le,z⟩ := (touchIff w (by omega : n-a<c+L)).mp t
    have zb : n-a-d<B := by
      by_cases hh : L≤n-a-d
      · exact False.elim (bandWin w hh (by omega) z)
      · omega
    exact ⟨d,hd,by omega,by rw [k1,show n-d=n-a-d+a by omega]; exact bandOne w z zb⟩
  obtain ⟨d,hd,le,z⟩ := w.s.cover n k hk
  by_cases hd' : d=a
  · exact ⟨d,hd' ▸ ua,le,z⟩
  unfold Tri at hd
  have := bandValue w (n:=n-d) (by omega)
  omega

end Liu
