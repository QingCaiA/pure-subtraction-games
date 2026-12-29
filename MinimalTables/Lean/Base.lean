import Game
namespace Liu

def Grid (a x : Nat) := 2*a ∣ x
def Low (a n : Nat) := ∃ x, Grid a x ∧ x ≤ n ∧ n < x+a

variable {a b c d n m t u r v x y i j B : Nat} {g : Word} {T : Rule}

theorem grid0 : Grid a 0 := Nat.dvd_zero _
theorem grid2 : Grid a (2*a) := Nat.dvd_refl _
theorem Grid.plus (h : Grid a x) (k : Grid a y) (e : x+y=n) : Grid a n :=
  e ▸ Nat.dvd_add h k
theorem Grid.minus (h : Grid a x) (k : Grid a y) (e : x-y=n) : Grid a n :=
  e ▸ Nat.dvd_sub h k
theorem Grid.gap (h : Grid a x) (k : Grid a y) (e : x<y) : x+2*a ≤ y := by
  have := Nat.le_of_dvd (show 0<y-x by omega) (k.minus h rfl)
  omega
theorem Grid.order (h : Grid a x) (k : Grid a y) (e : x<y+2*a) : x ≤ y := by
  by_cases b : y<x
  · have := k.gap h b; omega
  · omega

theorem splitGrid (pa : 0<a) (n : Nat) : ∃ x, Grid a x ∧ x ≤ n ∧ n < x+2*a := by
  refine ⟨2*a*(n/(2*a)), Nat.dvd_mul_right _ _, ?_⟩
  have := Nat.mod_add_div n (2*a)
  have := Nat.mod_lt n (show 0<2*a by omega)
  omega

theorem low_iff (h : Grid a x) (l : x≤n) (r : n<x+2*a) : Low a n ↔ n<x+a := by
  refine ⟨?_,fun k => ⟨x,h,l,k⟩⟩
  rintro ⟨j,hj,lj,rj⟩
  have := hj.order h (by omega)
  omega

theorem alt (h : Grid a x) (l : x+a≤n) (r : n<x+2*a) : ¬Low a n :=
  fun z => by have := (low_iff h (by omega) r).mp z; omega

theorem toggle (pa : 0<a) (l : a≤n) : Low a n ↔ ¬ Low a (n-a) := by
  obtain ⟨i,hi,li,ri⟩ := splitGrid pa n
  rw [low_iff hi li ri]
  by_cases h : n<i+a
  · have pos : 0<i := by omega
    have := grid0.gap hi pos
    have g' := hi.minus grid2 rfl
    exact iff_of_true h (alt g' (by omega) (by omega))
  · have hl : Low a (n-a) := ⟨i,hi,by omega,by omega⟩
    exact iff_of_false h (fun hh => hh hl)

structure Setup (a b c : Nat) (g : Word) (T : Rule) : Prop where
  pa : 0 < a
  ab : a < b
  bc : b < c
  s : SG (Tri a b c) g
  u : SG T g

variable (q : Setup a b c g T)
include q

theorem early (hn : n<b) : Z g n ↔ Low a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have pa := q.pa
    by_cases h : n<a
    · exact iff_of_true (first q.s q.ab q.bc h) ⟨0,grid0,by omega,by omega⟩
    rw [toggle pa (by omega), ← ih (n-a) (by omega) (by omega)]
    refine ⟨fun z => q.s.down (.inl rfl) z (by omega), fun z => q.s.lost ?_⟩
    have bc := q.bc
    rintro d (rfl|rfl|rfl) le
    · exact z
    · omega
    · omega

theorem beginZ (hn : n<a) : Z g n := first q.s q.ab q.bc hn
theorem beginN (l : a≤n) (r : n<2*a) : ¬Z g n :=
  q.s.block (.inl rfl) (beginZ q (n:=n-a) (by omega)) (by omega)
theorem afterB (l : b≤n) (r : n<b+a) : ¬Z g n :=
  q.s.block (.inr (.inl rfl)) (beginZ q (n:=n-b) (by omega)) (by omega)
theorem afterC (l : c≤n) (r : n<c+a) : ¬Z g n :=
  q.s.block (.inr (.inr rfl)) (beginZ q (n:=n-c) (by omega)) (by omega)
theorem atP (l : a+b≤n) (r : n<a+b+a) (lt : n<c) : Z g n := by
  apply q.s.lost
  rintro d (rfl|rfl|rfl) le
  · exact afterB q (by omega) (by omega)
  · exact beginN q (by omega) (by omega)
  · omega

theorem hit (hn : ¬Z g n) : ∃ d y, T d ∧ Z g y ∧ d+y=n ∧ 0<d := by
  obtain ⟨d,hd,le,z⟩ := q.u.win hn
  exact ⟨d,n-d,hd,z,by omega,q.u.pos hd⟩

theorem noShort (hd : T d) (hz : Z g x) (l : d≤x) (r : x<d+a) : False :=
  q.u.block hd (beginZ q (n:=x-d) (by omega)) (by omega) hz

theorem oddStep (hd : T d) (hd' : d<B) (hB : Grid a B) (le : B<b) :
    ∃ i, Grid a i ∧ d=i+a := by
  obtain ⟨i,hi,l,r⟩ := splitGrid q.pa d
  have h1 : i+a≤d := by
    by_cases f : d<i+a
    · exact False.elim (noShort q hd ((early q (by omega : d<b)).mpr ⟨i,hi,l,f⟩) (by omega) (by have := q.pa; omega))
    · omega
  have := hi.gap hB (by omega)
  have gj := hi.plus grid2 rfl
  have z := (early q (by omega : i+2*a<b)).mpr ⟨_,gj,by omega,by have := q.pa; omega⟩
  by_cases e : d=i+a
  · exact ⟨i,hi,e⟩
  · exact False.elim (noShort q hd z (by omega) (by omega))

theorem oddMiss (hd : T d) (hd' : d<B) (hB : Grid a B) (le : B<b)
    (z : Z g y) (hy : y<b) (eq : d+y=n) (low : Low a n) : False := by
  obtain ⟨i,hi,e⟩ := oddStep q hd hd' hB le
  obtain ⟨j,hj,l,r⟩ := (early q hy).mp z
  exact alt (hi.plus hj rfl) (by omega) (by omega) low

theorem forceEven (hB : Grid a B) (l : B<b) (r : b<B+a) : T b := by
  have pa := q.pa
  obtain ⟨d,y,hd,z,e,pos⟩ := hit q (afterB q (n:=b) (by omega) (by omega))
  by_cases ld : d<B
  · exact False.elim (oddMiss q hd ld hB l z (by omega) e ⟨B,hB,by omega,r⟩)
  by_cases lt : d<b
  · exact False.elim (noShort q hd ((early q lt).mpr ⟨B,hB,by omega,by omega⟩) (by omega) (by omega))
  rwa [show b=d by omega]

theorem forceOdd (hB : Grid a B) (l : B+a<b) (r : b≤B+2*a) (pc : a+b<c) : T b := by
  have pa := q.pa
  obtain ⟨d,y,hd,z,e,pos⟩ := hit q (afterB q (n:=a+b-1) (by omega) (by omega))
  have hy : y<b := by
    by_cases k : b≤y
    · exact False.elim (afterB q (by omega) (by omega) z)
    · omega
  have hb : d≤b := by
    by_cases k : b<d
    · exact False.elim (noShort q hd (atP q (by omega) (by omega) pc) (by omega) (by omega))
    · omega
  by_cases ld : d<B
  · exact False.elim (oddMiss q hd ld hB (by omega) z hy e
      ⟨_,hB.plus grid2 rfl,by omega,by omega⟩)
  by_cases d1 : d<B+a
  · exact False.elim (noShort q hd ((early q (by omega : d<b)).mpr
      ⟨B,hB,by omega,d1⟩) (by omega) (by omega))
  by_cases k : d<b
  · exact False.elim (beginN q (by omega) (by omega) z)
  rwa [show b=d by omega]

theorem wrap (hn : n<c) (le : a+b≤n) : Z g n ↔ Z g (n-(a+b)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have pa := q.pa
    have ab := q.ab
    by_cases l : n<a+b+a
    · exact iff_of_true (atP q le l hn) (beginZ q (by omega))
    have ha := ih (n-a) (by omega) (by omega) (by omega)
    constructor
    · intro z
      apply q.s.lost
      rintro d (hd|hd|hd) h <;> subst d
      · rw [show n-(a+b)-a=n-a-(a+b) by omega, ← ha]
        exact q.s.down (.inl rfl) z (by omega)
      · rw [show n-(a+b)-b=n-b-(a+b) by omega, ← ih (n-b) (by omega) (by omega) (by omega)]
        exact q.s.down (.inr (.inl rfl)) z (by omega)
      · omega
    · intro z
      apply q.s.lost
      rintro d (hd|hd|hd) h <;> subst d
      · rw [ha]
        exact q.s.down (.inl rfl) z (by omega)
      · by_cases k : a+b≤n-b
        · rw [ih (n-b) (by omega) (by omega) k]
          exact q.s.down (.inr (.inl rfl)) z (by omega)
        by_cases k' : b≤n-b
        · exact afterB q k' (by omega)
        intro f
        exact q.s.block (.inl rfl) z (by omega : n-(a+b)+a=n-b) f
      · omega

theorem cycleZ (hK : a+b ∣ i) (e : i+x=n) (lt : n<c) (hx : x<b) (lx : Low a x) : Z g n := by
  subst n
  obtain ⟨k,rfl⟩ := hK
  induction k with
  | zero => simpa using (early q hx).mpr lx
  | succ k ih =>
    have := q.pa
    rw [Nat.mul_succ] at lt ⊢
    rw [wrap q lt (by omega),show (a+b)*k+(a+b)+x-(a+b)=(a+b)*k+x by omega]
    exact ih (by omega)

end Liu
