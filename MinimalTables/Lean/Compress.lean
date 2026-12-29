import Band
namespace Liu

variable {a b c B L i j n d x y z t l h : Nat} {g : Word} {T U : Rule}

theorem leastNat (R : Rule) (ex : ∃ d, R d) : ∃ x, R x ∧ ∀ d, R d → x≤d := by
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases f : ∃ d, R d ∧ d<n
    · obtain ⟨d,h,k⟩ := f
      exact ih _ k h
    exact ⟨n,hn,fun d h => Nat.le_of_not_lt (fun lt => f ⟨d,h,lt⟩)⟩

theorem greatestNat (R : Rule) (m : Nat) (ex : ∃ d, R d ∧ d≤m) :
    ∃ x, R x ∧ x≤m ∧ ∀ d, R d → d≤m → d≤x := by
  obtain ⟨d,h,l⟩ := ex
  obtain ⟨j,⟨x,hx,lx,eq⟩,minj⟩ := leastNat (fun j => ∃ x, R x ∧ x≤m ∧ j=m-x)
    ⟨m-d,d,h,l,rfl⟩
  exact ⟨x,hx,lx,fun i hi li => by have := minj (m-i) ⟨i,hi,li,rfl⟩; omega⟩

def Five (a l x y h : Nat) : Rule := fun d => d=a ∨ d=l ∨ d=x ∨ d=y ∨ d=h

theorem fiveSize : AtMost 5 (Five a l x y h) :=
  ⟨[a,l,x,y,h],by simp,fun _ hd => by simpa [Tab,Five] using hd⟩

theorem makePack (ha : T a) (hl : T l) (hx : T x) (hy : T y) (hh : T h)
    (cov : ∀ n, L≤n → n<c+L → ∃ d, Five a l x y h d ∧ Touch a B n d) : Pack a c B L T := by
  refine ⟨Five a l x y h,?_,fiveSize,.inl rfl,cov⟩
  rintro d (rfl|rfl|rfl|rfl|rfl) <;> assumption

variable (w : Band a b c B L g)
include w

theorem residue (s : SG T g) (hd : T d) (le : d≤L) : ∃ j, Grid a j ∧ d=j+a := by
  have len := w.len
  have big := w.big
  have pa := w.pa
  by_cases l : d<B-2*a
  · exact oddStep ⟨pa,w.ab,w.bc,w.s,s⟩ hd l (w.grid.minus grid2 rfl) (by have := w.bl; omega)
  by_cases eq : d=L
  · exact ⟨_,w.grid.minus grid2 rfl,by omega⟩
  have z := (bandLow w (by omega : d<B)).mpr ⟨_,w.grid.minus grid2 rfl,by omega,by omega⟩
  exact False.elim (s.block hd (first w.s w.ab w.bc (x:=0) pa) (by omega) z)

theorem complement (s : SG T g) (hd : T d) (bound : d<c+L) (lo : c≤d) :
    ∃ j, Grid a j ∧ c+L-d=j+a := by
  have len := w.len
  have big := w.big
  have pa := w.pa
  obtain ⟨i,hi,l,r⟩ := splitGrid pa (c+L-d)
  have ub := hi.gap w.grid (by omega)
  by_cases e : c+L-d=i+a
  · exact ⟨_,hi,e⟩
  have h : ∃ y, Z g y ∧ c+L≤y+d ∧ y+d<c+L+a := by
    by_cases u : c+L-d<i+a
    · exact ⟨c+L-d,(bandLow w (by omega)).mpr ⟨_,hi,l,u⟩,by omega,by omega⟩
    refine ⟨i+2*a,(bandLow w (by omega)).mpr ⟨_,hi.plus grid2 rfl,by omega,by omega⟩,by omega,by omega⟩
  obtain ⟨y,z,l',r'⟩ := h
  exact False.elim (s.block hd z rfl (shift w.per
    (first w.s w.ab w.bc (x:=y+d-(c+L)) (by omega)) (by omega)))

theorem lowDom (s : SG T g) (hd : T d) (hl : T l) (dl : d≤l) (ll : l≤L) (ln : L≤n)
    (tch : Touch a B n d) : Touch a B n l := by
  obtain ⟨i,hi,ei⟩ := residue w s hd (by omega)
  obtain ⟨k,hk,ek⟩ := residue w s hl ll
  obtain ⟨j,hj,jb,f,r⟩ := tch
  have := hk.order (hi.plus hj rfl) (by omega)
  exact ⟨_,(hi.plus hj rfl).minus hk rfl,by omega,by omega,by omega⟩

theorem highDom (s : SG T g) (hd : T d) (hh : T h) (dh : h≤d) (ch : c≤h) (hn : n<c+L)
    (tch : Touch a B n d) : Touch a B n h := by
  obtain ⟨j,hj,jb,f,r⟩ := tch
  obtain ⟨i,hi,ei⟩ := complement w s hd (by omega) (by omega)
  obtain ⟨k,hk,ek⟩ := complement w s hh (by omega) ch
  have := w.len
  exact ⟨_,(hk.plus hj rfl).minus hi rfl,by omega,by omega,by omega⟩

theorem thin (s : SG T g) (ha : T a) (hl : T l) (ll : l≤L) (lm : ∀ d, T d → d≤L → d≤l)
    (hh : T h) (ch : c≤h) (hm : ∀ d, T d → c≤d → h≤d)
    (hx : T x) (hy : T y) (mid : ∀ d, T d → L<d → d<c → x≤d ∧ d≤y) (xy : y≤x+a) :
    Pack a c B L T := by
  apply makePack ha hl hx hy hh
  intro n ln hn
  obtain ⟨d,hd,tch⟩ := touchAny w s ln hn
  by_cases dl : d≤L
  · exact ⟨l,by simp [Five],lowDom w s hd hl (lm _ hd dl) ll ln tch⟩
  by_cases dc : c≤d
  · exact ⟨h,by simp [Five],highDom w s hd hh (hm _ hd dc) ch hn tch⟩
  obtain ⟨j,hj,lt,f,r⟩ := tch
  have := mid d hd (by omega) (by omega)
  by_cases u : n<x+j+a
  · exact ⟨x,by simp [Five],j,hj,lt,by omega,u⟩
  · exact ⟨y,by simp [Five],j,hj,lt,by omega,by omega⟩

theorem wide (s : SG T g) (ha : T a) (hh : T h) (last : Touch a B (c+L-1) h)
    (hx : T x) (hy : T y) (lx : L<x) (yc : y<c) (xy : x+a≤y)
    (next : ∀ d, T d → x<d → d+a>y) : Pack a c B L T := by
  have pa := w.pa
  have len := w.len
  have big := w.big
  have cr := w.cr
  have br := w.br
  obtain ⟨z,hz,j,hj,jb,f,r⟩ := touchAny w s (n:=x+a) (by omega) (by omega)
  have j0 : j=0 := by
    by_cases h0 : j=0
    · exact h0
    have := grid0.gap hj (by omega)
    have md : a≤z := by
      by_cases lt : z<a
      · exact False.elim (s.block hz (first w.s w.ab w.bc pa) (by omega)
          (first w.s w.ab w.bc lt))
      · omega
    have zL : L<z := by
      by_cases l : z≤L
      · obtain ⟨k,hk,ek⟩ := residue w s hz l
        have G := hk.plus hj rfl
        have up := G.order (w.grid.minus grid2 rfl) (by omega)
        omega
      · omega
    omega
  have := next z hz (by omega)
  apply makePack ha hx hz hy hh
  intro n ln hn
  by_cases lb : n<B
  · exact ⟨a,by simp [Five],_,w.grid.minus grid2 rfl,by omega,by omega,by omega⟩
  obtain ⟨i,hi,li,ri⟩ := splitGrid pa (n-x)
  by_cases ib : i<B
  · by_cases f1 : n<x+i+a
    · exact ⟨x,by simp [Five],i,hi,ib,by omega,f1⟩
    by_cases f2 : n<z+i+a
    · exact ⟨z,by simp [Five],i,hi,ib,by omega,f2⟩
    exact ⟨y,by simp [Five],i,hi,ib,by omega,by omega⟩
  obtain ⟨k,hk,kb,lf,lr⟩ := last
  have huc : c≤h := by have := hk.gap w.grid kb; omega
  obtain ⟨m,hm,em⟩ := complement w s hh (by omega) huc
  have eq := (hm.minus hk rfl)
  have := hk.order hm (by omega)
  have := hm.order hk (by omega)
  exact ⟨h,by simp [Five],k,hk,kb,by omega,by omega⟩

theorem fiveBand (ms : Minimal T g) : AtMost 5 T := by
  have s := ms.1
  have pa := w.pa
  have big := w.big
  have len := w.len
  have bc := w.bc
  have ha := minStep w.s w.ab bc s
  obtain ⟨h0,hh0,tch⟩ := touchAny w s (n:=c+L-1) (by omega) (by omega)
  have ch0 : c≤h0 := by
    obtain ⟨j,hj,jb,f,r⟩ := tch
    have := hj.gap w.grid jb
    omega
  obtain ⟨h,⟨hh,ch⟩,mh⟩ := leastNat (fun u => T u ∧ c≤u) ⟨h0,hh0,ch0⟩
  have hm : ∀ d, T d → c≤d → h≤d := fun d u v => mh d ⟨u,v⟩
  obtain ⟨l,hl,ll,lm⟩ := greatestNat T L ⟨a,ha,big⟩
  apply fromPack w ms
  by_cases mid : ∃ d, T d ∧ L<d ∧ d<c
  · obtain ⟨x,⟨hx,lx,xc⟩,mx⟩ := leastNat (fun d => T d ∧ L<d ∧ d<c) mid
    obtain ⟨y,hy,uy,my⟩ := greatestNat T (c-1) ⟨x,hx,by omega⟩
    by_cases lt : y≤x+a
    · exact thin w s ha hl ll lm hh ch hm hx hy (fun d hd ld dc =>
        ⟨mx d ⟨hd,ld,dc⟩,my _ hd (by omega)⟩) lt
    obtain ⟨z,hz,uz,mz⟩ := greatestNat T (y-a) ⟨x,hx,by omega⟩
    have := mz x hx (by omega)
    exact wide w s ha hh0 tch hz hy (by omega) (by omega) (by omega)
      (fun d hd zd => by
        by_cases dd : d≤y-a
        · have := mz d hd dd; omega
        · omega)
  · exact thin w s ha hl ll lm hh ch hm ha ha
      (fun d hd ld dc => False.elim (mid ⟨d,hd,ld,dc⟩)) (by omega)

end Liu
