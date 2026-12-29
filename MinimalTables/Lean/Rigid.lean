import Base
namespace Liu

variable {a b c d n m t u r v x y i j B p l e : Nat} {g : Word} {T : Rule}
variable (q : Setup a b c g T)
include q

theorem earlyZ (h : Grid a i) (l : i≤x) (r : x<i+a) (lt : x<b) : Z g x :=
  (early q lt).mpr ⟨_,h,l,r⟩

theorem mirror (hp : Period g p) (hd : T d) (hz : Z g x) (l : p≤d+x) (r : d+x<p+a) : False :=
  q.u.block hd hz rfl (shift hp (beginZ q (n:=d+x-p) (by omega)) (by omega))

theorem forceC (_tl : t<b) (zt : Z g t) (lo : a+b≤c+t) (zb : Z g (c+t-(a+b)))
    (tail : ∀ d y, T d → Z g y → d+y=c+t → c≤y → False)
    (firstBlock : ∀ d y, T d → Z g y → d+y=c+t → y<b → y=t) : T c := by
  have neg := q.s.block (.inr (.inr rfl)) zt (by omega : t+c=c+t)
  obtain ⟨d,y,hd,z,h,_⟩ := hit q neg
  by_cases hy : c≤y
  · exact False.elim (tail _ _ hd z h hy)
  by_cases hy' : a+b≤y
  · have yz := (wrap q (by omega : y<c) hy').mp z
    exact False.elim (q.u.block hd yz (by omega : y-(a+b)+d=c+t-(a+b)) zb)
  by_cases k : b≤y
  · exact False.elim (afterB q k (by omega) z)
  have := firstBlock _ _ hd z h (by omega)
  rwa [show c=d by omega]

theorem shortTail (h : t<a) (d y : Nat) (hd : T d) (z : Z g y) (e : d+y=c+t) (l : c≤y) :
    False := by
  have := q.u.pos hd
  exact afterC q l (by omega) z

theorem oddTail (hb : b=B+a+e) (hB : Grid a B) (he : 0<e) (ea : e≤a) (lt : a+b<c) (zb : Z g (c+B-(a+b)))
    (d y : Nat) (hd : T d) (z : Z g y) (eq : d+y=c+B) (ly : c≤y) : False := by
  have pos := q.u.pos hd
  have pa := q.pa
  have ld : d<B := by
    by_cases h : d=B
    · exact False.elim (afterC q ly (by omega) z)
    · omega
  obtain ⟨i,hi,ei⟩ := oddStep q hd ld hB (by omega)
  by_cases ia : i=0
  · exact q.s.block (.inr (.inl rfl)) zb (by omega) z
  have gi := grid0.gap hi (by omega)
  by_cases small : c≤a+b+a-e
  · have gz := earlyZ q (hB.minus hi rfl) (x:=y-b) (by omega) (by omega) (by omega)
    exact q.s.block (.inr (.inl rfl)) gz (by omega) z
  have gx := earlyZ q ((hB.plus grid2 rfl).minus hi rfl)
    (x:=B+2*a-i) (by omega) (by omega) (by omega)
  exact q.u.block hd gx (by omega) (atP q (n:=a+b+a-e) (by omega) (by omega) (by omega))

theorem oddCentral (hb : b=B+a+e) (hB : Grid a B) (he : 0<e) (ea : e≤a)
    (lt : a+b<c) (hp : Period g (c+b)) (d y : Nat) (hd : T d) (z : Z g y)
    (eq : d+y=c+B) (ly : y<b) : y=B := by
  obtain ⟨j,hj,l,r⟩ := (early q ly).mp z
  have ub := hj.order hB (by omega)
  by_cases jB : j<B
  · have := hj.gap hB jB
    have gx := earlyZ q (hj.plus grid2 rfl) (x:=max (j+2*a) (a+e+y))
      (by omega) (by omega) (by omega)
    exact False.elim (mirror q hp hd gx (by omega) (by omega))
  by_cases yy : y=B
  · exact yy
  exact False.elim (mirror q hp hd (atP q (n:=a+b) (by omega) (by omega) lt) (by omega) (by omega))

theorem evenTail (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a)
    (large : a+b<c ∨ c≤b+e) (zb : Z g (c+(B-a-1)-(a+b))) (B2 : 2*a≤B)
    (d y : Nat) (hd : T d) (z : Z g y) (eq : d+y=c+(B-a-1)) (ly : c≤y) : False := by
  have pos := q.u.pos hd
  have pa := q.pa
  have bc := q.bc
  obtain ⟨i,hi,ei⟩ := oddStep q hd (by omega : d<B) hB (by omega)
  have := hi.gap hB (by omega)
  rcases large with lt|lt
  · by_cases ia : i=0
    · exact q.s.block (.inr (.inl rfl)) zb (by omega) z
    have := grid0.gap hi (by omega)
    have gx := earlyZ q (hB.minus hi rfl) (x:=B-i+e) (by omega) (by omega) (by omega)
    exact q.u.block hd gx (by omega) (atP q (n:=a+b) (by omega) (by omega) lt)
  · have gx := earlyZ q (hB.minus (hi.plus grid2 rfl) rfl)
      (x:=y-b) (by omega) (by omega) (by omega)
    exact q.s.block (.inr (.inl rfl)) gx (by omega) z

theorem evenCentral (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a)
    (large : a+b+e<c ∨ c≤b+e) (B2 : 2*a≤B) (hp : Period g (c+b))
    (d y : Nat) (hd : T d) (z : Z g y) (eq : d+y=c+(B-a-1)) (ly : y<b) : y=B-a-1 := by
  have bc := q.bc
  obtain ⟨j,hj,l,r⟩ := (early q ly).mp z
  have ub := hj.order hB (by omega)
  by_cases jB : j<B
  · have := hj.gap hB jB
    by_cases yy : y=B-a-1
    · exact yy
    have gx := earlyZ q (hj.plus grid2 rfl) (x:=max (j+2*a) (a+e+1+y))
      (by omega) (by omega) (by omega)
    exact False.elim (mirror q hp hd gx (by omega) (by omega))
  rcases large with lt|lt
  · have gx := atP q (n:=a+e+1+y) (by omega) (by omega) (by omega)
    exact False.elim (mirror q hp hd gx (by omega) (by omega))
  · have gx := earlyZ q hB (x:=max B d) (by omega) (by omega) (by omega)
    exact False.elim (noShort q hd gx (by omega) (by omega))

theorem oddA (hb : b=B+a+e) (hB : Grid a B) (he : 0<e) (ea : e≤a) (B2 : 2*a≤B)
    (lt : a+b+a-e<c) (hp : Period g (c+a)) (zb : Z g (c+(a-1)-(a+b))) : T c := by
  have pa := q.pa
  apply forceC q (t:=a-1) (by omega) (beginZ q (by omega)) (by omega) zb (shortTail q (by omega))
  intro d y hd z eq ly
  obtain ⟨j,hj,l,r⟩ := (early q ly).mp z
  have ub := hj.order hB (by omega)
  by_cases u : y+1<j+a
  · have gx := earlyZ q hj (x:=y+1) (by omega) (by omega) (by omega)
    exact False.elim (mirror q hp hd gx (by omega) (by omega))
  by_cases j0 : j=0
  · omega
  have := grid0.gap hj (by omega)
  have gx := earlyZ q ((hB.plus grid2 rfl).minus hj rfl)
    (x:=B+2*a-j) (by omega) (by omega) (by omega)
  exact False.elim (q.u.block hd (atP q (n:=a+b+a-e) (by omega) (by omega) lt)
    (by omega) (shift hp gx (y:=B+2*a-j+(c+a)) rfl))

theorem evenA (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a) (_B2 : 2*a≤B)
    (lt : a+b<c) (hp : Period g (c+a)) (zb : Z g (c+0-(a+b))) : T c := by
  have pa := q.pa
  apply forceC q (t:=0) (by omega) (beginZ q pa) (by omega) zb (shortTail q pa)
  intro d y hd z eq ly
  obtain ⟨j,hj,l,r⟩ := (early q ly).mp z
  have ub := hj.order hB (by omega)
  by_cases yj : y=j
  · by_cases j0 : j=0
    · omega
    have := grid0.gap hj (by omega)
    have gx := earlyZ q (hB.minus hj rfl) (x:=B-j+e) (by omega) (by omega) (by omega)
    exact False.elim (q.u.block hd (atP q (n:=a+b) (by omega) (by omega) lt)
      (by omega) (shift hp gx (y:=B-j+e+(c+a)) rfl))
  by_cases jB : j<B
  · have := hj.gap hB jB
    have gx := earlyZ q (hj.plus grid2 rfl) (x:=j+2*a) (by omega) (by omega) (by omega)
    exact False.elim (mirror q hp hd gx (by omega) (by omega))
  exact False.elim (mirror q hp hd (atP q (n:=a+b) (by omega) (by omega) lt) (by omega) (by omega))

theorem smallA (sm : b≤2*a) (lt : a+b<c) (hp : Period g (c+a))
    (zb : Z g (c+(a-1)-(a+b))) : T c := by
  have pa := q.pa
  have ab := q.ab
  apply forceC q (t:=a-1) (by omega) (beginZ q (by omega)) (by omega) zb (shortTail q (by omega))
  intro d y hd z eq ly
  by_cases ya : a≤y
  · exact False.elim (beginN q ya (by omega) z)
  by_cases ye : y=a-1
  · exact ye
  exact False.elim (mirror q hp hd (beginZ q (n:=y+1) (by omega)) (by omega) (by omega))

theorem smallB (sm : b≤2*a) (lt : a+b<c) (hp : Period g (c+b)) (zb : Z g (c+0-(a+b))) :
    T c := by
  have pa := q.pa
  have ab := q.ab
  apply forceC q (t:=0) (by omega) (beginZ q pa) (by omega) zb (shortTail q pa)
  intro d y hd z eq ly
  by_cases ya : a≤y
  · exact False.elim (beginN q ya (by omega) z)
  by_cases ye : y=0
  · exact ye
  exact False.elim (mirror q hp hd (atP q (n:=a+b) (by omega) (by omega) lt) (by omega) (by omega))

end Liu
