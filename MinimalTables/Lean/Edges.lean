import Rigid
namespace Liu

variable {a b c d n m t u r v x y i j B C p l e : Nat} {g : Word} {T : Rule}

theorem gap_last (s : SG (Tri a b c) g) (pa : 0<a) (ab : a<b) (bc : b<c)
    (hp : Period g p) (lt : c<p) (hc : c=a+b) : Z g (p-c-1) := by
  have gap : ∀ n, p-c≤n → n<p → ¬ Z g n := by
    intro n l h z
    by_cases h1 : p≤n+a
    · exact s.block (.inl rfl) z rfl (shift hp (first s ab bc (x:=n+a-p) (by omega)) (by omega))
    by_cases h2 : p≤n+b
    · have z1 := s.block (.inr (.inl rfl)) z rfl
      have z2 := s.block (.inr (.inr rfl)) z rfl
      have tx : ¬Z g (n+b-p) := fun hz => z1 (shift hp hz (by omega))
      have w1 : Z g (n+c-p) := by
          apply s.lost
          rintro d (hd|hd|hd) le' <;> subst d
          · rwa [show n+c-p-a=n+b-p by omega]
          · omega
          · omega
      exact z2 (shift hp w1 (by omega))
    exact s.block (.inr (.inr rfl)) z rfl (shift hp (first s ab bc (x:=n+c-p) (by omega)) (by omega))
  obtain ⟨d,hd,_,z⟩ := s.win (gap (p-1) (by omega) (by omega))
  rcases hd with hd|hd|hd <;> subst d
  · exact False.elim (gap _ (by omega) (by omega) z)
  · exact False.elim (gap _ (by omega) (by omega) z)
  · rwa [show p-c-1=p-1-c by omega]

variable (q : Setup a b c g T)
include q

theorem additiveEven (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a)
    (hc : c=a+b) (hp : Period g p) (lt : c<p) : T c := by
  have pa := q.pa
  have ab := q.ab
  have bc := q.bc
  have gl := gap_last q.s pa ab bc hp lt hc
  obtain ⟨d,y,hd,z,h,pos⟩ := hit q (afterC q (n:=c+a-1) (by omega) (by omega))
  have ub : d≤c := by
    by_cases h1 : c<d
    · exact False.elim (mirror q hp hd gl (by omega) (by omega))
    · omega
  by_cases hy : b≤y
  · by_cases hy' : c≤y
    · exact False.elim (afterC q hy' (by omega) z)
    · exact False.elim (afterB q hy (by omega) z)
  by_cases ld : d<B
  · exact False.elim (oddMiss q hd ld hB (by omega) z (by omega) h
      ⟨_,hB.plus grid2 rfl,by omega,by omega⟩)
  by_cases ld' : d<b
  · exact False.elim (noShort q hd (earlyZ q hB (by omega) (by omega) ld') (by omega) (by omega))
  by_cases u : d<c
  · exact False.elim (beginN q (by omega) (by omega) z)
  rwa [show c=d by omega]

theorem harmonicEarly (hb : b=B+a) (hB : Grid a B) (hn : n<c) : Z g n ↔ Low a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have pa := q.pa
    by_cases h : n<a
    · exact iff_of_true (beginZ q h) ⟨0,grid0,by omega,by omega⟩
    constructor
    · intro z
      rw [toggle pa (by omega), ← ih (n-a) (by omega) (by omega)]
      exact q.s.down (.inl rfl) z (by omega)
    · intro z
      apply q.s.lost
      rintro d (hd|hd|hd) le <;> subst d
      · rw [ih _ (by omega) (by omega)]
        exact (toggle pa (by omega)).mp z
      · rw [ih _ (by omega) (by omega)]
        rintro ⟨j,hj,l,r⟩
        exact alt (hB.plus hj rfl) (by omega) (by omega) z
      · omega

theorem runOdd (hb : b=B+a) (hB : Grid a B) (hd : T d) (hC : Grid a C)
    (dl : d<C) (le : C<c) : ∃ i, Grid a i ∧ d=i+a := by
  have pa := q.pa
  obtain ⟨i,hi,l,r⟩ := splitGrid pa d
  have := hi.gap hC (by omega)
  by_cases dd : d<i+a
  · have zd := (harmonicEarly q hb hB (by omega : d<c)).mpr ⟨i,hi,l,dd⟩
    exact False.elim (noShort q hd zd (by omega) (by omega))
  by_cases dd' : d=i+a
  · exact ⟨i,hi,dd'⟩
  have zg := (harmonicEarly q hb hB (by omega : i+2*a<c)).mpr
    ⟨_,hi.plus grid2 rfl,by omega,by omega⟩
  exact False.elim (noShort q hd zg (by omega) (by omega))

theorem harmC (hb : b=B+a) (hB : Grid a B) (hC : Grid a C) (cl : C<c)
    (cr : c≤C+2*a) (ne : c≠C+a) (hp : Period g (c+b)) : T c := by
  have pa := q.pa
  have ab := q.ab
  have bc := q.bc
  let n := if c<C+a then c else c+a-1
  have bounds : (c<C+a ∧ n=c) ∨ (C+a<c ∧ n=c+a-1) := by
    unfold n
    split <;> omega
  obtain ⟨d,y,hd,z,h,pos⟩ := hit q (afterC q (n:=n) (by omega) (by omega))
  have hy : y<c := by
    by_cases k : c≤y
    · exact False.elim (afterC q k (by omega) z)
    · omega
  have dd : d≤c := by
    by_cases k : c<d
    · exact False.elim (mirror q hp hd (earlyZ q hB (x:=b-1) (by omega) (by omega) (by omega)) (by omega) (by omega))
    · omega
  by_cases dl : d<C
  · obtain ⟨i,hi,eq⟩ := runOdd q hb hB hd hC dl cl
    obtain ⟨j,hj,l,r⟩ := (harmonicEarly q hb hB hy).mp z
    have nn := alt (hi.plus hj rfl) (n:=n) (by omega) (by omega)
    rcases bounds with k|k
    · exact False.elim (nn ⟨_,hC,by omega,by omega⟩)
    · exact False.elim (nn ⟨_,hC.plus grid2 rfl,by omega,by omega⟩)
  by_cases lt : d<c
  · by_cases sm : d<C+a
    · have dz := (harmonicEarly q hb hB lt).mpr ⟨_,hC,by omega,sm⟩
      exact False.elim (noShort q hd dz (by omega) (by omega))
    · exact False.elim (beginN q (by omega) (by omega) z)
  rwa [show c=d by omega]

theorem harmB (hb : b=B+a) (hB : Grid a B) (hC : Grid a C) (cl : C<c)
    (cr : c≤C+2*a) (ne : c≠C+a) (hp : Period g (c+b)) : T b := by
  have pa := q.pa
  have ab := q.ab
  have bc := q.bc
  let t := if c<C+a then c-2*a else C
  have bounds : (c<C+a ∧ t=c-2*a ∧ 2*a≤C) ∨ (C+a<c ∧ t=C) := by
    unfold t
    split
    · have := grid0.gap hC (by omega)
      omega
    · omega
  have zt : Z g t := by
    rw [harmonicEarly q hb hB (by omega)]
    rcases bounds with f|f
    · exact ⟨_,hC.minus grid2 rfl,by omega,by omega⟩
    · exact ⟨_,hC,by omega,by omega⟩
  obtain ⟨d,y,hd,z,h,pos⟩ := hit q (q.s.block (.inr (.inl rfl)) zt rfl)
  by_cases l : y<t
  · obtain ⟨j,hj,lj,rj⟩ := (harmonicEarly q hb hB (by omega : y<c)).mp z
    rcases bounds with f|f
    · have zg := (harmonicEarly q hb hB (n:=y+2*a) (by omega)).mpr
        ⟨_,hj.plus grid2 rfl,by omega,by omega⟩
      exact False.elim (mirror q hp hd zg (by omega) (by omega))
    · have := hj.gap hC (by omega)
      have zg := (harmonicEarly q hb hB (n:=max (j+2*a) (c-C+y)) (by omega)).mpr
        ⟨_,hj.plus grid2 rfl,by omega,by omega⟩
      exact False.elim (mirror q hp hd zg (by omega) (by omega))
  by_cases r : t<y
  · by_cases db : B≤d
    · exact False.elim (noShort q hd (earlyZ q hB db (by omega) (by omega)) (by omega) (by omega))
    obtain ⟨i,hi,di⟩ := oddStep q hd (by omega : d<B) hB (by omega)
    have := hi.gap hB (by omega)
    have zy := (harmonicEarly q hb hB (n:=y-c) (by omega)).mpr
      ⟨_,hB.minus (hi.plus grid2 rfl) rfl,by omega,by omega⟩
    exact False.elim (q.s.block (.inr (.inr rfl)) zy (by omega) z)
  rwa [show b=d by omega]

end Liu
