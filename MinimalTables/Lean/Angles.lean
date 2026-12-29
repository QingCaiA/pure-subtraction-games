import Edges
namespace Liu

def AngleA (a b c : Nat) := ∃ k, a+b ∣ k ∧ c=k+(a+b)+(b-2*a)
def AngleB (a b c l h endpt : Nat) := ∃ k j r,
  a+b ∣ k ∧ Grid a j ∧ l≤r ∧ r≤h ∧ j+r≠a ∧ j+r<a+b ∧ j+r≤endpt ∧ c=k+(a+b)+j+r
def SmallAngleA (a b c : Nat) := ∃ k r, a+b ∣ k ∧ (r=0 ∨ b<r) ∧ r<a+b ∧ c=k+(a+b)+r
def SmallAngleB (a b c : Nat) := ∃ k r, a+b ∣ k ∧ r<a ∧ c=k+(a+b)+r

variable {a b c B k e r : Nat} {g : Word} {T : Rule}
variable (q : Setup a b c g T)
include q

theorem oddPairB (hb : b=B+a+e) (hB : Grid a B) (he : 0<e) (ea : e≤a)
    (angle : AngleB a b c e a (a+b)) (hp : Period g (c+b)) : T c := by
  obtain ⟨k,j,r,hk,hj,lr,hr,ne,lt,_,eq⟩ := angle
  have pa := q.pa
  have pc : a+b<c := by omega
  have zb : Z g (c+B-(a+b)) := by
    by_cases j0 : j=0
    · exact cycleZ q hk (x:=B+r) (by omega) (by omega) (by omega) ⟨_,hB,by omega,by omega⟩
    have := grid0.gap hj (by omega)
    have := hj.order hB (by omega)
    exact cycleZ q (Nat.dvd_add hk (Nat.dvd_refl _)) (x:=j-2*a+r-e)
      (by omega) (by omega) (by omega) ⟨_,hj.minus grid2 rfl,by omega,by omega⟩
  exact forceC q (by omega) (earlyZ q hB (by omega) (by omega) (by omega)) (by omega)
    zb (oddTail q hb hB he ea pc zb) (oddCentral q hb hB he ea pc hp)

theorem oddPairA (hb : b=B+a+e) (hB : Grid a B) (he : 0<e) (ea : e≤a)
    (B2 : 2*a≤B) (angle : AngleA a b c) (hp : Period g (c+a)) : T c := by
  obtain ⟨k,hk,eq⟩ := angle
  exact oddA q hb hB he ea B2 (by omega) hp
    (cycleZ q hk (x:=B+e-1) (by omega) (by omega) (by omega) ⟨_,hB,by omega,by omega⟩)

theorem evenPairA (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a)
    (B2 : 2*a≤B) (angle : AngleA a b c) (hp : Period g (c+a)) : T c := by
  obtain ⟨k,hk,eq⟩ := angle
  exact evenA q hb hB he ea B2 (by omega) hp
    (cycleZ q hk (x:=B-2*a+e) (by omega) (by omega) (by omega)
      ⟨_,hB.minus grid2 rfl,by omega,by omega⟩)

theorem evenPairB (hb : b=B+e) (hB : Grid a B) (he : 0<e) (ea : e<a) (B2 : 2*a≤B)
    (angle : c≤b+e ∨ AngleB a b c a (a+e) (b+e)) (hp : Period g (c+b)) : T c := by
  have bc := q.bc
  have hh : (a+b+e<c ∨ c≤b+e) ∧ Z g (c+(B-a-1)-(a+b)) := by
    rcases angle with h|⟨k,j,r,hk,hj,lr,hr,ne,_,lt,eq⟩
    · exact ⟨.inr h, earlyZ q (hB.minus grid2 rfl) (by omega) (by omega) (by omega)⟩
    refine ⟨.inl (by omega),?_⟩
    by_cases j0 : j=0
    · exact cycleZ q hk (x:=B+r-a-1) (by omega) (by omega) (by omega) ⟨_,hB,by omega,by omega⟩
    have := grid0.gap hj (by omega)
    exact cycleZ q (Nat.dvd_add hk (Nat.dvd_refl _)) (x:=j-2*a+r-e-1)
      (by omega) (by omega) (by omega) ⟨_,hj.minus grid2 rfl,by omega,by omega⟩
  obtain ⟨large,zb⟩ := hh
  exact forceC q (by omega) (earlyZ q (hB.minus grid2 rfl) (by omega) (by omega) (by omega))
    (by omega) zb (evenTail q hb hB he ea (by omega) zb B2) (evenCentral q hb hB he ea large B2 hp)

theorem smallPairA (sm : b≤2*a) (pc : a+b<c) (angle : SmallAngleA a b c)
    (hp : Period g (c+a)) : T c := by
  have pa := q.pa
  have ab := q.ab
  obtain ⟨k,r,hk,h,lr,eq⟩ := angle
  apply smallA q sm pc hp
  rcases h with h|h
  · exact cycleZ q hk (x:=a-1) (by omega) (by omega) (by omega) ⟨_,grid0,by omega,by omega⟩
  · exact cycleZ q (Nat.dvd_add hk (Nat.dvd_refl _)) (x:=r-b-1)
      (by omega) (by omega) (by omega) ⟨_,grid0,by omega,by omega⟩

theorem smallPairB (sm : b≤2*a) (pc : a+b<c) (angle : SmallAngleB a b c)
    (hp : Period g (c+b)) : T c := by
  have ab := q.ab
  obtain ⟨k,r,hk,lr,eq⟩ := angle
  exact smallB q sm pc hp (cycleZ q hk (x:=r) (by omega) (by omega) (by omega) ⟨_,grid0,by omega,by omega⟩)

end Liu
