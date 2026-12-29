import Angles
import Compress

namespace Liu

/- Explicit interface to the published classification. No theorem asserting
   this interface is imported or postulated. -/
def Cases (a b c : Nat) (g : Word) : Prop :=
  (∃ p, 0<p ∧ p≤c ∧ Period g p) ∨
  (b≤2*a ∧ (
    (c≤a+b ∧ Period g (c+a)) ∨
    (a+b<c ∧ SmallAngleA a b c ∧ Period g (c+a)) ∨
    (a+b<c ∧ SmallAngleB a b c ∧ Period g (c+b)))) ∨
  (∃ B C, b=B+a ∧ Grid a B ∧ Grid a C ∧ C<c ∧ c≤C+2*a ∧ c≠C+a ∧ Period g (c+b)) ∨
  (∃ B e, Grid a B ∧ 2*a≤B ∧ b=B+a+e ∧ 0<e ∧ e≤a ∧ (
    (c=a+b ∧ Period g (c+(B+a))) ∨
    (AngleA a b c ∧ Period g (c+a)) ∨
    (AngleB a b c e a (a+b) ∧ Period g (c+b)))) ∨
  (∃ B e, Grid a B ∧ 2*a≤B ∧ b=B+e ∧ 0<e ∧ e<a ∧ (
    c=a+b ∨
    (AngleA a b c ∧ Period g (c+a)) ∨
    ((c≤b+e ∨ AngleB a b c a (a+e) (b+e)) ∧ Period g (c+b))))

def Classification := ∀ (a b c : Nat) (g : Word), 0<a → a<b → b<c →
  SG (Tri a b c) g → Pure g → Cases a b c g

variable {a b c p n : Nat} {g : Word} {T : Rule}

theorem periodLarge (s : SG (Tri a b c) g) (short : Shortest3 g)
    (hp : Period g p) (pp : 0<p) : c<p := by
  by_cases h : c<p
  · exact h
  apply False.elim
  apply short.2 _ (truncate s hp pp)
  refine ⟨[a,b],by simp,?_⟩
  rintro d ⟨hd,le⟩
  simp only [Tab,List.mem_cons,List.not_mem_nil,or_false]
  unfold Tri at hd
  omega

theorem tooClose (q : Setup a b c g T) (short : Shortest3 g) (hc : c≤2*a)
    (hp : Period g (c+a)) : False := by
  have pa := q.pa
  have ab := q.ab
  have bc := q.bc
  have one : ∀ n, a≤n → n<c → g n=1 := by
    intro n l r
    have u := beginN q l (by omega)
    unfold Z at u
    by_cases h : 1<g n
    · obtain ⟨d,hd,le,z⟩ := q.s.cover n 1 h
      unfold Tri at hd
      have f := beginZ q (n:=n-d) (by omega)
      unfold Z at f
      omega
    · omega
  have alt : SG (fun d => d=a ∨ d=c) g := by
    apply q.s.rebuild hp (by omega) (by intro d h; unfold Tri; rcases h with l|r; exact .inl l; exact .inr (.inr r))
    intro n hn k hk
    obtain ⟨d,hd,le,z⟩ := q.s.cover n k hk
    rcases hd with hd|hd|hd <;> subst d
    · exact ⟨a, .inl rfl,le,z⟩
    · by_cases h : n<2*a
      · have l1 := beginZ q (n:=n-a) (by omega)
        have l2 := beginZ q (n:=n-b) (by omega)
        unfold Z at l1 l2
        exact ⟨a,.inl rfl,by omega,by omega⟩
      by_cases u : n-b<a
      · have l1 := beginZ q (n:=n-c) (by omega)
        have l2 := beginZ q u
        unfold Z at l1 l2
        exact ⟨c,.inr rfl,by omega,by omega⟩
      exact ⟨a,.inl rfl,by omega,by rw [one (n-a) (by omega) (by omega),
        ← z, one (n-b) (by omega) (by omega)]⟩
    · exact ⟨c,.inr rfl,le,z⟩
  exact short.2 _ alt ⟨[a,c],by simp,fun d hd => by simpa [Tab] using hd⟩

theorem reduceCases (pa : 0<a) (ab : a<b) (bc : b<c) (s : SG (Tri a b c) g)
    (short : Shortest3 g) (pureG : Pure g) (casesG : Cases a b c g)
    (ms : Minimal T g) : AtMost 5 T := by
  have q : Setup a b c g T := ⟨pa,ab,bc,s,ms.1⟩
  have ha := minStep s ab bc ms.1
  rcases casesG with ⟨p,pp,le,hp⟩|⟨sm,h⟩|⟨B,C,hb,hB,hC,cl,cr,ne,hp⟩|
      ⟨B,e,hB,B2,hb,he,ea,h⟩|⟨B,e,hB,B2,hb,he,ea,h⟩
  · have := periodLarge s short hp pp
    omega
  · rcases h with ⟨le,hp⟩|⟨pc,hc,hp⟩|⟨pc,hc,hp⟩
    · by_cases f : c≤2*a
      · exact False.elim (tooClose q short f hp)
      exact fiveBand (a:=a) (b:=b) (c:=c) (B:=2*a) (L:=a)
        ⟨pa,ab,bc,grid2,by omega,by omega,ab,sm,by omega,by omega,.inl rfl,hp,s⟩ ms
    · exact forced ms s ha (forceOdd q grid0 (by omega) (by omega) pc) (smallPairA q sm pc hc hp)
    · exact forced ms s ha (forceOdd q grid0 (by omega) (by omega) pc) (smallPairB q sm pc hc hp)
  · exact forced ms s ha (harmB q hb hB hC cl cr ne hp) (harmC q hb hB hC cl cr ne hp)
  · rcases h with ⟨hc,hp⟩|⟨ang,hp⟩|⟨ang,hp⟩
    · exact fiveBand (a:=a) (b:=b) (c:=c) (B:=B+2*a) (L:=B+a)
        ⟨pa,ab,bc,hB.plus grid2 rfl,by omega,by omega,by omega,by omega,by omega,
         by omega,.inr (by omega),hp,s⟩ ms
    · have pc : a+b<c := by obtain ⟨k,_,eq⟩ := ang; omega
      exact forced ms s ha (forceOdd q hB (by omega) (by omega) pc) (oddPairA q hb hB he ea B2 ang hp)
    · have pc : a+b<c := by obtain ⟨k,j,r,_,_,lr,_,_,_,_,eq⟩ := ang; omega
      exact forced ms s ha (forceOdd q hB (by omega) (by omega) pc) (oddPairB q hb hB he ea ang hp)
  · have tb := forceEven q hB (by omega) (by omega)
    apply forced ms s ha tb
    rcases h with hc|⟨ang,hp⟩|⟨ang,hp⟩
    · obtain ⟨p,pp,hp⟩ := pureG
      exact additiveEven q hb hB he ea hc hp (periodLarge s short hp pp)
    · exact evenPairA q hb hB he ea B2 ang hp
    · exact evenPairB q hb hB he ea B2 ang hp

theorem upper (classification : Classification) (pureG : Pure g) (short : Shortest3 g)
    (ms : Minimal T g) : AtMost 5 T := by
  obtain ⟨a,b,c,pa,ab,bc,s⟩ := short.1
  exact reduceCases pa ab bc s short pureG (classification a b c g pa ab bc s pureG) ms

end Liu
