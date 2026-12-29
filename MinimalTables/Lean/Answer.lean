import Tables

namespace Liu

/- Only the input of rows is needed, even if g has multiple shortest triples. -/
def InRows (g : Word) :=
  ∃ a b c, 0<a ∧ a<b ∧ b<c ∧ SG (Tri a b c) g ∧ Rows a b c (Period g)

def Bound (domain : Word → Prop) (k : Nat) :=
  ∀ g T, domain g → Pure g → Shortest3 g → Minimal T g → AtMost k T

def Unbounded := ∀ k, ∃ g T, Pure g ∧ Shortest3 g ∧ Minimal T g ∧ ¬AtMost k T

theorem sharpRow (m : Nat) (h : 3≤m) : InRows (seq (4*m)) := by
  refine ⟨2,4*m-1,4*m+1,by omega,by omega,by omega,(realizes m h).1,?_⟩
  unfold Rows
  dsimp only
  right; right; right; left
  have gr : Grid 2 (4*m-4) :=
    Nat.dvd_sub (Nat.dvd_mul_right 4 m) (Nat.dvd_refl 4)
  refine ⟨by omega,4*m-4,1,gr,by omega,by omega,by omega,.inl ⟨by omega,?_⟩⟩
  rw [show 2*(4*m-1)+2-1=8*m-1 by omega]
  exact (exactPeriod m h).1

theorem bestOnRows : Bound InRows 5 ∧ ¬Bound InRows 4 := by
  constructor
  · intro g T row pureG short ms
    obtain ⟨a,b,c,pa,ab,bc,s,h⟩ := row
    exact reduceCases pa ab bc s short pureG (casesOfRows pa bc h) ms
  · intro bound
    obtain ⟨p,s,ms,_,no⟩ := sharp 3 (by decide)
    exact no (bound _ _ (sharpRow 3 (by decide)) p s ms)

theorem arbitrarilyLong (N : Nat) :
    ∃ g T p, N<p ∧ Period g p ∧ (∀ q, 0<q → Period g q → p≤q) ∧
      InRows g ∧ Shortest3 g ∧ Minimal T g ∧ AtMost 5 T ∧ ¬AtMost 4 T := by
  have h : 3≤N+3 := by omega
  obtain ⟨_,s,ms,sz,no⟩ := sharp (N+3) h
  obtain ⟨p,minp⟩ := exactPeriod (N+3) h
  exact ⟨_,_,_,by omega,p,minp,sharpRow (N+3) h,s,ms,sz,no⟩

theorem answer (published : PublishedPeriods) :
    Bound (fun _ => True) 5 ∧ ¬Bound (fun _ => True) 4 ∧ ¬Unbounded := by
  have ub : Bound (fun _ => True) 5 :=
    fun _ _ _ pur short ms => upper (ofPublished published) pur short ms
  refine ⟨ub,?_,?_⟩
  · intro h
    exact bestOnRows.2 (fun _ _ _ p s m => h _ _ trivial p s m)
  · intro h
    obtain ⟨g,T,p,s,m,no⟩ := h 5
    exact no (ub g T trivial p s m)

end Liu
