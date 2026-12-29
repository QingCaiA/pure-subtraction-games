import Main
import Sharp

namespace Liu

/- Only the period column and the associated arithmetic conditions are used.
   Width k in the two long rows is a multiple of 2*a. The odd row allows
   e = a for the even multiple boundary in the unit-minimum table. -/
def Rows (a b c : Nat) (W : Nat → Prop) :=
  let r := c % (a+b)
  let s := r % (2*a)
  (∃ p, 0<p ∧ p≤c ∧ W p) ∨
  (b≤2*a ∧ (((r=0 ∨ b<r) ∧ W (c+a)) ∨ (a+b<c ∧ r<a ∧ W (c+b)))) ∨
  (2*a<b ∧ b%(2*a)=a ∧ c%(2*a)≠a ∧ W (c+b)) ∨
  (2*a<b ∧ ∃ k e, Grid a k ∧ b=k+a+e ∧ 0<e ∧ e≤a ∧ (
    (c=a+b ∧ W (2*b+a-e)) ∨
    (r=b-2*a ∧ W (c+a)) ∨
    (e≤s ∧ s≤a ∧ r≠a ∧ W (c+b)))) ∨
  (2*a<b ∧ ∃ k e, Grid a k ∧ b=k+e ∧ 0<e ∧ e<a ∧ (
    c=a+b ∨
    (r=b-2*a ∧ W (c+a)) ∨
    (a≤s ∧ s≤a+e ∧ r≤b+e ∧ r≠a ∧ W (c+b))))

def PublishedPeriods :=
  ∀ (a b c : Nat) (g : Word), 0<a → a<b → b<c → SG (Tri a b c) g → Pure g →
    ∃ d A B C, 0<d ∧ a=d*A ∧ b=d*B ∧ c=d*C ∧
      Rows A B C (fun p => Period g (d*p))

variable {a b c d e i j k r s p : Nat} {g : Word} {T : Rule}

theorem gridScale (h : Grid a k) (d : Nat) : Grid (d*a) (d*k) := by
  unfold Grid at *
  rw [Nat.mul_left_comm]
  exact Nat.mul_dvd_mul (Nat.dvd_refl d) h

theorem scaleRows (hd : 0<d) (h : Rows a b c (fun p => Period g (d*p))) :
    Rows (d*a) (d*b) (d*c) (Period g) := by
  unfold Rows at *
  dsimp only at h ⊢
  rw [← Nat.mul_add, Nat.mul_mod_mul_left, Nat.mul_left_comm 2 d a,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  have up := fun {x y : Nat} (u : x<y) => Nat.mul_lt_mul_of_pos_left u hd
  have dn := fun {x y : Nat} (u : x≤y) => Nat.mul_le_mul_left d u
  have neq := fun {x y : Nat} (u : x≠y) (e : d*x=d*y) => u (Nat.eq_of_mul_eq_mul_left hd e)
  rcases h with ⟨p,pp,le,hp⟩|⟨sm,h⟩|⟨bg,hb,hc,hp⟩|⟨bg,k,e,hk,hb,he,ea,h⟩|⟨bg,k,e,hk,hb,he,ea,h⟩
  · exact .inl ⟨_,Nat.mul_pos hd pp,dn le,hp⟩
  · right; left
    refine ⟨dn sm,?_⟩
    rcases h with ⟨h,hp⟩|⟨pc,ra,hp⟩
    · left
      rw [Nat.mul_add] at hp
      refine ⟨?_,hp⟩
      rcases h with hz|lt
      · exact .inl (by rw [hz,Nat.mul_zero])
      · exact .inr (up lt)
    · right
      rw [Nat.mul_add] at hp
      exact ⟨up pc,up ra,hp⟩
  · right; right; left
    rw [Nat.mul_add] at hp
    exact ⟨up bg,by rw [hb],neq hc,hp⟩
  · right; right; right; left
    refine ⟨up bg,d*k,d*e,gridScale hk d,by rw [hb,Nat.mul_add,Nat.mul_add],
      Nat.mul_pos hd he,dn ea,?_⟩
    rcases h with ⟨hc,hp⟩|⟨hr,hp⟩|⟨es,sa,ra,hp⟩
    · rw [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm d 2] at hp
      exact .inl ⟨by rw [hc],hp⟩
    · rw [Nat.mul_add] at hp
      exact .inr (.inl ⟨by rw [hr,Nat.mul_sub],hp⟩)
    · rw [Nat.mul_add] at hp
      exact .inr (.inr ⟨dn es,dn sa,neq ra,hp⟩)
  · right; right; right; right
    refine ⟨up bg,d*k,d*e,gridScale hk d,by rw [hb,Nat.mul_add],Nat.mul_pos hd he,up ea,?_⟩
    rcases h with hc|⟨hr,hp⟩|⟨as',se,re,ra,hp⟩
    · exact .inl (by rw [hc])
    · rw [Nat.mul_add] at hp
      exact .inr (.inl ⟨by rw [hr,Nat.mul_sub],hp⟩)
    · rw [Nat.mul_add] at hp
      exact .inr (.inr ⟨dn as',by rw [← Nat.mul_add]; exact dn se,
        by rw [← Nat.mul_add]; exact dn re,neq ra,hp⟩)

theorem decompose (le : p≤c) (pp : 0<p) :
    ∃ k, p ∣ k ∧ c=k+p+c%p := by
  have := Nat.mod_add_div c p
  have := Nat.mod_lt c pp
  have h := Nat.dvd_mul_right p (c/p)
  have kl : p≤p*(c/p) := Nat.le_of_dvd (by omega) h
  exact ⟨_,Nat.dvd_sub h (Nat.dvd_refl _),by omega⟩

theorem fromA (pa : 0<a) (bc : b<c) (h : c%(a+b)=b-2*a) : AngleA a b c := by
  have l : a+b≤c := by
    by_cases f : c<a+b
    · rw [Nat.mod_eq_of_lt f] at h; omega
    · omega
  obtain ⟨k,hk,eq⟩ := decompose l (by omega)
  exact ⟨k,hk,by omega⟩

theorem fromB (pa : 0<a) (le : a+b≤c) (l : i≤c%(a+b)%(2*a)) (u : c%(a+b)%(2*a)≤j)
    (ra : c%(a+b)≠a) (ur : c%(a+b)≤k) : AngleB a b c i j k := by
  obtain ⟨x,hx,eq⟩ := decompose le (by omega)
  have rt := Nat.mod_lt c (show 0<a+b by omega)
  have h := Nat.div_add_mod (c%(a+b)) (2*a)
  exact ⟨x,_,_,hx,Nat.dvd_mul_right (2*a) (c%(a+b)/(2*a)),l,u,by omega,by omega,by omega,by omega⟩

theorem casesOfRows (pa : 0<a) (bc : b<c) (h : Rows a b c (Period g)) : Cases a b c g := by
  unfold Rows at h
  dsimp only at h
  have rt := Nat.mod_lt c (show 0<a+b by omega)
  rcases h with h|⟨sm,h⟩|⟨bg,hb,hc,hp⟩|⟨bg,k,e,hk,hb,he,ea,h⟩|⟨bg,k,e,hk,hb,he,ea,h⟩
  · exact .inl h
  · right; left; refine ⟨sm,?_⟩
    rcases h with ⟨h,hp⟩|⟨pc,ra,hp⟩
    · by_cases l : c≤a+b
      · exact .inl ⟨l,hp⟩
      obtain ⟨k,hk,eq⟩ := decompose (by omega : a+b≤c) (by omega)
      exact .inr (.inl ⟨by omega,⟨k,_,hk,h,rt,eq⟩,hp⟩)
    · obtain ⟨k,hk,eq⟩ := decompose (by omega : a+b≤c) (by omega)
      exact .inr (.inr ⟨pc,⟨k,_,hk,ra,eq⟩,hp⟩)
  · right; right; left
    have h1 := Nat.div_add_mod b (2*a)
    have h2 := Nat.div_add_mod c (2*a)
    have h3 := Nat.mod_lt c (show 0<2*a by omega)
    have hB : Grid a (2*a*(b/(2*a))) := Nat.dvd_mul_right _ _
    have hC : Grid a (2*a*(c/(2*a))) := Nat.dvd_mul_right _ _
    by_cases z : c%(2*a)=0
    · exact ⟨_,_,by omega,hB,hC.minus grid2 rfl,by omega,by omega,by omega,hp⟩
    · exact ⟨_,_,by omega,hB,hC,by omega,by omega,by omega,hp⟩
  · right; right; right; left
    refine ⟨k,e,hk,by have := grid0.gap hk (by omega); omega,hb,he,ea,?_⟩
    rcases h with ⟨hc,hp⟩|⟨hr,hp⟩|⟨es,sa,ra,hp⟩
    · exact .inl ⟨hc,by rwa [show c+(k+a)=2*b+a-e by omega]⟩
    · exact .inr (.inl ⟨fromA pa bc hr,hp⟩)
    have pc : a+b≤c := by
      by_cases f : c<a+b
      · rw [Nat.mod_eq_of_lt f] at sa es
        have := Nat.div_add_mod c (2*a)
        have gj : Grid a (2*a*(c/(2*a))) := Nat.dvd_mul_right _ _
        have := Nat.mod_lt c (show 0<2*a by omega)
        have := gj.order hk (by omega)
        omega
      · omega
    exact .inr (.inr ⟨fromB pa pc es sa ra (by omega),hp⟩)
  · right; right; right; right
    refine ⟨k,e,hk,by have := grid0.gap hk (by omega); omega,hb,he,ea,?_⟩
    rcases h with hc|⟨hr,hp⟩|⟨l,u,v,ra,hp⟩
    · exact .inl hc
    · exact .inr (.inl ⟨fromA pa bc hr,hp⟩)
    right; right
    refine ⟨?_,hp⟩
    by_cases f : c<a+b
    · rw [Nat.mod_eq_of_lt f] at v; exact .inl v
    · exact .inr (fromB pa (by omega) l u ra v)

theorem ofPublished (input : PublishedPeriods) : Classification := by
  intro a b c g pa ab bc s pur
  obtain ⟨d,A,B,C,hd,ha,hb,hc,row⟩ := input a b c g pa ab bc s pur
  apply casesOfRows pa bc
  rw [ha,hb,hc]
  exact scaleRows hd row

end Liu
