import PureGame.Encode

/-! Transfer from losing positions to a three-word SG sequence. -/
namespace PureGame

open scoped Classical

def Starts (T : Nat → Prop) (m : Nat) : Prop :=
  Positive T ∧ T m ∧ ∀ t, T t → m ≤ t

def blue (P : Nat → Prop) (m i : Nat) := m ≤ i ∧ P (i-m)

noncomputable def state (T P : Nat → Prop) (m i : Nat) : Nat :=
  if blue P m i then 1 else if Hit T (fun j => ¬ blue P m j) i then 2 else 0

noncomputable def game (T P : Nat → Prop) (m n : Nat) : Nat :=
  word (state T P m (n/13)) (n%13)

def profile (n : Nat) := n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 7

theorem lift_positive {T} (ht : Positive T) : Positive (liftMoves T) := by
  intro s h
  rcases h with h|h|h|h|h|⟨t, ht', rfl⟩
  all_goals first | omega | have := ht _ ht'; omega

theorem lift_bounded {T} : Bounded (liftMoves T) ↔ Bounded T := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M, fun t ht => ?_⟩
    have e := h (13*t-4) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))))
    omega
  · rintro ⟨M,h⟩
    refine ⟨13*M+10, ?_⟩
    intro s hs
    rcases hs with e|e|e|e|e|⟨t,ht,rfl⟩
    all_goals first | omega | have := h _ ht; omega

theorem isBlue {T P m i} : state T P m i = 1 ↔ blue P m i := by
  unfold state
  grind

theorem state_lt (T P m i) : state T P m i < 3 := by
  unfold state
  grind

theorem blue_hit {T P m i} (hp : IsLoss T P) :
    blue P m i ↔ m ≤ i ∧ ¬ Hit T (blue P m) i := by
  unfold blue
  rw [hp (i-m)]
  apply and_congr_right
  intro hm
  apply not_congr
  constructor
  · rintro ⟨t,ht,hi,hp'⟩
    exact ⟨t,ht, by omega, by omega, by rwa [show i-t-m = i-m-t by omega]⟩
  · rintro ⟨t,ht,hi,hm',hp'⟩
    exact ⟨t,ht, by omega, by rwa [show i-m-t = i-t-m by omega]⟩

theorem recurrence {T P m} (ht : Starts T m) (hp : IsLoss T P) (i : Nat) :
    state T P m i =
      if Hit T (fun j => state T P m j ≠ 1) i then
        (if Hit T (fun j => state T P m j = 1) i then 2 else 1) else 0 := by
  simp only [ne_eq, isBlue]
  have eq : blue P m i ↔ Hit T (fun j => ¬ blue P m j) i ∧ ¬ Hit T (blue P m) i := by
    rw [blue_hit hp]
    constructor
    · rintro ⟨hm,hn⟩
      exact ⟨⟨m,ht.2.1,hm, fun h => hn ⟨m,ht.2.1,hm,h⟩⟩,hn⟩
    · rintro ⟨⟨t,h,hi,_⟩,hn⟩
      exact ⟨Nat.le_trans (ht.2.2 t h) hi, hn⟩
  unfold state
  rw [eq]
  grind

theorem transfer {T P m} (ht : Starts T m) (hp : IsLoss T P) :
    IsSG (liftMoves T) (game T P m) :=
  encode ht.1 (recurrence ht hp)

theorem game_bound (T P m n) : game T P m n ≤ 6 := by
  have h : ∀ a : Fin 3, ∀ r : Fin 13, word a.val r.val ≤ 6 := by decide +kernel
  exact h ⟨_, state_lt T P m (n/13)⟩ ⟨n%13, by omega⟩

theorem game_zero (T P m) : (fun n => game T P m n = 0) = profile := by
  have h : ∀ a : Fin 3, ∀ r : Fin 13, word a.val r.val = 0 ↔
      r.val = 0 ∨ r.val = 1 ∨ r.val = 7 := by decide +kernel
  funext n
  exact propext (h ⟨_, state_lt T P m (n/13)⟩ ⟨n%13, by omega⟩)

theorem read_column (T P m i) :
    game T P m (13*i+6) = 3 + state T P m i := by
  unfold game
  rw [show (13*i+6)/13 = i by omega, show (13*i+6)%13 = 6 by omega]
  rfl

theorem decode (T P m i) : game T P m (13*(i+m)+6) = 4 ↔ P i := by
  rw [read_column, show ∀ x : Nat, 3+x = 4 ↔ x = 1 from by omega, isBlue]
  simp [blue]

theorem pure_profile : Pure profile 13 := by
  refine ⟨by decide, fun n => propext ?_⟩
  unfold profile
  omega

theorem profile_divides {p} (h : Tail profile p) : 13 ∣ p := by
  obtain ⟨_,N,e⟩ := h
  have a := e (13*N) (by omega)
  have b := e (13*N+1) (by omega)
  have x : profile (13*N+p) := a.mpr (by unfold profile; omega)
  have y : profile (13*N+1+p) := b.mpr (by unfold profile; omega)
  unfold profile at x y
  omega

theorem least_profile : Least profile 13 :=
  ⟨⟨pure_profile.1,0,fun n _ => pure_profile.2 n⟩,
    fun _ h => Nat.le_of_dvd h.1 (profile_divides h)⟩

theorem zeros_tail {g : Nat → Nat} {p} (h : Tail g p) : Tail (fun n => g n = 0) p := by
  obtain ⟨hp,N,e⟩ := h
  exact ⟨hp,N,fun n hn => congrArg (fun x => x = 0) (e n hn)⟩

/-- Decoding eventual periods needs no finiteness assumption. -/
theorem decode_tail {T P m p} (h : Tail (game T P m) p) :
    ∃ q, p = 13*q ∧ Tail P q := by
  have hz := zeros_tail h
  rw [game_zero] at hz
  obtain ⟨q,rfl⟩ := profile_divides hz
  obtain ⟨hp,N,e⟩ := h
  refine ⟨q,rfl,by omega,N,fun n hn => propext ?_⟩
  rw [← decode T P m (n+q), ← decode T P m n,
    show 13*(n+q+m)+6 = 13*(n+m)+6+13*q by omega, e _ (by omega)]

theorem state_tail {T P m q} (hf : Bounded T) (h : Tail P q) :
    Tail (state T P m) q := by
  obtain ⟨M,hm⟩ := hf
  obtain ⟨hq,N,e⟩ := h
  have b : ∀ i, N+m ≤ i → blue P m (i+q) = blue P m i := by
    intro i hi
    unfold blue
    rw [show i+q-m = i-m+q by omega, e _ (by omega)]
    simp [show m ≤ i+q by omega,show m ≤ i by omega]
  refine ⟨hq,N+m+M,?_⟩
  intro n hn
  have o : Hit T (fun j => ¬ blue P m j) (n+q) ↔ Hit T (fun j => ¬ blue P m j) n := by
    constructor
    · rintro ⟨t,ht,_,hb⟩
      have := hm _ ht
      rw [show n+q-t = n-t+q by omega,b _ (by omega)] at hb
      exact ⟨t,ht,by omega,hb⟩
    · rintro ⟨t,ht,_,hb⟩
      have := hm _ ht
      refine ⟨t,ht,by omega,?_⟩
      change ¬ blue P m (n+q-t)
      rwa [show n+q-t = n-t+q by omega,b _ (by omega)]
  unfold state
  rw [b n (by omega),o]

theorem encode_tail {T P m q} (h : Tail (state T P m) q) : Tail (game T P m) (13*q) := by
  obtain ⟨hq,N,e⟩ := h
  refine ⟨by omega,13*N,?_⟩
  intro n hn
  unfold game
  rw [show (n+13*q)/13 = n/13+q by omega, show (n+13*q)%13 = n%13 by omega, e _ (by omega)]

theorem period_transfer {T P m p} (hf : Bounded T) :
    Tail (game T P m) p ↔ ∃ q, p = 13*q ∧ Tail P q := by
  refine ⟨decode_tail, ?_⟩
  rintro ⟨q,rfl,hq⟩
  exact encode_tail (state_tail hf hq)

theorem least_transfer {T P m q} (hf : Bounded T) (h : Least P q) :
    Least (game T P m) (13*q) := by
  refine ⟨encode_tail (state_tail hf h.1), ?_⟩
  intro p hp
  obtain ⟨r,rfl,hr⟩ := decode_tail hp
  have := h.2 r hr
  omega

end PureGame
