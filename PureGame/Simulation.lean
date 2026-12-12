import PureGame.Transfer
import PureGame.Criterion
import PureGame.Sources
import PureGame.Aperiodic

namespace PureGame

/-- A source losing predicate exists even when membership in T is undecidable. -/
def losing (T : Nat → Prop) (n : Nat) : Prop :=
  ∀ t, T t → 0 < t → t ≤ n → ¬ losing T (n-t)
termination_by n
decreasing_by omega

theorem losing_spec {T} (ht : Positive T) : IsLoss T (losing T) := by
  intro n
  rw [losing]
  constructor
  · rintro f ⟨t,h,l,e⟩
    exact f t h (ht t h) l e
  · intro f t h _ l e
    exact f ⟨t,h,l,e⟩

theorem sg_loss {S g} (hg : IsSG S g) : IsLoss S (fun n => g n = 0) := by
  intro n
  constructor
  · rintro hz ⟨s,hs,hl,e⟩
    exact (hg n).1 s hs hl (e.trans hz.symm)
  · intro h
    exact Classical.byContradiction (fun hn => h ((hg n).2 0 (Nat.pos_of_ne_zero hn)))

theorem simulation {T m} (ht : Starts T m) :
    ∃ g, IsSG (liftMoves T) g ∧ (fun n => g n = 0) = profile ∧
      (∀ n, g n ≤ 6) ∧ (∀ i, g (13*(i+m)+6) = 4 ↔ losing T i) ∧
      (Bounded T → ∀ p, Tail g p ↔ ∃ q, p = 13*q ∧ Tail (losing T) q) :=
  ⟨game T (losing T) m, transfer ht (losing_spec ht.1), game_zero _ _ _,
    game_bound _ _ _, decode _ _ _, fun hf _ => period_transfer hf⟩

theorem pure_lift {T P m} (ht : Starts T m) (hp : IsLoss T P) :
    (∃ p, Pure (game T P m) p) ↔ ∀ t, T t → t%(2*m) = m := by
  rw [← criterion ht.1 ht.2.1 ht.2.2 (recurrence ht hp)]
  constructor
  · rintro ⟨p,h⟩
    have hz := zeros_tail (g:=game T P m) (p:=p) ⟨h.1,0,fun n _ => h.2 n⟩
    rw [game_zero] at hz
    obtain ⟨q,rfl⟩ := profile_divides hz
    have := h.1
    refine ⟨q,by omega,fun n => ?_⟩
    have e := h.2 (13*n+6)
    rw [show 13*n+6+13*q = 13*(n+q)+6 by omega,read_column,read_column] at e
    omega
  · rintro ⟨q,hq,e⟩
    refine ⟨13*q,by omega,fun n => ?_⟩
    unfold game
    rw [show (n+13*q)/13 = n/13+q by omega, show (n+13*q)%13 = n%13 by omega,e]

theorem pure_pattern {T P m} (ht : Starts T m) (hp : IsLoss T P)
    (ha : ∀ t, T t → t%(2*m) = m) :
    (∀ i, state T P m i = if i%(2*m) < m then 0 else 1) ∧
    Pure (game T P m) (26*m) ∧ Least (game T P m) (26*m) := by
  have h := ht.1 m ht.2.1
  have e := blocks ht.1 ht.2.1 ht.2.2 (recurrence ht hp) ha
  refine ⟨e, ?_, ?_⟩
  · refine ⟨by omega,fun n => ?_⟩
    unfold game
    rw [show (n+26*m)/13 = n/13+2*m by omega, show (n+26*m)%13 = n%13 by omega,
        e, e (n/13), Nat.add_mod_right]
  · have src := single_source h
    have ht' : Starts (fun t => t = m) m := ⟨by rintro _ rfl; exact h,rfl,by rintro _ rfl; exact Nat.le_refl _⟩
    have e' := blocks ht'.1 ht'.2.1 ht'.2.2 (recurrence ht' src.1)
      (by rintro _ rfl; exact Nat.mod_eq_of_lt (by omega))
    have eq : game T P m = game (fun t => t = m) (fun n => n%(2*m) < m) m := by
      funext n
      unfold game
      rw [e,e']
    rw [eq,show 26*m = 13*(2*m) by omega]
    exact least_transfer ⟨m, by rintro _ rfl; exact Nat.le_refl _⟩ src.2.1

theorem unbounded_example :
    ∃ S g, Positive S ∧ ¬ Bounded S ∧ IsSG S g ∧ (fun n => g n = 0) = profile ∧
      (∀ n, g n ≤ 6) ∧ ¬ ∃ p, Tail g p := by
  obtain ⟨T,P,ht,h2,hmin,hf,hp,hn⟩ := aperiodic_source
  refine ⟨liftMoves T,game T P 2,lift_positive ht, fun h => hf (lift_bounded.mp h),
    transfer ⟨ht,h2,hmin⟩ hp,game_zero _ _ _,game_bound _ _ _,?_⟩
  rintro ⟨p,h⟩
  obtain ⟨q,_,hq⟩ := decode_tail h
  exact hn ⟨q,hq⟩

end PureGame
