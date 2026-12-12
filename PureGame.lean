import PureGame.Optimal
import PureGame.Simulation
import PureGame.Paired

/-! Sharp separation threshold and spectra for the two exceptional profiles. -/

namespace PureGame

theorem pure_tail {α : Sort u} {f : Nat → α} {p} (h : Pure f p) : Tail f p :=
  ⟨h.1,0,fun n _ => h.2 n⟩

def Realizes (P : Nat → Prop) (p : Nat) : Prop :=
  ∃ S g, Positive S ∧ Bounded S ∧ IsSG S g ∧
    (fun n => g n = 0) = P ∧ Pure g p ∧ Least g p

theorem first_realization {k} (hk : 0 < k) : Realizes profile (13*k) := by
  by_cases h : k = 1
  · subst k
    let T := fun _ : Nat => False
    let P := fun _ : Nat => False
    have ht : Positive T := by intro _ h; contradiction
    have z (n : Nat) : state T P 0 n = 0 := by simp [state,blue,Hit,P,T]
    have hg : IsSG (liftMoves T) (game T P 0) := by
      apply encode ht (b:=state T P 0)
      intro i
      simp [z,Hit,T]
    have hp : Pure (game T P 0) 13 := by
      exact ⟨by decide,fun n => by simp [game,z]⟩
    refine ⟨liftMoves T,game T P 0,lift_positive ht,lift_bounded.mpr ⟨0,by simp [T]⟩,
      hg,game_zero _ _ _,hp,pure_tail hp,fun p hc => ?_⟩
    have hz := zeros_tail hc
    rw [game_zero] at hz
    exact least_profile.2 p hz
  · have le : 1 ≤ k-1 := by omega
    have e : 13*k = 13*(1+(k-1)) := by omega
    rw [e]
    exact ⟨Paired.steps 1 (k-1), Paired.value 1 (k-1),Paired.positive (by decide) le,
      Paired.finite _ _,Paired.mex (by decide) le,Paired.losses _ _,
      Paired.periodic (by decide),Paired.least (by decide) le⟩

theorem second_realization {k} (hk : 0 < k) : Realizes second (13*k) := by
  obtain ⟨g,hs,hf,hg,hz,hp,hl,_⟩ := other_realization hk
  exact ⟨_,g,hs,hf,hg,hz,hp,hl⟩

theorem spectra (p : Nat) :
    (Realizes profile p ↔ 0 < p ∧ 13 ∣ p) ∧
    (Realizes second p ↔ 0 < p ∧ 13 ∣ p) := by
  constructor
  · constructor
    · rintro ⟨_,g,_,_,_,hz,hp,_⟩
      exact ⟨hp.1,profile_divides (hz ▸ zeros_tail (pure_tail hp))⟩
    · rintro ⟨hp,k,rfl⟩
      exact first_realization (by omega)
  · constructor
    · rintro ⟨_,g,_,_,_,hz,hp,_⟩
      exact ⟨hp.1,second_divides (hz ▸ zeros_tail (pure_tail hp))⟩
    · rintro ⟨hp,k,rfl⟩
      exact second_realization (by omega)

/-- Even if arbitrary prefixes are allowed for SG, the spectrum is unchanged. -/
theorem eventual_spectra {P : Nat → Prop} (h : P = profile ∨ P = second) (p : Nat) :
    (∃ S g, Positive S ∧ Bounded S ∧ IsSG S g ∧ (fun n => g n = 0) = P ∧ Least g p)
      ↔ 0 < p ∧ 13 ∣ p := by
  constructor
  · rintro ⟨_,_,_,_,_,hz,hl⟩
    have hp := zeros_tail hl.1
    rw [hz] at hp
    exact ⟨hl.1.1,h.elim (fun e => profile_divides (e ▸ hp)) (fun e => second_divides (e ▸ hp))⟩
  · intro hp
    have he : Realizes P p := by
      rcases h with rfl|rfl
      · exact (spectra p).1.mpr hp
      · exact (spectra p).2.mpr hp
    obtain ⟨S,g,hs,hf,hg,hz,_,hl⟩ := he
    exact ⟨S,g,hs,hf,hg,hz,hl⟩

theorem sharp {k} (hk : 2 ≤ k) :
    ∃ S g, Positive S ∧ Bounded S ∧ ExactlySix S ∧ IsSG S g ∧
      Pure (fun n => g n = 0) 13 ∧ Least (fun n => g n = 0) 13 ∧
      Pure g (13*k) ∧ Least g (13*k) ∧ ¬ Tail g 13 ∧
      (∀ n, g n ≤ 4) ∧ (∃ n, g n = 4) := by
  obtain ⟨g,hs,hf,hg,hz,hp,hl,hb⟩ := other_realization (show 0 < k by omega)
  have he : ¬ Tail g 13 := by intro h; have := hl.2 _ h; omega
  have po : Pure (fun n => g n = 0) 13 := hz.symm ▸ second_profile.1
  refine ⟨_,g,hs,hf,six_witness (by omega),hg,po,hz.symm ▸ second_profile.2,hp,hl,he,hb,?_⟩
  rcases height_needed hs hg po (fun h => he (pure_tail h)) with h|h
  · exact ⟨8,Nat.le_antisymm (hb _) h⟩
  · exact ⟨18,Nat.le_antisymm (hb _) h⟩

theorem threshold :
    (∀ S g d, Positive S → IsSG S g → Pure (fun n => g n = 0) d → ¬ Pure g d → 13 ≤ d) ∧
    (∃ S g, Positive S ∧ Bounded S ∧ IsSG S g ∧ Pure (fun n => g n = 0) 13 ∧
        Least (fun n => g n = 0) 13 ∧ Pure g 26 ∧ Least g 26 ∧ ¬ Tail g 13) := by
  constructor
  · intro S g d hs hg hp hn
    exact Nat.le_of_not_lt fun h => hn (rigidity hs hg hp (by omega))
  · obtain ⟨S,g,hs,hf,_,hg,hp,hl,hq,hr,he,_⟩ := sharp (k:=2) (by decide)
    exact ⟨S,g,hs,hf,hg,hp,hl,hq,hr,he⟩

/-- The two rows displayed in the expository example, for every heap. -/
theorem example_twenty :
    (∀ s, other 2 s ↔ s ∈ [2,5,6,8,11,20]) ∧ IsSG (other 2) (Other.value 2) ∧
    (∀ n, Other.value 2 n =
      [0,0,1,1,0,2,1,3,2,2,3,3,2,0,0,1,1,0,4,1,3,2,2,3,3,4][n%26]?.getD 0) ∧
    (fun n => Other.value 2 n = 0) = second ∧ Pure (Other.value 2) 26 ∧
    Least (Other.value 2) 26 := by
  refine ⟨?_,Other.mex (by decide),?_,Other.outcome 2,
    Other.periodic (by decide),Other.minimal (by decide)⟩
  · simp [other]
  · have h : ∀ i : Fin 26, Other.value 2 i.val =
        [0,0,1,1,0,2,1,3,2,2,3,3,2,0,0,1,1,0,4,1,3,2,2,3,3,4][i.val]?.getD 0 :=
      by decide +kernel
    intro n
    exact (Rigidity.pure_mod (Other.periodic (k:=2) (by decide)) n).symm.trans
      (h ⟨n%26,by omega⟩)

/-- Five moves can break pure inheritance without breaking eventual inheritance. -/
theorem transient :
    IsSG (fun s => s ∈ [11,8,6,5,2]) fiveValue ∧
    (fun n => fiveValue n = 0) = second ∧ ¬ Pure fiveValue 13 ∧ Tail fiveValue 13 := by
  have hg := five_isSG (S:=fun s => s ∈ [11,8,6,5,2]) (fun _ => Iff.rfl)
  refine ⟨hg,?_,?_,five_tail (fun _ => Iff.rfl) hg⟩
  · have h : ∀ r : Fin 13, [0,0,1,1,0,4,1,3,2,2,3,3,2][r.val]?.getD 0 = 0 ↔
        r.val = 0 ∨ r.val = 1 ∨ r.val = 4 := by decide +kernel
    funext n
    by_cases e : n = 5
    · subst n; apply propext; unfold second; decide +kernel
    change (fiveValue n = 0) = second n
    rw [fiveValue, ite_eq_right e]
    exact propext (h ⟨n%13,by omega⟩)
  · intro hn
    exact (show fiveValue (5+13) ≠ fiveValue 5 by decide +kernel) (hn.2 5)

end PureGame
