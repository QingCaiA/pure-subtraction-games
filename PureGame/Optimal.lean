import PureGame.Rigidity
import PureGame.Other
import PureGame.Five
import PureGame.Transfer

/-! Lower bounds for separation at the first possible pure outcome period. -/
namespace PureGame
open Rigidity

def SixInside (S : Nat → Prop) := ∃ A : List Nat,
  A.Nodup ∧ A.length = 6 ∧ ∀ s, s ∈ A → S s

def ExactlySix (S : Nat → Prop) := ∃ A : List Nat,
  A.Nodup ∧ A.length = 6 ∧ ∀ s, S s ↔ s ∈ A

theorem six_witness {k} (hk : 0 < k) : ExactlySix (other k) := by
  refine ⟨[13*k-6,11,8,6,5,2], ?_, rfl, fun s => ?_⟩
  · by_cases h : k = 1
    · subst k; decide
    simp only [List.nodup_cons, List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · simp only [other,List.mem_cons,List.not_mem_nil]
    grind

private theorem fromFive {S : Nat → Prop} (x a b c d e : Nat)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e)
    (ha : [a,b,c,d,e].Nodup) (hs : S x ∧ S a ∧ S b ∧ S c ∧ S d ∧ S e) : SixInside S := by
  refine ⟨[x,a,b,c,d,e],List.nodup_cons.mpr ⟨?_,ha⟩,rfl,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil]; grind
  · simp only [List.mem_cons,List.not_mem_nil]; grind

theorem six_needed {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (he : ¬ Tail g 13) : SixInside S := by
  have hn : ¬ Pure g 13 := fun h => he ⟨h.1,0,fun n _ => h.2 n⟩
  rcases (classify13 hs hg).mp ⟨hp,hn⟩ with ⟨⟨A,hA,hp'⟩,_,x,hx,hr⟩|⟨hA,_⟩
  · have small : S 2 ∧ S 3 ∧ S 5 ∧ S 8 ∧ (S 10 ∨ S 11) := by
      rw [hp' 2 (by decide),hp' 3 (by decide),hp' 5 (by decide),
        hp' 8 (by decide),hp' 10 (by decide),hp' 11 (by decide)]
      simp only [choices7,List.mem_cons,List.not_mem_nil] at hA
      rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | decide | contradiction
    rcases small with ⟨s,t,u,v,w|w⟩
    · exact fromFive x 2 3 5 8 10 (by omega) (by decide) ⟨hx,s,t,u,v,w⟩
    · exact fromFive x 2 3 5 8 11 (by omega) (by decide) ⟨hx,s,t,u,v,w⟩
  · have extra : ∃ x, S x ∧ 13 ≤ x := by
      apply Classical.byContradiction
      intro h
      apply he
      apply five_tail _ hg
      intro s
      by_cases hl : s < 13
      · exact hA s hl
      simp only [List.mem_cons,List.not_mem_nil]
      exact ⟨fun ss => (h ⟨s,ss,by omega⟩).elim, fun hm => by grind⟩
    obtain ⟨x,hx,hl⟩ := extra
    refine fromFive x 2 5 6 8 11 (by omega) (by decide) ⟨hx,?_⟩
    rw [hA 2 (by decide),hA 5 (by decide),hA 6 (by decide),
      hA 8 (by decide),hA 11 (by decide)]
    decide

theorem height_needed {S g} (hs : Positive S) (hg : IsSG S g)
    (hp : Pure (fun n => g n = 0) 13) (hn : ¬ Pure g 13) :
    4 ≤ g 8 ∨ 4 ≤ g 18 := by
  rcases (boundary13_iff hs hg hp).mp hn with ⟨_,hw,_⟩|⟨hz,hw,hA⟩
  · left
    rw [← hw.2 8 (by decide)]
    decide +kernel
  right
  have avoid := (avoids_iff (F:=[0,1,3,4,9,10,12]) hs hg hw (by decide +kernel)).mp hp
  have one : g 16 = 1 := by
    have nn : g 16 ≠ 0 := fun h => (show ¬ (16%13=0 ∨ 16%13=1 ∨ 16%13=4) by decide) ((hz 16).mp h)
    by_cases big : 1 < g 16
    · obtain ⟨s,ss,sl,hv⟩ := (hg 16).2 1 big
      have v := avoid s ss
      have pos := hs s ss
      have sn : s ≠ 2 := by
        rintro rfl
        have hn' : g (16-2) = 0 := (hz _).mpr (by decide)
        omega
      simp only [List.mem_cons,List.not_mem_nil] at v
      have ht : 16-s < 13 := by
        by_cases small : s < 13
        · have := (hA s small).mp ss
          simp [choice4] at this
          omega
        omega
      rw [← hw.2 _ ht] at hv
      have m : 16-s = 2 ∨ 16-s = 3 ∨ 16-s = 6 := by
        have aux : ∀ i : Fin 13, get block4 i.val = 1 →
            i.val = 2 ∨ i.val = 3 ∨ i.val = 6 := by decide +kernel
        exact aux ⟨_,ht⟩ hv
      omega
    omega
  have ne1 : g 16 ≠ g 18 := (hg 18).1 2 ((hA 2 (by decide)).mpr (by decide)) (by decide)
  have ne2 : g 12 ≠ g 18 := (hg 18).1 6 ((hA 6 (by decide)).mpr (by decide)) (by decide)
  have ne3 : g 7 ≠ g 18 := (hg 18).1 11 ((hA 11 (by decide)).mpr (by decide)) (by decide)
  have e2 : g 12 = 2 := (hw.2 12 (by decide)).symm
  have e3 : g 7 = 3 := (hw.2 7 (by decide)).symm
  have nn : g 18 ≠ 0 := fun h => (show ¬ (18%13=0 ∨ 18%13=1 ∨ 18%13=4) by decide) ((hz 18).mp h)
  omega

end PureGame
