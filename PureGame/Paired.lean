import PureGame.Transfer
import PureGame.Sources

/-! A pair of opposite offsets gives every multiplier without a transient. -/
namespace PureGame.Paired

abbrev base (s : Nat) := s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 8 ∨ s = 10

def steps (a b s : Nat) := base s ∨ s = 13*a+4 ∨ s = 13*b-4

/-- Indices 0, 1, 2 label A, D, B respectively. -/
def tile (x : Nat) : Nat → Nat
  | 0 | 1 | 7 => 0
  | 2 | 3 | 9 => 1
  | 4 | 5 | 11 => 2
  | 6 => if x = 2 then 4 else 3
  | 8 => if x = 2 then 3 else 4
  | 10 => if x = 0 then 3 else if x = 1 then 5 else 4
  | 12 => if x = 0 then 4 else 3
  | _ => 0

def label (a b i : Nat) :=
  if i%(a+b) < a then 0 else if i%(a+b) < b then 1 else 2

def value (a b n : Nat) := tile (label a b (n/13)) (n%13)

private theorem small (a b i) : label a b i < 3 := by unfold label; grind

private theorem flip {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (i : Nat) :
    label a b (i+a) = 0 ↔ label a b i = 2 := by
  have := Nat.mod_lt i (show 0 < a+b by omega)
  have e : (i+a)%(a+b) < a ↔ b ≤ i%(a+b) := by
    rw [← Nat.mod_add_mod]
    by_cases h : i%(a+b) < b
    · rw [Nat.mod_eq_of_lt (show i%(a+b)+a < a+b by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (show i%(a+b)+a ≥ a+b by omega),
          Nat.mod_eq_of_lt (show i%(a+b)+a-(a+b) < a+b by omega)]
      omega
  unfold label
  grind

private theorem flip_back {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (i : Nat) :
    label a b (i+b) = 2 ↔ label a b i = 0 := by
  rw [← flip ha hab (i+b), show i+b+a = i+(a+b) by omega]
  simp only [label, Nat.add_mod_right]

private theorem covered : ∀ x : Fin 3, ∀ r : Fin 13, ∀ v : Fin 5, v.val < tile x.val r.val →
    (∃ s : Fin 11, base s.val ∧ s.val ≤ r.val ∧ tile x.val (r.val-s.val) = v.val) ∨
    (x.val = 1 ∧ r.val = 10 ∧ v.val = 3) ∨
    (x.val = 2 ∧ r.val = 6 ∧ v.val = 3) := by decide +kernel

private theorem bounded : ∀ x : Fin 3, ∀ r : Fin 13, tile x.val r.val ≤ 5 := by decide +kernel

private theorem short : ∀ x : Fin 3, ∀ r : Fin 13, ∀ s : Fin 11, base s.val →
    (s.val ≤ r.val → tile x.val (r.val-s.val) ≠ tile x.val r.val) ∧
    (r.val < s.val → ∀ y : Fin 3, tile y.val (13+r.val-s.val) ≠ tile x.val r.val) := by
  decide +kernel

private theorem plus : ∀ x y : Fin 3, ∀ r : Fin 13,
    (4 ≤ r.val → (x.val = 0 ↔ y.val = 2) → tile y.val (r.val-4) ≠ tile x.val r.val) ∧
    (r.val < 4 → tile y.val (r.val+9) ≠ tile x.val r.val) := by decide +kernel

private theorem minus : ∀ x y : Fin 3, ∀ r : Fin 13,
    (r.val < 9 → (x.val = 2 ↔ y.val = 0) → tile y.val (r.val+4) ≠ tile x.val r.val) ∧
    (9 ≤ r.val → tile y.val (r.val-9) ≠ tile x.val r.val) := by decide +kernel

theorem positive {a b} (ha : 0 < a) (hab : a ≤ b) : Positive (steps a b) := by
  intro s h
  unfold steps base at h
  omega

theorem finite (a b) : Bounded (steps a b) := by
  refine ⟨13*(a+b)+10, fun s h => ?_⟩
  unfold steps base at h
  omega

theorem max_value (a b n) : value a b n ≤ 5 :=
  bounded ⟨_,small a b (n/13)⟩ ⟨n%13,by omega⟩

theorem losses (a b) : (fun n => value a b n = 0) = profile := by
  have h : ∀ x : Fin 3, ∀ r : Fin 13, tile x.val r.val = 0 ↔
      r.val = 0 ∨ r.val = 1 ∨ r.val = 7 := by decide +kernel
  funext n
  exact propext (h ⟨_,small a b (n/13)⟩ ⟨n%13,by omega⟩)

theorem mex {a b} (ha : 0 < a) (hab : a ≤ b) : IsSG (steps a b) (value a b) := by
  intro n
  let i := n/13
  let r := n%13
  let X (j : Nat) : Fin 3 := ⟨_, small a b j⟩
  let R : Fin 13 := ⟨r,by unfold r; omega⟩
  have nr : n = 13*i+r := by unfold i r; omega
  have rr : r < 13 := R.isLt
  constructor
  · intro s hs hn
    change tile (label a b ((n-s)/13)) ((n-s)%13) ≠ tile (label a b i) r
    rcases hs with h|rfl|rfl
    · have h' := short (X i) R ⟨s,by unfold base at h; omega⟩ h
      by_cases hsr : s ≤ r
      · rw [show (n-s)/13 = i by omega,show (n-s)%13 = r-s by omega]
        exact h'.1 hsr
      · have : s ≤ 10 := by unfold base at h; omega
        rw [show (n-s)%13 = 13+r-s by omega]
        exact h'.2 (Nat.lt_of_not_le hsr) (X _)
    · by_cases h : 4 ≤ r
      · rw [show (n-(13*a+4))/13 = i-a by omega,show (n-(13*a+4))%13 = r-4 by omega]
        apply (plus (X i) (X (i-a)) R).1 h
        have f := flip ha hab (i-a)
        rwa [show i-a+a = i by omega] at f
      · rw [show (n-(13*a+4))%13 = r+9 by omega]
        exact (plus (X i) (X _) R).2 (Nat.lt_of_not_le h)
    · by_cases h : r < 9
      · rw [show (n-(13*b-4))/13 = i-b by omega,show (n-(13*b-4))%13 = r+4 by omega]
        apply (minus (X i) (X (i-b)) R).1 h
        have f := flip_back ha hab (i-b)
        rwa [show i-b+b = i by omega] at f
      · rw [show (n-(13*b-4))%13 = r-9 by omega]
        exact (minus (X i) (X _) R).2 (Nat.le_of_not_lt h)
  · intro v hv
    have h := max_value a b n
    rcases covered (X i) R ⟨v,by omega⟩ hv with ⟨s,hs,hr,e⟩|⟨hx,hr,he⟩|⟨hx,hr,he⟩
    · change s.val ≤ r at hr
      refine ⟨s.val,Or.inl hs,by omega,?_⟩
      unfold value
      rw [show (n-s.val)/13 = i by omega,show (n-s.val)%13 = r-s.val by omega]
      exact e
    · change label a b i = 1 at hx
      change r = 10 at hr
      change v = 3 at he
      have hi : a ≤ i := by have := Nat.mod_le i (a+b); unfold label at hx; grind
      have f := flip ha hab (i-a)
      rw [show i-a+a = i by omega,hx] at f
      refine ⟨13*a+4,Or.inr (Or.inl rfl),by omega,?_⟩
      unfold value
      rw [show (n-(13*a+4))/13 = i-a by omega,show (n-(13*a+4))%13 = 6 by omega,he]
      simp [tile, show label a b (i-a) ≠ 2 by omega]
    · change label a b i = 2 at hx
      change r = 6 at hr
      change v = 3 at he
      have hi : b ≤ i := by have := Nat.mod_le i (a+b); unfold label at hx; grind
      have f := flip_back ha hab (i-b)
      rw [show i-b+b = i by omega] at f
      refine ⟨13*b-4,Or.inr (Or.inr rfl),by omega,?_⟩
      unfold value
      rw [show (n-(13*b-4))/13 = i-b by omega,show (n-(13*b-4))%13 = 10 by omega,he,f.mp hx]
      rfl

theorem periodic {a b} (ha : 0 < a) : Pure (value a b) (13*(a+b)) := by
  refine ⟨by omega, fun n => ?_⟩
  unfold value label
  rw [show (n+13*(a+b))/13 = n/13+(a+b) by omega,
    show (n+13*(a+b))%13 = n%13 by omega, Nat.add_mod_right]

theorem marker (a b i) : value a b (13*i+10) = 3 ↔ i%(a+b) < a := by
  unfold value
  rw [show (13*i+10)/13 = i by omega, show (13*i+10)%13 = 10 by omega]
  simp only [tile,label]
  grind

theorem least {a b} (ha : 0 < a) (hab : a ≤ b) : Least (value a b) (13*(a+b)) := by
  have per := periodic (b:=b) ha
  refine ⟨⟨per.1,0,fun n _ => per.2 n⟩, fun p h => ?_⟩
  have hz := zeros_tail h
  rw [losses] at hz
  obtain ⟨q,rfl⟩ := profile_divides hz
  obtain ⟨hq,N,e⟩ := h
  have hq' : Tail (fun i => i%(a+b) < a) q := by
    refine ⟨by omega,N, fun i hi => propext ?_⟩
    change (i+q)%(a+b) < a ↔ i%(a+b) < a
    rw [← marker, ← marker, show 13*(i+q)+10 = 13*i+10+13*q by omega,e _ (by omega)]
  have := (block_period (m:=a+b) ha (by omega)).1.2 q hq'
  omega

end PureGame.Paired
