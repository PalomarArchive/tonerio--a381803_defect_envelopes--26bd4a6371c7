module

public import Defect.Fibres

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Arithmetic
open Grid
variable {a b c d e i j k m n p q r t x y : Nat}

theorem remNo (hx : 0 < x) (hl : x < p) (e : n = x+p*t) : ¬p ∣ n := by
  rw [e]; exact fun h => dvdNotSmall hx hl ((Cong.shift _ _ _).dvd (dvdRefl _) h)

theorem smallPrime (h : 1 < p) (L : p < k*k) (f : ∀ x, 1 < x → x < k → ¬x ∣ p) : Prime p := by
  refine ⟨h,?_⟩; intro x hx xd
  have xl := Nat.le_of_not_lt (fun t => f _ hx t xd)
  obtain ⟨y,hy⟩ := xd
  have pos := facpos (show 0 < x*y by nb [h,hy])
  rcases Nat.eq_or_lt_of_le pos with e | e
  · rw [←e,Nat.mul_one] at hy; exact hy.symm
  have yl := Nat.le_of_not_lt (fun t => f y e t ⟨x,hy.trans (Nat.mul_comm _ _)⟩)
  exact False.elim (Nat.not_le_of_gt L (by rw [hy]; exact Nat.mul_le_mul xl yl))

theorem two : Prime 2 := smallPrime (k:=2) (by decide) (by decide) (fun x l u => False.elim (Nat.not_le_of_gt u l))
theorem three : Prime 3 := smallPrime (k:=2) (by decide) (by decide) (fun x l u => False.elim (Nat.not_le_of_gt u l))
theorem five : Prime 5 := by
  apply smallPrime (k:=3) (by decide) (by decide); intro x l u
  rw [Nat.le_antisymm (Nat.le_of_lt_succ u) l]; exact remNo (x:=1) (t:=2) (by decide) (by decide) rfl
theorem seven : Prime 7 := by
  apply smallPrime (k:=3) (by decide) (by decide); intro x l u
  rw [Nat.le_antisymm (Nat.le_of_lt_succ u) l]; exact remNo (x:=1) (t:=3) (by decide) (by decide) rfl
theorem eleven : Prime 11 := by
  apply smallPrime (k:=4) (by decide) (by decide); intro x l u
  rcases Nat.eq_or_lt_of_le l with e | e
  · rw [←e]; exact remNo (x:=1) (t:=5) (by decide) (by decide) rfl
  · rw [Nat.le_antisymm (Nat.le_of_lt_succ u) e]; exact remNo (x:=2) (t:=3) (by decide) (by decide) rfl

theorem Prime.skip (hp : Prime p) (l : a ≤ p) (h : 1 < x) (k : x < a) (dvd : x ∣ a) : a < p := by
  rcases Nat.eq_or_lt_of_le l with e | e
  · rw [←e] at hp; exact False.elim (Nat.ne_of_lt k (hp.indiv h dvd))
  · exact e

theorem Prime.ge5 (hp : Prime p) (h : 3 < p) : 5 ≤ p := hp.skip (a:=4) h two.big (by decide) ⟨2,rfl⟩
theorem Prime.ge7 (hp : Prime p) (h : 5 < p) : 7 ≤ p := hp.skip (a:=6) h two.big (by decide) ⟨3,rfl⟩
theorem Prime.ge11 (hp : Prime p) (h : 7 < p) : 11 ≤ p := by
  have a := hp.skip (a:=8) h two.big (by decide) ⟨4,rfl⟩
  have b := hp.skip (a:=9) a three.big (by decide) ⟨3,rfl⟩
  exact hp.skip (a:=10) b two.big (by decide) ⟨5,rfl⟩

theorem Prime.other (hp : Prime p) (h : p ≠ 2) : 2 < p := (Nat.eq_or_lt_of_le hp.big).resolve_left (Ne.symm h)
theorem Prime.odd (hp : Prime p) (h : 2 < p) : RelPrime p 2 := rpDistinct hp two (Ne.symm (Nat.ne_of_lt h))

theorem sqMono (h : a ≤ b) : a*a ≤ b*b := Nat.mul_le_mul h h
theorem cbMono (h : a ≤ b) : a*a*a ≤ b*b*b := Nat.mul_le_mul (sqMono h) h
theorem cbStrict (h : a < b) : a*a*a < b*b*b := by
  have hb := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (sqMono (Nat.le_of_lt h)))
    (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hb hb))

def Strict (n d : Nat) := n*n < 4*((d+2)*(d+2)*(d+2))
def Square (n : Nat) := ∃ p, Prime p ∧ n=p*p
def Full2 (p q : Nat) := ∃ a, p=a+1 ∧ Order q (p*p) (p*a)
def Full3 (p : Nat) := ∃ a, p=a+1 ∧ Order 2 (p*(p*p)) (p*p*a)
def Exceptional (n : Nat) := ∃ p q, Prime p ∧ Prime q ∧ p ≠ q ∧ n=q*(p*p) ∧ Full2 p q
def Ns (n : Nat) := 0 < n ∧ ∃ p, Prime p ∧ p*p ∣ n
def Residual (n : Nat) := Ns n ∧ ¬Square n ∧ ¬Exceptional n
def Tower (n : Nat) := ∃ p, Prime p ∧ 2 < p ∧ n=2*(p*(p*p)) ∧ Full3 p

theorem strictOf (h : n*n ≤ 4*(k*k*k)) (l : k < d+2) : Strict n d :=
  Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left (cbStrict l) (by decide))

theorem strictStep (h : n*n < 4*(k*k*k)) (l : k ≤ d+2) : Strict n d :=
  Nat.lt_of_lt_of_le h (mulL 4 (cbMono l))

theorem closedSlope (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k)
    (D : Budget (p*m) d) (L : (p*m)*(p*m) < 4*((k+1)*(k+1)*(k+1))) : Strict (p*m) d := by
  have h := repeatBound hp hm hd F D
  exact strictStep L (by nb [h])

/-- Slope m a b certifies φ(m)^3 / m² ≥ a/b, using only a lower
    bound on the cardinality. No rational division is used. -/
def Slope (m a b : Nat) := ∃ k, Phi m k ∧ a*(m*m) ≤ b*(k*k*k)
def Clear (m t : Nat) := ∀ q, Prime q → q ∣ t → q ∣ m ∨ 5 ≤ q

theorem clearTwo (h : ¬3 ∣ t) : Clear 2 t := by
  intro q hq hd
  rcases discr q 2 with e | e
  · rw [e]; exact .inl (dvdRefl _)
  rcases Nat.eq_or_lt_of_le (hq.other e) with l | l
  · rw [←l] at hd; exact False.elim (h hd)
  · exact .inr (hq.ge5 l)

theorem clearSix (h2 : 2 ∣ m) (h3 : 3 ∣ m) (t : Nat) : Clear m t := by
  intro q hq _
  rcases discr q 2 with e | e
  · rw [e]; exact .inl h2
  rcases Nat.eq_or_lt_of_le (hq.other e) with l | l
  · rw [←l]; exact .inl h3
  · exact .inr (hq.ge5 l)

theorem growPrime (hm : 0 < m) (hp : Prime p) (safe : p ∣ m ∨ 5 ≤ p) (H : Phi m k) :
    ∃ x, Phi (p*m) (x*k) ∧ 2*(p*p) ≤ x*x*x ∧ (3 ≤ p → 9*(p*p) ≤ 4*(x*x*x)) := by
  rcases safe with hd | hl
  · refine ⟨p,phiRepeat H hm hp hd,?_,?_⟩
    · nb [mulL (p*p) hp.big]
    · intro l; nb [mulL (4*(p*p)) l]
  · obtain ⟨y,rfl⟩ := diff hl
    refine ⟨4+y,phiStep H hm hp (by nb []),by nb [],fun _ => by nb []⟩

theorem Slope.step (s : Slope m a b) (hb : 0 < b) (hm : 0 < m) (hp : Prime p)
    (safe : p ∣ m ∨ 5 ≤ p) (tune : c*b ≤ d*a*2) : Slope (p*m) c d := by
  obtain ⟨k,H,L⟩ := s
  obtain ⟨x,F,B,_⟩ := growPrime hm hp safe H
  refine ⟨x*k,F,Nat.le_of_mul_le_mul_left (c:=b) ?_ hb⟩
  nb [mulL (m*m*p*p) tune,mulL (d*a*m*m) B,mulL (d*x*x*x) L]

theorem Slope.step9 (s : Slope m a b) (hb : 0 < b) (hm : 0 < m) (hp : Prime p)
    (safe : p ∣ m ∨ 5 ≤ p) (l : 3 ≤ p) (tune : 4*c*b ≤ d*a*9) : Slope (p*m) c d := by
  obtain ⟨k,H,L⟩ := s
  obtain ⟨x,F,_,B⟩ := growPrime hm hp safe H
  refine ⟨x*k,F,Nat.le_of_mul_le_mul_left (c:=4*b) ?_ (Nat.mul_pos (by decide) hb)⟩
  nb [mulL (m*m*p*p) tune,mulL (d*a*m*m) (B l),mulL (4*d*x*x*x) L]

theorem Slope.extend (s : Slope m a b) (hb : 0 < b) (hm : 0 < m) (ht : 0 < t) (clear : Clear m t) :
    Slope (m*t) a b := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases Nat.eq_or_lt_of_le ht with e | l
    · rw [←e,Nat.mul_one]; exact s
    obtain ⟨p,hp,hd,_⟩ := leastPrime l
    obtain ⟨v,rfl⟩ := hd
    have hv := facpos ht
    have G := ih v (mulbig hp.big hv) hv (fun q hq qv => clear q hq (dvdTrans qv (dvdR _ _)))
    have safe : p ∣ m*v ∨ 5 ≤ p := by
      rcases clear p hp (dvdL _ _) with h | h
      · exact .inl (dvdMul h _)
      · exact .inr h
    rw [show m*(p*v) = p*(m*v) by nb []]
    exact G.step hb (Nat.mul_pos hm hv) hp safe (by nb [])

theorem Slope.more (s : Slope m a b) (hb : 0 < b) (hm : 0 < m) (ht : 1 < t) (clear : Clear m t)
    (hd : 0 < d) (tune : c*b ≤ d*a*2) : Slope (m*t) c d := by
  obtain ⟨p,hp,hdv,_⟩ := leastPrime ht
  obtain ⟨v,rfl⟩ := hdv
  have hv := facpos (Nat.lt_trans (by decide) ht)
  have g := s.step hb hm hp (clear p hp (dvdL _ _)) tune
  rw [show m*(p*v)=p*m*v by nb []]
  apply g.extend hd (Nat.mul_pos hp.pos hm) hv
  intro q hq hqv; rcases clear q hq (dvdTrans hqv (dvdR _ _)) with h | h
  · exact .inl (dvdTrans h (dvdR _ _))
  · exact .inr h

theorem repeated (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (s : Slope m (p*p) 4)
    (D : Budget (p*m) d) : Strict (p*m) d := by
  obtain ⟨k,F,L⟩ := s
  exact strictOf (by nb [L]) (show k < d+2 by nb [repeatBound hp hm hd F D])

theorem separated (hp : Prime p) (hm : 0 < m) (rp : RelPrime m p) (ng : ¬Generates p m)
    (s : Slope m (2*(p*p)) 1) (D : Budget (p*m) d) : Strict (p*m) d := by
  obtain ⟨k,F,L⟩ := s
  have B := cbMono (splitBound hp hm rp F ng D)
  have U : (p*m)*(p*m) ≤ 4*(d*d*d) := Nat.le_of_mul_le_mul_left (c:=2) (by nb [L,B]) (by decide)
  exact strictOf U (by nb [])

end Arithmetic
