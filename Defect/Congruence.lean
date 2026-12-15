module

public import Defect.Divisors

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Arithmetic
open Grid
variable {a b c d e f g n m p q r x y z : Nat}

def Cong (m a b : Nat) := ∃ s t : Nat, a + m*s = b + m*t

theorem Cong.refl (m x : Nat) : Cong m x x := ⟨0,0,rfl⟩
theorem Cong.ofEq (m : Nat) (h : a = b) : Cong m a b := by rw [h]; exact .refl _ _
theorem Cong.sym (h : Cong m a b) : Cong m b a := by
  obtain ⟨s,t,k⟩ := h; exact ⟨t,s,k.symm⟩
theorem Cong.tr (h : Cong m a b) (k : Cong m b c) : Cong m a c := by
  obtain ⟨s,t,H⟩ := h; obtain ⟨u,v,K⟩ := k; exact ⟨s+u,t+v,by nb [H,K]⟩
theorem Cong.drop (h : Cong m a b) (d : n ∣ m) : Cong n a b := by
  obtain ⟨s,t,H⟩ := h; obtain ⟨k,rfl⟩ := d; exact ⟨k*s,k*t,by nb [H]⟩
theorem Cong.add (h : Cong m a b) (k : Cong m c d) : Cong m (a+c) (b+d) := by
  obtain ⟨s,t,H⟩ := h; obtain ⟨u,v,K⟩ := k; exact ⟨s+u,t+v,by nb [H,K]⟩
theorem Cong.addCancel (h : Cong m (a+c) (b+c)) : Cong m a b := by
  obtain ⟨s,t,H⟩ := h; exact ⟨s,t,by nb [H]⟩
theorem Cong.times (h : Cong m a b) (c : Nat) : Cong m (c*a) (c*b) := by
  obtain ⟨s,t,H⟩ := h; exact ⟨c*s,c*t,by nb [mulE c H]⟩
theorem Cong.mul (h : Cong m a b) (k : Cong m c d) : Cong m (a*c) (b*d) := by
  rw [Nat.mul_comm a c]
  exact ((h.times c).tr (.ofEq m (Nat.mul_comm c b))).tr (k.times b)

theorem Cong.shift (m x t : Nat) : Cong m (x+m*t) x := ⟨0,t,rfl⟩
theorem Cong.zero (h : m ∣ x) : Cong m x 0 := by
  obtain ⟨k,rfl⟩ := h; exact ⟨0,k,(Nat.zero_add _).symm⟩
theorem Cong.dvd (h : Cong m a b) (d : p ∣ m) (k : p ∣ a) : p ∣ b := by
  obtain ⟨s,t,H⟩ := h; apply dvdSub (c := m*t) _ (dvdMul d t); rw [←H]; exact dvdAdd k (dvdMul d s)
theorem Cong.rp (h : Cong m a b) (k : RelPrime m a) : RelPrime m b :=
  fun p hp hd hb => k p hp hd (h.sym.dvd hd hb)
theorem Cong.cancel (hc : 0 < c) (h : Cong (c*m) (c*a) (c*b)) : Cong m a b := by
  obtain ⟨s,t,H⟩ := h; exact ⟨s,t,mcancel hc (by nb [H])⟩
theorem Cong.scale (h : Cong m a b) (d : Nat) : Cong (d*m) (d*a) (d*b) := by
  obtain ⟨s,t,H⟩ := h; exact ⟨s,t,by nb [mulE d H]⟩

theorem Cong.gap (h : Cong m (a+x) a) : m ∣ x := by
  rw [Nat.add_comm a x] at h
  have g : Cong m (x+a) (0+a) := by rw [Nat.zero_add]; exact h
  exact g.addCancel.sym.dvd (dvdRefl _) ⟨0,rfl⟩

theorem Cong.noGap (h : Cong m a b) (hl : a < b) (hb : b < m) : False := by
  obtain ⟨k,rfl⟩ := diff (Nat.le_of_lt hl)
  exact dvdNotSmall (x := k) (p := m) (by nb [hl]) (by nb [hb]) h.sym.gap

theorem Cong.unique (h : Cong m a b) (ha : a < m) (hb : b < m) : a = b :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun l => h.sym.noGap l ha))
    (Nat.le_of_not_lt (fun l => h.noGap l hb))

theorem reduce (hm : 0 < m) (x : Nat) : ∃ y, y < m ∧ Cong m x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.lt_or_ge x m with h | h
    · exact ⟨x,h,.refl _ _⟩
    obtain ⟨k,hk⟩ := diff h
    obtain ⟨y,hy,H⟩ := ih k (by nb [hm,hk.symm])
    exact ⟨y,hy,Cong.tr (b:=k) ⟨0,1,by nb [hk]⟩ H⟩

theorem congEM (hm : 0 < m) (x y : Nat) : Cong m x y ∨ ¬Cong m x y := by
  obtain ⟨u,hu,U⟩ := reduce hm x; obtain ⟨v,hv,V⟩ := reduce hm y
  rcases discr u v with h | h
  · rw [h] at U; exact .inl (U.tr V.sym)
  · exact .inr fun H => h ((U.sym.tr (H.tr V)).unique hu hv)

theorem inverse (hm : 0 < m) (h : RelPrime m a) : ∃ x, Cong m (x*a) 1 := by
  obtain ⟨s,t,u,v,H⟩ := bezout hm h
  obtain ⟨x,hx⟩ := diff (lefac t hm)
  exact ⟨v+x,u,s+a*t,by nb [H.symm,(mulE a hx).symm]⟩

theorem Cong.unitCancel (hm : 0 < m) (k : RelPrime m c) (h : Cong m (c*a) (c*b)) : Cong m a b := by
  obtain ⟨x,H⟩ := inverse hm k
  have l (y : Nat) : Cong m (x*(c*y)) y := by
    rw [←assoc]; exact (H.mul (.refl _ y)).tr (.ofEq m (Nat.one_mul _))
  exact (l a).sym.tr ((h.times x).tr (l b))

theorem Cong.merge (ha : 0 < a) (rp : RelPrime a b) (h : Cong a x y) (k : Cong b x y) : Cong (b*a) x y := by
  rcases Nat.le_total x y with le | le
  · obtain ⟨s,rfl⟩ := diff le
    obtain ⟨t,ht⟩ := mulDvd ha rp h.sym.gap k.sym.gap
    rw [ht]; exact (Cong.shift _ _ _).sym
  · obtain ⟨s,rfl⟩ := diff le
    obtain ⟨t,ht⟩ := mulDvd ha rp h.gap k.gap
    rw [ht]; exact Cong.shift _ _ _

theorem crtSigns (ha : 0 < a) (hb : 0 < b) (h : RelPrime a b) :
    ∃ x, Cong a x 1 ∧ b ∣ x+1 := by
  obtain ⟨v,H⟩ := inverse ha h
  obtain ⟨t,ht⟩ := pred (Nat.mul_pos ha hb)
  refine ⟨2*(v*b)+t,?_,2*v+a,by nb [ht.symm]⟩
  have K := (H.times 2).add (Cong.refl a t)
  exact K.tr ⟨0,b,by nb [ht.symm]⟩

theorem squareMinus (h : b ∣ x+1) : Cong b (x*x) 1 := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,t*x,by nb [ht.symm,mulE x ht]⟩

theorem signsApart (ha : 2 < a) (h : Cong a x 1) (k : a ∣ x+1) : False :=
  dvdNotSmall (by decide) ha ((h.add (Cong.refl a 1)).dvd (dvdRefl _) k)

theorem powerAdd (a x y : Nat) : a^(x+y) = a^x*a^y := by
  induction y with
  | zero => exact (Nat.mul_one _).symm
  | succ y ih => rw [←Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ,assoc]

theorem powerPos (h : 0 < a) (x : Nat) : 0 < a^x := by
  induction x with
  | zero => exact Nat.succ_pos _
  | succ x ih => exact Nat.mul_pos ih h

end Arithmetic
