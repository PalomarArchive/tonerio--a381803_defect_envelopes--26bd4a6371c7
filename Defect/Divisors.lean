module

public import Defect.Balance

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- Elementary arithmetic without quotient primitives. Congruence and the Bézout
   identity use two nonnegative coefficients in place of a signed coefficient. -/
namespace Arithmetic
open Grid
variable {a b c d e f g n m p q r x y z : Nat}

theorem diff (h : a ≤ b) : ∃ c, b = a + c := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih => obtain ⟨c,hc⟩ := ih; exact ⟨c+1,congrArg Nat.succ hc⟩

theorem pred (h : 0 < a) : ∃ b, a = b + 1 := by
  obtain ⟨k,hk⟩ := diff (show 1 ≤ a from h)
  exact ⟨k, hk.trans (Nat.add_comm _ _)⟩

theorem discr (a b : Nat) : a = b ∨ a ≠ b := Decidable.em _

theorem mcancel (hc : 0 < c) (h : c*a = c*b) : a = b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hc)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hc)

theorem facpos (h : 0 < a*b) : 0 < b := by
  cases b with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ b => exact Nat.succ_pos _

theorem lefac (a : Nat) (h : 0 < b) : a ≤ a*b := by
  obtain ⟨k,hk⟩ := pred h
  rw [hk, Nat.mul_succ]
  exact Nat.le_add_left _ _

theorem mulbig (ha : 1 < a) (hb : 0 < b) : b < a*b := by
  have h := Nat.mul_lt_mul_of_pos_right ha hb
  rw [Nat.one_mul] at h
  exact h

theorem findSmall (P : Nat → Prop) (em : ∀ a, P a ∨ ¬P a) (n : Nat) :
    (∃ a, a < n ∧ P a ∧ ∀ b, b < a → ¬P b) ∨ (∀ b, b < n → ¬P b) := by
  induction n with
  | zero => exact .inr fun b h => False.elim (Nat.not_lt_zero b h)
  | succ n ih =>
    rcases ih with ⟨a,ha,h,k⟩ | miss
    · exact .inl ⟨a,Nat.lt_succ_of_le (Nat.le_of_lt ha),h,k⟩
    rcases em n with h | h
    · exact .inl ⟨n,Nat.lt_succ_self _,h,miss⟩
    right; intro b hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with he | hl
    · rw [he]; exact h
    · exact miss b hl

theorem dvdRefl (a : Nat) : a ∣ a := ⟨1,(Nat.mul_one _).symm⟩
theorem dvdL (a b : Nat) : a ∣ a*b := ⟨b,rfl⟩
theorem dvdR (a b : Nat) : b ∣ a*b := ⟨a,Nat.mul_comm _ _⟩
theorem dvdTrans (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := k; exact ⟨x*y,assoc _ _ _⟩
theorem dvdMul (h : a ∣ b) (c : Nat) : a ∣ b*c := dvdTrans h (dvdL _ c)
theorem dvdAdd (ha : a ∣ b) (hb : a ∣ c) : a ∣ b+c := by
  obtain ⟨u,rfl⟩ := ha; obtain ⟨v,rfl⟩ := hb; exact ⟨u+v,(Nat.mul_add _ _ _).symm⟩
theorem dvdLe (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c,rfl⟩ := h; exact lefac a (facpos hb)
theorem dvdNotSmall (hx : 0 < x) (hl : x < p) : ¬p ∣ x := fun h => Nat.not_le_of_gt hl (dvdLe h hx)

theorem dvdSub (ha : a ∣ b+c) (hb : a ∣ c) : a ∣ b := by
  obtain ⟨u,hu⟩ := ha; obtain ⟨v,hv⟩ := hb
  rcases Nat.le_total v u with h | h
  · obtain ⟨k,rfl⟩ := diff h; exact ⟨k,by nb [hu,hv.symm]⟩
  · have e := Nat.mul_le_mul_left a h
    have bz : b = 0 := Nat.eq_zero_of_le_zero (by nb [hu,hv.symm,e])
    exact ⟨0,bz⟩

theorem dvdEM (a b : Nat) : a ∣ b ∨ ¬a ∣ b := by
  rcases discr b 0 with h | h
  · exact .inl ⟨0,h⟩
  rcases findSmall (fun k => b = a*k) (fun k => discr _ _) (b+1) with ⟨k,_,hk,_⟩ | miss
  · exact .inl ⟨k,hk⟩
  right; intro hd; obtain ⟨k,hk⟩ := hd
  exact miss k (Nat.lt_succ_of_le (dvdLe ⟨a,hk.trans (Nat.mul_comm _ _)⟩ (Nat.zero_lt_of_ne_zero h))) hk

structure Prime (p : Nat) : Prop where
  big : 1 < p
  indiv : ∀ {x}, 1 < x → x ∣ p → x = p

theorem Prime.pos (hp : Prime p) : 0 < p := Nat.lt_trans (by decide) hp.big

def Least (r n : Nat) := ∀ p, Prime p → p ∣ n → r ≤ p

theorem leastPrime (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n ∧ Least p n := by
  have test (x : Nat) : (1 < x ∧ x ∣ n) ∨ ¬(1 < x ∧ x ∣ n) := by
    rcases Nat.lt_or_ge 1 x with h | h
    · rcases dvdEM x n with k | k
      · exact .inl ⟨h,k⟩
      · exact .inr (fun t => k t.2)
    · exact .inr (fun t => Nat.not_lt_of_ge h t.1)
  rcases findSmall _ test (n+1) with ⟨p,_,⟨hp,hd⟩,minp⟩ | miss
  · refine ⟨p,⟨hp,?_⟩,hd,fun q hq hqn => Nat.le_of_not_lt fun hl => minp q hl ⟨hq.big,hqn⟩⟩
    intro x hx hxp
    exact Nat.le_antisymm (dvdLe hxp (Nat.lt_trans (by decide) hp))
      (Nat.le_of_not_lt fun hl => minp x hl ⟨hx,dvdTrans hxp hd⟩)
  · exact False.elim (miss n (Nat.lt_succ_self _) ⟨h,dvdRefl n⟩)

theorem primeEM (x : Nat) : Prime x ∨ ¬Prime x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · obtain ⟨p,hp,hd,_⟩ := leastPrime h
    rcases discr p x with he | he
    · rw [←he]; exact .inl hp
    · exact .inr (fun hx => he (hx.indiv hp.big hd))
  · exact .inr (fun hx => Nat.not_lt_of_ge h hx.big)

def RelPrime (a b : Nat) := ∀ p, Prime p → p ∣ a → p ∣ b → False

theorem RelPrime.sym (h : RelPrime a b) : RelPrime b a := fun p hp hpb hpa => h p hp hpa hpb
theorem RelPrime.of_dvd (h : RelPrime a b) (k : c ∣ a) : RelPrime c b :=
  fun p hp hpc hpb => h p hp (dvdTrans hpc k) hpb
theorem rpOne (a : Nat) : RelPrime a 1 := fun _ hp _ hd => dvdNotSmall (by decide) hp.big hd
theorem rpOfPrime (hp : Prime p) (k : ¬p ∣ a) : RelPrime p a := by
  intro q hq hqp hqa; rw [hp.indiv hq.big hqp] at hqa; exact k hqa
theorem rpDistinct (hp : Prime p) (hq : Prime q) (ne : p ≠ q) : RelPrime p q :=
  rpOfPrime hp (fun h => ne (hq.indiv hp.big h))

theorem rpEM (ha : 0 < a) (b : Nat) : RelPrime a b ∨ ¬RelPrime a b := by
  have test (p : Nat) : (Prime p ∧ p ∣ a ∧ p ∣ b) ∨ ¬(Prime p ∧ p ∣ a ∧ p ∣ b) := by
    rcases primeEM p with h | h
    · rcases dvdEM p a with k | k
      · rcases dvdEM p b with l | l
        · exact .inl ⟨h,k,l⟩
        · exact .inr fun t => l t.2.2
      · exact .inr fun t => k t.2.1
    · exact .inr fun t => h t.1
  rcases findSmall _ test (a+1) with ⟨p,_,⟨hp,hpa,hpb⟩,_⟩ | miss
  · exact .inr fun h => h p hp hpa hpb
  · exact .inl fun p hp hpa hpb => miss p (Nat.lt_succ_of_le (dvdLe hpa ha)) ⟨hp,hpa,hpb⟩

def Combination (a b g : Nat) := ∃ s t u v : Nat, g + a*s + b*t = a*u + b*v

theorem gcdCert (a b : Nat) (hab : 0 < a+b) : ∃ g, 0 < g ∧ g ∣ a ∧ g ∣ b ∧ Combination a b g := by
  generalize he : a + b = n at *
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases a with
    | zero =>
      have pos : 0 < b := by nb [he.symm,hab]
      exact ⟨b,pos,⟨0,rfl⟩,dvdRefl b,0,0,0,1,by nb []⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a+1,Nat.succ_pos _,dvdRefl _,⟨0,rfl⟩,0,0,1,0,by nb []⟩
      | succ b =>
        rcases Nat.le_total (a+1) (b+1) with l | l
        · obtain ⟨k,hk⟩ := diff l
          obtain ⟨g,hg,ga,gk,s,t,u,v,H⟩ := ih (a+1+k) (by nb [he,hk.symm]) (a+1) k rfl (by nb [])
          rw [hk]; refine ⟨g,hg,ga,dvdAdd ga gk,s+v,t,u+t,v,?_⟩; nb [H]
        · obtain ⟨k,hk⟩ := diff l
          obtain ⟨g,hg,gb,gk,s,t,u,v,H⟩ := ih (b+1+k) (by nb [he,hk.symm]) (b+1) k rfl (by nb [])
          rw [hk]; refine ⟨g,hg,dvdAdd gb gk,gb,t,s+v,v,u+t,?_⟩; nb [H]

theorem bezout (ha : 0 < a) (h : RelPrime a b) : Combination a b 1 := by
  obtain ⟨g,hg,ga,gb,H⟩ := gcdCert a b (by nb [ha])
  rcases Nat.eq_or_lt_of_le hg with he | hl
  · rw [←he] at H; exact H
  · obtain ⟨p,hp,hd,_⟩ := leastPrime hl
    exact False.elim (h p hp (dvdTrans hd ga) (dvdTrans hd gb))

theorem common (ha : 0 < a) (h : RelPrime a b) (ha' : d ∣ c*a) (hb' : d ∣ c*b) : d ∣ c := by
  obtain ⟨s,t,u,v,H⟩ := bezout ha h
  apply dvdSub (c := c*a*s+c*b*t) _ (dvdAdd (dvdMul ha' s) (dvdMul hb' t))
  rw [show c+(c*a*s+c*b*t)=c*a*u+c*b*v by nb [mulE c H]]
  exact dvdAdd (dvdMul ha' u) (dvdMul hb' v)

theorem Prime.split (hp : Prime p) (hd : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  rcases dvdEM p a with h | h
  · exact .inl h
  · rw [Nat.mul_comm] at hd
    exact .inr (common hp.pos (rpOfPrime hp h) (dvdR _ _) hd)

theorem rpMul (h : RelPrime a b) (k : RelPrime a c) : RelPrime a (b*c) := by
  intro p hp hpa hbc
  rcases hp.split hbc with hb | hc
  · exact h p hp hpa hb
  · exact k p hp hpa hc

theorem rpPow (h : RelPrime a b) (n : Nat) : RelPrime a (b^n) := by
  induction n with
  | zero => exact rpOne a
  | succ n ih => exact rpMul ih h

theorem mulDvd (ha : 0 < a) (h : RelPrime a b) (hax : a ∣ x) (hbx : b ∣ x) : b*a ∣ x := by
  obtain ⟨k,rfl⟩ := hbx
  rw [Nat.mul_comm b k] at hax
  obtain ⟨t,ht⟩ := common ha h (dvdR k a) hax
  exact ⟨t,by rw [ht,assoc]⟩

end Arithmetic
