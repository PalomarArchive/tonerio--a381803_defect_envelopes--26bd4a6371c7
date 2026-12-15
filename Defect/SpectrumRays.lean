module

public import Defect.SpectrumBridge

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Spectrum
open Grid
variable {P Q R : Nat → Prop} {i j k x p q u v a b n : Nat}

/-- Counting by a disjoint cover, preserving the original predicates. -/
theorem partition (s : Arithmetic.Size P i) (t : Arithmetic.Size Q j) (w : Arithmetic.Size R k)
    (f : ∀ y, P y → Q y ∨ R y) (g : ∀ y, Q y → P y) (h : ∀ y, R y → P y)
    (dis : ∀ y, Q y → R y → False) : i=j+k := by
  obtain ⟨l,r,e,c,d⟩ := s.1.split f
  apply Nat.le_antisymm
  · rw [e]; exact Nat.add_le_add (t.2 c) (w.2 d)
  · exact s.2 (w.1.union t.1 h g (fun y hy gy => dis y gy hy))

def Times (p : Nat) (P : Nat → Prop) (x : Nat) : Prop := ∃ y, P y ∧ x=p*y

theorem scaled (pp : 0<p) (s : Arithmetic.Size P k) : Arithmetic.Size (Times p P) k := by
  constructor
  · exact pack_out ((pack_in s.1 (Q:=P) (fun _ h => h)).inject (Q:=Times p P) (p*·)
      (fun y h => ⟨y,h,rfl⟩) (fun _ _ _ _ => mCancel pp)) (fun _ h => h)
  · intro l t
    exact s.2 (t.map (fun x y => x=p*y) (fun _ h => h) (fun _ _ _ _ _ e g => e.trans g.symm))

theorem size_move (s : Arithmetic.Size P k) (g : ∀ x, P x ↔ Q x) : Arithmetic.Size Q k :=
  ⟨s.1.mono (fun x => (g x).mp),fun {_} h => s.2 (h.mono fun x => (g x).mpr)⟩

theorem prefix_exact (k : Nat) : Arithmetic.Size (fun x => x<k) k :=
  ⟨.less k,fun {_} h => h.bound (fun _ h => h)⟩

def Window (p q x : Nat) := x<q*p ∧ ¬q∣x

theorem window_size (hq : Prime q) (eq : q=b+1) (p : Nat) : Arithmetic.Size (Window p q) (p*b) := by
  obtain ⟨k,s⟩ := Arithmetic.finiteSize (P:=Window p q) (n:=q*p) (fun _ h => h.1) (by
    intro y
    cases Nat.lt_or_ge y (q*p) with
    | inr no => exact .inr (fun h => Nat.not_le_of_lt h.1 no)
    | inl lt =>
      cases divTest q y with
      | isTrue d => exact .inr (fun h => h.2 d)
      | isFalse no => exact .inl ⟨lt,no⟩)
  have e : q*p=k+p := by
    apply partition (prefix_exact _) s (scaled hq.pos (prefix_exact p))
    · intro y hy
      cases divTest q y with
      | isTrue d => obtain ⟨z,rfl⟩ := d; exact .inr ⟨z,mLt hy,rfl⟩
      | isFalse no => exact .inl ⟨hy,no⟩
    · exact fun _ h => h.1
    · rintro _ ⟨z,hz,rfl⟩; exact Nat.mul_lt_mul_of_pos_left hz hq.pos
    · rintro _ h ⟨z,_,rfl⟩; exact h.2 ⟨z,rfl⟩
  rw [eq,Nat.succ_mul,Nat.mul_comm b p] at e
  exact (Grid.cancel e).symm ▸ s

theorem all_multiples (hp : Prime p) (hq : Prime q) (gen : Generates q (sq p))
    (u : Nat) (hu : u<sq p) : Hit (q*sq p) (q*u) := by
  cases divTest p u with
  | isFalse no => exact pow_hit hq (gen u ⟨hu,U_square hp no⟩)
  | isTrue d =>
    obtain ⟨y,rfl⟩ := d
    have l := mLt (a:=p) (c:=p) hu
    cases Nat.eq_zero_or_pos y with
    | inl e => subst y; exact hit_zero (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos))
    | inr pos =>
      have nd : ¬p∣y := fun v => Nat.not_le_of_lt l (dLe pos v)
      obtain ⟨z,s,c⟩ := pow_hit hq (gen y ⟨Nat.lt_of_lt_of_le l (le_square hp.pos),U_square hp nd⟩)
      have a := c.mul p
      rw [ma q,Nat.mul_comm y p] at a
      exact ⟨_,s.step hp (dLeft (Nat.dvd_mul_right p p) q),a⟩

def Seen (p q x : Nat) := Window p q x ∧ Hit (q*sq p) (p*x)
def Dark (p q x : Nat) := Window p q x ∧ ¬Hit (q*sq p) (p*x)
def Cycle (p q z : Nat) := Arithmetic.U q z ∧ Arithmetic.Hit p q z

theorem placed (p q : Nat) : p*(q*p)=q*sq p := mlc p q p

theorem dark_size (hp : Prime p) (hq : Prime q) (gen : Generates q (sq p)) :
    Arithmetic.Size (Dark p q) (defect (q*sq p)) := by
  have np := Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos)
  have cut : ∀ r, Missing (q*sq p) r → Times p (Dark p q) r := by
    intro r h
    have no : ¬q∣r := by
      intro v
      obtain ⟨z,rfl⟩ := v
      exact h.2.2 (all_multiples hp hq gen z (mLt h.1))
    obtain ⟨s,hs,d,e⟩ := nonunit_factor np h.2.1
    have right := (hs.split (a:=q) (b:=sq p) d).resolve_left fun g => no (hs.eq hq g ▸ e)
    have sp := only_prime hp right hs
    subst s
    obtain ⟨y,rfl⟩ := e
    have lt := h.1
    rw [←placed] at lt
    exact ⟨y,⟨⟨mLt lt,fun v => no (dLeft v p)⟩,h.2.2⟩,rfl⟩
  constructor
  · have s := (enough _).pull (Q:=Dark p q) (p*·) (fun r h => by
      obtain ⟨y,w,e⟩ := cut r h
      exact ⟨y,w,e.symm⟩)
    exact pack_out s (fun _ h => h)
  · intro l z
    have a := pack_in z (Q:=Dark p q) (fun _ h => h)
    refine lower (a.inject (p*·) ?_ (fun _ _ _ _ => mCancel hp.pos))
    intro i h
    have lt := Nat.mul_lt_mul_of_pos_left h.1.1 hp.pos
    rw [placed] at lt
    exact ⟨lt,fun v => v p hp (dLeft (Nat.dvd_mul_right p p) q) ⟨i,rfl⟩,h.2⟩

theorem seen_cases (hp : Prime p) (hq : Prime q) (ne : p≠q) (y : Nat) :
    Seen p q y ↔ y=1 ∨ Times p (Cycle p q) y := by
  have pn : p∣q*sq p := dLeft (Nat.dvd_mul_right p p) q
  constructor
  · rintro ⟨⟨lt,no⟩,h⟩
    cases divTest p y with
    | isFalse nd =>
      left
      rw [←placed] at h
      exact fixed_fibre hp (Nat.dvd_mul_left p q)
        ⟨lt,unit_product (unit_prime hq no) (unit_prime hp nd)⟩ h
    | isTrue d =>
      right
      obtain ⟨z,rfl⟩ := d
      rw [Nat.mul_comm q p] at lt
      have nz : ¬q∣z := fun v => no (dLeft v p)
      have u := unit_prime hq nz
      refine ⟨z,⟨⟨mLt lt,unit_transfer.mp u⟩,?_⟩,rfl⟩
      obtain ⟨v,s,c⟩ := h
      rw [Nat.mul_comm q,←ma,show p*p=sq p from rfl] at c
      have pp := Nat.mul_pos hp.pos hp.pos
      obtain ⟨r,rfl⟩ := c.sym.dv pp (Nat.dvd_mul_right (sq p) q) (Nat.dvd_mul_right (sq p) z)
      have cr := Cong.cancel pp c
      have sr := s.factor
      have only : ∀ t, Prime t → t∣r → t=p := by
        intro t ht v
        cases ht.split (sr.2 t ht v) with
        | inl f => exact False.elim (u t ht f (cr.dv ht.pos f v))
        | inr f => exact only_prime hp f ht
      obtain ⟨i,rfl⟩ := power_only hp r sr.1 only
      exact ⟨i,cr⟩
  · rintro (e | ⟨z,⟨hu,i,h⟩,rfl⟩)
    · subst y
      have gt := Nat.lt_of_lt_of_le hq.1 (dLe (Nat.mul_pos hq.pos hp.pos) (Nat.dvd_mul_right q p))
      exact ⟨⟨gt,hq.not_one⟩,p,supported_prime hp pn,by rw [Nat.mul_one];exact Cong.refl _ _⟩
    · have lt := Nat.mul_lt_mul_of_pos_left hu.1 hp.pos
      rw [Nat.mul_comm p q] at lt
      have no : ¬q∣p*z := fun d => (hq.split d).elim (fun v => ne (hq.eq hp v).symm)
        (fun v => hu.2 q hq.arith (drefl _) v)
      refine ⟨⟨lt,no⟩,_,((supported_power hp pn i).step hp pn).step hp pn,?_⟩
      have a : Cong q (p^i) z := h
      rw [Nat.mul_comm q, ←ma p p z, ma (p^i), Nat.mul_comm (p^i)]
      exact a.scale (sq p)

theorem seen_size (hp : Prime p) (hq : Prime q) (ne : p≠q) (o : Arithmetic.Order p q k) :
    Arithmetic.Size (Seen p q) (k+1) := by
  have rp := Arithmetic.rpDistinct hq.arith hp.arith ne.symm
  have orbit : Arithmetic.Size (Cycle p q) k := ⟨Arithmetic.orbitSize hq.pos rp o.2.2,fun {_} h => Arithmetic.noOverrun o h⟩
  have t := scaled hp.pos orbit
  have no : ∀ y, Times p (Cycle p q) y → y≠1 := by
    rintro _ ⟨z,_,rfl⟩ e
    exact hp.not_one ⟨z,e.symm⟩
  constructor
  · refine .cons ((seen_cases hp hq ne 1).mpr (.inl rfl)) ?_
    exact t.1.mono fun y h => ⟨(seen_cases hp hq ne y).mpr (.inr h),no y h⟩
  · intro l z
    obtain ⟨i,j,e,a,b⟩ := z.split (Q:=fun y => y=1) (R:=Times p (Cycle p q))
      (fun y => (seen_cases hp hq ne y).mp)
    rw [e,Nat.add_comm i]
    exact Nat.add_le_add (t.2 b) (a.subsingleton (fun _ _ u v => u.trans v.symm))

/-- Exact defect on every primitive prime-square ray. The small return exponent is the full correction. -/
theorem ray_formula (h : Ray n p q) (eq : q=b+1) (o : Arithmetic.Order p q k) :
    defect n+1+k=p*b := by
  obtain ⟨hp,hq,ne,rfl,g⟩ := h
  have ng := Nat.lt_of_lt_of_le hq.1 (dLe (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos))
    (Nat.dvd_mul_right q (sq p)))
  have e := partition (window_size hq eq p) (dark_size hp hq g) (seen_size hp hq ne o)
    (by
      intro y w
      cases hitTable ng (p*y) with
      | isTrue yes => exact .inr ⟨w,yes⟩
      | isFalse no => exact .inl ⟨w,no⟩)
    (fun _ s => s.1) (fun _ s => s.1) (fun _ a c => a.2 c.2)
  rw [e, Nat.add_assoc,Nat.add_comm 1 k]

end Spectrum
