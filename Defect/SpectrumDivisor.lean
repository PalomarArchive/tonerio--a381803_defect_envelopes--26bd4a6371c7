module

public import Defect.SpectrumCodes

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Spectrum
open Grid
variable {n m p q k x y j i a b d : Nat}

/-- A power orbit starting from a unit x. -/
def Shift (p m x y : Nat) := Arithmetic.U m y ∧ ∃ i, Arithmetic.Cong m (x*p^i) y

theorem short_shift (o : Arithmetic.Order p m k) (s : Shift p m x y) :
    ∃ i, i<k ∧ Arithmetic.Cong m (x*p^i) y := by
  obtain ⟨e,c⟩ := s.2
  obtain ⟨t,l,h⟩ := o.reduce e
  exact ⟨t,l,(h.times x).tr c⟩

theorem shift_size (hm : 0<m) (hp : Arithmetic.RelPrime m p) (hx : Arithmetic.U m x) (o : Arithmetic.Order p m k) :
    Arithmetic.Size (Shift p m x) k := by
  constructor
  · apply (Arithmetic.Many.less k).map (fun i y => Arithmetic.Cong m (x*p^i) y)
    · intro i _
      obtain ⟨y,lt,h⟩ := Arithmetic.reduce hm (x*p^i)
      exact ⟨y,⟨⟨lt,h.rp (Arithmetic.rpMul hx.2 (Arithmetic.rpPow hp i))⟩,i,h⟩,h⟩
    · intro i j y il jl e f
      exact Arithmetic.distinctPowers hm hp o.2.2 il jl (Arithmetic.Cong.unitCancel hm hx.2 (e.tr f.sym))
  · intro l s
    have g : Arithmetic.Many (fun i => i<k) l := by
      apply s.map (fun y i => Arithmetic.Cong m (x*p^i) y) (fun _ h => short_shift o h)
      exact fun _ _ _ u v g f => (g.sym.tr f).unique u.1.1 v.1.1
    exact g.bound (fun _ h => h)

theorem shift_dec (hm : 0<m) (o : Arithmetic.Order p m k) (hy : Arithmetic.U m y) (x : Nat) :
    Shift p m x y ∨ ¬Shift p m x y := by
  rcases Arithmetic.findSmall _ (fun i => Arithmetic.congEM hm (x*p^i) y) k with ⟨i,_,h,_⟩ | no
  · exact .inl ⟨hy,i,h⟩
  · right
    intro s
    obtain ⟨i,l,h⟩ := short_shift o s
    exact no i l h

theorem shift_chain (a : Shift p m x y) (b : Shift p m y j) : Shift p m x j := by
  obtain ⟨r,h⟩ := a.2
  obtain ⟨s,g⟩ := b.2
  refine ⟨b.1,r+s,?_⟩
  rw [pow_add,←ma]
  exact (h.mul (Arithmetic.Cong.refl _ _)).tr g

theorem shift_back (o : Arithmetic.Order p m k) (hx : Arithmetic.U m x) (s : Shift p m x y) : Shift p m y x := by
  obtain ⟨i,lt,v⟩ := short_shift o s
  obtain ⟨j,e⟩ := Arithmetic.diff (Nat.le_of_lt lt)
  refine ⟨hx,j,?_⟩
  have z := v.sym.mul (Arithmetic.Cong.refl m (p^j))
  rw [ma,←pow_add,←e] at z
  exact (z.tr (o.2.1.times x)).tr (.ofEq _ (Nat.mul_one _))

/-- Remove complete cycles. The residual invariant subset is smaller by exactly k. -/
theorem cycle_tiles (hm : 0<m) (hp : Arithmetic.RelPrime m p) (o : Arithmetic.Order p m k)
    {P : Nat → Prop} (sz : Arithmetic.Size P n) (inside : ∀ x, P x → Arithmetic.U m x)
    (stable : ∀ x y, P x → Shift p m x y → P y) : k∣n := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    cases Nat.eq_zero_or_pos n with
    | inl e => rw [e]; exact dzero _
    | inr pos =>
      have one := sz.1.shrink (n:=1) pos
      obtain ⟨x,hx,_⟩ := (pack_in one (Q:=P) (fun _ h => h)).pop (l:=0) rfl
      have u := inside x hx
      obtain ⟨l,s,e⟩ := Arithmetic.subSize sz (shift_size hm hp u o) (fun y g => stable x y hx g)
        (fun y h => shift_dec hm o (inside y h) x)
      have lt : l<n := by rw [←e]; exact Nat.lt_add_of_pos_right o.1
      have dl := ih l lt s (fun y h => inside y h.1) (by
        intro i j h g
        exact ⟨stable i j h.1 g,fun z => h.2 (shift_chain z (shift_back o (inside _ h.1) g))⟩)
      rw [←e]; exact dAdd dl (drefl k)

theorem order_divides (hp : Prime p) (hq : Prime q) (ne : p≠q) (e : q=b+1) (o : Arithmetic.Order p q k) :
    k∣b := cycle_tiles hq.pos (Arithmetic.rpDistinct hq.arith hp.arith ne.symm) o
      (Arithmetic.primeSize hq.arith e) (fun _ h => h) (fun _ _ _ h => h.1)

/-- The dual ticket: choose k|d+1, then a prime p dividing (d+1)/k+1.
    This is an integer equality, not a field cancellation or floating approximation. -/
def DivisorRay (n d : Nat) := ∃ p q k t j, Ray n p q ∧ Arithmetic.Order p q k ∧
    d+1=k*t ∧ t+1=p*j ∧ q=k*j+1

theorem ray_to_divisor (g : Ray n p q) : DivisorRay n (defect n) := by
  obtain ⟨b,e⟩ := Arithmetic.pred g.2.1.pos
  obtain ⟨k,o⟩ := Arithmetic.orderExists g.2.1.pos (Arithmetic.rpDistinct g.2.1.arith g.1.arith g.2.2.1.symm)
  have price := ray_formula g e o
  obtain ⟨j,rfl⟩ := order_divides g.1 g.2.1 g.2.2.1 e o
  have a : k∣defect n+1+k := ⟨p*j,price.trans (mlc _ _ _)⟩
  rw [Nat.add_comm _ k] at a
  obtain ⟨t,v⟩ := dDrop o.1 (drefl _) a
  refine ⟨p,q,k,t,j,g,o,v,?_,e⟩
  rw [v,←Nat.mul_succ,mlc p k] at price
  exact mCancel o.1 price

theorem divisor_sound (g : DivisorRay n d) : Repeated n ∧ defect n=d := by
  obtain ⟨p,q,k,t,j,h,o,bill,v,e⟩ := g
  have a := ray_formula h e o
  have b : d+1+k=p*(k*j) := by rw [bill,←Nat.mul_add_one,v,mlc]
  have dom : Repeated n := by
    rw [h.2.2.2.1]
    exact ⟨Nat.mul_pos h.2.1.pos (Nat.mul_pos h.1.pos h.1.pos),p,h.1,Nat.dvd_mul_left _ _⟩
  exact ⟨dom,Nat.succ.inj (Grid.cancel (a.trans b.symm))⟩

theorem divisor_iff (far : 4*((d+2)*(d+2)*(d+2))≤n*n) :
    (Repeated n ∧ defect n=d) ↔ (Prime (d+2) ∧ n=sq (d+2)) ∨ AtTower n d ∨ DivisorRay n d := by
  constructor
  · rintro ⟨h,rfl⟩
    rcases (tail_iff far).mp ⟨h,rfl⟩ with s | t | ⟨b,hb,_,r⟩
    · exact .inl s
    · exact .inr (.inl t)
    · exact .inr (.inr (ray_to_divisor r.1))
  · rintro (s|t|r)
    · exact code_sound (.inl s)
    · exact code_sound (.inr (.inl t))
    · exact divisor_sound r

end Spectrum
