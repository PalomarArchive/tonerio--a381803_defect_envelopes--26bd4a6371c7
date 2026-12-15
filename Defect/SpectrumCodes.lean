module

public import Defect.SpectrumTail
public import Defect.Witnesses

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Spectrum
open Grid
variable {n p q k b x d t : Nat}

/-- For a fixed defect and cofactor q=b+1 there is at most one possible prime p
    and at most one reverse order k.  Store them together, with their bill. -/
structure Ticket (t b : Nat) where
  base : Nat
  back : Nat
  positive : 0<back
  bound : back≤b
  bill : t+back=base*b

def nextTicket (hb : 0<b) (s : Ticket t b) : Ticket (t+1) b := by
  obtain ⟨p,k,pos,hi,e⟩ := s
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ i =>
    cases i with
    | zero => exact ⟨p+1,b,hb,Nat.le_refl _,by rw [e,Nat.succ_mul]⟩
    | succ i => exact ⟨p,i+1,Nat.zero_lt_succ _,Nat.le_of_succ_le hi,by rw [Nat.succ_add];exact e⟩

def ticket (t : Nat) (hb : 0<b) : Ticket t b :=
  Nat.rec (motive:=fun v => Ticket v b) ⟨1,b,hb,Nat.le_refl _,by rw [Nat.one_mul,Nat.zero_add]⟩
    (fun _ s => nextTicket hb s) t

theorem Ticket.ceiling (s : Ticket t b) : Ceiling (t+1) b s.base :=
  ⟨by nb [s.bill,s.positive],by nb [s.bill.symm,s.bound]⟩

theorem Ticket.unique (s : Ticket t b) (e : t+k=p*b) (l : 0<k) (u : k≤b) :
    s.base=p ∧ s.back=k := by
  have g := ceiling_unique s.ceiling (Ticket.ceiling ⟨p,k,l,u,e⟩)
  exact ⟨g,aCancel (s.bill.trans ((congrArg (·*b) g).trans e.symm))⟩

def TicketRay (n d b : Nat) (hb : 0<b) : Prop :=
  let s := ticket (d+1) hb
  Ray n s.base (b+1) ∧ Arithmetic.Order s.base (b+1) s.back

def AtTower (n d : Nat) := Arithmetic.Tower n ∧ ∃ p, p*p=d+3 ∧ n=2*(p*(p*p))

def Code (n d : Nat) : Prop :=
  (Prime (d+2) ∧ n=sq (d+2)) ∨ AtTower n d ∨
  ∃ b, ∃ hb : 0<b, (b+1)*(b+1)≤4*(d+2) ∧ TicketRay n d b hb

theorem coefficient_limit (x0 : 0<x) (cost : n*q≤4*(x*x))
    (far : 4*(x*x*x)≤n*n) : q*q≤4*x := by
  apply mLe (Nat.mul_pos (by decide : 0<4) (Nat.mul_pos (Nat.mul_pos x0 x0) x0))
  nb [mulL (q*q) far,Arithmetic.sqMono cost]

theorem ticket_for_ray (g : Ray n p q) (far : 4*((defect n+2)*(defect n+2)*(defect n+2)) ≤ n*n) :
    ∃ b, ∃ hb : 0<b, (b+1)*(b+1)≤4*(defect n+2) ∧ TicketRay n (defect n) b hb := by
  have cost : n*q ≤ 4*((defect n+2)*(defect n+2)) := by
    have e := g.2.2.2.1
    unfold sq at e
    nb [Arithmetic.sqMono (ray_price g),mulE q e]
  obtain ⟨b,rfl⟩ := Arithmetic.pred g.2.1.pos
  have hb := Nat.le_of_lt_succ g.2.1.1
  obtain ⟨k,o⟩ := Arithmetic.orderExists g.2.1.pos (Arithmetic.rpDistinct g.2.1.arith g.1.arith g.2.2.1.symm)
  have pin := (ticket (defect n+1) hb).unique (ray_formula g rfl o) o.1 (order_width g.1 g.2.1 g.2.2.1 rfl o)
  refine ⟨b,hb,coefficient_limit (Nat.zero_lt_succ _) cost far,?_⟩
  unfold TicketRay
  dsimp only
  rw [pin.1,pin.2]
  exact ⟨g,o⟩

theorem tower_exact (h : Arithmetic.Tower n) : ∃ p, p*p=defect n+3 ∧ n=2*(p*(p*p)) := by
  obtain ⟨p,hp,l,rfl,f⟩ := h
  exact ⟨p,(Arithmetic.towerExact hp l f (counts_exact _)).symm,rfl⟩

theorem code_sound (g : Code n d) : Repeated n ∧ defect n=d := by
  rcases g with ⟨hp,rfl⟩ | ⟨tower,p,bill,e⟩ | ⟨b,hb,_,r⟩
  · exact ⟨⟨Nat.mul_pos hp.pos hp.pos,_,hp,drefl _⟩,Nat.succ.inj (Nat.succ.inj (prime_square hp))⟩
  · have dom : Repeated n := by
      obtain ⟨s,hs,l,rfl,_⟩ := tower
      exact ⟨Nat.mul_pos Nat.two_pos (Nat.mul_pos hs.pos (Nat.mul_pos hs.pos hs.pos)),s,home hs,
        dLeft (Nat.dvd_mul_left _ _) _⟩
    obtain ⟨s,bs,es⟩ := tower_exact tower
    have g := mCancel Nat.two_pos (e.symm.trans es)
    have eq : p=s := by
      have strict : ∀ a b : Nat, a<b → a*(a*a)<b*(b*b) := by
        intro a b h
        rw [←ma,←ma]; exact Arithmetic.cbStrict h
      exact Nat.le_antisymm (Nat.le_of_not_lt fun h => Nat.ne_of_lt (strict s p h) g.symm)
        (Nat.le_of_not_lt fun h => Nat.ne_of_lt (strict p s h) g)
    subst p
    exact ⟨dom,Grid.cancel (bs.symm.trans bill)⟩
  · let s := ticket (d+1) hb
    have a : Ray n s.base (b+1) := r.1
    have z := ray_formula a rfl r.2
    have dom : Repeated n := by
      rw [a.2.2.2.1]
      exact ⟨Nat.mul_pos a.2.1.pos (Nat.mul_pos a.1.pos a.1.pos),_,a.1,Nat.dvd_mul_left _ _⟩
    exact ⟨dom,Nat.succ.inj (Grid.cancel (z.trans s.bill.symm))⟩

/-- The complete inverse test in the cubic tail including the non-strict boundary.
    Apart from a single square and a possible double cube, test one ticket per q. -/
theorem tail_iff (far : 4*((d+2)*(d+2)*(d+2))≤n*n) :
    (Repeated n ∧ defect n=d) ↔ Code n d := by
  refine ⟨?_,code_sound⟩
  rintro ⟨h,rfl⟩
  rcases Arithmetic.select (domain_out h) with ⟨p,hp,rfl⟩ | r | s
  · left
    rw [show defect (p*p)+2=p from prime_square (home hp)]
    exact ⟨home hp,rfl⟩
  · obtain ⟨p,q,g⟩ := ray_in r
    exact .inr (.inr (ticket_for_ray g far))
  · have t := (Arithmetic.shiftTwo s (counts_exact _)).mp far
    exact .inr (.inl ⟨t,tower_exact t⟩)

theorem exact54 : Other 54 ∧ defect 54=6 := by
  have w := Arithmetic.sharp54
  refine ⟨⟨⟨by decide,3,primeThree,6,rfl⟩,?_,?_⟩,Arithmetic.defectUnique (counts_exact _) w.2.1⟩
  · rintro ⟨p,hp,e⟩; exact w.1.2.1 ⟨p,hp.arith,e⟩
  · rintro ⟨p,q,g⟩; exact w.1.2.2 (ray_out g)

theorem exact75 : Repeated 75 ∧ defect 75=7 :=
  ⟨⟨by decide,5,five_prime,3,rfl⟩,Arithmetic.defectUnique (counts_exact _) Arithmetic.sharp75.2⟩

theorem sharpness : (128*(54*54)=729*((defect 54+2)*(defect 54+2)*(defect 54+2))) ∧
    (27*75=25*sq (defect 75+2)) ∧ Slim 75 := by
  unfold Slim
  rw [exact54.2,exact75.2]
  exact ⟨rfl,rfl,by decide⟩

end Spectrum
