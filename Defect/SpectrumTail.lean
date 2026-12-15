module

public import Defect.SpectrumRays

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Spectrum
open Grid
variable {n p q k b x d : Nat}

/-- p is the least natural with x ≤ p b. The lower endpoint is open. -/
def Ceiling (x b p : Nat) : Prop := x≤p*b ∧ p*b<x+b

theorem ceiling_unique {s : Nat} (u : Ceiling x b p) (v : Ceiling x b s) : p=s := by
  have one : ∀ {i j : Nat}, Ceiling x b i → Ceiling x b j → i≤j := by
    intro i j f g
    apply Nat.le_of_not_lt
    intro t
    have z := Nat.mul_le_mul_right b t
    rw [Nat.succ_mul] at z
    exact Nat.not_le_of_lt f.2 (Nat.le_trans (Nat.add_le_add_right g.1 b) z)
  exact Nat.le_antisymm (one u v) (one v u)

theorem order_width (hp : Prime p) (hq : Prime q) (ne : p≠q) (eq : q=b+1)
    (o : Arithmetic.Order p q k) : k≤b := by
  have a := Arithmetic.orbitSize hq.pos (Arithmetic.rpDistinct hq.arith hp.arith ne.symm) o.2.2
  have c : Arithmetic.Many (fun i => i<q) (k+1) := by
    refine .cons (x:=0) hq.pos ?_
    refine a.mono ?_
    intro i h
    exact ⟨h.1.1,fun e => h.1.2 q hq.arith (drefl q) (e.symm ▸ dzero q)⟩
  have g := c.bound (fun _ h => h)
  rw [eq] at g
  exact Nat.le_of_succ_le_succ g

theorem ray_ceiling (h : Ray n p q) (eq : q=b+1) (o : Arithmetic.Order p q k) :
    Ceiling (defect n+2) b p := by
  have e := ray_formula h eq o
  have w := order_width h.1 h.2.1 h.2.2.1 eq o
  exact ⟨by nb [e,o.1],by nb [e.symm,w]⟩

theorem ray_bounds (h : Ray n p q) (eq : q=b+1) :
    q*sq (defect n+2) ≤ n*sq b ∧ p*(n*sq b) ≤ (p+6)*(q*sq (defect n+2)) := by
  have pos := h.1.pos
  have e := h.2.2.2.1
  subst n
  obtain ⟨k,o⟩ := Arithmetic.orderExists h.2.1.pos (Arithmetic.rpDistinct h.2.1.arith h.1.arith h.2.2.1.symm)
  obtain ⟨lo,hi⟩ := ray_ceiling h eq o
  have w := ray_price h
  have le : p*b≤2*(defect (q*sq p)+2) := by
    have u := Nat.mul_le_mul_left p (Nat.le_of_lt (show b<q from eq ▸ Nat.lt_succ_self b))
    exact Nat.le_trans u w
  have z : p*(p*b) ≤ (p+2)*(defect (q*sq p)+2) := by nb [mulL p (Nat.le_of_lt hi),le]
  have t : (p+2)*(p+2)≤p*(p+6) := by nb [mulL 2 h.1.1]
  unfold sq at *
  constructor
  · nb [mulL q (Arithmetic.sqMono lo)]
  · apply mLe pos
    nb [mulL q (Arithmetic.sqMono z), mulL (q*(defect (q*(p*p))+2)*(defect (q*(p*p))+2)) t]

/-- The order test need only be applied to q²<4x in the strict outer region. -/
theorem tail_arithmetic (x0 : 0<x) (cost : n*q ≤ 4*(x*x))
    (far : 4*((x+1)*(x+1)*(x+1))<n*n) : q*q<4*x := by
  have lt : 4*(x*x*x)<n*n := Nat.lt_of_le_of_lt (mulL 4 (Arithmetic.cbMono (Nat.le_succ x))) far
  apply Nat.lt_of_not_ge
  intro high
  have u := Arithmetic.sqMono cost
  have v := Nat.mul_lt_mul_of_pos_right lt (Nat.mul_pos (by decide : 0<4) x0)
  have w := Nat.mul_le_mul_left (n*n) high
  have fail : 1≤0 := by nb [v,w,u]
  exact Nat.not_succ_le_zero _ fail

def Outer (n d : Nat) : Prop := 4*((d+3)*(d+3)*(d+3)) < n*n

def RayCode (n d p q b k : Nat) : Prop :=
  Ray n p q ∧ q=b+1 ∧ q*q<4*(d+2) ∧ Ceiling (d+2) b p ∧ Arithmetic.Order p q k ∧ d+1+k=p*b

theorem inverse_iff (far : Outer n d) :
    (Repeated n ∧ defect n=d) ↔
    (Prime (d+2) ∧ n=sq (d+2)) ∨ ∃ p q b k, RayCode n d p q b k := by
  constructor
  · rintro ⟨h,rfl⟩
    rcases Arithmetic.select (domain_out h) with ⟨p,hp,e⟩ | r | s
    · left
      subst n
      have c : defect (p*p)+2=p := prime_square (home hp)
      rw [c]
      exact ⟨home hp,rfl⟩
    · right
      obtain ⟨p,q,g⟩ := ray_in r
      obtain ⟨b,eq⟩ := Arithmetic.pred g.2.1.pos
      obtain ⟨k,o⟩ := Arithmetic.orderExists g.2.1.pos (Arithmetic.rpDistinct g.2.1.arith g.1.arith g.2.2.1.symm)
      have cost : n*q≤4*((defect n+2)*(defect n+2)) := by
        have a := Arithmetic.sqMono (ray_price g)
        have e := g.2.2.2.1
        unfold sq at e
        nb [a,mulE q e]
      exact ⟨p,q,b,k,g,eq,tail_arithmetic (Nat.zero_lt_succ _) cost far,ray_ceiling g eq o,o,ray_formula g eq o⟩
    · exact False.elim (Nat.not_le_of_lt far (Arithmetic.residualCubic s (counts_exact _)))
  · rintro (⟨hp,e⟩ | ⟨p,q,b,k,g,eq,_,_,o,bill⟩)
    · subst n
      have c := prime_square hp
      exact ⟨⟨Nat.mul_pos hp.pos hp.pos,_,hp,drefl _⟩,Nat.succ.inj (Nat.succ.inj c)⟩
    · have value := ray_formula g eq o
      have domain : Repeated n := by
        rw [g.2.2.2.1]
        exact ⟨Nat.mul_pos g.2.1.pos (Nat.mul_pos g.1.pos g.1.pos),p,g.1,Nat.dvd_mul_left _ _⟩
      exact ⟨domain,Nat.succ.inj (Grid.cancel (value.trans bill.symm))⟩

end Spectrum
