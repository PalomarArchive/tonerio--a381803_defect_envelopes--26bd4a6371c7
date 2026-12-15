module

public import Defect.SpectrumRays
public import Defect.Certificates

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
namespace Spectrum
variable {n p q k d a b r x y : Nat}

/-- Lucas's criterion via a size obstruction. A return of order n−1 forces
    every nonzero residue to be a unit, with no primality oracle. -/
theorem lucas (hn : 1<n) (eq : n=k+1) (o : Arithmetic.Order a n k) : Prime n := by
  have np := Nat.lt_trans Nat.zero_lt_one hn
  have rp : Arithmetic.RelPrime n a := by
    intro q hq d v
    obtain ⟨j,e⟩ := Arithmetic.pred o.1
    have g := o.2.1
    rw [e,Nat.pow_succ] at g
    exact (home hq).not_one (g.dvd d (dLeft v _))
  have s := Arithmetic.orbitSize np rp o.2.2
  have z : ∀ u, Arithmetic.U n u → u≠0 := by
    intro u g e
    obtain ⟨q,hq,d⟩ := primeFactor _ hn
    exact g.2 q hq.arith d (e.symm ▸ dzero q)
  have f : Arithmetic.Many (fun i => i<n ∧ i≠0) k := s.mono fun _ h => ⟨h.1.1,z _ h.1⟩
  refine ⟨hn,?_⟩
  intro u du
  have up : 0<u := by
    obtain ⟨j,e⟩ := du
    rw [Nat.mul_comm] at e
    exact rpos (e ▸ np : 0<j*u)
  cases Nat.lt_or_eq_of_le up with
  | inr e => exact .inl e.symm
  | inl gt =>
    right
    cases Nat.lt_or_eq_of_le (dLe np du) with
    | inr e => exact e
    | inl lt =>
      obtain ⟨q,hq,dq⟩ := primeFactor _ gt
      have no : ¬Arithmetic.U n u := fun h => h.2 q hq.arith (dtrans dq du) dq
      have t : Arithmetic.Many (fun i => i<n) (k+1+1) := by
        refine .cons (x:=0) np (.cons (x:=u) ⟨lt,(Nat.ne_of_lt up).symm⟩ ?_)
        exact s.mono fun i h => ⟨⟨h.1.1,z _ h.1⟩,fun e => no (e ▸ h.1)⟩
      have bad := t.bound (fun _ v => v)
      rw [eq] at bad
      exact False.elim (Nat.not_succ_le_self _ bad)

def Preimage (d n : Nat) := Repeated n ∧ defect n=d ∧ 4*((d+2)*(d+2)*(d+2))≤n*n

theorem ray_pin (hp : Prime p) (hq : Prime q) (ne : p≠q) (ep : p=a+1) (eq : q=b+1)
    (f : Arithmetic.Order q (p*p) (p*a)) (o : Arithmetic.Order p q k)
    (e : n=q*sq p) (bill : d+1+k=p*b) (far : 4*((d+2)*(d+2)*(d+2))≤n*n) : Preimage d n := by
  have r : Ray n p q := ⟨hp,hq,ne,e,(full_iff hp hq ne).mpr ⟨a,ep,f⟩⟩
  have cost := ray_formula r eq o
  refine ⟨?_,Nat.succ.inj (Grid.cancel (cost.trans bill.symm)),far⟩
  rw [e]
  exact ⟨Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos),p,hp,Nat.dvd_mul_left _ _⟩

theorem square_pin (hp : Prime p) (bill : d+2=p) (e : n=sq p)
    (far : 4*((d+2)*(d+2)*(d+2))≤n*n) : Preimage d n := by
  subst n
  exact ⟨⟨Nat.mul_pos hp.pos hp.pos,p,hp,drefl _⟩,
    Nat.succ.inj (Nat.succ.inj ((prime_square hp).trans bill.symm)),far⟩

def Above (d x y : Nat) := Preimage d y ∧ x<y

theorem insert_above (e : x<y) (h : Preimage d y) (s : Pack (Above d y) k) : Pack (Above d x) (k+1) :=
  .add (x:=y) ⟨h,e⟩ (s.mono (fun _ v => ⟨⟨v.1,Nat.lt_trans e v.2⟩,(Nat.ne_of_lt v.2).symm⟩))

end Spectrum
