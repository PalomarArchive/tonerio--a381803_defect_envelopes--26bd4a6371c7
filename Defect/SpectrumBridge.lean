module

public import Defect.SpectrumDecision
public import Defect.Global

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Spectrum
open Grid
variable {m n p q k x a b : Nat} {P Q : Nat → Prop}

/-- Independent cardinality constructions are connected pointwise, not by predicate equality. -/
theorem Prime.arith (h : Prime p) : Arithmetic.Prime p :=
  ⟨h.1,fun {_} gt d => (h.2 _ d).resolve_left (Nat.ne_of_lt gt).symm⟩

theorem home (h : Arithmetic.Prime p) : Prime p := by
  refine ⟨h.big,?_⟩
  intro x d
  have xp : 0<x := by
    obtain ⟨u,e⟩ := d
    rw [Nat.mul_comm] at e
    exact rpos (e ▸ h.pos : 0<u*x)
  cases Nat.lt_or_eq_of_le xp with
  | inl g => exact .inr (h.indiv g d)
  | inr e => exact .inl e.symm

theorem pack_out (s : Pack P k) (f : ∀ x, P x → Q x) : Arithmetic.Many Q k := by
  induction s generalizing Q with
  | nil => exact .nil _
  | add h _ ih => exact .cons (f _ h) (ih fun x v => ⟨f x v.1,v.2⟩)

theorem pack_in (s : Arithmetic.Many P k) (f : ∀ x, P x → Q x) : Pack Q k := by
  induction s generalizing Q with
  | nil => exact .nil
  | cons h _ ih => exact .add (f _ h) (ih fun x v => ⟨f x v.1,v.2⟩)

theorem unit_transfer : UnitAt m x ↔ Arithmetic.RelPrime m x :=
  ⟨fun h r hr => h r (home hr),fun h r hr => h r hr.arith⟩

theorem reach_transfer : Hit n x ↔ Arithmetic.Reach n x := by
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u,⟨v.1,fun p hp => v.2 p (home hp)⟩,h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨u,⟨v.1,fun p hp => v.2 p hp.arith⟩,h⟩

theorem missing_transfer : Missing n x ↔ Arithmetic.Missing n x :=
  ⟨fun h => ⟨h.1,fun u => h.2.1 (unit_transfer.mpr u),fun r => h.2.2 (reach_transfer.mpr r)⟩,
   fun h => ⟨h.1,fun u => h.2.1 (unit_transfer.mp u),fun r => h.2.2 (reach_transfer.mp r)⟩⟩

theorem counts_exact (n : Nat) : Arithmetic.Defect n (defect n) :=
  ⟨pack_out (enough n) (fun _ => missing_transfer.mp),
   fun {_} s => lower (pack_in s (fun _ => missing_transfer.mpr))⟩

theorem domain_out (h : Repeated n) : Arithmetic.Ns n := by
  obtain ⟨pos,p,hp,d⟩ := h
  exact ⟨pos,p,hp.arith,d⟩

theorem generate_transfer : Generates q m ↔ Arithmetic.Generates q m :=
  ⟨fun h u hu => h u ⟨hu.1,unit_transfer.mpr hu.2⟩,fun h u hu => h u ⟨hu.1,unit_transfer.mp hu.2⟩⟩

theorem full_iff (hp : Prime p) (hq : Prime q) (ne : p≠q) :
    Generates q (sq p) ↔ Arithmetic.Full2 p q := by
  have pos := Nat.mul_pos hp.pos hp.pos
  have u := (Arithmetic.rpMul (Arithmetic.rpDistinct hq.arith hp.arith ne.symm) (Arithmetic.rpDistinct hq.arith hp.arith ne.symm)).sym
  constructor
  · intro g
    obtain ⟨i,hi⟩ := Arithmetic.pred hp.pos
    exact ⟨i,hi,Arithmetic.ordFull pos u (Arithmetic.squareSize hp.arith hi) (generate_transfer.mp g)⟩
  · rintro ⟨i,hi,o⟩
    exact generate_transfer.mpr (Arithmetic.genFull pos u (Arithmetic.squareSize hp.arith hi) o)

def Ray (n p q : Nat) : Prop := Prime p ∧ Prime q ∧ p≠q ∧ n=q*sq p ∧ Generates q (sq p)
def Other (n : Nat) := Repeated n ∧ ¬IsSquare n ∧ ¬∃ p q, Ray n p q

theorem ray_out (h : Ray n p q) : Arithmetic.Exceptional n :=
  ⟨p,q,h.1.arith,h.2.1.arith,h.2.2.1,h.2.2.2.1,(full_iff h.1 h.2.1 h.2.2.1).mp h.2.2.2.2⟩

theorem ray_in (h : Arithmetic.Exceptional n) : ∃ p q, Ray n p q := by
  obtain ⟨p,q,hp,hq,g,e,f⟩ := h
  exact ⟨p,q,home hp,home hq,g,e,(full_iff (home hp) (home hq) g).mpr f⟩

theorem other_out (h : Other n) : Arithmetic.Residual n := by
  refine ⟨domain_out h.1,?_,fun e => h.2.2 (ray_in e)⟩
  rintro ⟨p,hp,v⟩
  exact h.2.1 ⟨p,home hp,v⟩

theorem cubic (h : Other n) : n*n≤4*((defect n+3)*(defect n+3)*(defect n+3)) :=
  Arithmetic.residualCubic (other_out h) (counts_exact n)

/-- The unshifted denominator has a sharp rational constant instead. -/
theorem normalized_cubic (h : Other n) : 128*(n*n)≤729*((defect n+2)*(defect n+2)*(defect n+2)) := by
  rcases Arithmetic.residualSplit (other_out h) (counts_exact n).2 with u | ⟨p,hp,l,rfl,_⟩
  · unfold Arithmetic.Strict at u
    nb [mulL 128 (Nat.le_of_lt u)]
  · have base := Arithmetic.towerLower hp l (counts_exact _).2
    have a : 8*(p*p)≤9*(defect (2*(p*(p*p)))+2) := by nb [Arithmetic.sqMono (show 3≤p from l),mulL 9 base]
    nb [Arithmetic.cbMono a]

theorem narrow (h : Repeated n) (hn : 12<n) (sl : Slim n) : 27*n ≤ 25*sq (defect n+2) := by
  rcases Arithmetic.gap (domain_out h) hn (counts_exact n).2 with ⟨p,hp,e⟩ | ⟨p,hp,l,e,f⟩ | z
  · have s : IsSquare n := ⟨p,home hp,e⟩
    exact False.elim (Nat.ne_of_lt sl s.edge)
  · have g : DoubleRay n := ⟨p,home hp,l,e,(full_iff (home hp) primeTwo (Nat.ne_of_lt l).symm).mpr f⟩
    exact False.elim (Nat.lt_asymm sl g.above)
  · exact z

theorem ray_price (h : Ray n p q) : p*q ≤ 2*(defect n+2) := by
  obtain ⟨hp,hq,_,rfl,_⟩ := h
  obtain ⟨u,e⟩ := Arithmetic.pred hp.pos
  obtain ⟨v,g⟩ := Arithmetic.pred hq.pos
  have w := Arithmetic.pairLower hp.arith hq.arith (counts_exact _).2 e g
  have z : u+v ≤ u*v+1 := by
    obtain ⟨s,i⟩ := Arithmetic.diff (show 1≤u by nb [hp.1,e])
    obtain ⟨t,j⟩ := Arithmetic.diff (show 1≤v by nb [hq.1,g])
    rw [i,j]; nb []
  unfold sq
  rw [e,g] at w ⊢
  nb [z,mulL 2 w]

theorem cubic_cut {A B : Nat} (pos : 0<n) (c : A*(n*n)≤B*(x*x*x))
    (tail : a*(x*x)≤b*n) : A*A*(a*a*a)*n ≤ B*B*(b*b*b) := by
  apply mLe (Nat.mul_pos (Nat.mul_pos pos pos) pos)
  nb [mulL (a*a*a) (Arithmetic.sqMono c),mulL (B*B) (Arithmetic.cbMono tail)]

/-- Outside the finite exceptional block a positive normalized threshold forces a prime ray.
    Constants use exact integers, so a/b can be any positive rational. -/
theorem inverse_cutoff (h : Repeated n) (tail : a*sq (defect n+2) ≤ b*n)
    (far : 531441*(b*b*b) < 16384*(a*a*a)*n) :
    IsSquare n ∨ ∃ p q, Ray n p q ∧ a*q≤4*b := by
  rcases Arithmetic.select (domain_out h) with ⟨p,hp,e⟩ | f | r
  · exact .inl ⟨p,home hp,e⟩
  · obtain ⟨p,q,g⟩ := ray_in f
    refine .inr ⟨p,q,g,?_⟩
    have eq := g.2.2.2.1
    subst n
    have t := Arithmetic.sqMono (ray_price g)
    have pos := Nat.mul_pos (Nat.mul_pos g.1.pos g.1.pos) g.2.1.pos
    apply mLe pos
    unfold sq at tail t
    nb [mulL a t,mulL 4 tail]
  · have o : Other n := by
      refine ⟨h,?_,?_⟩
      · rintro ⟨p,hp,g⟩; exact r.2.1 ⟨p,hp.arith,g⟩
      · rintro ⟨p,q,g⟩; exact r.2.2 (ray_out g)
    exact False.elim (Nat.not_le_of_lt far (cubic_cut h.1 (normalized_cubic o) tail))

end Spectrum
