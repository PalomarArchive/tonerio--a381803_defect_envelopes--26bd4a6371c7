module

public import Defect.SpectrumFinal

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
namespace Spectrum.Records
open Grid
variable {n d p q a b k j t c e f r L i m : Nat} {F : Nat → Prop}

/-- Remaining shapes after the single square and double cube have been accounted for. -/
def Valid (d p k j : Nat) :=
  let q := k*j+1
  Ray (q*sq p) p q ∧ Arithmetic.Order p q k ∧ defect (q*sq p)=d ∧ 4*((d+2)*(d+2)*(d+2)) ≤ (q*sq p)*(q*sq p)
def Case (d : Nat) (F : Nat → Prop) (p k j : Nat) := Valid d p k j → F ((k*j+1)*sq p)

theorem base_floor (h : Valid d p k j) : d+2≤sq p := by
  have price := ray_price h.1
  rw [h.2.2.1] at price
  have m := Nat.mul_le_mul_left p price
  rw [show p*(p*(k*j+1))=(k*j+1)*sq p by unfold sq; rw [←ma,Nat.mul_comm]] at m
  have x : 0<d+2 := Nat.zero_lt_succ _
  apply mLe (Nat.mul_pos (by decide : 0<4) (Nat.mul_pos x x))
  have g := h.2.2.2
  unfold sq at *
  nb [g,Arithmetic.sqMono m]

theorem nonprime (h : 1<a) (g : a<q) (e : q=a*b) : ¬Prime q :=
  fun hp => Nat.ne_of_lt g (hp.arith.indiv h ⟨b,e⟩)

theorem composite_q (h : ¬Prime (k*j+1)) : Case d F p k j := fun v => False.elim (h v.1.2.1)

theorem lower_tail (h : ((k*j+1)*sq p)*((k*j+1)*sq p)<4*((d+2)*(d+2)*(d+2))) : Case d F p k j :=
  fun v => False.elim (Nat.not_le_of_lt h v.2.2.2)

theorem no_return (h : ¬Arithmetic.Cong (k*j+1) (p^k) 1) : Case d F p k j := fun v => False.elim (h v.2.1.2.1)

theorem early (h : 0<i) (g : i<k) (r : Arithmetic.Cong (k*j+1) (p^i) 1) : Case d F p k j :=
  fun v => False.elim (v.2.1.2.2 i h g r)

theorem early_square (h : 0<i) (e : p=a+1) (g : i<p*a)
    (qe : q=k*j+1) (me : m=sq p) (w : Arithmetic.Residue q m i 1) : Case d F p k j := by
  subst q m
  intro v
  obtain ⟨b,s,o⟩ := (full_iff v.1.1 v.1.2.1 v.1.2.2.1).mp v.1.2.2.2.2
  have z : b=a := Nat.succ.inj (s.symm.trans e)
  subst b
  exact False.elim (o.2.2 i h g w)

/-- `r` covers possible prime divisors of t+1. No completeness assumption on a factor list. -/
def Sift (d L : Nat) (F : Nat → Prop) (k t r : Nat) :=
  ∀ p j, Prime p → L≤p → p∣r → t+1=p*j → Case d F p k j

theorem tiny (pos : 0<r) (h : r<L) : Sift d L F k t r := by
  intro p j _ hl dv _
  exact False.elim (Nat.not_le_of_lt h (Nat.le_trans hl (dLe pos dv)))

theorem split_factor (x : Sift d L F k t a) (y : Sift d L F k t b) : Sift d L F k t (a*b) := by
  intro p j hp hl dv z
  exact (hp.split dv).elim (fun v => x p j hp hl v z) (fun v => y p j hp hl v z)

theorem major (h : Prime r) (e : t+1=r*b) (g : Case d F r k b) : Sift d L F k t r := by
  intro p j hp _ dv z
  have s := hp.eq h dv
  subst p
  have a := mCancel h.pos (z.symm.trans e)
  subst j
  exact g

/-- Work backwards through the exact factorization of d+1. -/
def Node (d L : Nat) (F : Nat → Prop) (a b m : Nat) :=
  ∀ u v, m=u*v → ∀ p j, Prime p → L≤p → b*v+1=p*j → Case d F p (a*u) j

theorem leaf (h : Sift d L F a b (b+1)) : Node d L F a b 1 := by
  intro u v e p j hp hl z
  have vp := rpos (e ▸ Nat.zero_lt_one : 0<u*v)
  have up := rpos (show 0<v*u by rw [Nat.mul_comm,←e]; exact Nat.zero_lt_one)
  have u1 := Nat.le_antisymm (dLe Nat.zero_lt_one (show u∣1 from ⟨v,e⟩)) up
  have v1 := Nat.le_antisymm (dLe Nat.zero_lt_one (show v∣1 from ⟨u,e.trans (Nat.mul_comm _ _)⟩)) vp
  rw [u1,Nat.mul_one]
  rw [v1,Nat.mul_one] at z
  exact h p j hp hl ⟨j,z⟩ z

theorem prune (mp : 0<m) (h : b*m+1<L) : Node d L F a b m := by
  intro u v e p j _ hl z
  have step := dLe (Nat.zero_lt_succ (b*v)) (show p∣b*v+1 from ⟨j,z⟩)
  have vm : v≤m := dLe mp ⟨u,e.trans (Nat.mul_comm _ _)⟩
  exact False.elim (Nat.not_le_of_lt h (Nat.le_trans hl (Nat.le_trans step (Nat.succ_le_succ (Nat.mul_le_mul_left b vm)))))

theorem fork (hr : Prime r) (x : Node d L F (a*r) b m) (y : Node d L F a (b*r) m) :
    Node d L F a b (r*m) := by
  intro u v e
  have dv : r∣u*v := ⟨m,e.symm⟩
  cases hr.split dv with
  | inl l =>
    obtain ⟨w,rfl⟩ := l
    rw [ma r] at e
    rw [←ma a]
    exact x w v (mCancel hr.pos e)
  | inr l =>
    obtain ⟨w,rfl⟩ := l
    rw [mlc u r] at e
    rw [←ma b]
    exact y u w (mCancel hr.pos e)

theorem finish (M : Node d (c+1) F 1 1 (d+1)) (r : c*c<d+2)
    (s : Prime (d+2) → F (sq (d+2))) (e : a*a<d+3) (g : d+3<(a+1)*(a+1)) :
    ∀ n, Preimage d n → F n := by
  rintro n ⟨ns,bill,tail⟩
  rcases (divisor_iff tail).mp ⟨ns,bill⟩ with ⟨hp,rfl⟩ | ⟨_,i,w,_⟩ | ⟨p,q,k,t,j,h,o,v,b,c⟩
  · exact s hp
  · cases Nat.lt_or_ge a i with
    | inl lt => exact False.elim (Nat.not_le_of_lt g (Nat.le_trans (Arithmetic.sqMono lt) (Nat.le_of_eq w)))
    | inr le => exact False.elim (Nat.not_le_of_lt e (Nat.le_trans (Nat.le_of_eq w.symm) (Arithmetic.sqMono le)))
  · obtain ⟨hp,hq,ne,rfl,G⟩ := h
    subst q
    have valid : Valid d p k j := ⟨⟨hp,hq,ne,rfl,G⟩,o,bill,tail⟩
    have hl : c+1≤p := Nat.lt_of_not_ge (fun f => Nat.not_le_of_lt r (Nat.le_trans (base_floor valid) (Arithmetic.sqMono f)))
    have u := M k t v
    rw [Nat.one_mul,Nat.one_mul] at u
    exact u p j hp hl b valid

def Image (m : Nat) (f : Nat → Nat) (n : Nat) := ∃ i, i<m ∧ f i=n

theorem covered {f : Nat → Nat} (h : ∀ n, Preimage d n → Image m f n) :
    ∀ k, Pack (Preimage d) k → k≤m := by
  intro k z
  exact (z.pull (Q:=fun i => i<m) f h).bounded (fun _ h => h)
end Spectrum.Records
