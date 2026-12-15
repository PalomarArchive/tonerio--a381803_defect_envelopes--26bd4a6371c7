module

public import Defect.Envelope

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b c d e k m n p q r t u v w : Nat}

/-- A second envelope after removing the primitive 2p³ towers. -/
def Revised (n : Nat) := Residual n ∧ ¬Tower n
def Tight (n d : Nat) := 8*(n*n) < 9*((d+4)*(d+4)*(d+4))
def Third (n : Nat) := ∃ p a, Prime p ∧ 3<p ∧ n=3*(p*(p*p)) ∧ p=a+1 ∧
  Order 3 (p*(p*p)) (p*p*a) ∧ Order p 3 2

theorem tightOf (g : 8*(n*n) ≤ 9*(k*k*k)) (h : k<d+4) : Tight n d :=
  Nat.lt_of_le_of_lt g (Nat.mul_lt_mul_of_pos_left (cbStrict h) (by decide))

theorem tightStep (g : 8*(n*n) < 9*(k*k*k)) (h : k≤d+4) : Tight n d :=
  Nat.lt_of_lt_of_le g (mulL 9 (cbMono h))

theorem tightRepeat (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (S : Slope m (8*(p*p)) 9)
    (D : Budget (p*m) d) : Tight (p*m) d := by
  obtain ⟨k,F,G⟩ := S
  exact tightOf (k:=k) (by nb [G]) (by nb [repeatBound hp hm hd F D])

theorem tightSmall (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k)
    (D : Budget (p*m) d) (G : 8*(p*m*(p*m)) < 9*((k+3)*(k+3)*(k+3))) : Tight (p*m) d :=
  tightStep G (by nb [repeatBound hp hm hd F D])

theorem Slope.raise (s : Slope m a b) (hb : 0<b) (h : ∀ k, Phi m k → ∃ x, Phi (m*p) (x*k) ∧
    c*b*(p*p) ≤ d*a*(x*x*x)) : Slope (m*p) c d := by
  obtain ⟨k,F,H⟩ := s
  obtain ⟨x,G,L⟩ := h k F
  refine ⟨x*k,G,Nat.le_of_mul_le_mul_left (c:=b) ?_ hb⟩
  nb [mulL (m*m) L,mulL (d*x*x*x) H]

theorem Slope.times (s : Slope m a b) (hb : 0<b) (hm : 0<m) (hp : Prime p) (h : p ∣ m)
    (tune : c*b ≤ d*a*p) : Slope (m*p) c d := by
  apply s.raise hb; intro k F; rw [Nat.mul_comm m p]
  exact ⟨p,phiRepeat F hm hp h,by nb [mulL (p*p) tune]⟩

theorem Slope.rate (s : Slope m a b) (hb : 0<b) (hm : 0<m) (hp : Prime p) (h : 5 ≤ p)
    (tune : 2*c*b ≤ d*a*p) : Slope (m*p) c d := by
  apply s.raise hb; intro k F; rw [Nat.mul_comm m p]
  obtain ⟨x,X⟩ := pred hp.pos
  refine ⟨x,phiStep F hm hp X,Nat.le_of_mul_le_mul_left (c:=2) ?_ (by decide)⟩
  nb [mulL (p*p) tune,mulL (d*a) (above5 h X)]

theorem Slope.four (s : Slope m a b) (hb : 0<b) (hm : 0<m) (hp : Prime p) (h : 7 ≤ p)
    (tune : c*b ≤ 4*d*a) : Slope (m*p) c d := by
  apply s.raise hb; intro k F; rw [Nat.mul_comm m p]
  obtain ⟨x,X⟩ := pred hp.pos
  exact ⟨x,phiStep F hm hp X,by nb [mulL (p*p) tune,mulL (d*a) (fourfold h X)]⟩

theorem Least.onDvd (h : Least r m) (hd : t ∣ m) : Least r t := fun q hq l => h q hq (dvdTrans l hd)
theorem Least.clear (h : Least r t) (l : 5 ≤ r) (m : Nat) : Clear m t :=
  fun q hq hd => .inr (Nat.le_trans l (h q hq hd))
theorem Least.with3 (h : Least 3 t) (hd : 3 ∣ m) : Clear m t := by
  intro q hq hqt
  rcases Nat.eq_or_lt_of_le (h q hq hqt) with E | E
  · rw [←E]; exact .inl hd
  · exact .inr (hq.ge5 E)

theorem Least.from3 (h : ¬2 ∣ m) : Least 3 m := by
  intro q hq hd; exact hq.other (by intro e; rw [e] at hd; exact h hd)
theorem Least.from5 (h : Least 3 m) (k : ¬3 ∣ m) : Least 5 m := by
  intro q hq hd; apply hq.ge5
  exact (Nat.eq_or_lt_of_le (h q hq hd)).resolve_left (by intro e; rw [←e] at hd; exact k hd)

theorem primeOrProduct (h : 1 < u) (l : Least r u) :
    Prime u ∨ ∃ p q t, Prime p ∧ Prime q ∧ 0<t ∧ u=p*(q*t) ∧ r≤p ∧ p≤q ∧ Least q t := by
  obtain ⟨p,hp,hd,lo⟩ := leastPrime h
  have P := l p hp hd; obtain ⟨v,rfl⟩ := hd
  rcases Nat.eq_or_lt_of_le (facpos (Nat.lt_trans (by decide) h)) with e | e
  · rw [←e,Nat.mul_one]; exact .inl hp
  obtain ⟨q,hq,qv,L⟩ := leastPrime e
  have Q := lo q hq (dvdTrans qv (dvdR _ _))
  obtain ⟨t,rfl⟩ := qv
  exact .inr ⟨p,q,t,hp,hq,facpos (Nat.lt_trans (by decide) e),rfl,P,Q,L.onDvd (dvdR _ _)⟩

/-- A single AM–GM bound works on either side of q=p, including p=2. -/
theorem tightRibbon (hp : Prime p) (hq : Prime q) (ne : p≠q) (N : ¬Exceptional (q*(p*p)))
    (D : Budget (q*(p*p)) d) : Tight (q*(p*p)) d := by
  obtain ⟨a,A⟩ := pred hp.pos; obtain ⟨b,B⟩ := pred hq.pos
  have rp := rpDistinct hp hq ne
  have pos := Nat.mul_pos hp.pos hp.pos
  have ng : ¬Generates q (p*p) := fun G => N ⟨p,q,hp,hq,ne,rfl,a,A,
    ordFull pos (rpMul rp.sym rp.sym).sym (squareSize hp A) G⟩
  obtain ⟨i,I,H⟩ := primeCost hp (Nat.lt_of_lt_of_le hp.big (lefac _ hq.pos)) (dvdL _ _)
    (phiStep (phiPrime hq B) hq.pos hp A)
  obtain ⟨j,J,K⟩ := rootCost hq pos (rpMul rp.sym rp.sym).sym (phiSquare hp A) ng
  rw [show p*(p*q)=q*(p*p) by nb []] at H
  have L := H.pair K (Nat.mul_pos hq.pos pos) ne D
  obtain ⟨x,X⟩ := diff (show 1 ≤ a by nb [hp.big,A])
  have low : a ≤ j+3 := by
    have l : 2*a ≤ p*a := Nat.mul_le_mul_right a hp.big
    exact Nat.le_of_mul_le_mul_left (c:=2) (by nb [l,J]) (by decide)
  obtain ⟨z,Z⟩ := diff low
  have U : a*q+z ≤ d+4 := by nb [mulE a B,Z.symm,I,L]
  have T : 6+a*x ≤ 2*z := by
    have px : p=2+x := by nb [A,X]
    nb [mulE a px.symm,J,mulE 2 Z]
  have C : 8*(p*p*p*p) ≤ 27*a*a*(6+a*x) := by rw [A,X]; nb []
  have G := amgm (a*q) z
  have F : (q*(p*p))*(q*(p*p)) ≤ (d+4)*(d+4)*(d+4) := by
    apply Nat.le_of_mul_le_mul_left (c:=8) _ (by decide)
    nb [mulL (q*q) C,mulL (27*a*a*q*q) T,mulL 2 G,mulL 8 (cbMono U)]
  have R := Nat.mul_pos hq.pos pos
  unfold Tight; nb [mulL 9 F,Nat.mul_pos R R]

end Arithmetic
