module

public import Defect.SecondBase

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Arithmetic
open Grid
variable {a b c d k m n p q r t v w z : Nat}

theorem Slope.tune (s : Slope m a b) (hb : 0<b) (h : c*b ≤ d*a) : Slope m c d := by
  obtain ⟨k,F,L⟩ := s
  refine ⟨k,F,Nat.le_of_mul_le_mul_left (c:=b) ?_ hb⟩
  nb [mulL (m*m) h,mulL d L]

theorem above3 (l : 3 ≤ p) (A : p=a+1) : 8*(p*p) ≤ 9*(a*a*a) := by
  obtain ⟨x,X⟩ := diff (show 2 ≤ a by nb [l,A]); rw [A,X]; nb []

theorem atLeast5 (hp : Prime p) (l : 5 ≤ p) : Slope p p 2 := by
  obtain ⟨x,X⟩ := pred hp.pos
  exact ⟨x,phiPrime hp X,by nb [above5 l X]⟩

theorem mixSeed (hr : Prime r) (hp : Prime p) (hq : Prime q) (lp : r<p) (lq : r<q)
    (ne : p≠q) (B : r=b+1) (K : k=p+2*b) : Slope (p*q) (64*r*r*p*p) (9*k*k*k) := by
  rcases discr r 2 with R | R
  · rw [R] at lp lq B ⊢
    have b1 : b=1 := cancel (c:=1) B.symm
    rw [b1] at K
    rcases Nat.eq_or_lt_of_le lp with P | P
    · have G := hq.ge5 ((Nat.eq_or_lt_of_le lq).resolve_left (fun e => ne (P.symm.trans e)))
      rw [K,←P]
      have S : Slope 3 8 9 := ⟨2,phiPrime three rfl,by decide⟩
      have T : Slope (3*q) 20 9 := S.rate (by decide) three.pos hq G (by nb [mulL 72 G])
      exact T.tune (by decide) (by decide)
    obtain ⟨y,Y⟩ := pred hq.pos
    have S : Slope q 8 9 := ⟨y,phiPrime hq Y,above3 lq Y⟩
    have U : Slope (q*p) (4*p) 9 := S.rate (by decide) hq.pos hp (hp.ge5 P) (by nb [])
    have G : 64*p ≤ k*k*k := by
      obtain ⟨x,X⟩ := diff (hp.ge5 P); rw [K,X]; nb []
    rw [Nat.mul_comm p q]
    have scale (a b c : Nat) (h : a*p ≤ k*k*k) : b*a*p*p*c ≤ c*k*k*k*(b*p) := by
      nb [mulL (c*b*p) h]
    exact U.tune (by decide) (scale 64 4 9 G)
  have L := hr.other R
  have P := hp.ge5 (by nb [L,lp]); have Q := hq.ge5 (by nb [L,lq])
  have S : Slope (p*q) (p*q) 4 := (atLeast5 hp P).rate (by decide) hp.pos hq Q (by nb [])
  have W : 8*p*r*r ≤ k*k*k := by
    have l : p+r ≤ k := by nb [K.symm,mulE 2 B,hr.big]
    apply Nat.le_trans _ (cbMono l)
    obtain ⟨x,X⟩ := diff (Nat.le_of_lt lp); rw [X]; nb []
  exact S.tune (by decide) (by nb [mulL (32*p) W,mulL (9*k*k*k*p) Q])

/-- The decisive strengthening: charge both gcd-r and gcd-p, rather than
    asking the least-prime fibre to finance the entire bound. -/
theorem twoCosts (hr : Prime r) (hp : Prime p) (lp : r<p) (hd : p ∣ z) (hz : 1<z)
    (rp : RelPrime (p*z) r) (ng : ¬Generates r (p*z))
    (B : r=b+1) (K : k=p+2*b) (S : Slope z (64*r*r*p*p) (9*k*k*k))
    (D : Budget (r*(p*z)) d) : Tight (r*(p*z)) d := by
  obtain ⟨a,F,L⟩ := S
  have pos : 0 < z := Nat.lt_trans (by decide) hz
  have pm := Nat.mul_pos hp.pos pos
  obtain ⟨i,I,H⟩ := rootCost hr pm rp (phiRepeat F pos hp hd) ng
  obtain ⟨j,J,T⟩ := primeCost hp (Nat.lt_trans hz (mulbig hr.big pos)) (dvdTrans hd (dvdR _ _))
    (phiStep F pos hr B)
  rw [show p*(r*z)=r*(p*z) by nb []] at T
  have M := H.pair T (Nat.mul_pos hr.pos pm) (Nat.ne_of_lt lp) D
  have C : k*a ≤ 2*(d+1) := by nb [mulE a K,I,mulL 2 J,mulL 2 M]
  exact tightOf (k:=d+1) (Nat.le_of_mul_le_mul_left (c:=8) (by nb [L,mulL 9 (cbMono C)]) (by decide)) (by nb [])

theorem mixCase (hr : Prime r) (hp : Prime p) (lp : r < p) (sw : Supported p w)
    (hv : 1 < v) (nov : ¬p ∣ v) (least : Least r v)
    (rp : RelPrime (p*p*(w*v)) r) (D : Budget (r*(p*p*(w*v))) d) : Tight (r*(p*p*(w*v))) d := by
  obtain ⟨q,hq,hd,lo⟩ := leastPrime hv
  have ne : p ≠ q := fun e => nov (by rw [e]; exact hd)
  have nd : r ≠ q := by
    intro e; rw [←e] at hd
    exact rp r hr (dvdTrans hd (dvdTrans (dvdR w v) (dvdR _ _))) (dvdRefl _)
  have lq := (Nat.eq_or_lt_of_le (least q hq hd)).resolve_left nd
  have c : RelPrime (p*p*w) v := by
    have a := rpOfPrime hp nov
    have b : RelPrime w v := fun x hx hxw hxv => a x hx (sw.2 x hx hxw) hxv
    exact (rpMul (rpMul a.sym a.sym) b.sym).sym
  have l1 : 2 < p*p*w := Nat.lt_of_lt_of_le (show 2 < p by nb [hr.big,lp])
    (Nat.le_trans (lefac _ hp.pos) (lefac _ sw.1))
  have l2 : 2 < v := Nat.lt_of_lt_of_le (show 2 < q by nb [hr.big,lq]) (dvdLe hd (by nb [hv]))
  have ng : ¬Generates r (p*p*(w*v)) := by
    rw [show p*p*(w*v)=v*(p*p*w) by nb []] at rp ⊢
    exact noncyclic l1 l2 c rp
  obtain ⟨y,rfl⟩ := hd
  have safe : Clear (p*q) (w*y) := by
    intro x hx h
    rcases hx.split h with hw | hy
    · exact .inl (dvdMul (sw.2 x hx hw) q)
    have L := lo x hx (dvdTrans hy (dvdR _ _))
    rcases Nat.eq_or_lt_of_le L with e | e
    · rw [←e]; exact .inl (dvdR _ _)
    · exact .inr (hx.ge5 (by nb [hr.big,lq,e]))
  rw [show p*p*(w*(q*y))=p*(p*q*(w*y)) by nb []] at rp ng D ⊢
  obtain ⟨b,B⟩ := pred hr.pos
  have kp : 0<p+2*b := by nb [hp.pos]
  have C := mixSeed hr hp hq lp lq ne B (k:=p+2*b) rfl
  have V := Nat.mul_pos sw.1 (facpos (Nat.lt_trans (by decide) hv))
  have S := C.extend (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) kp) kp) kp) (Nat.mul_pos hp.pos hq.pos) V safe
  have Z := Nat.lt_of_lt_of_le hp.big (Nat.le_trans (lefac _ hq.pos) (lefac _ V))
  exact twoCosts hr hp lp (dvdMul (dvdL _ _) _) Z rp ng B rfl S D

end Arithmetic
