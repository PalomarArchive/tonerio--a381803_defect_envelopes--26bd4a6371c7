module

public import Defect.Rows

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b c d e f i j k m n p q r x y : Nat}

def GcdAt (n x d : Nat) := d ∣ n ∧ d ∣ x ∧ ∀ t, t ∣ n → t ∣ x → t ∣ d
def Cost (n d k : Nat) := Many (fun x => Missing n x ∧ GcdAt n x d) k
def Blind (d m : Nat) := ∀ p, Prime p → p ∣ d → p ∣ m

theorem gcdAt (hm : 0 < m) (d : Nat) (hx : U m x) : GcdAt (d*m) (d*x) d :=
  ⟨dvdL _ _,dvdL _ _,fun _ => common hm hx.2⟩

theorem gcdUnique (hn : 0 < n) (h : GcdAt n x d) (k : GcdAt n x e) : d=e := by
  have ep : 0 < e := by obtain ⟨w,rfl⟩ := k.1; rw [Nat.mul_comm] at hn; exact facpos hn
  have dp : 0 < d := by obtain ⟨w,rfl⟩ := h.1; rw [Nat.mul_comm] at hn; exact facpos hn
  exact Nat.le_antisymm (dvdLe (k.2.2 _ h.1 h.2.1) ep) (dvdLe (h.2.2 _ k.1 k.2.1) dp)

theorem Cost.loss (h : Cost n d k) (D : Budget n a) : k ≤ a := D (h.mono (fun _ hx => hx.1))

theorem Cost.pair (h : Cost n d i) (l : Cost n e j) (hn : 0 < n) (ne : d ≠ e) (D : Budget n a) : i+j ≤ a :=
  D (l.union h (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx hy => ne (gcdUnique hn hy.2 hx.2)))

theorem Cost.triple (h : Cost n d i) (l : Cost n e j) (s : Cost n f k) (hn : 0 < n)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) (D : Budget n a) : i+j+k ≤ a := by
  have L := l.union h (R:=fun x => Missing n x ∧ (GcdAt n x d ∨ GcdAt n x e))
    (fun _ hx => ⟨hx.1,.inr hx.2⟩) (fun _ hx => ⟨hx.1,.inl hx.2⟩)
    (fun _ hx hy => de (gcdUnique hn hy.2 hx.2))
  apply D; apply s.union L (fun _ hx => hx.1) (fun _ hx => hx.1)
  intro _ hx hy; rcases hy.2 with hd | he
  · exact df (gcdUnique hn hd hx.2)
  · exact ef (gcdUnique hn he hx.2)

/-- Cancellation in a gcd stratum. No assumption about cyclicity. -/
theorem fibre (hd : 0 < d) (hx : U m x) : Reach (d*m) (d*x) ↔
    (∃ u, Supported d u ∧ Cong m u x) := by
  -- Only the supported quotient modulo m is relevant.
  constructor
  · rintro ⟨a,ha,H⟩
    obtain ⟨u,rfl⟩ := H.sym.dvd (dvdL _ _) (dvdL _ _)
    have K := H.cancel hd
    have R := K.sym.rp hx.2
    refine ⟨u,⟨facpos ha.1,?_⟩,K⟩
    intro p hp hpu
    exact (hp.split (ha.2 p hp (dvdTrans hpu (dvdR _ _)))).resolve_right fun l => R p hp l hpu
  · rintro ⟨u,hu,K⟩
    exact ⟨d*u,(supportedDvd hd (dvdL _ _)).mul ⟨hu.1,fun p hp hpu => dvdMul (hu.2 p hp hpu) m⟩,K.scale d⟩

theorem fibreCost {P : Nat → Prop} (hd : 1 < d) (hm : 0 < m)
    (H : Many P k) (f : ∀ x, P x → U m x) (g : ∀ x, P x → ¬Reach (d*m) (d*x)) : Cost (d*m) d k := by
  have pos := Nat.lt_trans (show 0 < 1 by decide) hd
  obtain ⟨p,hp,hpd,_⟩ := leastPrime hd
  apply H.map (fun x y => y=d*x)
  · intro x hx; have u := f x hx
    exact ⟨d*x,⟨⟨Nat.mul_lt_mul_of_pos_left u.1 pos,
      fun r => r p hp (dvdMul hpd m) (dvdMul hpd x),g _ hx⟩,gcdAt hm d u⟩,rfl⟩
  · exact fun _ _ _ _ _ a b => mcancel pos (a.symm.trans b)

theorem blindCost (hd : 1 < d) (hm : 1 < m) (B : Blind d m) (F : Phi m k) :
    ∃ i, k ≤ i+1 ∧ Cost (d*m) d i := by
  cases k with
  | zero => exact ⟨0,Nat.zero_le _,.nil _⟩
  | succ k =>
    have H := F.reject (Q:=fun x => x=1) (fun x _ => discr x 1)
      (fun _ _ _ _ a b => a.trans b.symm)
    refine ⟨k,Nat.le_refl _,fibreCost hd (by nb [hm]) H (fun _ hx => hx.1) ?_⟩
    intro x hx row
    obtain ⟨u,hu,C⟩ := (fibre (by nb [hd]) hx.1).mp row
    rcases Nat.eq_or_lt_of_le hu.1 with e | l
    · rw [←e] at C; exact hx.2 (C.sym.unique hx.1.1 hm)
    obtain ⟨p,hp,hpu,_⟩ := leastPrime l
    exact C.sym.rp hx.1.2 p hp (B _ hp (hu.2 p hp hpu)) hpu

theorem primeCost (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k) :
    ∃ i, k ≤ i+1 ∧ Cost (p*m) p i := blindCost hp.big hm (fun _ _ h => dvdTrans h hd) F

theorem squareCost (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k) :
    ∃ i, k ≤ i+1 ∧ Cost ((p*p)*m) (p*p) i := by
  apply blindCost (Nat.lt_trans hp.big (mulbig hp.big hp.pos)) hm _ F
  intro q hq h; exact dvdTrans ((hq.split h).elim id id) hd

theorem rootCost (hp : Prime p) (hm : 0 < m) (rp : RelPrime m p) (F : Phi m k) (ng : ¬Generates p m) :
    ∃ i, k ≤ 2*i ∧ Cost (p*m) p i := by
  obtain ⟨i,h,H⟩ := halfMiss hm rp F ng
  refine ⟨i,h,fibreCost hp.big hm H (fun _ hx => hx.1) ?_⟩
  intro x hx row
  obtain ⟨u,hu,C⟩ := (fibre hp.pos hx.1).mp row
  obtain ⟨e,rfl⟩ := primePowerOnly hp hu
  exact hx.2 ⟨e,C⟩

theorem repeatBound (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k) (D : Budget (p*m) d) : k ≤ d+1 := by
  obtain ⟨i,l,H⟩ := primeCost hp hm hd F
  nb [l,H.loss D]

theorem splitBound (hp : Prime p) (hm : 0 < m) (rp : RelPrime m p) (F : Phi m k)
    (ng : ¬Generates p m) (D : Budget (p*m) d) : k ≤ 2*d := by
  obtain ⟨i,l,H⟩ := rootCost hp hm rp F ng
  nb [l,mulL 2 (H.loss D)]

end Arithmetic
