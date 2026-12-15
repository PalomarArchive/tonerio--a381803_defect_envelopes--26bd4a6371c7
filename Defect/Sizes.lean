module

public import Defect.Global

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b c d i j k m n p q r x y : Nat} {P Q R : Nat → Prop}

theorem sumSize (A : Size P a) (B : Size Q b) (f : ∀ x, P x → R x)
    (g : ∀ x, Q x → R x) (dis : ∀ x, P x → Q x → False)
    (inv : ∀ x, R x → P x ∨ Q x) : Size R (a+b) := by
  refine ⟨B.1.union A.1 g f (fun _ hx hy => dis _ hy hx),?_⟩
  intro k h; obtain ⟨i,j,e,l,r⟩ := h.split inv; nb [e,A.2 l,B.2 r]

theorem subSize (A : Size P a) (B : Size Q b) (sub : ∀ x, Q x → P x)
    (em : ∀ x, P x → Q x ∨ ¬Q x) : ∃ c, Size (fun x => P x ∧ ¬Q x) c ∧ c+b=a := by
  obtain ⟨i,j,e,H,K⟩ := A.1.split (Q:=fun x => P x ∧ ¬Q x) (R:=Q) (by
    intro x hx; rcases em _ hx with h | h
    · exact .inr h
    · exact .inl ⟨hx,h⟩)
  have up {d} (h : Many (fun x => P x ∧ ¬Q x) d) : d+b ≤ a :=
    A.2 (B.1.union h sub (fun _ hx => hx.1) (fun _ hx hy => hy.2 hx))
  have E : i+b=a := Nat.le_antisymm (up H) (by nb [e,B.2 K])
  exact ⟨i,⟨H,fun h => strip (by rw [E]; exact up h)⟩,E⟩

theorem sizeEquiv (A : Size P a) (f : ∀ x, P x → Q x) (g : ∀ x, Q x → P x) : Size Q a :=
  ⟨A.1.mono f,fun h => A.2 (h.mono g)⟩

theorem sizeId (A : Size P a) (B : Size P b) : a=b := Nat.le_antisymm (B.2 A.1) (A.2 B.1)

def Image (p : Nat) (P : Nat → Prop) (x : Nat) := ∃ y, P y ∧ x=p*y

theorem imageSize (hp : 0 < p) (A : Size P a) : Size (Image p P) a := by
  constructor
  · apply A.1.map (fun i y => y=p*i) (fun i h => ⟨p*i,⟨i,h,rfl⟩,rfl⟩)
    exact fun _ _ _ _ _ u v => mcancel hp (u.symm.trans v)
  · intro k K; apply A.2
    apply K.map (fun x i => x=p*i) (fun _ hx => hx)
    exact fun _ _ _ _ _ u v => u.trans v.symm

theorem rangeSize (m : Nat) : Size (fun x => x<m) m := ⟨.less _,fun h => h.bound (fun _ hx => hx)⟩

theorem primeSize (hp : Prime p) (e : p=a+1) : Size (U p) a := by
  have H := phiPowerSize (m:=1) (a:=a) (by rw [Nat.one_mul,Nat.mul_one]; exact phiPrime hp e) hp e
  rw [Nat.one_mul,Nat.mul_one] at H; exact H

theorem lifts (A : Many P a) (f : ∀ x, P x → x < m) (hm : 0 < m) (p : Nat) :
    Many (fun y => y < p*m ∧ ∃ x, P x ∧ Cong m y x) (p*a) := by
  let F := fun x y => y < p*m ∧ Cong m y x
  have give (x) (hx : P x) : Many (F x) p := by
    apply (Many.less p).map (fun i y => y=x+m*i)
    · intro i hi; exact ⟨x+m*i,⟨by nb [f _ hx,mulL m hi],.shift _ _ _⟩,rfl⟩
    · intro i j z _ _ I J; exact mcancel hm (show m*i=m*j by nb [I.symm,J])
  have H := A.bind F give (fun _ _ _ hx hy X Y => (X.2.sym.tr Y.2).unique (f _ hx) (f _ hy))
  exact H.mono (by rintro y ⟨x,hx,h,C⟩; exact ⟨h,x,hx,C⟩)

theorem phiProductSize (hp : Prime p) (e : p=a+1) (hm : 0 < m) (rel : RelPrime m p)
    (A : Size (U m) b) : Size (U (p*m)) (a*b) := by
  refine ⟨phiStep A.1 hm hp e,?_⟩
  intro k K
  obtain ⟨j,H,E⟩ := subSize (rangeSize m) A (fun _ hx => hx.1) (fun _ _ => uEM hm _)
  have B := lifts H.1 (fun _ hx => hx.1) hm p
  have C := (imageSize hp.pos A).1
  have I (x) (h : Image p (U m) x) : x < p*m ∧ RelPrime m x ∧ p ∣ x := by
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨Nat.mul_lt_mul_of_pos_left hy.1 hp.pos,rpMul rel hy.2,dvdL _ _⟩
  have L := C.union K (R:=fun x => x<p*m ∧ RelPrime m x) (fun x h => ⟨(I x h).1,(I x h).2.1⟩)
    (fun _ h => ⟨h.1,h.2.of_dvd (dvdR _ _)⟩) (fun x h g => g.2 p hp (dvdL _ _) (I x h).2.2)
  have T := B.union L (R:=fun x => x<p*m) (fun _ h => h.1) (fun _ h => h.1) (by
    rintro _ ⟨_,x,hx,C⟩ g; exact hx.2 ⟨hx.1,C.rp g.2⟩)
  have l := T.bound (fun _ h => h)
  nb [l,mulE p E.symm,mulE b e]

theorem hitSize (hm : 0 < m) (hr : RelPrime m r) (o : Order r m k) : Size (fun x => U m x ∧ Hit r m x) k :=
  ⟨orbitSize hm hr o.2.2, fun h => noOverrun o h⟩

def Undershoot (r m x : Nat) := U m x ∧ ¬Hit r m x

theorem shortSize (hm : 0 < m) (hr : RelPrime m r) (o : Order r m k) (U0 : Size (U m) a) :
    ∃ i, Size (Undershoot r m) i ∧ i+k=a := by
  obtain ⟨i,H,E⟩ := subSize U0 (hitSize hm hr o) (fun _ h => h.1) (by
    intro x hx; rcases hitEM hm o x with h | h
    · exact .inl ⟨hx,h⟩
    · exact .inr fun t => h t.2)
  exact ⟨i,sizeEquiv H (fun _ h => ⟨h.1,fun t => h.2 ⟨h.1,t⟩⟩) (fun _ h => ⟨h.1,fun t => h.2 t.2⟩),E⟩

theorem noUnitExceptOne (hm : 1 < m) (h : U m x) (R0 : Reach m x) : x=1 := by
  obtain ⟨a,ha,H⟩ := R0
  rcases Nat.eq_or_lt_of_le ha.1 with e | l
  · rw [←e] at H; exact H.sym.unique h.1 hm
  obtain ⟨p,hp,hd,_⟩ := leastPrime l
  exact False.elim (H.sym.rp h.2 _ hp (ha.2 p hp hd) hd)

def Bare (m x : Nat) := x<m ∧ ¬Reach m x

theorem bareSize (hm : 1 < m) (A : Size (U m) a) (D : Defect m d) :
    ∃ i, Size (Bare m) i ∧ i+1=d+a := by
  have one : Size (fun x : Nat => x=1) 1 := ⟨.single (x:=1) rfl,
    fun h => h.subsingleton fun _ _ hx hy => hx.trans hy.symm⟩
  obtain ⟨j,H,E⟩ := subSize A one (by intro x h; rw [h]; exact ⟨hm,rpOne _⟩) (fun _ _ => discr _ _)
  refine ⟨d+j,sumSize D H (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1.1,fun k => h.2 (noUnitExceptOne hm h.1 k)⟩)
    (fun _ g h => g.2.1 h.1.2) ?_,by nb [E]⟩
  intro x hx
  rcases rpEM (Nat.lt_trans (by decide) hm) x with k | k
  · right; refine ⟨⟨hx.1,k⟩,?_⟩; intro e; apply hx.2; rw [e]; exact ⟨1,supportedOne _,.refl _ _⟩
  · exact .inl ⟨hx.1,k,hx.2⟩

end Arithmetic
