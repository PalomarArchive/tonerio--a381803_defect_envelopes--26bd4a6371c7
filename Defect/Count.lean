module

public import Defect.Congruence

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- Finite cardinality without quotients, functions-as-sets extensionality or a
   global decidability assumption. Many P k means k distinct witnesses to P. -/
namespace Arithmetic
open Grid
variable {P Q R : Nat → Prop} {a b d k m n p q r x y : Nat}

inductive Many : (Nat → Prop) → Nat → Prop where
  | nil (P : Nat → Prop) : Many P 0
  | cons {P : Nat → Prop} {n x : Nat} : P x → Many (fun y => P y ∧ y ≠ x) n → Many P (n+1)

def Upper (P : Nat → Prop) (k : Nat) := ∀ {n}, Many P n → n ≤ k
def Size (P : Nat → Prop) (k : Nat) := Many P k ∧ Upper P k

theorem Many.single (h : P x) : Many P 1 := .cons h (.nil _)

theorem Many.mono (h : Many P k) (f : ∀ x, P x → Q x) : Many Q k := by
  induction h generalizing Q with
  | nil => exact .nil _
  | cons hx _ ih => exact .cons (f _ hx) (ih fun y hy => ⟨f _ hy.1,hy.2⟩)

theorem Many.shrink (h : Many P k) (l : n ≤ k) : Many P n := by
  induction h generalizing n with
  | nil => rw [Nat.eq_zero_of_le_zero l]; exact .nil _
  | cons hx _ ih =>
    cases n with
    | zero => exact .nil _
    | succ n => exact .cons hx (ih (Nat.le_of_succ_le_succ l))

theorem Many.union (hp : Many P a) (hq : Many Q b) (f : ∀ x, P x → R x)
    (g : ∀ x, Q x → R x) (dis : ∀ x, P x → Q x → False) : Many R (b+a) := by
  induction hp generalizing R with
  | nil => exact hq.mono g
  | @cons P n x hx _ ih =>
    apply Many.cons (f x hx)
    apply ih (fun y hy => ⟨f _ hy.1,hy.2⟩)
    · intro y hy; refine ⟨g _ hy,?_⟩; intro he; rw [he] at hy; exact dis _ hx hy
    · exact fun _ h k => dis _ h.1 k

theorem Many.less (n : Nat) : Many (fun x => x < n) n := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (Nat.lt_succ_self n) (ih.mono fun _ h =>
      ⟨Nat.lt_succ_of_le (Nat.le_of_lt h),Nat.ne_of_lt h⟩)

theorem Many.bind (h : Many P n) (F : Nat → Nat → Prop)
    (give : ∀ x, P x → Many (F x) k)
    (dis : ∀ x y z, P x → P y → F x z → F y z → x = y) :
    Many (fun z => ∃ x, P x ∧ F x z) (k*n) := by
  induction h with
  | nil => exact .nil _
  | @cons P n x hx _ ih =>
    have H := ih (fun y hy => give y hy.1) (fun y z w hy hz => dis y z w hy.1 hz.1)
    rw [Nat.mul_succ]
    apply (give _ hx).union H (fun _ f => ⟨x,hx,f⟩)
    · rintro z ⟨y,hy,f⟩; exact ⟨y,hy.1,f⟩
    · rintro z fx ⟨y,hy,fy⟩; exact hy.2 (dis _ _ _ hy.1 hx fy fx)

theorem Many.map (h : Many P n) (F : Nat → Nat → Prop)
    (give : ∀ x, P x → ∃ y, Q y ∧ F x y)
    (inj : ∀ x y z, P x → P y → F x z → F y z → x = y) : Many Q n := by
  have H := h.bind (k:=1) (fun x y => Q y ∧ F x y) (by
    intro x hx; obtain ⟨y,hy⟩ := give x hx; exact .single hy)
    (fun x y z hx hy f g => inj x y z hx hy f.2 g.2)
  rw [Nat.one_mul] at H
  exact H.mono (by rintro _ ⟨_,_,hy,_⟩; exact hy)

theorem Many.split (h : Many P n) (f : ∀ x, P x → Q x ∨ R x) :
    ∃ a b, n = a+b ∧ Many Q a ∧ Many R b := by
  induction h generalizing Q R with
  | nil => exact ⟨0,0,rfl,.nil _,.nil _⟩
  | @cons P n x hx _ ih =>
    rcases f x hx with hq | hr
    · obtain ⟨a,b,e,h,k⟩ := ih (Q:=fun y => Q y ∧ y ≠ x) (R:=R) (by
        intro y hy; rcases f y hy.1 with l | l
        · exact .inl ⟨l,hy.2⟩
        · exact .inr l)
      exact ⟨a+1,b,by nb [e],.cons hq h,k⟩
    · obtain ⟨a,b,e,h,k⟩ := ih (Q:=Q) (R:=fun y => R y ∧ y ≠ x) (by
        intro y hy; rcases f y hy.1 with l | l
        · exact .inl l
        · exact .inr ⟨l,hy.2⟩)
      exact ⟨a,b+1,by nb [e],h,.cons hr k⟩

theorem Many.subsingleton (h : Many P n) (f : ∀ x y, P x → P y → x = y) : n ≤ 1 := by
  cases h with
  | nil => exact Nat.zero_le _
  | cons hx ht =>
    cases ht with
    | nil => exact Nat.le_refl _
    | cons hy _ => exact False.elim (hy.2 (f _ _ hy.1 hx))

theorem Many.reject (h : Many P (k+1)) (test : ∀ x, P x → Q x ∨ ¬Q x)
    (bad : ∀ x y, P x → P y → Q x → Q y → x = y) : Many (fun x => P x ∧ ¬Q x) k := by
  obtain ⟨a,b,e,H,K⟩ := h.split (Q:=fun x => P x ∧ Q x) (R:=fun x => P x ∧ ¬Q x) (by
    intro x hx; rcases test x hx with t | t
    · exact .inl ⟨hx,t⟩
    · exact .inr ⟨hx,t⟩)
  have u := H.subsingleton (fun x y hx hy => bad x y hx.1 hy.1 hx.2 hy.2)
  exact K.shrink (by nb [e,u])

theorem Many.bound (h : Many P k) (f : ∀ x, P x → x < n) : k ≤ n := by
  induction n generalizing k P with
  | zero =>
    cases h with
    | nil => exact Nat.le_refl _
    | cons hx _ => exact False.elim (Nat.not_lt_zero _ (f _ hx))
  | succ n ih =>
    obtain ⟨a,b,e,H,K⟩ := h.split (Q:=fun x => x = n) (R:=fun x => x < n)
      (fun x hx => Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (f x hx)))
    have l := H.subsingleton fun _ _ hx hy => hx.trans hy.symm
    have u := ih K fun _ hx => hx
    nb [e,l,u]

theorem Many.full (h : Many P k) (u : Upper Q k) (f : ∀ x, P x → Q x)
    (hx : Q x) (em : P x ∨ ¬P x) : P x := by
  rcases em with hp | hp
  · exact hp
  have H : Many Q (k+1) := .cons hx (h.mono (by
    intro y hy; refine ⟨f _ hy,?_⟩; intro he; rw [he] at hy; exact hp hy))
  exact False.elim (Nat.lt_irrefl _ (u H))

theorem finiteSize (f : ∀ x, P x → x < n) (em : ∀ x, P x ∨ ¬P x) : ∃ k, Size P k := by
  obtain ⟨a,b,e,h,k⟩ := (Many.less n).split (Q:=P) (R:=fun x => x < n ∧ ¬P x) (by
    intro x hx; rcases em x with l | l
    · exact .inl l
    · exact .inr ⟨hx,l⟩)
  refine ⟨a,h,?_⟩; intro t H
  have l := H.union k (R:=fun x => x < n) f (fun _ hx => hx.1) (fun _ hx hy => hy.2 hx)
  have u := l.bound (fun _ hx => hx)
  nb [u,e]

end Arithmetic
