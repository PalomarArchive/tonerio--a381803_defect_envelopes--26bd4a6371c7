module


@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

/- Core arithmetic, with no propositional rewriting of iff into equality. -/
theorem ma (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem am (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mlc (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [←ma,Nat.mul_comm a b,ma]

macro "poly" : tactic => `(tactic|
  (conv => lhs; simp -failIfUnchanged only [Nat.mul_add, am, Nat.mul_one, Nat.one_mul,
   Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_comm,Nat.add_assoc,
   Nat.add_left_comm,Nat.mul_comm,ma,mlc]) <;>
  (conv => rhs; simp -failIfUnchanged only [Nat.mul_add, am, Nat.mul_one, Nat.one_mul,
   Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_comm,Nat.add_assoc,
   Nat.add_left_comm,Nat.mul_comm,ma,mlc]) <;> rfl)

theorem aCancel {x a b : Nat} (h : x+a = x+b) : a=b := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun e => Nat.ne_of_lt (Nat.add_lt_add_left e x) h.symm)
  · exact Nat.le_of_not_lt (fun e => Nat.ne_of_lt (Nat.add_lt_add_left e x) h)

theorem aLe {x a b : Nat} (h : x+a ≤ x+b) : a≤b :=
  Nat.le_of_not_lt fun e => Nat.not_le_of_lt (Nat.add_lt_add_left e x) h

theorem mLe {x a b : Nat} (hx : 0<x) (h : x*a ≤ x*b) : a≤b :=
  Nat.le_of_not_lt fun e => Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left e hx) h

theorem mCancel {x a b : Nat} (hx : 0<x) (h : x*a = x*b) : a=b :=
  Nat.le_antisymm (mLe hx (Nat.le_of_eq h)) (mLe hx (Nat.le_of_eq h.symm))

theorem ltSplit {a b : Nat} (h : a < b) : ∃ u, b = a + (u+1) := by
  obtain ⟨u,hu⟩ := Nat.le.dest h
  exact ⟨u,hu.symm.trans (Nat.succ_add a u)⟩

theorem geSplit {a b : Nat} (h : a ≤ b) : ∃ u, b = a + u := by
  obtain ⟨u,hu⟩ := Nat.le.dest h
  exact ⟨u,hu.symm⟩

theorem drefl (p : Nat) : p∣p := ⟨1,(Nat.mul_one _).symm⟩
theorem dzero (p : Nat) : p∣0 := ⟨0,rfl⟩
theorem dtrans {p x y : Nat} (h : p∣x) (g : x∣y) : p∣y := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨s*t,ma p s t⟩

theorem dMul {p a : Nat} (h : p∣a) (b : Nat) : p∣a*b :=
  dtrans h ⟨b,rfl⟩

theorem dLeft {p b : Nat} (h : p∣b) (a : Nat) : p∣a*b := by
  rw [Nat.mul_comm]; exact dMul h _

theorem dAdd {p a b : Nat} (h : p∣a) (g : p∣b) : p∣a+b := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,(Nat.mul_add p i j).symm⟩

theorem dDrop {p a b : Nat} (hp : 0<p) (h : p∣a) (g : p∣a+b) : p∣b := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,hj⟩ := g
  have hij := mLe hp (Nat.le.intro hj)
  obtain ⟨k,rfl⟩ := geSplit hij
  exact ⟨k,aCancel (hj.trans (Nat.mul_add p i k))⟩

theorem dLe {p a : Nat} (ha : 0<a) (h : p∣a) : p≤a := by
  obtain ⟨i,rfl⟩ := h
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ ha)
  | succ i => exact Nat.le_add_left p (p*i)

theorem radix_unique {a b m i j : Nat} (ha : a<m) (hb : b<m)
    (e : a+m*i = b+m*j) : a=b ∧ i=j := by
  have small : ∀ {x y k l : Nat}, x<m → k<l → x+m*k < y+m*l := by
    intro x y k l hx hk
    have h1 := Nat.add_lt_add_right hx (m*k)
    rw [Nat.add_comm m, ← Nat.mul_succ] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left m hk) (Nat.le_add_left _ _))
  have h : i=j := Nat.le_antisymm
    (Nat.le_of_not_lt (fun z => Nat.ne_of_lt (small hb z) e.symm))
    (Nat.le_of_not_lt (fun z => Nat.ne_of_lt (small ha z) e))
  subst j
  rw [Nat.add_comm a, Nat.add_comm b] at e
  exact ⟨aCancel e,rfl⟩

structure Remainder (m a : Nat) where
  val : Nat
  below : val<m
  multiple : ∃ i, a = val+m*i

/-- Computable Euclidean remainder, by increment. Used by the proof-side reference decider. -/
def reduce {m : Nat} (hm : 0<m) (a : Nat) : Remainder m a :=
  Nat.rec (motive:=fun x => Remainder m x) ⟨0,hm,0,rfl⟩ (fun x r =>
    if h : r.val+1<m then
      ⟨r.val+1,h, by
        obtain ⟨i,hi⟩ := r.multiple
        exact ⟨i,(congrArg Nat.succ hi).trans (Nat.succ_add _ _).symm⟩⟩
    else
      ⟨0,hm,by
        have e : r.val+1=m := Nat.le_antisymm r.below (Nat.le_of_not_lt h)
        obtain ⟨i,hi⟩ := r.multiple
        exact ⟨i+1,by
          rw [hi,Nat.zero_add,Nat.mul_succ,Nat.add_comm r.val]
          exact congrArg (fun k => m*i+k) e⟩⟩) a

def divTest (p x : Nat) : Decidable (p∣x) :=
  if hp : 0<p then
    let r := reduce hp x
    if h : r.val=0 then .isTrue (by
      obtain ⟨k,e⟩ := r.multiple
      exact ⟨k,by rw [e,h,Nat.zero_add]⟩)
    else .isFalse (by
      intro z
      obtain ⟨k,e⟩ := r.multiple
      obtain ⟨j,g⟩ := z
      exact h (radix_unique r.below hp (e.symm.trans (g.trans (Nat.zero_add _).symm))).1)
  else
    if h : x=0 then .isTrue (h.symm ▸ dzero p)
    else .isFalse (by
      intro z
      obtain ⟨k,e⟩ := z
      exact h (e.trans (by rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hp), Nat.zero_mul])))

/-- Search a bounded predicate without a choice operator. -/
inductive Scan (P : Nat → Prop) (m : Nat) : Type where
  | found (x : Nat) (hx : x<m) (ok : P x)
  | clear (no : ∀ x, x<m → ¬P x)

def scan {P : Nat → Prop} (test : ∀ x, Decidable (P x)) (m : Nat) : Scan P m :=
  Nat.rec (motive:=Scan P) (.clear (fun _ h => False.elim (Nat.not_succ_le_zero _ h)))
    (fun k r => match test k with
    | .isTrue h => .found k (Nat.lt_succ_self _) h
    | .isFalse hk => match r with
      | .found x hx px => .found x (Nat.lt_succ_of_lt hx) px
      | .clear h => .clear (by
          intro x hx
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
          | inl v => exact h x v
          | inr e => exact e.symm ▸ hk)) m

def Prime (p : Nat) : Prop := 1<p ∧ ∀ a : Nat, a∣p → a=1 ∨ a=p

theorem Prime.pos {p : Nat} (hp : Prime p) : 0<p := Nat.lt_trans Nat.zero_lt_one hp.1

theorem Prime.eq {p q : Nat} (hp : Prime p) (hq : Prime q) (d : p∣q) : p=q :=
  (hq.2 _ d).resolve_left (Nat.ne_of_lt hp.1).symm

theorem Prime.not_one {p : Nat} (hp : Prime p) (d : p∣1) : False :=
  Nat.not_le_of_lt hp.1 (dLe Nat.zero_lt_one d)

def smaller (p a : Nat) : Prop := 1<a ∧ a∣p

def smallTest (p a : Nat) : Decidable (smaller p a) :=
  letI := divTest a p
  inferInstanceAs (Decidable (1<a ∧ a∣p))

theorem prime_or_factor (p : Nat) (hp : 1<p) : Prime p ∨ ∃ d, 1<d ∧ d<p ∧ d∣p := by
  cases scan (smallTest p) p with
  | found x hx h => exact .inr ⟨x,h.1,hx,h.2⟩
  | clear h =>
    refine .inl ⟨hp,fun a d => ?_⟩
    have hpos := Nat.lt_trans Nat.zero_lt_one hp
    have ha : 0<a := by
      apply Nat.pos_of_ne_zero
      intro e
      obtain ⟨b,hb⟩ := d
      rw [e,Nat.zero_mul] at hb
      exact Nat.ne_of_lt hpos hb.symm
    cases Nat.lt_or_eq_of_le (dLe hpos d) with
    | inr e => exact .inr e
    | inl v => exact .inl (Nat.le_antisymm (Nat.le_of_not_lt (fun g => h a v ⟨g,d⟩)) ha)

def primeTest (p : Nat) : Decidable (Prime p) :=
  if hp : 1<p then
    match scan (smallTest p) p with
    | .found x hx h => .isFalse (fun g => (g.2 x h.2).elim (Nat.ne_of_lt h.1).symm (Nat.ne_of_lt hx))
    | .clear no => .isTrue (by
        cases prime_or_factor p hp with
        | inl h => exact h
        | inr h =>
          obtain ⟨d,hd,lt,dv⟩ := h
          exact False.elim (no d lt ⟨hd,dv⟩))
  else .isFalse (fun g => hp g.1)

theorem primeFactor (n : Nat) (h : 1<n) : ∃ p, Prime p ∧ p∣n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases prime_or_factor n h with
    | inl g => exact ⟨n,g,drefl _⟩
    | inr g =>
      obtain ⟨d,hd,lt,dv⟩ := g
      obtain ⟨p,hp,dp⟩ := ih d lt hd
      exact ⟨p,hp,dtrans dp dv⟩

/-- Euclid's lemma via descent on the factor not divisible by p. -/
theorem Prime.cancel {p : Nat} (hp : Prime p) (a b : Nat) (nd : ¬p∣a) (d : p∣a*b) : p∣b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have ha := Nat.pos_of_ne_zero (fun z : a=0 => nd (z.symm ▸ dzero p))
    cases Nat.lt_or_eq_of_le ha with
    | inr e => rw [←e,Nat.one_mul] at d; exact d
    | inl gt =>
      cases Nat.lt_or_ge p a with
      | inl h =>
        obtain ⟨u,hu⟩ := ltSplit h
        have hsmall : u+1<a := hu.symm ▸ Nat.lt_add_of_pos_left (n:=u+1) hp.pos
        rw [hu,am] at d
        exact ih (u+1) hsmall (fun z => nd (hu.symm ▸ dAdd (drefl p) z)) (dDrop hp.pos (dMul (drefl p) b) d)
      | inr h =>
        let r := reduce ha p
        obtain ⟨i,e⟩ := r.multiple
        have h0 : r.val≠0 := by
          intro z
          rw [z,Nat.zero_add] at e
          have e' := (hp.2 a ⟨i,e⟩).resolve_left (Nat.ne_of_lt gt).symm
          exact nd (e'.symm ▸ drefl p)
        have hnd : ¬p∣r.val := fun v => Nat.not_le_of_lt (Nat.lt_of_lt_of_le r.below h) (dLe (Nat.pos_of_ne_zero h0) v)
        have v := dMul (drefl p) b
        have eq : p*b = (a*b)*i+r.val*b := by
          conv => lhs; rw [e]
          poly
        rw [eq] at v
        exact ih _ r.below hnd (dDrop hp.pos (dMul d i) v)

theorem Prime.split {p a b : Nat} (hp : Prime p) (d : p∣a*b) : p∣a ∨ p∣b := by
  cases divTest p a with
  | isTrue h => exact .inl h
  | isFalse h => exact .inr (hp.cancel a b h d)

theorem primeTwo : Prime 2 := by
  cases prime_or_factor 2 (Nat.lt_succ_self 1) with
  | inl g => exact g
  | inr g =>
    obtain ⟨_,h,l,_⟩ := g
    exact False.elim (Nat.not_le_of_lt l h)

theorem primeThree : Prime 3 := by
  cases prime_or_factor 3 (by decide) with
  | inl g => exact g
  | inr g =>
    obtain ⟨d,h,l,dv⟩ := g
    have e : d=2 := Nat.le_antisymm (Nat.le_of_lt_succ l) h
    rw [e] at dv
    exact False.elim (primeTwo.not_one (dDrop primeTwo.pos (drefl 2) (b:=1) dv))

end Spectrum
