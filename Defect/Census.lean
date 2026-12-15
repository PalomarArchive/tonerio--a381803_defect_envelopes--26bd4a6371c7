module

public import Defect.Sharp

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2500000
/- Executable bounded search complementary to the counting proofs. -/
namespace Arithmetic
variable {a b d k m n p q r x y z : Nat} {P Q : Prop}

def dAnd (dp : Decidable P) (dq : Decidable Q) : Decidable (P ∧ Q) :=
  match dp with
  | .isFalse f => .isFalse (fun t => f t.1)
  | .isTrue h => match dq with
    | .isFalse f => .isFalse (fun t => f t.2)
    | .isTrue g => .isTrue ⟨h,g⟩

def also (dp : Decidable P) (dq : Unit → Decidable Q) : Decidable (P ∧ Q) :=
  match dp with
  | .isFalse f => .isFalse (fun t => f t.1)
  | .isTrue h => dAnd (.isTrue h) (dq ())

/-- Cache a finite prefix. Each entry's type is its specification. -/
inductive Memo (A : Nat → Type) : Type where
  | base (f : ∀ i, A i)
  | push (i : Nat) (v : A i) (rest : Memo A)

def Memo.get {A : Nat → Type} (u : Memo A) (j : Nat) : A j :=
  match u with
  | .base f => f j
  | .push i v rest => if h : i=j then h ▸ v else rest.get j

def cache {A : Nat → Type} (n : Nat) (f : ∀ j, A j) : Memo A :=
  Nat.rec (motive:=fun _ => Memo A) (.base f) (fun i g => .push i (f i) g) n

def dNot (dp : Decidable P) : Decidable (¬P) :=
  match dp with
  | .isFalse f => .isTrue f
  | .isTrue h => .isFalse (fun f => f h)

def via (dp : Decidable P) (f : P → Q) (g : Q → P) : Decidable Q :=
  match dp with
  | .isFalse h => .isFalse (fun v => h (g v))
  | .isTrue h => .isTrue (f h)

inductive Search (A : Nat → Prop) (n : Nat) : Type where
  | found (x : Nat) : x<n → A x → Search A n
  | miss : (∀ x, x<n → ¬A x) → Search A n

def seek (A : Nat → Prop) (test : ∀ x, Decidable (A x)) (n : Nat) : Search A n :=
  Nat.rec (motive:=fun i => Search A i) (.miss (fun x h => False.elim (Nat.not_lt_zero _ h)))
    (fun i ih => match ih with
      | .found x h f => .found x (Nat.lt_succ_of_le (Nat.le_of_lt h)) f
      | .miss no => match test i with
        | .isTrue h => .found i (Nat.lt_succ_self _) h
        | .isFalse f => .miss (by
          intro y hy; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with e | e
          · rw [e]; exact f
          · exact no y e)) n

def dSome (A : Nat → Prop) (test : ∀ x, Decidable (A x)) (n : Nat) : Decidable (∃ x, x<n ∧ A x) :=
  match seek A test n with
  | .found x h f => .isTrue ⟨x,h,f⟩
  | .miss no => .isFalse (by rintro ⟨x,h,f⟩; exact no x h f)

def dDvd (p n : Nat) : Decidable (p ∣ n) :=
  if h : n=0 then .isTrue ⟨0,h⟩ else
  via (dSome (fun k => n=p*k) (fun _ => Nat.decEq _ _) (n+1))
    (by rintro ⟨k,_,e⟩; exact ⟨k,e⟩)
    (by rintro ⟨k,e⟩; exact ⟨k,Nat.lt_succ_of_le (dvdLe ⟨p,e.trans (Nat.mul_comm _ _)⟩ (Nat.zero_lt_of_ne_zero h)),e⟩)

def dPrime (p : Nat) : Decidable (Prime p) :=
  via (dAnd (Nat.decLt 1 p) (dNot (dSome (fun x => 1<x ∧ x ∣ p)
    (fun x => dAnd (Nat.decLt 1 x) (dDvd x p)) p)))
    (by
      rintro ⟨h,k⟩; refine ⟨h,?_⟩; intro x l f
      exact Nat.le_antisymm (dvdLe f (Nat.lt_trans (by decide) h))
        (Nat.le_of_not_lt fun t => k ⟨x,t,l,f⟩))
    (fun hp => ⟨hp.big,by rintro ⟨x,h,l,f⟩; exact Nat.ne_of_lt h (hp.indiv l f)⟩)

abbrev Generators (n : Nat) := Memo (fun p => Decidable (Prime p ∧ p ∣ n))

def dRP (n x : Nat) (hn : 0<n) (gen : Generators n) : Decidable (RelPrime n x) :=
  via (dNot (dSome (fun p => (Prime p ∧ p ∣ n) ∧ p ∣ x)
    (fun p => also (gen.get p) (fun _ => dDvd p x)) (n+1)))
    (fun f p hp h k => f ⟨p,Nat.lt_succ_of_le (dvdLe h hn),⟨hp,h⟩,k⟩)
    (by rintro co ⟨p,_,⟨hp,h⟩,k⟩; exact co p hp h k)

structure Rep (m a : Nat) : Type where
  val : Nat
  lt : val < m
  ok : Cong m a val

def representative (m : Nat) (hm : 0<m) (a : Nat) : Rep m a :=
  Nat.rec (motive:=fun i => Rep m i) ⟨0,hm,.refl _ _⟩
    (fun _ u => if h : u.val+1=m then
        ⟨0,hm,(u.ok.add (.refl m 1)).tr (.zero ⟨1,h.trans (Nat.mul_one _).symm⟩)⟩
      else ⟨u.val+1,Nat.lt_of_le_of_ne u.lt h,u.ok.add (.refl m 1)⟩) a

def dCong (n : Nat) (hn : 0<n) (x y : Nat) : Decidable (Cong n x y) :=
  let u := representative n hn x
  let v := representative n hn y
  via (Nat.decEq u.val v.val) (fun e => u.ok.tr ((Cong.ofEq _ e).tr v.ok.sym))
    (fun h => (u.ok.sym.tr (h.tr v.ok)).unique u.lt v.lt)

def Edge (n x y : Nat) := ∃ p, p<n+1 ∧ (Prime p ∧ p ∣ n) ∧ Cong n (p*x) y

abbrev Edges (n : Nat) := Memo (fun x => Memo (fun y => Decidable (Edge n x y)))

def dEdge (n : Nat) (hn : 0<n) (gen : Generators n) : Edges n :=
  cache (A:=fun x => Memo (fun y => Decidable (Edge n x y))) n fun x =>
    cache (A:=fun y => Decidable (Edge n x y)) n fun y =>
      dSome (fun p => (Prime p ∧ p ∣ n) ∧ Cong n (p*x) y)
        (fun p => also (gen.get p) (fun _ => dCong n hn (p*x) y)) (n+1)

def New (n : Nat) (A : Nat → Prop) (y : Nat) := ¬A y ∧ ∃ x, x<n ∧ A x ∧ Edge n x y

def dNew (n : Nat) (edge : ∀ x y, Decidable (Edge n x y)) (A : Nat → Prop)
    (test : ∀ x, Decidable (A x)) (y : Nat) : Decidable (New n A y) :=
  also (dNot (test y)) (fun _ => dSome (fun x => A x ∧ Edge n x y)
    (fun x => also (test x) (fun _ => edge x y)) n)

theorem growSound {A : Nat → Prop} (sound : ∀ x, A x → x<n ∧ Reach n x)
    (hw : y<n) (f : New n A y) : ∀ x, x=y ∨ A x → x<n ∧ Reach n x := by
  intro x hx; rcases hx with e | h
  · obtain ⟨_,b,_,hb,r,_,⟨hr,hd⟩,C⟩ := f
    obtain ⟨u,hu,k⟩ := (sound b hb).2; rw [e]
    exact ⟨hw,r*u,(supportedDvd hr.pos hd).mul hu,(k.times r).tr C⟩
  · exact sound x h

theorem growCount {A : Nat → Prop} (h : Many A k) (fresh : ¬A y) : Many (fun x => x=y ∨ A x) (k+1) := by
  apply Many.cons (x:=y) (.inl rfl)
  apply h.mono; intro x hx; refine ⟨.inr hx,?_⟩; intro e; rw [e] at hx; exact fresh hx

theorem closedRow {A : Nat → Prop} (hn : 0<n) (hz : z<n) (Z : Cong n 1 z)
    (test : ∀ x, Decidable (A x)) (start : A z) (closed : ∀ y, y<n → ¬New n A y)
    (hx : x<n) (g : Reach n x) : A x := by
  obtain ⟨a,ha,C⟩ := g
  have path : ∃ x, x<n ∧ A x ∧ Cong n a x := by
    apply supportedInd (fun b => ∃ x, x<n ∧ A x ∧ Cong n b x) ⟨z,hz,start,Z⟩ _ ha
    rintro p hp hd b ⟨y,hy,k,B⟩
    obtain ⟨w,hw,W⟩ := reduce hn (p*y)
    have pw : A w := by
      cases test w with
      | isTrue h => exact h
      | isFalse f => exact False.elim (closed w hw ⟨f,y,hy,k,p,Nat.lt_succ_of_le (dvdLe hd hn),⟨hp,hd⟩,W⟩)
    exact ⟨w,hw,pw,(B.times p).tr W⟩
  obtain ⟨y,hy,k,B⟩ := path; rw [(C.sym.tr B).unique hx hy]; exact k

structure Row (n : Nat) : Type where
  discovered : Nat
  member : ∀ x, x<n → Decidable (Reach n x)

def close (n : Nat) (hn : 0<n) (z : Rep n 1) (edge : Edges n) (fuel : Nat) :
    ∀ (k : Nat) (A : Nat → Prop), n ≤ fuel+k → A z.val → (∀ x, A x → x<n ∧ Reach n x) →
      (∀ x, Decidable (A x)) → Many A k → Row n := by
  induction fuel with
  | zero =>
    intro k A L start sound test count
    refine ⟨k,?_⟩; intro x hx
    have u : Upper (fun x => x<n) k := fun H => Nat.le_trans (H.bound (fun _ h => h)) (by nb [L])
    have em : A x ∨ ¬A x := by
      cases test x with
      | isTrue h => exact .inl h
      | isFalse f => exact .inr f
    exact .isTrue (sound x (count.full u (fun _ h => (sound _ h).1) hx em)).2
  | succ fuel ih =>
    intro k A L start sound test count
    cases seek (New n A) (dNew n (fun x y => (edge.get x).get y) A test) n with
    | miss closed => exact ⟨k,fun x hx => via (test x) (fun h => (sound _ h).2) (closedRow hn z.lt z.ok test start closed hx)⟩
    | found y hy f =>
      apply ih (k+1) (fun x => x=y ∨ A x) (by nb [L]) (.inr start) (growSound sound hy f) _ (growCount count f.1)
      intro x; exact if e : x=y then .isTrue (.inl e) else via (test x) Or.inr (fun t => t.resolve_left e)

def computeRow (n : Nat) (hn : 0<n) (gen : Generators n) : Row n :=
  let z := representative n hn 1
  close n hn z (dEdge n hn gen) n 1 (fun x => x=z.val) (by nb []) rfl
    (by intro x e; rw [e]; exact ⟨z.lt,1,supportedOne _,z.ok⟩)
    (fun x => Nat.decEq x z.val) (.single (x:=z.val) rfl)

structure Total (A : Nat → Prop) : Type where
  val : Nat
  ok : Size A val

def countBelow (A : Nat → Prop) (test : ∀ x, Decidable (A x)) (k : Nat) : Total (fun x => x<k ∧ A x) := by
  induction k with
  | zero => exact ⟨0,.nil _,fun h => h.bound (fun _ hx => hx.1)⟩
  | succ k ih =>
    cases test k with
    | isFalse f =>
      exact ⟨ih.val,sizeEquiv ih.ok (fun _ h => ⟨Nat.lt_succ_of_le (Nat.le_of_lt h.1),h.2⟩)
        (fun _ h => ⟨(Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h.1)).resolve_left (fun e => f (e ▸ h.2)),h.2⟩)⟩
    | isTrue h =>
      have one : Size (fun x => x=k) 1 := ⟨.single (x:=k) rfl,
        fun H => H.subsingleton fun _ _ f g => f.trans g.symm⟩
      refine ⟨ih.val+1,sumSize ih.ok one (fun _ u => ⟨Nat.lt_succ_of_le (Nat.le_of_lt u.1),u.2⟩) ?_
        (fun _ u => Nat.ne_of_lt u.1) ?_⟩
      · intro x e; rw [e]; exact ⟨Nat.lt_succ_self _,h⟩
      · intro x hx; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx.1) with e | l
        · exact .inr e
        · exact .inl ⟨l,hx.2⟩

def census (n : Nat) (hn : 0<n) : Total (Missing n) := by
  let gen := cache (A:=fun p => Decidable (Prime p ∧ p ∣ n)) (n+1) (fun p => dAnd (dPrime p) (dDvd p n))
  let row := computeRow n hn gen
  let test : ∀ x, Decidable (Missing n x) := fun x =>
    if l : x<n then dAnd (.isTrue l) (dAnd (dNot (dRP n x hn gen)) (dNot (row.member x l)))
    else .isFalse (fun h => l h.1)
  let result := countBelow (Missing n) test n
  exact ⟨result.val,sizeEquiv result.ok (fun _ h => h.2) (fun _ h => ⟨h.1,h⟩)⟩

def defect (n : Nat) : Nat := if h : 0<n then (census n h).val else 0

theorem defectCorrect (hn : 0<n) : Defect n (defect n) := by
  unfold defect; rw [dite_eq_left hn]; exact (census n hn).ok

def inverseGate (n : Nat) (h : Ns n) (lo : 12<n) : Gate n (defect n) := decideGate n _ h lo (defectCorrect h.1)
def cubicGate (n : Nat) (h : Residual n) : CubicGate n (defect n) := decideCubic n _ h (defectCorrect h.1.1)

end Arithmetic
