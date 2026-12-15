module

public import Defect.Units

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b d i j k m n p q r x y z : Nat}

/-- Ordinary multiplicative order: least strictly positive return exponent. -/
def Order (r m k : Nat) := 0 < k ∧ Cong m (r^k) 1 ∧ ∀ i, 0 < i → i < k → ¬Cong m (r^i) 1

def Hit (r m x : Nat) := ∃ i, Cong m (r^i) x
def Generates (r m : Nat) := ∀ x, U m x → Hit r m x

theorem distinctPowers (hm : 0 < m) (hr : RelPrime m r)
    (f : ∀ t, 0 < t → t < k → ¬Cong m (r^t) 1)
    (hi : i < k) (hj : j < k) (h : Cong m (r^i) (r^j)) : i = j := by
  have bad {u v : Nat} (l : u < v) (hv : v < k) (H : Cong m (r^v) (r^u)) : False := by
    obtain ⟨t,ht⟩ := diff (Nat.le_of_lt l)
    rw [ht,powerAdd] at H
    apply f t (by nb [l,ht]) (by nb [ht.symm,hv])
    exact Cong.unitCancel hm (rpPow hr u) (by rw [Nat.mul_one]; exact H)
  exact Nat.le_antisymm (Nat.le_of_not_lt fun l => bad l hi h) (Nat.le_of_not_lt fun l => bad l hj h.sym)

theorem orbitSize (hm : 0 < m) (hr : RelPrime m r)
    (f : ∀ t, 0 < t → t < k → ¬Cong m (r^t) 1) : Many (fun x => U m x ∧ Hit r m x) k := by
  apply (Many.less k).map (fun i x => Cong m (r^i) x)
  · intro i _; obtain ⟨x,hx,H⟩ := reduce hm (r^i)
    exact ⟨x,⟨⟨hx,H.rp (rpPow hr i)⟩,i,H⟩,H⟩
  · exact fun i j _ hi hj f1 f2 => distinctPowers hm hr f hi hj (f1.tr f2.sym)

theorem orderExists (hm : 0 < m) (hr : RelPrime m r) : ∃ k, Order r m k := by
  have em (t : Nat) : (0 < t ∧ Cong m (r^t) 1) ∨ ¬(0 < t ∧ Cong m (r^t) 1) := by
    rcases Nat.lt_or_ge 0 t with h | h
    · rcases congEM hm (r^t) 1 with l | l
      · exact .inl ⟨h,l⟩
      · exact .inr fun k => l k.2
    · exact .inr fun k => Nat.not_lt_of_ge h k.1
  rcases findSmall _ em (m+1) with ⟨k,_,⟨hk,H⟩,f⟩ | miss
  · exact ⟨k,hk,H,fun i hi hl t => f i hl ⟨hi,t⟩⟩
  have L := orbitSize (k:=m+1) hm hr (fun i hi hl t => miss i hl ⟨hi,t⟩)
  exact False.elim (Nat.lt_irrefl m (L.bound (fun _ h => h.1.1)))

theorem Order.reduce (h : Order r m k) (e : Nat) : ∃ i, i < k ∧ Cong m (r^i) (r^e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rcases Nat.lt_or_ge e k with hl | hl
    · exact ⟨e,hl,.refl _ _⟩
    obtain ⟨t,ht⟩ := diff hl
    obtain ⟨i,hi,H⟩ := ih t (by nb [h.1,ht.symm])
    rw [ht,powerAdd]
    exact ⟨i,hi,H.tr ((h.2.1.mul (.refl m (r^t))).tr (.ofEq _ (Nat.one_mul _))).sym⟩

theorem Order.short (h : Order r m k) (t : Hit r m x) : ∃ i, i < k ∧ Cong m (r^i) x := by
  obtain ⟨e,H⟩ := t; obtain ⟨i,hi,K⟩ := h.reduce e; exact ⟨i,hi,K.tr H⟩

theorem hitEM (hm : 0 < m) (o : Order r m k) (x : Nat) : Hit r m x ∨ ¬Hit r m x := by
  rcases findSmall _ (fun i => congEM hm (r^i) x) k with ⟨i,_,h,_⟩ | miss
  · exact .inl ⟨i,h⟩
  right; intro h; obtain ⟨i,hi,H⟩ := o.short h; exact miss i hi H

theorem outsideOrFull (hm : 0 < m) (o : Order r m k) :
    (∃ x, U m x ∧ ¬Hit r m x) ∨ Generates r m := by
  have em (x : Nat) : (U m x ∧ ¬Hit r m x) ∨ ¬(U m x ∧ ¬Hit r m x) := by
    rcases uEM hm x with h | h
    · rcases hitEM hm o x with k | k
      · exact .inr fun t => t.2 k
      · exact .inl ⟨h,k⟩
    · exact .inr fun t => h t.1
  rcases findSmall _ em m with ⟨x,_,h,_⟩ | miss
  · exact .inl ⟨x,h⟩
  right; intro x hx; rcases hitEM hm o x with h | h
  · exact h
  · exact False.elim (miss x hx.1 ⟨hx,h⟩)

theorem noOverrun (o : Order r m k) (h : Many (fun x => U m x ∧ Hit r m x) n) : n ≤ k := by
  have L : Many (fun i => i < k) n := by
    apply h.map (fun x i => Cong m (r^i) x) (fun _ hx => o.short hx.2)
    exact fun _ _ _ hx hy u v => (u.sym.tr v).unique hx.1.1 hy.1.1
  exact L.bound (fun _ hx => hx)

theorem ordFull (hm : 0 < m) (hr : RelPrime m r) (h : Size (U m) n) (g : Generates r m) : Order r m n := by
  obtain ⟨k,o⟩ := orderExists hm hr
  have l := noOverrun o (h.1.mono (fun x hx => ⟨hx,g x hx⟩))
  have u := h.2 ((orbitSize hm hr o.2.2).mono (fun _ hx => hx.1))
  rw [Nat.le_antisymm l u]; exact o

theorem genFull (hm : 0 < m) (hr : RelPrime m r) (h : Size (U m) n) (o : Order r m n) : Generates r m := by
  intro x hx
  have L := orbitSize hm hr o.2.2
  have E : (U m x ∧ Hit r m x) ∨ ¬(U m x ∧ Hit r m x) := by
    rcases hitEM hm o x with e | e
    · exact .inl ⟨hx,e⟩
    · exact .inr fun t => e t.2
  exact (L.full h.2 (fun _ hx => hx.1) hx E).2

theorem cosetOutside (hm : 0 < m) (hr : RelPrime m r) (o : Order r m k)
    (hz : U m z) (out : ¬Hit r m z) : Many (fun x => U m x ∧ ¬Hit r m x) k := by
  apply (Many.less k).map (fun i x => Cong m (z*r^i) x)
  · intro i hi; obtain ⟨x,hx,H⟩ := reduce hm (z*r^i)
    refine ⟨x,⟨⟨hx,H.rp (rpMul hz.2 (rpPow hr i))⟩,?_⟩,H⟩
    rintro ⟨j,hj⟩
    obtain ⟨s,hs⟩ := diff (Nat.le_of_lt hi)
    have T := (hj.tr H.sym).mul (.refl m (r^s))
    rw [←powerAdd,assoc,←powerAdd,←hs] at T
    exact out ⟨j+s,T.tr ((o.2.1.times z).tr (.ofEq _ (Nat.mul_one _)))⟩
  · exact fun _ _ _ hi hj f g => distinctPowers hm hr o.2.2 hi hj ((f.tr g.sym).unitCancel hm hz.2)

theorem halfMiss (hm : 0 < m) (hr : RelPrime m r) (H : Phi m n) (ng : ¬Generates r m) :
    ∃ j, n ≤ 2*j ∧ Many (fun x => U m x ∧ ¬Hit r m x) j := by
  obtain ⟨k,o⟩ := orderExists hm hr
  obtain ⟨z,hz,out⟩ := (outsideOrFull hm o).resolve_right ng
  obtain ⟨a,b,e,A,B⟩ := H.split (Q:=fun x => U m x ∧ Hit r m x) (R:=fun x => U m x ∧ ¬Hit r m x) (by
    intro x hx; rcases hitEM hm o x with h | h
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hx,h⟩)
  rcases Nat.le_total a b with l | l
  · exact ⟨b,by nb [e,l],B⟩
  · exact ⟨a,by nb [e,l],(cosetOutside hm hr o hz out).shrink (noOverrun o A)⟩

theorem involution (o : Order r m k) (h : Hit r m x) (s : Cong m (x*x) 1) (t : ¬Cong m x 1) :
    ∃ i, i+i = k ∧ Cong m (r^i) x := by
  obtain ⟨i,hi,H⟩ := o.short h
  have pos : 0 < i := by
    rcases discr i 0 with he | he
    · rw [he] at H; exact False.elim (t H.sym)
    · exact Nat.zero_lt_of_ne_zero he
  have L : Cong m (r^(i+i)) 1 := by rw [powerAdd]; exact (H.mul H).tr s
  have le := Nat.le_of_not_lt (fun l => o.2.2 (i+i) (by nb [pos]) l L)
  rcases Nat.eq_or_lt_of_le le with he | hl
  · exact ⟨i,he.symm,H⟩
  obtain ⟨j,hj⟩ := diff le
  rw [hj,powerAdd] at L
  have W := (o.2.1.mul (Cong.refl m (r^j))).sym.tr L
  rw [Nat.one_mul] at W
  exact False.elim (o.2.2 j (by nb [hl,hj]) (by nb [hj.symm,hi,hi]) W)

/-- The four independent sign choices rule out a single generator. -/
theorem noncyclic (ha : 2 < a) (hb : 2 < b) (h : RelPrime a b) (hr : RelPrime (b*a) r) :
    ¬Generates r (b*a) := by
  have ap : 0 < a := by nb [ha]
  have bp : 0 < b := by nb [hb]
  have hm := Nat.mul_pos bp ap
  obtain ⟨k,o⟩ := orderExists hm hr
  have root (w : Nat) (s : Cong (b*a) (w*w) 1) (t : ¬Cong (b*a) w 1) (g : Generates r (b*a)) :
      ∃ i, i+i = k ∧ Cong (b*a) (r^i) w := by
    have u : RelPrime (b*a) w := fun p hp hd hw => s.dvd hd (dvdMul hw w) |> dvdNotSmall (by decide) hp.big
    obtain ⟨x,hx,H⟩ := reduce hm w
    obtain ⟨i,L⟩ := g x ⟨hx,H.rp u⟩
    exact involution o ⟨i,L.tr H.sym⟩ s t
  intro g
  obtain ⟨x,hx,dx⟩ := crtSigns ap bp h
  obtain ⟨y,hy⟩ := pred hm
  have dy : b*a ∣ y+1 := by rw [←hy]; exact dvdRefl _
  have ax : Cong a (x*x) 1 := hx.mul hx
  obtain ⟨i,hi,I⟩ := root x (ax.merge ap h (squareMinus dx))
    (fun T => signsApart hb (T.drop (dvdL _ _)) dx) g
  obtain ⟨j,hj,J⟩ := root y (squareMinus dy)
    (fun T => signsApart hb (T.drop (dvdL _ _)) (dvdTrans (dvdL _ _) dy)) g
  have e : i = j := mcancel (c:=2) (by decide) (by nb [hi,hj.symm])
  rw [e] at I
  exact signsApart ha (((J.sym.tr I).drop (dvdR _ _)).tr hx) (dvdTrans (dvdR _ _) dy)

end Arithmetic
