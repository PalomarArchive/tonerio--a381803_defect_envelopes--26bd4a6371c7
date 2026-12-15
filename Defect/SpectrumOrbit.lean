module

public import Defect.SpectrumRigidity

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

variable {n m p q x y a b k : Nat}

theorem rpos (h : 0<x*y) : 0<y := by
  cases Nat.eq_zero_or_pos y with
  | inr g => exact g
  | inl e => rw [e] at h; exact False.elim (Nat.lt_irrefl _ h)

theorem lt_prod (hx : 1<x) (hy : 0<y) : y<x*y := by
  have g := Nat.mul_lt_mul_of_pos_right hx hy
  rw [Nat.one_mul] at g
  exact g

theorem UnitAt.product (hx : UnitAt m x) (hy : UnitAt m y) : UnitAt m (x*y) :=
  fun p hp d g => (hp.split g).elim (hx p hp d) (hy p hp d)

theorem UnitAt.pow (h : UnitAt m x) (i : Nat) : UnitAt m (x^i) := by
  induction i with
  | zero => exact fun _ hq _ d => hq.not_one d
  | succ i ih => rw [Nat.pow_succ]; exact ih.product h

theorem UnitAt.move (h : UnitAt m x) (e : Cong m x y) : UnitAt m y :=
  fun p hp d g => h p hp d (e.sym.dv hp.pos d g)

theorem UnitAt.cancelD (h : UnitAt m x) (pos : 0<m) (d : m∣x*y) : m∣y := by
  induction m using Nat.strongRecOn generalizing y with
  | ind m ih =>
    cases Nat.lt_or_eq_of_le pos with
    | inr e => rw [←e]; exact Nat.one_dvd _
    | inl g =>
      obtain ⟨p,hp,z,rfl⟩ := primeFactor m g
      have dz := Nat.dvd_mul_right p z
      have zp := rpos pos
      obtain ⟨u,rfl⟩ := hp.cancel _ _ (h p hp dz) (dtrans dz d)
      obtain ⟨v,e⟩ := d
      rw [mlc x p,ma] at e
      have dv := ih z (lt_prod hp.1 zp) (fun q hq v => h q hq (dLeft v p)) zp
        (y:=u) ⟨v,mCancel hp.pos e⟩
      obtain ⟨w,rfl⟩ := dv
      exact ⟨w,(ma _ _ _).symm⟩

theorem UnitAt.cancel (h : UnitAt m x) (pos : 0<m) (e : Cong m (x*a) (x*b)) : Cong m a b := by
  have le : ∀ {c d}, c≤d → Cong m (x*c) (x*d) → Cong m c d := by
    intro c d g t
    obtain ⟨u,rfl⟩ := geSplit g
    obtain ⟨i,j,v⟩ := t
    rw [Nat.mul_add,Nat.add_assoc] at v
    have dv : m∣x*u+m*j := ⟨i,(aCancel v).symm⟩
    rw [Nat.add_comm] at dv
    obtain ⟨k,rfl⟩ := h.cancelD pos (dDrop pos (Nat.dvd_mul_right _ _) dv)
    exact ⟨k,0,rfl⟩
  cases Nat.le_total a b with
  | inl g => exact le g e
  | inr g => exact (le g e.sym).sym

theorem Cong.product (h : Cong m a b) (g : Cong m x y) : Cong m (a*x) (b*y) := by
  have s := g.mul b
  rw [Nat.mul_comm x b,Nat.mul_comm y b] at s
  exact (h.mul x).trans s

theorem Cong.pow (h : Cong m a b) (i : Nat) : Cong m (a^i) (b^i) := by
  induction i with
  | zero => exact .refl _ _
  | succ i ih => rw [Nat.pow_succ,Nat.pow_succ]; exact ih.product h

theorem pow_add (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,ma]

theorem pow_mul (a b c : Nat) : a^(b*c)=(a^b)^c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,pow_add,ih,Nat.pow_succ]

theorem one_pow (a : Nat) : (1:Nat)^a=1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.pow_succ,ih]

theorem repeated_value (f : Nat → Nat) (hf : ∀ i, f i<m) :
    ∃ i j, i<j ∧ f i=f j := by
  let early := fun j => ∃ i, i<j ∧ f i=f j
  let test : ∀ j, Decidable (early j) := fun j => anyUnder
    (P:=fun i => f i=f j) (fun i => Nat.decEq (f i) (f j)) j
  cases scan test (m+1) with
  | found j _ v => obtain ⟨i,h,e⟩ := v; exact ⟨i,j,h,e⟩
  | clear none =>
    have s : Pack (fun x => x<m) (m+1) := by
      refine (Pack.range (m+1)).inject f (fun _ _ => hf _) ?_
      intro i j hi hj e
      exact Nat.le_antisymm (Nat.le_of_not_lt fun g => none i hi ⟨j,g,e.symm⟩)
        (Nat.le_of_not_lt fun g => none j hj ⟨i,g,e⟩)
    exact False.elim (Nat.not_succ_le_self _ (s.bounded (n:=m) (fun _ h => h)))

theorem period (pos : 0<m) (h : UnitAt m q) : ∃ l, 0<l ∧ Cong m (q^l) 1 := by
  obtain ⟨i,j,g,e⟩ := repeated_value (m:=m) (fun i => (reduce pos (q^i)).val) (fun _ => (reduce pos _).below)
  have u := red pos (q^i)
  change (reduce pos (q^i)).val=(reduce pos (q^j)).val at e
  rw [e] at u
  have v := (red pos (q^j)).trans u.sym
  obtain ⟨k,rfl⟩ := ltSplit g
  rw [pow_add] at v
  refine ⟨k+1,Nat.zero_lt_succ _,(h.pow i).cancel pos ?_⟩
  rw [Nat.mul_one]; exact v

theorem ratio_power (pos : 0<m) (hu : UnitAt m q) (h : Cong m (x*q^a) (q^b)) :
    ∃ i, Cong m (q^i) x := by
  obtain ⟨l,lp,t⟩ := period pos hu
  have ta := t.pow a
  rw [one_pow,←pow_mul] at ta
  have z := Nat.mul_le_mul_right a lp
  rw [Nat.one_mul] at z
  obtain ⟨i,e⟩ := geSplit (Nat.le_trans z (Nat.le_add_left (l*a) b))
  have u := (Cong.refl m (q^b)).product ta
  rw [←pow_add,e,pow_add,Nat.mul_one] at u
  refine ⟨i,(hu.pow a).cancel pos ?_⟩
  rw [Nat.mul_comm _ x]
  exact u.trans h.sym

theorem Pack.bisect {P A B : Nat → Prop} (s : Pack P k) (f : ∀ x, P x → A x ∨ B x) :
    ∃ i j, k=i+j ∧ Pack (fun x => P x ∧ A x) i ∧ Pack (fun x => P x ∧ B x) j := by
  induction s with
  | nil => exact ⟨0,0,rfl,.nil,.nil⟩
  | @add P k x hx _ ih =>
    obtain ⟨i,j,e,a,b⟩ := ih (fun y h => f y h.1)
    cases f x hx with
    | inl g =>
      exact ⟨i+1,j,by rw [e,Nat.succ_add],
        .add ⟨hx,g⟩ (a.mono fun _ v => ⟨⟨v.1.1,v.2⟩,v.1.2⟩), b.mono (fun _ v => ⟨v.1.1,v.2⟩)⟩
    | inr g =>
      exact ⟨i,j+1,congrArg Nat.succ e, a.mono (fun _ v => ⟨v.1.1,v.2⟩),
        .add ⟨hx,g⟩ (b.mono fun _ v => ⟨⟨v.1.1,v.2⟩,v.1.2⟩)⟩

/-- Cardinal index two, obtained by one translate instead of invoking a group library. -/
theorem orbit_half (hq : Prime q) (hm : 0<m) (u : UnitAt m q) (s : Pack (U m) k)
    (w : UnitAt m x) (bad : ¬∃ i, Cong m (q^i) x) :
    ∃ j, k≤j+j ∧ Pack (fun r => Missing (q*m) r ∧ q∣r) j := by
  have ng : 1<q*m := Nat.lt_of_lt_of_le hq.1 (dLe (Nat.mul_pos hq.pos hm) (Nat.dvd_mul_right _ _))
  let holes := fun y => U m y ∧ ¬Hit (q*m) (q*y)
  let target := fun r => Missing (q*m) r ∧ q∣r
  have lift : ∀ {j}, Pack holes j → Pack target j := by
    intro j a
    refine a.inject (fun i => q*i) ?_ (fun _ _ _ _ => mCancel hq.pos)
    intro i h
    have d := Nat.dvd_mul_right q i
    exact ⟨⟨Nat.mul_lt_mul_of_pos_left h.1.1 hq.pos,fun v => v q hq (Nat.dvd_mul_right _ _) d,h.2⟩,d⟩
  obtain ⟨i,j,eq,a,b⟩ := s.bisect (A:=fun y => Hit (q*m) (q*y)) (B:=fun y => ¬Hit (q*m) (q*y))
    (fun y _ => match hitTable ng (q*y) with | .isTrue yes => .inl yes | .isFalse no => .inr no)
  rw [eq]
  cases Nat.le_total i j with
  | inl v => exact ⟨j,Nat.add_le_add_right v j,lift b⟩
  | inr v =>
    refine ⟨i,Nat.add_le_add_left v i,lift ?_⟩
    refine a.inject (fun y => (reduce hm (x*y)).val) ?_ ?_
    · intro y hy
      have t := red hm (x*y)
      have z := (w.product hy.1.2).move t
      refine ⟨⟨(reduce hm _).below,z⟩,?_⟩
      intro g
      obtain ⟨f,hf⟩ := power_of_hit hq y hy.1.2 hy.2
      obtain ⟨r,hr⟩ := power_of_hit hq _ z g
      exact bad (ratio_power hm u ((((Cong.refl m x).product hf).trans t).trans hr.sym))
    · intro a b ha hb e
      have v := red hm (x*a)
      change (reduce hm (x*a)).val = (reduce hm (x*b)).val at e
      rw [e] at v
      exact (w.cancel hm (v.trans (red hm _).sym)).eq ha.1.1 hb.1.1

end Spectrum
