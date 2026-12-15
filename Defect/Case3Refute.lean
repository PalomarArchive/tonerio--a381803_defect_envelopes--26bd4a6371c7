module

public import Defect.Case3Core

/-!
# Leaf Refutation Verifier (`Refute3`) for Case 3 Completeness

Provides compact kernel-checked certificates for any factored `n = facProd fac`:
- `.witness` (`n = 28960` or `n = 78475`),
- `.gt` (blind strata + greedy non-blind `chainValid` strata proving `D n > 16799`),
- `.lt` (greedy kernel-filtration `triValid` strata with `E = 1` proving `D n < 16799`).
-/

@[expose] public section

namespace A381803.Case3

open scoped BigOperators
open A381803.Strata
open A381803.Case2

/-! ### 1. Exponent-Vector Divisor Helpers -/

def expsValid : List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (_, e) :: r1, f :: r2 => decide (f ≤ e) && expsValid r1 r2
  | _, _ => false

def evalExps : List (ℕ × ℕ) → List ℕ → ℕ
  | (p, _) :: r1, f :: r2 => p ^ f * evalExps r1 r2
  | _, _ => 1

def phiExps : List (ℕ × ℕ) → List ℕ → ℕ
  | (p, _) :: r1, f :: r2 =>
      (if f == 0 then 1 else p ^ (f - 1) * (p - 1)) * phiExps r1 r2
  | _, _ => 1

def missingPrimes : List (ℕ × ℕ) → List ℕ → List ℕ
  | (p, _) :: r1, f :: r2 =>
      if f == 0 then p :: missingPrimes r1 r2 else missingPrimes r1 r2
  | _, _ => []

theorem evalExps_dvd : ∀ (fac : List (ℕ × ℕ)) (fs : List ℕ),
    expsValid fac fs = true → evalExps fac fs ∣ facProd fac := by
  intro fac
  induction fac with
  | nil =>
    intro fs h
    cases fs with
    | nil => simp [evalExps, facProd]
    | cons _ _ => simp [expsValid] at h
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro fs h
    cases fs with
    | nil => simp [expsValid] at h
    | cons f rest2 =>
      simp only [expsValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [evalExps, facProd]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p h.1) (ih rest2 h.2)

theorem phiExps_eq_totient : ∀ (fac : List (ℕ × ℕ)) (fs : List ℕ),
    ValidFac fac → expsValid fac fs = true → phiExps fac fs = (evalExps fac fs).totient := by
  intro fac
  induction fac with
  | nil =>
    intro fs _ h
    cases fs with
    | nil => simp [phiExps, evalExps]
    | cons _ _ => simp [expsValid] at h
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro fs hf h
    cases fs with
    | nil => simp [expsValid] at h
    | cons f rest2 =>
      simp only [expsValid, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpe := hf.1 (p, e) List.mem_cons_self
      have hrest : ValidFac rest :=
        ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
      have hcop := coprime_head_facProd hf
      have hcop_f : Nat.Coprime (p ^ f) (evalExps rest rest2) :=
        (hcop.coprime_dvd_left (Nat.pow_dvd_pow p h.1)).coprime_dvd_right (evalExps_dvd rest rest2 h.2)
      simp only [phiExps, evalExps]
      rw [Nat.totient_mul hcop_f, ih rest2 hrest h.2]
      congr 1
      rcases Nat.eq_zero_or_pos f with rfl | hfpos
      · simp
      · have hne : (f == 0) = false := beq_false_of_ne (Nat.ne_of_gt hfpos)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact (Nat.totient_prime_pow hpe.1 hfpos).symm

theorem mem_missingPrimes_iff : ∀ (fac : List (ℕ × ℕ)) (fs : List ℕ),
    ValidFac fac → expsValid fac fs = true →
    ∀ r, r.Prime → (r ∈ missingPrimes fac fs ↔ r ∣ facProd fac ∧ ¬(r ∣ evalExps fac fs)) := by
  intro fac
  induction fac with
  | nil =>
    intro fs _ h r hr
    cases fs with
    | nil => simp [missingPrimes, facProd, hr.not_dvd_one]
    | cons _ _ => simp [expsValid] at h
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro fs hf h r hr
    cases fs with
    | nil => simp [expsValid] at h
    | cons f rest2 =>
      simp only [expsValid, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpe := hf.1 (p, e) List.mem_cons_self
      have hrest : ValidFac rest :=
        ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
      have hnot : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
      have hp_nd_rest : ¬(p ∣ facProd rest) := by
        intro hd
        obtain ⟨x, hx, rfl⟩ := mem_primesOfFac rest (fun y hy => (hrest.1 y hy).1) p hpe.1 hd
        exact hnot (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hdvd_rest := evalExps_dvd rest rest2 h.2
      simp only [missingPrimes, facProd, evalExps]
      rcases Nat.eq_zero_or_pos f with rfl | hfpos
      · simp only [beq_self_eq_true, ↓reduceIte, pow_zero, one_mul, List.mem_cons]
        rw [ih rest2 hrest h.2 r hr]
        constructor
        · rintro (rfl | ⟨hr_rest, hr_nev⟩)
          · exact ⟨dvd_mul_of_dvd_left (dvd_pow_self r (Nat.ne_of_gt hpe.2)) _,
              fun hd => hp_nd_rest (dvd_trans hd hdvd_rest)⟩
          · exact ⟨dvd_mul_of_dvd_right hr_rest _, hr_nev⟩
        · rintro ⟨hr_mul, hr_nev⟩
          rcases hr.dvd_mul.mp hr_mul with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hr hpe.1).mp (hr.dvd_of_dvd_pow h1)
          · right; exact ⟨h2, hr_nev⟩
      · have hne : (f == 0) = false := beq_false_of_ne (Nat.ne_of_gt hfpos)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih rest2 hrest h.2 r hr]
        constructor
        · rintro ⟨hr_rest, hr_nev⟩
          refine ⟨dvd_mul_of_dvd_right hr_rest _, fun hd => ?_⟩
          rcases hr.dvd_mul.mp hd with h1 | h2
          · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hpe.1).mp (hr.dvd_of_dvd_pow h1)
            subst hrp; exact hp_nd_rest hr_rest
          · exact hr_nev h2
        · rintro ⟨hr_mul, hr_nev⟩
          rcases hr.dvd_mul.mp hr_mul with h1 | h2
          · exfalso
            have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hpe.1).mp (hr.dvd_of_dvd_pow h1)
            subst hrp
            exact hr_nev (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.ne_of_gt hfpos)) _)
          · exact ⟨h2, fun hd => hr_nev (dvd_mul_of_dvd_right hd _)⟩

theorem missingPrimes_prime : ∀ (fac : List (ℕ × ℕ)) (fs : List ℕ),
    ValidFac fac → expsValid fac fs = true → ∀ r ∈ missingPrimes fac fs, r.Prime := by
  intro fac
  induction fac with
  | nil =>
    intro fs _ h r hr
    cases fs with
    | nil => simp [missingPrimes] at hr
    | cons _ _ => simp [expsValid] at h
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro fs hf h r hr
    cases fs with
    | nil => simp [expsValid] at h
    | cons f rest2 =>
      simp only [expsValid, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpe := hf.1 (p, e) List.mem_cons_self
      have hrest : ValidFac rest :=
        ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
      simp only [missingPrimes] at hr
      split at hr
      · rcases List.mem_cons.mp hr with rfl | hr2
        · exact hpe.1
        · exact ih rest2 hrest h.2 r hr2
      · exact ih rest2 hrest h.2 r hr

/-! ### 2. Word Representation for Small-Arithmetic Triangular Steps -/

def wordProd (word : List (ℕ × ℕ)) : ℕ :=
  (word.map (fun pe => pe.1 ^ pe.2)).prod

def evalWordMod (word : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  word.foldl (fun acc pe => (acc * powMod pe.1 pe.2 d) % d) (1 % d)

private theorem foldl_word_mod (d : ℕ) :
    ∀ (word : List (ℕ × ℕ)) (init : ℕ),
      word.foldl (fun acc pe => (acc * powMod pe.1 pe.2 d) % d) (init % d) =
        (init * wordProd word) % d := by
  intro word
  induction word with
  | nil => intro init; simp [wordProd]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    intro init
    simp only [List.foldl_cons, wordProd, List.map_cons, List.prod_cons]
    have h1 : (init % d * powMod q e d) % d = (init * q ^ e) % d := by
      rw [powMod_eq, ← Nat.mul_mod]
    rw [h1, ih (init * q ^ e), mul_assoc]; rfl

theorem evalWordMod_eq (word : List (ℕ × ℕ)) (d : ℕ) :
    evalWordMod word d = wordProd word % d := by
  unfold evalWordMod
  rw [foldl_word_mod d word 1, one_mul]

theorem wordProd_pos {word : List (ℕ × ℕ)} (hpr : ∀ pe ∈ word, pe.1.Prime) :
    0 < wordProd word := by
  induction word with
  | nil => simp [wordProd]
  | cons pe rest ih =>
    simp only [wordProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hpr pe List.mem_cons_self).pos pe.2)
      (ih (fun x hx => hpr x (List.mem_cons.mpr (.inr hx))))

theorem prime_dvd_wordProd {word : List (ℕ × ℕ)} (hpr : ∀ pe ∈ word, pe.1.Prime)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ wordProd word) : ∃ pe ∈ word, r = pe.1 := by
  induction word with
  | nil => simp [wordProd] at hd; exact absurd hd hr.ne_one
  | cons pe rest ih =>
    simp only [wordProd, List.map_cons, List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact ⟨pe, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hr (hpr pe List.mem_cons_self)).mp (hr.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := ih (fun y hy => hpr y (List.mem_cons.mpr (.inr hy))) h2
      exact ⟨x, List.mem_cons.mpr (.inr hx), rfl⟩

/-! ### 3. Triangular Basis Verifier (with `E = 1` Everywhere!) -/

/-- Each step is `(word, k, fac_k, d)` certifying `orderOf ((wordProd word) : ZMod d) = k`
    and `wordProd word' ≡ 1 (mod d)` for all subsequent steps `word'` in `rest`. -/
def triValid (m : ℕ) (miss : List ℕ) :
    List (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × ℕ) → Bool
  | [] => true
  | (word, k, fac_k, d) :: rest =>
      word.all (fun pe => miss.contains pe.1) &&
      (0 < d) && (m % d == 0) &&
      checkOrderEq (evalWordMod word d) d k fac_k &&
      rest.all (fun st' => evalWordMod st'.1 d == 1 % d) &&
      triValid m miss rest

theorem hitStratum_card_ge_triValid {fac : List (ℕ × ℕ)} {fs : List ℕ}
    (hf : ValidFac fac) (hgt1 : 1 < facProd fac) (hexps : expsValid fac fs = true)
    (hlt : evalExps fac fs < facProd fac)
    (steps : List (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × ℕ))
    (hvalid : triValid (evalExps fac fs) (missingPrimes fac fs) steps = true) :
    (steps.map (fun st => st.2.1)).prod ≤ (HitStratum (facProd fac) (evalExps fac fs)).card := by
  set n := facProd fac
  set m := evalExps fac fs
  set miss := missingPrimes fac fs
  have hm_mem : m ∈ n.divisors.erase n := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨Nat.ne_of_lt hlt, evalExps_dvd fac fs hexps, Nat.ne_of_gt (facProd_pos hf)⟩
  let lifted : List (ℕ × ℕ × ℕ × ℕ) := steps.map (fun st => (wordProd st.1, st.2.1, st.2.2.2, 1))
  have hprod_eq : (lifted.map (fun st => st.2.1)).prod = (steps.map (fun st => st.2.1)).prod := by
    simp [lifted, Function.comp_def]
  rw [← hprod_eq]
  -- Extract step-wise properties from `triValid`
  have hwalk : ∀ (L : List (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × ℕ)),
      triValid m miss L = true →
      (∀ st ∈ L, st.1.all (fun pe => miss.contains pe.1) = true) ∧
      (∀ L₁ st R, L = L₁ ++ st :: R →
        0 < st.2.2.2 ∧ m % st.2.2.2 = 0 ∧
        checkOrderEq (evalWordMod st.1 st.2.2.2) st.2.2.2 st.2.1 st.2.2.1 = true ∧
        ∀ st' ∈ R, evalWordMod st'.1 st.2.2.2 = 1 % st.2.2.2) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨by simp, fun L₁ st R h => ?_⟩
      cases L₁ <;> simp at h
    | cons hd tl ih =>
      rcases hd with ⟨word, k, fac_k, d⟩
      intro hv
      simp only [triValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hv
      rcases hv with ⟨⟨⟨⟨⟨hword, hdpos⟩, hmd⟩, hord⟩, hkill⟩, htl⟩
      obtain ⟨htl_w, htl_s⟩ := ih htl
      refine ⟨?_, ?_⟩
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst'
        · exact List.all_eq_true.mpr hword
        · exact htl_w st hst'
      · intro L₁ st R heq
        cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨hdpos, hmd, hord, hkill⟩
        | cons x L₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact htl_s L₁' st R heq.2
  obtain ⟨hall_w, hall_s⟩ := hwalk steps hvalid
  apply hitStratum_card_ge_triangular hgt1 hm_mem lifted
  · intro x hx
    rcases List.mem_map.mp hx with ⟨st, hst, rfl⟩
    have hw := List.all_eq_true.mp (hall_w st hst)
    have hpr : ∀ pe ∈ st.1, pe.1.Prime := fun pe hpe =>
      missingPrimes_prime fac fs hf hexps pe.1 (List.contains_iff_mem.mp (hw pe hpe))
    refine ⟨wordProd_pos hpr, ?_⟩
    intro r hr hrd
    obtain ⟨pe, hpe, rfl⟩ := prime_dvd_wordProd hpr hr hrd
    exact (mem_missingPrimes_iff fac fs hf hexps pe.1 hr).mp (List.contains_iff_mem.mp (hw pe hpe))
  · intro L₁ h k d E R heq
    -- Recover the matching split of `steps` via length of `L₁`
    have hlen_lt : L₁.length < steps.length := by
      have := congrArg List.length heq
      simp only [lifted, List.length_map, List.length_append, List.length_cons] at this
      omega
    let S₁ := steps.take L₁.length
    let S₂ := steps.drop (L₁.length + 1)
    let st := steps[L₁.length]'hlen_lt
    have hsteps_split : steps = S₁ ++ st :: S₂ := by
      have h1 : steps = steps.take L₁.length ++ steps.drop L₁.length := (List.take_append_drop _ _).symm
      have h2 : steps.drop L₁.length = st :: steps.drop (L₁.length + 1) := List.drop_eq_getElem_cons hlen_lt
      rw [h1, h2]
    have hmap_split : lifted = S₁.map (fun s => (wordProd s.1, s.2.1, s.2.2.2, 1)) ++
        (wordProd st.1, st.2.1, st.2.2.2, 1) :: S₂.map (fun s => (wordProd s.1, s.2.1, s.2.2.2, 1)) := by
      simp only [lifted]; rw [hsteps_split, List.map_append, List.map_cons]
    have hlen_S1 : (S₁.map (fun s => (wordProd s.1, s.2.1, s.2.2.2, 1))).length = L₁.length := by
      simp [S₁, Nat.min_eq_left (Nat.le_of_lt hlen_lt)]
    have heq_both := heq.symm.trans hmap_split
    have hL1_eq : L₁ = S₁.map (fun s => (wordProd s.1, s.2.1, s.2.2.2, 1)) :=
      (List.append_inj heq_both hlen_S1.symm).1
    have htail_eq : (h, k, d, E) :: R = (wordProd st.1, st.2.1, st.2.2.2, 1) ::
        S₂.map (fun s => (wordProd s.1, s.2.1, s.2.2.2, 1)) :=
      (List.append_inj heq_both hlen_S1.symm).2
    have hhead_eq := (List.cons.inj htail_eq).1
    have hR_eq := (List.cons.inj htail_eq).2
    rcases Prod.mk.inj hhead_eq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h4⟩
    rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
    obtain ⟨hdpos, hmd, hord, hkill⟩ := hall_s S₁ st S₂ hsteps_split
    have hord_eq : orderOf ((evalWordMod st.1 st.2.2.2 : ℕ) : ZMod st.2.2.2) = st.2.1 :=
      orderOf_eq_of_check hdpos hord
    have hk_pos : 0 < st.2.1 := by
      simp only [checkOrderEq, Bool.and_eq_true, decide_eq_true_eq] at hord
      exact hord.1.1.1.1
    refine ⟨hk_pos, Nat.dvd_of_mod_eq_zero hmd, hdpos, ?_, ?_⟩
    · intro st' hst'
      rw [hR_eq, List.mem_map] at hst'
      rcases hst' with ⟨s', hs', rfl⟩
      simp only [pow_one]
      rw [← evalWordMod_eq]
      exact hkill s' hs'
    · intro u hupos hult hu
      rw [one_mul] at hu
      have hmod : (evalWordMod st.1 st.2.2.2) ^ u % st.2.2.2 = 1 % st.2.2.2 := by
        rw [evalWordMod_eq, ← Nat.pow_mod]; exact hu
      have hdvd : orderOf ((evalWordMod st.1 st.2.2.2 : ℕ) : ZMod st.2.2.2) ∣ u :=
        orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hdpos).mpr hmod)
      rw [hord_eq] at hdvd
      have hle := Nat.le_of_dvd hupos hdvd
      omega

/-! ### 4. Unified `Refute3` Certificate & Soundness Theorem -/

inductive Refute3 where
  | witness : Refute3
  | gt (strata : List (List ℕ × List (ℕ × ℕ × List (ℕ × ℕ)))) : Refute3
  | lt (strata : List (List ℕ × List (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × ℕ))) : Refute3

def Refute3.check (fac : List (ℕ × ℕ)) : Refute3 → Bool
  | .witness =>
      let n := facProd fac
      (n == 28960) || (n == 78475)
  | .gt strata =>
      isSortedStrict (strata.map (fun s => evalExps fac s.1)) &&
      strata.all (fun s =>
        let fs := s.1
        let steps := s.2
        let m := evalExps fac fs
        let miss := missingPrimes fac fs
        expsValid fac fs &&
        !(miss.isEmpty) &&
        miss.all (fun p => steps.any (fun st => st.1 == p)) &&
        chainValid m steps) &&
      decide (16799 + (facTauK fac - 1) <
        facPhiRad fac * (facSigmaK fac - facK fac) +
        (strata.map (fun s => phiExps fac s.1 - (s.2.map (fun st => st.2.1)).prod)).sum)
  | .lt strata =>
      let n := facProd fac
      isSortedStrict (strata.map (fun s => evalExps fac s.1)) &&
      strata.all (fun s =>
        let fs := s.1
        let steps := s.2
        let m := evalExps fac fs
        let miss := missingPrimes fac fs
        expsValid fac fs &&
        (m < n) &&
        triValid m miss steps) &&
      decide (n <
        16799 + (facTau fac - 1) +
        (strata.map (fun s => (s.2.map (fun st => st.2.1)).prod - 1)).sum +
        facTotient fac)

private theorem list_sum_le_finset_sum_of_nodup {α : Type*}
    (L : List α) (f : α → ℕ) (g : ℕ → ℕ) (val : α → ℕ)
    (hnd : (L.map val).Nodup)
    (hle : ∀ x ∈ L, f x ≤ g (val x)) :
    (L.map f).sum ≤ ∑ m ∈ (L.map val).toFinset, g m := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnot : val a ∉ (tl.map val).toFinset := by
      simp [hnd.1]
    rw [Finset.sum_insert hnot]
    have h1 := hle a List.mem_cons_self
    have h2 := ih hnd.2 (fun x hx => hle x (List.mem_cons.mpr (.inr hx)))
    omega

theorem Refute3.sound {fac : List (ℕ × ℕ)} (hf : ValidFac fac) (hgt1 : 1 < facProd fac)
    (c : Refute3) (hcheck : c.check fac = true) (hD : D (facProd fac) = 16799) :
    facProd fac = 28960 ∨ facProd fac = 78475 := by
  set n := facProd fac
  have hn_pos : 0 < n := facProd_pos hf
  cases c with
  | witness =>
    simp only [Refute3.check, Bool.or_eq_true, beq_iff_eq] at hcheck
    exact hcheck
  | gt strata =>
    exfalso
    simp only [Refute3.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨hsorted, hall⟩, hsum_gt⟩
    have hnd : (strata.map (fun s => evalExps fac s.1)).Nodup := nodup_of_isSortedStrict _ hsorted
    let S : Finset ℕ := (strata.map (fun s => evalExps fac s.1)).toFinset
    have hS_sub : S ⊆ n.divisors.erase n := by
      intro m hm
      rw [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨s, hs, rfl⟩
      have hs_ok := hall s hs
      rcases hs_ok with ⟨⟨⟨hexps, hne_empty⟩, _⟩, _⟩
      have hmiss_ne : missingPrimes fac s.1 ≠ [] := by
        cases hmp : missingPrimes fac s.1 with
        | nil => rw [hmp] at hne_empty; simp at hne_empty
        | cons _ _ => simp
      obtain ⟨r, hr_mem⟩ := List.exists_mem_of_ne_nil _ hmiss_ne
      have hr_pr := missingPrimes_prime fac s.1 hf hexps r hr_mem
      have hr_spec := (mem_missingPrimes_iff fac s.1 hf hexps r hr_pr).mp hr_mem
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨fun heq => hr_spec.2 (heq ▸ hr_spec.1), evalExps_dvd fac s.1 hexps, Nat.ne_of_gt hn_pos⟩
    have hdisj : Disjoint (blindDivs fac) S := by
      rw [Finset.disjoint_left]
      intro m hmb hmS
      rw [List.mem_toFinset, List.mem_map] at hmS
      rcases hmS with ⟨s, hs, rfl⟩
      have hs_ok := hall s hs
      rcases hs_ok with ⟨⟨⟨hexps, hne_empty⟩, _⟩, _⟩
      have hmiss_ne : missingPrimes fac s.1 ≠ [] := by
        cases hmp : missingPrimes fac s.1 with
        | nil => rw [hmp] at hne_empty; simp at hne_empty
        | cons _ _ => simp
      obtain ⟨r, hr_mem⟩ := List.exists_mem_of_ne_nil _ hmiss_ne
      have hr_pr := missingPrimes_prime fac s.1 hf hexps r hr_mem
      have hr_spec := (mem_missingPrimes_iff fac s.1 hf hexps r hr_pr).mp hr_mem
      obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) r hr_pr hr_spec.1
      exact hr_spec.2 (((mem_fullDivs hf _).mp (Finset.mem_erase.mp hmb).2).2 pe hpe)
    have hS_le : (strata.map (fun s => phiExps fac s.1 - (s.2.map (fun st => st.2.1)).prod)).sum ≤
        ∑ m ∈ S, (MissStratum n m).card := by
      apply list_sum_le_finset_sum_of_nodup strata _ (fun m => (MissStratum n m).card)
        (fun s => evalExps fac s.1) hnd
      intro s hs
      have hs_ok := hall s hs
      rcases hs_ok with ⟨⟨⟨hexps, _⟩, hmiss_cov⟩, hchain⟩
      have hm_mem : evalExps fac s.1 ∈ n.divisors.erase n :=
        hS_sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
      have hhit_le : (HitStratum n (evalExps fac s.1)).card ≤ (s.2.map (fun st => st.2.1)).prod := by
        apply hitStratum_card_le_chain hgt1 hm_mem s.2 _ hchain
        intro p hp hpn hpm
        have hp_miss : p ∈ missingPrimes fac s.1 :=
          (mem_missingPrimes_iff fac s.1 hf hexps p hp).mpr ⟨hpn, hpm⟩
        obtain ⟨st, hst_mem, hp_eq⟩ := hmiss_cov p hp_miss
        exact ⟨st.2.1, st.2.2, hp_eq ▸ hst_mem⟩
      have htot := hit_add_miss_eq_totient (n := n) (m := evalExps fac s.1)
      rw [← phiExps_eq_totient fac s.1 hf hexps] at htot
      omega
    have hsub_blind : blindDivs fac ⊆ n.divisors.erase n := by
      intro d hd
      have hd' := Finset.mem_erase.mp hd
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨hd'.1, ((mem_fullDivs hf d).mp hd'.2).1, Nat.ne_of_gt hn_pos⟩
    have hsum_D : ∑ d ∈ blindDivs fac, (MissStratum n d).card + ∑ m ∈ S, (MissStratum n m).card ≤ D n := by
      rw [D_eq_sum_strata hgt1, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_blind hS_sub) (fun _ _ _ => Nat.zero_le _)
    have hblind := blind_strata_sum hf Nat.zero_lt_one (Nat.coprime_one_right _) (by simpa using hgt1)
    simp only [mul_one, Nat.totient_one] at hblind
    change ∑ x ∈ blindDivs fac, (MissStratum n x).card + (facTauK fac - 1) = _ at hblind
    omega
  | lt strata =>
    exfalso
    simp only [Refute3.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
    rcases hcheck with ⟨⟨hsorted, hall⟩, hsum_gt⟩
    have hnd : (strata.map (fun s => evalExps fac s.1)).Nodup := nodup_of_isSortedStrict _ hsorted
    let S : Finset ℕ := (strata.map (fun s => evalExps fac s.1)).toFinset
    have hS_sub : S ⊆ n.divisors.erase n := by
      intro m hm
      rw [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨s, hs, rfl⟩
      rcases hall s hs with ⟨⟨hexps, hlt⟩, _⟩
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨Nat.ne_of_lt hlt, evalExps_dvd fac s.1 hexps, Nat.ne_of_gt hn_pos⟩
    have hS_le : (strata.map (fun s => (s.2.map (fun st => st.2.1)).prod - 1)).sum ≤
        ∑ m ∈ S, ((HitStratum n m).card - 1) := by
      apply list_sum_le_finset_sum_of_nodup strata _ (fun m => (HitStratum n m).card - 1)
        (fun s => evalExps fac s.1) hnd
      intro s hs
      rcases hall s hs with ⟨⟨hexps, hlt⟩, htri⟩
      have hge : (s.2.map (fun st => st.2.1)).prod ≤ (HitStratum n (evalExps fac s.1)).card := hitStratum_card_ge_triValid hf hgt1 hexps hlt s.2 htri
      omega
    have htot_sum : ∑ m ∈ n.divisors.erase n, m.totient + n.totient = n := by
      have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn_pos⟩
      rw [Finset.sum_erase_add _ _ hmem, Nat.sum_totient]
    have hcard_er : (n.divisors.erase n).card = n.divisors.card - 1 :=
      Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn_pos⟩)
    have hpart : D n + ∑ m ∈ n.divisors.erase n, (HitStratum n m).card =
        ∑ m ∈ n.divisors.erase n, m.totient := by
      rw [D_eq_sum_strata hgt1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := hit_add_miss_eq_totient (n := n) (m := m)
      omega
    have hhit_split : (n.divisors.card - 1) + ∑ m ∈ n.divisors.erase n, ((HitStratum n m).card - 1) =
        ∑ m ∈ n.divisors.erase n, (HitStratum n m).card := by
      calc (n.divisors.card - 1) + ∑ m ∈ n.divisors.erase n, ((HitStratum n m).card - 1)
          = ∑ _m ∈ n.divisors.erase n, (1 : ℕ) + ∑ m ∈ n.divisors.erase n, ((HitStratum n m).card - 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_er]
        _ = ∑ m ∈ n.divisors.erase n, (1 + ((HitStratum n m).card - 1)) := (Finset.sum_add_distrib).symm
        _ = ∑ m ∈ n.divisors.erase n, (HitStratum n m).card := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have := hitStratum_card_pos hgt1 hm
              omega
    have hS_sub_sum : ∑ m ∈ S, ((HitStratum n m).card - 1) ≤
        ∑ m ∈ n.divisors.erase n, ((HitStratum n m).card - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.zero_le _)
    have htau : facTau fac = n.divisors.card := facTau_eq hf
    have hphi : facTotient fac = n.totient := facTotient_eq hf
    omega

end A381803.Case3
