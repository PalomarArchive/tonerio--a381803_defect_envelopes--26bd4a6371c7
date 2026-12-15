module

public import Defect.Case3Core
public import Defect.Case2_16799

/-!
# Complete Ascending Prime-Factorization Enumeration for Case 3

Defines `dfsAsc` over `primes127` in ascending order using strictly monotonic blind-strata
and `max_pd` bounds plus closed-form zero-LCM 1-missing-prime bounds (`oneMissClosed`),
and proves `case3_in_resCase3`: EVERY `n` with `IsCase3 n` and `D n = 16799` is covered by
either `resCase3.1` (`q = 1`) or `resCase3.2` (`q > 127` prime in `[lo, hi]`).
-/

@[expose] public section

namespace A381803.Case3

open scoped BigOperators
open A381803.Strata
open A381803.Case2

def checkLeaf (u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt : ℕ) (fac : List (ℕ × ℕ))
    (acc1 : List (List (ℕ × ℕ))) (accg : List (List (ℕ × ℕ) × ℕ × ℕ)) :
    List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ) :=
  if rep_cnt ≥ 1 && omega ≥ 2 then
    let blind_phi := phi_rad * (sigma_K - K)
    let need_q1 := (omega ≥ 3 || rep_cnt ≥ 2) && (u - phi_u - (tau_u - 1) ≥ 16799)
    let need_qg := blind_phi * 130 ≤ 16799 + (tau_K - 1)
    if !need_q1 && !need_qg then (acc1, accg)
    else
      let om := oneMissClosed 1 1 fac
      let acc1' :=
        if need_q1 && (blind_phi + om.1 ≤ 16799 + (tau_K - 1)) then fac :: acc1 else acc1
      let a_univ := blind_phi + om.2
      let accg' :=
        if need_qg && (a_univ * 130 ≤ 16799 + (tau_K - 1)) then
          let hi := (16799 + (tau_K - 1)) / a_univ + 1
          let need := (16799 + 2 * tau_u - 1) - phi_u
          let step := u - phi_u
          let lo := max 131 ((need + step - 1) / step)
          if lo ≤ hi then (fac, lo, hi) :: accg else accg
        else accg
      (acc1', accg')
  else (acc1, accg)

def dfsLoop (p : ℕ)
    (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
      List (List (ℕ × ℕ)) → List (List (ℕ × ℕ) × ℕ × ℕ) →
      List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ))
    (u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt : ℕ) (fac : List (ℕ × ℕ))
    : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      List (List (ℕ × ℕ)) → List (List (ℕ × ℕ) × ℕ × ℕ) →
      List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ)
  | 0, _, _, _, _, _, _, acc1, accg => (acc1, accg)
  | fuel + 1, e, pe, k_pow, sig_k_p, phi_pe_v, phi_pe_div, acc1, accg =>
    let n_K := K * k_pow
    let n_sigma_K := sigma_K * sig_k_p
    let n_tau_K := tau_K * e
    let n_blind := n_phi_rad * (n_sigma_K - n_K)
    let n_pd := if rep_cnt == 0 then phi_u * phi_pe_div else max (max_pd * phi_pe_v) (phi_u * phi_pe_div)
    if n_blind > 16799 + (n_tau_K - 1) || n_pd > 16800 then (acc1, accg)
    else
      let r := cont (u * pe) (phi_u * phi_pe_v) n_pd n_phi_rad n_K n_sigma_K n_tau_K
        (tau_u * (e + 1)) (omega + 1) (rep_cnt + 1) ((p, e) :: fac) acc1 accg
      dfsLoop p cont u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt fac
        fuel (e + 1) (pe * p) (k_pow * p) (sig_k_p + k_pow * p) (phi_pe_v * p) (phi_pe_div * p) r.1 r.2

def dfsAsc : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
    List (List (ℕ × ℕ)) → List (List (ℕ × ℕ) × ℕ × ℕ) →
    List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ)
  | [], u, phi_u, _, phi_rad, K, sigma_K, tau_K, tau_u, omega, rep_cnt, fac, acc1, accg =>
    checkLeaf u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
  | p :: rest, u, phi_u, max_pd, phi_rad, K, sigma_K, tau_K, tau_u, omega, rep_cnt, fac, acc1, accg =>
    if rep_cnt == 0 && phi_u * (p - 1) > 16800 then (acc1, accg)
    else if rep_cnt ≥ 1 && max_pd * (p - 1) > 16800 then
      checkLeaf u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
    else
      let r0 := dfsAsc rest u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
      let n_phi_u := phi_u * (p - 1)
      let n_phi_rad := phi_rad * (p - 1)
      let r1 :=
        if rep_cnt == 0 then
          if n_phi_u ≤ 16800 then
            dfsAsc rest (u * p) n_phi_u 0 n_phi_rad K sigma_K tau_K (tau_u * 2) (omega + 1) 0 ((p, 1) :: fac) r0.1 r0.2
          else r0
        else
          let n_pd := max_pd * (p - 1)
          if n_pd ≤ 16800 && n_phi_rad * (sigma_K - K) ≤ 16799 + (tau_K - 1) then
            dfsAsc rest (u * p) n_phi_u n_pd n_phi_rad K sigma_K tau_K (tau_u * 2) (omega + 1) rep_cnt ((p, 1) :: fac) r0.1 r0.2
          else r0
      dfsLoop p (dfsAsc rest) u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt fac
        16 2 (p * p) p (1 + p) (p * (p - 1)) (p - 1) r1.1 r1.2

def resCase3 : List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ) :=
  dfsAsc primes127 1 1 0 1 1 1 1 1 0 0 [] [] []

/-! ### Monotonicity of Accumulators -/

private theorem checkLeaf_mono {u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt : ℕ}
    {fac : List (ℕ × ℕ)} {acc1 : List (List (ℕ × ℕ))} {accg : List (List (ℕ × ℕ) × ℕ × ℕ)} :
    (∀ x ∈ acc1, x ∈ (checkLeaf u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg).1) ∧
    (∀ y ∈ accg, y ∈ (checkLeaf u phi_u phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg).2) := by
  dsimp only [checkLeaf]
  split_ifs
  all_goals constructor
  all_goals intro z hz
  all_goals simp [hz]

private theorem dfsLoop_mono {p : ℕ}
    {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
      List (List (ℕ × ℕ)) → List (List (ℕ × ℕ) × ℕ × ℕ) →
      List (List (ℕ × ℕ)) × List (List (ℕ × ℕ) × ℕ × ℕ)}
    (hcont : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 f c1 cg,
      (∀ x ∈ c1, x ∈ (cont a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 f c1 cg).1) ∧
      (∀ y ∈ cg, y ∈ (cont a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 f c1 cg).2))
    {u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt : ℕ} {fac : List (ℕ × ℕ)} :
    ∀ fuel e pe k_pow sig_k_p phi_pe_v phi_pe_div acc1 accg,
      (∀ x ∈ acc1, x ∈ (dfsLoop p cont u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt fac
        fuel e pe k_pow sig_k_p phi_pe_v phi_pe_div acc1 accg).1) ∧
      (∀ y ∈ accg, y ∈ (dfsLoop p cont u phi_u max_pd n_phi_rad K sigma_K tau_K tau_u omega rep_cnt fac
        fuel e pe k_pow sig_k_p phi_pe_v phi_pe_div acc1 accg).2) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; exact ⟨fun _ h => h, fun _ h => h⟩
  | succ f ih =>
    intro e pe k_pow sig_k_p phi_pe_v phi_pe_div acc1 accg
    simp only [dfsLoop]
    set n_pd := if rep_cnt == 0 then phi_u * phi_pe_div else max (max_pd * phi_pe_v) (phi_u * phi_pe_div)
    by_cases hbrk : (decide (n_phi_rad * (sigma_K * sig_k_p - K * k_pow) > 16799 + (tau_K * e - 1)) ||
        decide (n_pd > 16800)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hbrk h)]
      exact ⟨fun _ h => h, fun _ h => h⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hbrk)]
      set r := cont (u * pe) (phi_u * phi_pe_v) n_pd n_phi_rad (K * k_pow) (sigma_K * sig_k_p) (tau_K * e)
        (tau_u * (e + 1)) (omega + 1) (rep_cnt + 1) ((p, e) :: fac) acc1 accg
      have h1 := hcont (u * pe) (phi_u * phi_pe_v) n_pd n_phi_rad (K * k_pow) (sigma_K * sig_k_p) (tau_K * e)
        (tau_u * (e + 1)) (omega + 1) (rep_cnt + 1) ((p, e) :: fac) acc1 accg
      have h2 := ih (e + 1) (pe * p) (k_pow * p) (sig_k_p + k_pow * p) (phi_pe_v * p) (phi_pe_div * p) r.1 r.2
      exact ⟨fun x hx => h2.1 x (h1.1 x hx), fun y hy => h2.2 y (h1.2 y hy)⟩

private theorem dfsAsc_mono : ∀ ps u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg,
    (∀ x ∈ acc1, x ∈ (dfsAsc ps u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg).1) ∧
    (∀ y ∈ accg, y ∈ (dfsAsc ps u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg).2) := by
  intro ps
  induction ps with
  | nil =>
    intro u phi_u _ phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
    exact checkLeaf_mono
  | cons p rest ih =>
    intro u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
    simp only [dfsAsc]
    by_cases hc0 : (rep_cnt == 0 && decide (phi_u * (p - 1) > 16800)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc0 h)]
      exact ⟨fun _ h => h, fun _ h => h⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc0)]
      by_cases hc1 : (decide (rep_cnt ≥ 1) && decide (max_pd * (p - 1) > 16800)) = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h)]
        exact checkLeaf_mono
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1)]
        set r0 := dfsAsc rest u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
        have h0 := ih u phi_u max_pd phi_rad K sigma_K tau_K tau_u omega rep_cnt fac acc1 accg
        set r1 := if rep_cnt == 0 then
            if phi_u * (p - 1) ≤ 16800 then
              dfsAsc rest (u * p) (phi_u * (p - 1)) 0 (phi_rad * (p - 1)) K sigma_K tau_K (tau_u * 2) (omega + 1) 0 ((p, 1) :: fac) r0.1 r0.2
            else r0
          else
            if max_pd * (p - 1) ≤ 16800 && phi_rad * (p - 1) * (sigma_K - K) ≤ 16799 + (tau_K - 1) then
              dfsAsc rest (u * p) (phi_u * (p - 1)) (max_pd * (p - 1)) (phi_rad * (p - 1)) K sigma_K tau_K (tau_u * 2) (omega + 1) rep_cnt ((p, 1) :: fac) r0.1 r0.2
            else r0
        have h1 : (∀ x ∈ r0.1, x ∈ r1.1) ∧ (∀ y ∈ r0.2, y ∈ r1.2) := by
          dsimp only [r1]
          split_ifs
          · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _
          · exact ⟨fun _ h => h, fun _ h => h⟩
          · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _
          · exact ⟨fun _ h => h, fun _ h => h⟩
        have h2 := dfsLoop_mono (p := p) ih
          (u := u) (phi_u := phi_u) (max_pd := max_pd) (n_phi_rad := phi_rad * (p - 1))
          (K := K) (sigma_K := sigma_K) (tau_K := tau_K) (tau_u := tau_u) (omega := omega) (rep_cnt := rep_cnt) (fac := fac)
          16 2 (p * p) p (1 + p) (p * (p - 1)) (p - 1) r1.1 r1.2
        exact ⟨fun x hx => h2.1 x (h1.1 x (h0.1 x hx)), fun y hy => h2.2 y (h1.2 y (h0.2 y hy))⟩

private theorem facProd_factorization {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∀ pe ∈ fac, (facProd fac).factorization pe.1 = pe.2 := by
  induction fac with
  | nil => intro _ h; simp at h
  | cons x rest ih =>
    rcases x with ⟨px, ex⟩
    intro pe hpe
    have hx := hf.1 (px, ex) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun y hy => hf.1 y (List.mem_cons.mpr (.inr hy)), (List.nodup_cons.mp hf.2).2⟩
    have hnot : px ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
    simp only [facProd]
    rw [Nat.factorization_mul (Nat.ne_of_gt (pow_pos hx.1.pos ex)) (Nat.ne_of_gt (facProd_pos hrest)),
        Finsupp.add_apply, hx.1.factorization_pow]
    rcases List.mem_cons.mp hpe with rfl | hxr
    · have hnd : ¬(px ∣ facProd rest) := fun hd => by
        obtain ⟨y, hy, rfl⟩ := mem_primesOfFac rest (fun z hz => (hrest.1 z hz).1) px hx.1 hd
        exact hnot (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · have hne : px ≠ pe.1 := fun h => hnot (h ▸ List.mem_map.mpr ⟨pe, hxr, rfl⟩)
      rw [Finsupp.single_eq_of_ne hne.symm, zero_add]
      exact ih hrest pe hxr

/-! ### Completeness of `checkLeaf`, `dfsLoop`, and `dfsAsc` -/

private theorem checkLeaf_complete {u q : ℕ} {fac : List (ℕ × ℕ)}
    (hf : ValidFac fac) (hu : facProd fac = u)
    (hrep_ex : ∃ p, p.Prime ∧ p ^ 2 ∣ u)
    (htwo : ∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ∣ u ∧ p₂ ∣ u)
    (hq_case : q = 1 ∨ (q.Prime ∧ 127 < q))
    (hu_smooth : ∀ p, p.Prime → p ∣ u → p ≤ 127)
    (hq1_c3 : q = 1 → IsCase3 u)
    (hD : D (u * q) = 16799)
    {omega rep_cnt : ℕ}
    (homega : omega = fac.length)
    (hrep : rep_cnt = (fac.filter (fun pe => decide (2 ≤ pe.2))).length)
    {acc1 accg} :
    (q = 1 ∧ fac ∈ (checkLeaf u (facTotient fac) (facPhiRad fac) (facK fac) (facSigmaK fac)
        (facTauK fac) (facTau fac) omega rep_cnt fac acc1 accg).1) ∨
    (∃ lo hi, q.Prime ∧ 127 < q ∧ lo ≤ q ∧ q ≤ hi ∧
      (fac, lo, hi) ∈ (checkLeaf u (facTotient fac) (facPhiRad fac) (facK fac) (facSigmaK fac)
        (facTauK fac) (facTau fac) omega rep_cnt fac acc1 accg).2) := by
  have hu_pos : 0 < u := hu ▸ facProd_pos hf
  have hphi_eq : facTotient fac = u.totient := hu ▸ facTotient_eq hf
  have htau_eq : facTau fac = u.divisors.card := hu ▸ facTau_eq hf
  -- Show rep_cnt ≥ 1
  have hrep_ge1 : 1 ≤ rep_cnt := by
    rcases hrep_ex with ⟨p, hp, hp2⟩
    have hpu : p ∣ facProd fac := hu ▸ dvd_trans (dvd_pow_self p (by decide)) hp2
    obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) p hp hpu
    have hge2 : 2 ≤ pe.2 := by
      have hfac_p : (facProd fac).factorization pe.1 = pe.2 := facProd_factorization hf pe hpe
      have hle := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp.pos 2)) (Nat.ne_of_gt hu_pos)).mpr hp2 pe.1
      rw [← hu, hfac_p] at hle
      simpa [hp.factorization] using hle
    have hmem_f : pe ∈ fac.filter (fun x => decide (2 ≤ x.2)) :=
      List.mem_filter.mpr ⟨hpe, decide_eq_true_eq.mpr hge2⟩
    rw [hrep]
    exact List.length_pos_of_mem hmem_f
  -- Show omega ≥ 2
  have homega_ge2 : 2 ≤ omega := by
    rcases htwo with ⟨p₁, p₂, hp₁, hp₂, hne, hp₁u, hp₂u⟩
    obtain ⟨pe₁, hpe₁, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) p₁ hp₁ (hu ▸ hp₁u)
    obtain ⟨pe₂, hpe₂, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) p₂ hp₂ (hu ▸ hp₂u)
    have hne_pe : pe₁ ≠ pe₂ := fun h => hne (congrArg Prod.fst h)
    rw [homega]
    cases hfac : fac with
    | nil => rw [hfac] at hpe₁; simp at hpe₁
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hfac] at hpe₁ hpe₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe₁ hpe₂
        exact absurd (hpe₁.trans hpe₂.symm) hne_pe
      | cons b tl => simp
  have hcond_top : (decide (rep_cnt ≥ 1) && decide (omega ≥ 2)) = true := by
    simp [hrep_ge1, homega_ge2]
  have hu_gt1 : 1 < u := by
    rcases hrep_ex with ⟨p, hp, hp2⟩
    have h4 : 4 ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hp.two_le hp.two_le
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_trans h4 (Nat.le_of_dvd hu_pos hp2))
  dsimp only [checkLeaf]
  simp only [hcond_top, ↓reduceIte]
  rcases hq_case with rfl | ⟨hq, hq_gt127⟩
  · -- q = 1
    left
    rw [mul_one] at hD
    have hc3 := hq1_c3 rfl
    have hor : omega ≥ 3 ∨ rep_cnt ≥ 2 := by
      by_contra hnot
      push Not at hnot
      have hlen2 : fac.length = 2 := by omega
      have hrc1 : (fac.filter (fun pe => decide (2 ≤ pe.2))).length = 1 := by omega
      cases hfac : fac with
      | nil => rw [hfac] at hlen2; simp at hlen2
      | cons a rest =>
        cases rest with
        | nil => rw [hfac] at hlen2; simp at hlen2
        | cons b tl =>
          cases tl with
          | cons _ _ => rw [hfac] at hlen2; simp at hlen2
          | nil =>
            rw [hfac] at hf hu hrc1
            have ha := hf.1 a List.mem_cons_self
            have hb := hf.1 b (List.mem_cons.mpr (.inr List.mem_cons_self))
            have hab : a.1 ≠ b.1 := by
              have hnd := hf.2; simp at hnd; exact hnd
            simp only [facProd, mul_one] at hu
            by_cases ha2 : 2 ≤ a.2
            · have hb1 : b.2 = 1 := by
                by_contra hbne
                have hb2 : 2 ≤ b.2 := by have := hb.2; omega
                simp [ha2, hb2] at hrc1
              rw [hb1, pow_one] at hu
              exact hc3.2.2.2 a.1 b.1 a.2 ha.1 hb.1 hab ha2 hu.symm
            · have hb2 : 2 ≤ b.2 := by
                by_contra hbn2
                simp [ha2, hbn2] at hrc1
              have ha1 : a.2 = 1 := by have := ha.2; omega
              rw [ha1, pow_one, mul_comm] at hu
              exact hc3.2.2.2 b.1 a.1 b.2 hb.1 ha.1 hab.symm hb2 hu.symm
    have hub := trivial_D_ub hu_gt1
    rw [hD, ← hphi_eq, ← htau_eq] at hub
    have hneed_q1 : ((decide (omega ≥ 3) || decide (rep_cnt ≥ 2)) &&
        decide (u - facTotient fac - (facTau fac - 1) ≥ 16799)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hor, by omega⟩
    have hlb := oneMissClosed_q1_le_D hf (hu.symm ▸ hu_gt1)
    rw [hu, hD] at hlb
    have hlb_b : decide (facPhiRad fac * (facSigmaK fac - facK fac) + (oneMissClosed 1 1 fac).1 ≤
        16799 + (facTauK fac - 1)) = true := decide_eq_true_eq.mpr hlb
    simp only [hneed_q1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, hlb_b, List.mem_cons, true_or, and_self]
  · -- q > 127 prime
    right
    have hq131 : 131 ≤ q := by
      rcases (show q = 128 ∨ q = 129 ∨ q = 130 ∨ 131 ≤ q by omega) with rfl | rfl | rfl | h
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact h
    have hqnd : ¬(q ∣ facProd fac) := fun hd => by
      have := hu_smooth q hq (hu ▸ hd); omega
    have hcop_uq : Nat.Coprime u q := (hq.coprime_iff_not_dvd.mpr (hu ▸ hqnd)).symm
    have hlb_all := oneMissClosed_qgt_le_D hf hq (by omega) hqnd
    rw [hu, hD] at hlb_all
    set blind_phi := facPhiRad fac * (facSigmaK fac - facK fac)
    set a_univ := blind_phi + (oneMissClosed 1 1 fac).2
    have ha_130 : a_univ * 130 ≤ 16799 + (facTauK fac - 1) :=
      Nat.le_trans (Nat.mul_le_mul_left a_univ (by omega : 130 ≤ q - 1)) hlb_all
    have hblind_130 : blind_phi * 130 ≤ 16799 + (facTauK fac - 1) :=
      Nat.le_trans (Nat.mul_le_mul_right 130 (Nat.le_add_right _ _)) ha_130
    have ha_pos : 0 < a_univ := by
      have hblind_pos : 0 < blind_phi := by
        have h1 : facPhiRad fac * (facSigmaK fac - facK fac) = ∑ m ∈ blindDivs fac, m.totient :=
          (blindDivs_sum_totient hf).symm
        rcases hrep_ex with ⟨p, hp, hp2⟩
        have hpu : p ∣ facProd fac := hu ▸ dvd_trans (dvd_pow_self p (by decide)) hp2
        have hdiv_mem : u / p ∈ blindDivs fac := by
          unfold blindDivs
          rw [Finset.mem_erase, mem_fullDivs hf]
          refine ⟨by rw [hu]; exact Nat.ne_of_lt (Nat.div_lt_self hu_pos hp.one_lt),
            hu.symm ▸ Nat.div_dvd_of_dvd (hu.symm ▸ hpu), fun pe hpe => ?_⟩
          by_cases hpep : pe.1 = p
          · rw [hpep]
            rcases hp2 with ⟨c, hc⟩
            exact ⟨c, by rw [hc, pow_two, mul_assoc, Nat.mul_div_right _ hp.pos]⟩
          · have hcop_p : Nat.Coprime pe.1 p := (Nat.coprime_primes (hf.1 pe hpe).1 hp).mpr hpep
            have hpe_u : pe.1 ∣ u := hu ▸ (((mem_fullDivs hf (facProd fac)).mp (facProd_mem_fullDivs hf)).2 pe hpe)
            have hmul : p * (u / p) = u := Nat.mul_div_cancel' (hu.symm ▸ hpu)
            exact hcop_p.dvd_of_dvd_mul_left (hmul.symm ▸ hpe_u)
        have hterm_pos : 0 < (u / p).totient := Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hu_pos (hu.symm ▸ hpu)) hp.pos)
        have hle := Finset.single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) hdiv_mem
        show 0 < facPhiRad fac * (facSigmaK fac - facK fac)
        omega
      omega
    have hq_le_hi : q ≤ (16799 + (facTauK fac - 1)) / a_univ + 1 := by
      have hdiv : q - 1 ≤ (16799 + (facTauK fac - 1)) / a_univ := by
        rw [Nat.le_div_iff_mul_le ha_pos, mul_comm]
        exact hlb_all
      omega
    -- Lower bound lo ≤ q from trivial_D_ub on u * q
    have hq_gt1 : 1 < u * q := Nat.lt_of_lt_of_le hu_gt1 (Nat.le_mul_of_pos_right u hq.pos)
    have hub_uq := trivial_D_ub hq_gt1
    rw [hD, Nat.totient_mul hcop_uq, Nat.totient_prime hq, ← hphi_eq] at hub_uq
    have htau_uq : (u * q).divisors.card = 2 * facTau fac := by
      have hf_uq : ValidFac ((q, 1) :: fac) := by
        refine ⟨fun pe hpe => ?_, ?_⟩
        · rcases List.mem_cons.mp hpe with rfl | htail
          · exact ⟨hq, Nat.zero_lt_one⟩
          · exact hf.1 pe htail
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, hf.2⟩
          rcases List.mem_map.mp hmem with ⟨pe, hpe, hqeq⟩
          have hqeq' : pe.1 = q := hqeq
          exact hqnd (hqeq' ▸ (((mem_fullDivs hf (facProd fac)).mp (facProd_mem_fullDivs hf)).2 pe hpe))
      have ht := facTau_eq hf_uq
      simp only [facTau, facProd, pow_one, hu, mul_comm q u] at ht
      exact ht.symm
    rw [htau_uq] at hub_uq
    have hphi_lt_u : facTotient fac < u := by
      rw [hphi_eq]; exact Nat.totient_lt u hu_gt1
    have hstep_pos : 0 < u - facTotient fac := by omega
    have hmul_lb : (16799 + 2 * facTau fac - 1) - facTotient fac ≤ (u - facTotient fac) * q := by
      have h1 : (u - facTotient fac) * q + facTotient fac * q = u * q := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hphi_lt_u)]
      have h2 : facTotient fac * (q - 1) + facTotient fac = facTotient fac * q := by
        calc facTotient fac * (q - 1) + facTotient fac
            = facTotient fac * ((q - 1) + 1) := by ring
          _ = facTotient fac * q := congrArg (facTotient fac * ·) (by omega)
      omega
    set need := (16799 + 2 * facTau fac - 1) - facTotient fac
    set step := u - facTotient fac
    set lo := max 131 ((need + step - 1) / step)
    set hi := (16799 + (facTauK fac - 1)) / a_univ + 1
    have hlo_le_q : lo ≤ q := by
      have hceil : (need + step - 1) / step ≤ q := by
        rw [Nat.div_le_iff_le_mul_add_pred hstep_pos]
        omega
      simp only [lo, max_le_iff]
      exact ⟨hq131, hceil⟩
    have hlo_le_hi : lo ≤ hi := Nat.le_trans hlo_le_q hq_le_hi
    refine ⟨lo, hi, hq, hq_gt127, hlo_le_q, hq_le_hi, ?_⟩
    have hneed_qg : decide (blind_phi * 130 ≤ 16799 + (facTauK fac - 1)) = true :=
      decide_eq_true_eq.mpr hblind_130
    have ha_b : decide (a_univ * 130 ≤ 16799 + (facTauK fac - 1)) = true := decide_eq_true_eq.mpr ha_130
    simp only [hneed_qg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, ha_b, hlo_le_hi, List.mem_cons, true_or]

private theorem dfsAsc_complete_aux (u q : ℕ)
    (hu_pos : 0 < u)
    (hrep_ex : ∃ p, p.Prime ∧ p ^ 2 ∣ u)
    (htwo : ∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ∣ u ∧ p₂ ∣ u)
    (hq_case : q = 1 ∨ (q.Prime ∧ 127 < q))
    (hu_smooth : ∀ p, p.Prime → p ∣ u → p ≤ 127)
    (hrb : ∀ p, p.Prime → p ^ 2 ∣ u → (u / p).totient * q.totient ≤ 16800)
    (hq1_c3 : q = 1 → IsCase3 u)
    (hD : D (u * q) = 16799) :
    ∀ (ps : List ℕ),
      ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p.Prime) →
      ∀ (fac : List (ℕ × ℕ)) (v max_pd : ℕ) (acc1 accg),
        ValidFac fac →
        (∀ pe ∈ fac, ∀ p ∈ ps, pe.1 < p) →
        u = facProd fac * v →
        0 < v →
        (∀ r, r.Prime → r ∣ v → r ∈ ps) →
        (0 < (fac.filter (fun pe => decide (2 ≤ pe.2))).length →
          ∃ r, r.Prime ∧ r ^ 2 ∣ facProd fac ∧ max_pd = (facProd fac / r).totient) →
        let res := dfsAsc ps (facProd fac) (facTotient fac) max_pd (facPhiRad fac)
          (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac)
          fac.length (fac.filter (fun pe => decide (2 ≤ pe.2))).length fac acc1 accg
        (q = 1 ∧ ∃ fac' ∈ res.1, ValidFac fac' ∧ facProd fac' = u) ∨
        (∃ fac' lo hi, q.Prime ∧ 127 < q ∧ lo ≤ q ∧ q ≤ hi ∧
          (fac', lo, hi) ∈ res.2 ∧ ValidFac fac' ∧ facProd fac' = u) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ fac v max_pd acc1 accg hf _ huv hvpos hv_ps _
    have hv1 : v = 1 := by
      by_contra hne
      obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd hne
      exact absurd (hv_ps r hr hrv) (by simp)
    rw [hv1, mul_one] at huv
    simp only [dfsAsc]
    rcases checkLeaf_complete hf huv.symm hrep_ex htwo hq_case hu_smooth hq1_c3 hD rfl rfl
        (acc1 := acc1) (accg := accg) with ⟨hq1, hmem⟩ | ⟨lo, hi, hq, hq127, hlo, hhi, hmem⟩
    · exact .inl ⟨hq1, fac, huv ▸ hmem, hf, huv.symm⟩
    · exact .inr ⟨fac, lo, hi, hq, hq127, hlo, hhi, huv ▸ hmem, hf, huv.symm⟩
  | cons p rest ih =>
    intro hpair hpr_ps fac v max_pd acc1 accg hf hlt_fac huv hvpos hv_ps hmax_pd
    have hp : p.Prime := hpr_ps p List.mem_cons_self
    have hpair_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hlt_rest : ∀ r ∈ rest, p < r := (List.pairwise_cons.mp hpair).1
    have hpr_rest : ∀ r ∈ rest, r.Prime := fun r hr => hpr_ps r (List.mem_cons.mpr (.inr hr))
    have hq_tot_pos : 0 < q.totient := Nat.totient_pos.mpr (by
      rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos)
    have hcop_uv : Nat.Coprime (facProd fac) v :=
      Nat.coprime_of_dvd fun r hr hrf hrv => by
        obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) r hr hrf
        have hlt := hlt_fac pe hpe pe.1 (hv_ps pe.1 hr hrv)
        omega
    set rep_cnt := (fac.filter (fun pe => decide (2 ≤ pe.2))).length
    -- Helper: if rep_cnt == 0, then phi_u * (p - 1) ≤ 16800
    have hno_prune0 : rep_cnt = 0 → facTotient fac * (p - 1) ≤ 16800 := by
      intro hrc0
      rcases hrep_ex with ⟨r, hr, hr2⟩
      have hr_nd_fac : ¬(r ∣ facProd fac) := by
        intro hrf
        obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) r hr hrf
        have hge2 : 2 ≤ pe.2 := by
          have hfp : (facProd fac).factorization pe.1 = pe.2 := facProd_factorization hf pe hpe
          have hp_nd_v : Nat.Coprime (pe.1 ^ 2) v :=
            (hr.coprime_iff_not_dvd.mpr fun hrv => by
              have := Nat.dvd_gcd hrf hrv; rw [hcop_uv.gcd_eq_one] at this; exact hr.not_dvd_one this).pow_left 2
          have hr2_f : pe.1 ^ 2 ∣ facProd fac := hp_nd_v.dvd_of_dvd_mul_right (huv ▸ hr2)
          have hle := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hr.pos 2)) (Nat.ne_of_gt (facProd_pos hf))).mpr hr2_f pe.1
          rw [hfp] at hle; simpa [hr.factorization] using hle
        have hpos : 0 < rep_cnt := List.length_pos_of_mem (List.mem_filter.mpr ⟨hpe, decide_eq_true_eq.mpr hge2⟩)
        omega
      have hr2_v : r ^ 2 ∣ v := ((hr.coprime_iff_not_dvd.mpr hr_nd_fac).pow_left 2).dvd_of_dvd_mul_left (huv ▸ hr2)
      have hrv : r ∣ v := dvd_trans (dvd_pow_self r (by decide)) hr2_v
      have hr_ge_p : p ≤ r := by
        rcases List.mem_cons.mp (hv_ps r hr hrv) with rfl | hrest_m
        · exact le_refl _
        · exact Nat.le_of_lt (hlt_rest r hrest_m)
      have hrb_r := hrb r hr hr2
      have hdiv_eq : u / r = facProd fac * (v / r) := by rw [huv, Nat.mul_div_assoc _ hrv]
      have hcop_fv : Nat.Coprime (facProd fac) (v / r) := hcop_uv.coprime_dvd_right (Nat.div_dvd_of_dvd hrv)
      rw [hdiv_eq, Nat.totient_mul hcop_fv, ← facTotient_eq hf] at hrb_r
      have hr_dvd_vr : r ∣ v / r := by
        rcases hr2_v with ⟨c, hc⟩
        exact ⟨c, by rw [hc, pow_two, mul_assoc, Nat.mul_div_right _ hr.pos]⟩
      have hvr_pos : 0 < v / r := Nat.div_pos (Nat.le_of_dvd hvpos hrv) hr.pos
      have htot_vr : r - 1 ≤ (v / r).totient := by
        have := totient_le_of_dvd hvr_pos hr_dvd_vr
        rwa [Nat.totient_prime hr] at this
      have h1 : facTotient fac * (p - 1) ≤ facTotient fac * (v / r).totient :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : facTotient fac * (v / r).totient ≤ facTotient fac * (v / r).totient * q.totient :=
        Nat.le_mul_of_pos_right _ hq_tot_pos
      omega
    -- Unfold dfsAsc
    simp only [dfsAsc]
    have hcond0 : (rep_cnt == 0 && decide (facTotient fac * (p - 1) > 16800)) = false := by
      by_cases h0 : rep_cnt = 0
      · have hle := hno_prune0 h0
        simp [h0, Nat.not_lt.mpr hle]
      · simp [beq_false_of_ne h0]
    rw [hcond0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hstop : rep_cnt ≥ 1 ∧ max_pd * (p - 1) > 16800
    · -- Early stop! Show v = 1!
      have hcond1 : (decide (rep_cnt ≥ 1) && decide (max_pd * (p - 1) > 16800)) = true := by
        simp [hstop.1, hstop.2]
      rw [hcond1]; simp only [↓reduceIte]
      have hv1 : v = 1 := by
        by_contra hne
        obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd hne
        have hr_ge_p : p ≤ r := by
          rcases List.mem_cons.mp (hv_ps r hr hrv) with rfl | hrm
          · exact le_refl _
          · exact Nat.le_of_lt (hlt_rest r hrm)
        obtain ⟨r₀, hr₀, hr₀2, hmpd⟩ := hmax_pd hstop.1
        have hr₀2_u : r₀ ^ 2 ∣ u := huv ▸ dvd_mul_of_dvd_left hr₀2 v
        have hr₀_f : r₀ ∣ facProd fac := dvd_trans (dvd_pow_self r₀ (by decide)) hr₀2
        have hrb0 := hrb r₀ hr₀ hr₀2_u
        have hdiv_eq : u / r₀ = (facProd fac / r₀) * v := by
          rw [huv, mul_comm (facProd fac) v, Nat.mul_div_assoc v hr₀_f, mul_comm]
        have hcop_div : Nat.Coprime (facProd fac / r₀) v := hcop_uv.coprime_dvd_left (Nat.div_dvd_of_dvd hr₀_f)
        rw [hdiv_eq, Nat.totient_mul hcop_div, ← hmpd] at hrb0
        have hv_tot : p - 1 ≤ v.totient := by
          have := totient_le_of_dvd hvpos hrv
          rw [Nat.totient_prime hr] at this
          omega
        have h1 : max_pd * (p - 1) ≤ max_pd * v.totient := Nat.mul_le_mul_left _ hv_tot
        have h2 : max_pd * v.totient ≤ max_pd * v.totient * q.totient := Nat.le_mul_of_pos_right _ hq_tot_pos
        omega
      rw [hv1, mul_one] at huv
      rcases checkLeaf_complete hf huv.symm hrep_ex htwo hq_case hu_smooth hq1_c3 hD rfl rfl
          (acc1 := acc1) (accg := accg) with ⟨hq1, hmem⟩ | ⟨lo, hi, hq, hq127, hlo, hhi, hmem⟩
      · exact .inl ⟨hq1, fac, huv ▸ hmem, hf, huv.symm⟩
      · exact .inr ⟨fac, lo, hi, hq, hq127, hlo, hhi, huv ▸ hmem, hf, huv.symm⟩
    · -- Continue recursing on e = v.factorization p
      have hcond1 : (decide (rep_cnt ≥ 1) && decide (max_pd * (p - 1) > 16800)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : rep_cnt ≥ 1
        · right; exact fun h2 => hstop ⟨h1, h2⟩
        · left; exact h1
      rw [hcond1]; simp only [Bool.false_eq_true, ↓reduceIte]
      set e := v.factorization p
      set v' := v / p ^ e
      have hpe_dvd : p ^ e ∣ v := Nat.ordProj_dvd v p
      have hv_eq : p ^ e * v' = v := Nat.mul_div_cancel' hpe_dvd
      have hv'_pos : 0 < v' := Nat.pos_of_mul_pos_left (hv_eq ▸ hvpos)
      have hp_nd_v' : ¬(p ∣ v') := by
        have hc := Nat.coprime_ordCompl hp (Nat.ne_of_gt hvpos)
        exact hp.coprime_iff_not_dvd.mp hc
      have hv'_rest : ∀ r, r.Prime → r ∣ v' → r ∈ rest := by
        intro r hr hrv'
        have hrv : r ∣ v := dvd_trans hrv' ⟨p ^ e, by rw [mul_comm, hv_eq]⟩
        rcases List.mem_cons.mp (hv_ps r hr hrv) with rfl | hrm
        · exact absurd hrv' hp_nd_v'
        · exact hrm
      -- Monotonicity wrappers to transport membership across the 3 branches (e = 0, e = 1, e ≥ 2)
      set r0 := dfsAsc rest (facProd fac) (facTotient fac) max_pd (facPhiRad fac) (facK fac)
        (facSigmaK fac) (facTauK fac) (facTau fac) fac.length rep_cnt fac acc1 accg
      set r1 := if rep_cnt == 0 then
          if facTotient fac * (p - 1) ≤ 16800 then
            dfsAsc rest (facProd fac * p) (facTotient fac * (p - 1)) 0 (facPhiRad fac * (p - 1))
              (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac * 2) (fac.length + 1) 0 ((p, 1) :: fac) r0.1 r0.2
          else r0
        else
          if max_pd * (p - 1) ≤ 16800 && facPhiRad fac * (p - 1) * (facSigmaK fac - facK fac) ≤ 16799 + (facTauK fac - 1) then
            dfsAsc rest (facProd fac * p) (facTotient fac * (p - 1)) (max_pd * (p - 1)) (facPhiRad fac * (p - 1))
              (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac * 2) (fac.length + 1) rep_cnt ((p, 1) :: fac) r0.1 r0.2
          else r0
      have hmono_1 : (∀ x ∈ r0.1, x ∈ r1.1) ∧ (∀ y ∈ r0.2, y ∈ r1.2) := by
        dsimp only [r1]
        split_ifs
        · exact dfsAsc_mono rest _ _ _ _ _ _ _ _ _ _ _ _ _
        · exact ⟨fun _ h => h, fun _ h => h⟩
        · exact dfsAsc_mono rest _ _ _ _ _ _ _ _ _ _ _ _ _
        · exact ⟨fun _ h => h, fun _ h => h⟩
      have hmono_2 := dfsLoop_mono (p := p) (dfsAsc_mono rest)
        (u := facProd fac) (phi_u := facTotient fac) (max_pd := max_pd) (n_phi_rad := facPhiRad fac * (p - 1))
        (K := facK fac) (sigma_K := facSigmaK fac) (tau_K := facTauK fac) (tau_u := facTau fac)
        (omega := fac.length) (rep_cnt := rep_cnt) (fac := fac)
        16 2 (p * p) p (1 + p) (p * (p - 1)) (p - 1) r1.1 r1.2
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · -- Branch e = 0: v' = v
        have hv'eq : v' = v := by simp [v', he0]
        have hlt_fac_r : ∀ pe ∈ fac, ∀ r ∈ rest, pe.1 < r :=
          fun pe hpe r hr => hlt_fac pe hpe r (List.mem_cons.mpr (.inr hr))
        rcases ih hpair_rest hpr_rest fac v max_pd acc1 accg hf hlt_fac_r huv hvpos (hv'eq ▸ hv'_rest) hmax_pd
          with ⟨hq1, fac', hmem, hvf', hpf'⟩ | ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmem, hvf', hpf'⟩
        · exact .inl ⟨hq1, fac', hmono_2.1 fac' (hmono_1.1 fac' hmem), hvf', hpf'⟩
        · exact .inr ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmono_2.2 _ (hmono_1.2 _ hmem), hvf', hpf'⟩
      · -- e ≥ 1: build ValidFac ((p, e) :: fac)
        have hp_not_fac : p ∉ fac.map Prod.fst := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨pe, hpe, rfl⟩
          have := hlt_fac pe hpe pe.1 List.mem_cons_self; omega
        have hf_new : ValidFac ((p, e) :: fac) := by
          refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hp_not_fac, hf.2⟩⟩
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact ⟨hp, hepos⟩
          · exact hf.1 x hxr
        have hlt_new : ∀ pe ∈ (p, e) :: fac, ∀ r ∈ rest, pe.1 < r := by
          intro pe hpe r hr
          rcases List.mem_cons.mp hpe with rfl | hxr
          · exact hlt_rest r hr
          · exact hlt_fac pe hxr r (List.mem_cons.mpr (.inr hr))
        have huv_new : u = facProd ((p, e) :: fac) * v' := by
          simp only [facProd]; rw [huv, ← hv_eq]; ring
        have hcop_new : Nat.Coprime (facProd ((p, e) :: fac)) v' :=
          Nat.coprime_of_dvd fun r hr hrf hrv => by
            obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac _ (fun x hx => (hf_new.1 x hx).1) r hr hrf
            have := hlt_new pe hpe pe.1 (hv'_rest pe.1 hr hrv); omega
        have hq_cop_new : Nat.Coprime (facProd ((p, e) :: fac)) q := by
          rcases hq_case with rfl | ⟨hq, hq127⟩
          · exact Nat.coprime_one_right _
          · exact (hq.coprime_iff_not_dvd.mpr fun hd => by
              have := hu_smooth q hq (huv_new ▸ dvd_mul_of_dvd_left hd v'); omega).symm
        rcases Nat.eq_or_lt_of_le hepos with he1 | he2
        · -- Branch e = 1
          have he1' : e = 1 := he1.symm
          have hfac_eqs :
              facProd ((p, 1) :: fac) = facProd fac * p ∧
              facTotient ((p, 1) :: fac) = facTotient fac * (p - 1) ∧
              facPhiRad ((p, 1) :: fac) = facPhiRad fac * (p - 1) ∧
              facK ((p, 1) :: fac) = facK fac ∧
              facSigmaK ((p, 1) :: fac) = facSigmaK fac ∧
              facTauK ((p, 1) :: fac) = facTauK fac ∧
              facTau ((p, 1) :: fac) = facTau fac * 2 ∧
              ((p, 1) :: fac).length = fac.length + 1 ∧
              (((p, 1) :: fac).filter (fun pe => decide (2 ≤ pe.2))).length = rep_cnt := by
            simp [facProd, facTotient, facPhiRad, facK, facSigmaK, facTauK, facTau, sigmaPow, rep_cnt, mul_comm]
          have hf1 : ValidFac ((p, 1) :: fac) := he1' ▸ hf_new
          have hlt1 : ∀ pe ∈ (p, 1) :: fac, ∀ r ∈ rest, pe.1 < r := he1' ▸ hlt_new
          have huv1 : u = facProd ((p, 1) :: fac) * v' := he1' ▸ huv_new
          by_cases hrc0 : rep_cnt = 0
          · have hphi_le : facTotient fac * (p - 1) ≤ 16800 := hno_prune0 hrc0
            have hinv : 0 < (((p, 1) :: fac).filter (fun pe => decide (2 ≤ pe.2))).length →
                ∃ r, r.Prime ∧ r ^ 2 ∣ facProd ((p, 1) :: fac) ∧ 0 = (facProd ((p, 1) :: fac) / r).totient := by
              rw [hfac_eqs.2.2.2.2.2.2.2.2, hrc0]; omega
            have hres := ih hpair_rest hpr_rest ((p, 1) :: fac) v' 0 r0.1 r0.2 hf1 hlt1 huv1 hv'_pos hv'_rest hinv
            have hr1_eq : r1 = dfsAsc rest (facProd fac * p) (facTotient fac * (p - 1)) 0
                (facPhiRad fac * (p - 1)) (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac * 2)
                (fac.length + 1) 0 ((p, 1) :: fac) r0.1 r0.2 := by
              dsimp only [r1]; simp [hrc0, hphi_le]
            rw [hfac_eqs.1, hfac_eqs.2.1, hfac_eqs.2.2.1, hfac_eqs.2.2.2.1, hfac_eqs.2.2.2.2.1,
                hfac_eqs.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.2.1,
                hfac_eqs.2.2.2.2.2.2.2.2, hrc0, ← hr1_eq] at hres
            rcases hres with ⟨hq1, fac', hmem, hvf', hpf'⟩ | ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmem, hvf', hpf'⟩
            · exact .inl ⟨hq1, fac', hmono_2.1 fac' hmem, hvf', hpf'⟩
            · exact .inr ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmono_2.2 _ hmem, hvf', hpf'⟩
          · -- rep_cnt ≥ 1, e = 1
            have hrc_pos : 0 < rep_cnt := by omega
            have hmpd_le : max_pd * (p - 1) ≤ 16800 := by omega
            have hblind_le : facPhiRad fac * (p - 1) * (facSigmaK fac - facK fac) ≤ 16799 + (facTauK fac - 1) := by
              have hgt1_uq : 1 < facProd ((p, 1) :: fac) * (v' * q) := by
                have : facProd ((p, 1) :: fac) * (v' * q) = u * q := by rw [← mul_assoc, ← huv1]
                rw [this]
                have h1 : 1 < u := by
                  rcases hrep_ex with ⟨r, hr, hr2⟩
                  have h4 : 4 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hr.two_le hr.two_le
                  exact Nat.lt_of_lt_of_le (by decide) (Nat.le_trans h4 (Nat.le_of_dvd hu_pos hr2))
                have hq_pos : 0 < q := by rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos
                exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right u hq_pos)
              have hcop_vq : Nat.Coprime (facProd ((p, 1) :: fac)) (v' * q) :=
                (he1' ▸ hcop_new).mul_right (he1' ▸ hq_cop_new)
              have hvq_pos : 0 < v' * q := Nat.mul_pos hv'_pos (by
                rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos)
              have hbl := blind_le_D hf1 hvq_pos hcop_vq hgt1_uq
              have hprod_eq : facProd ((p, 1) :: fac) * (v' * q) = u * q := by rw [← mul_assoc, ← huv1]
              rw [hprod_eq, hD, hfac_eqs.2.2.1, hfac_eqs.2.2.2.1, hfac_eqs.2.2.2.2.1, hfac_eqs.2.2.2.2.2.1] at hbl
              have htot_ge1 : 1 ≤ (v' * q).totient := Nat.totient_pos.mpr hvq_pos
              exact Nat.le_trans (Nat.le_mul_of_pos_right _ htot_ge1) hbl
            have hinv : 0 < (((p, 1) :: fac).filter (fun pe => decide (2 ≤ pe.2))).length →
                ∃ r, r.Prime ∧ r ^ 2 ∣ facProd ((p, 1) :: fac) ∧ max_pd * (p - 1) = (facProd ((p, 1) :: fac) / r).totient := by
              intro _
              obtain ⟨r₀, hr₀, hr₀2, hmpd⟩ := hmax_pd hrc_pos
              refine ⟨r₀, hr₀, by rw [hfac_eqs.1]; exact dvd_mul_of_dvd_left hr₀2 p, ?_⟩
              have hr₀_f : r₀ ∣ facProd fac := dvd_trans (dvd_pow_self r₀ (by decide)) hr₀2
              have hdiv_eq : facProd ((p, 1) :: fac) / r₀ = (facProd fac / r₀) * p := by
                rw [hfac_eqs.1, mul_comm (facProd fac) p, Nat.mul_div_assoc p hr₀_f, mul_comm]
              have hcop_rp : Nat.Coprime (facProd fac / r₀) p := by
                have hcf : Nat.Coprime (facProd fac) p := (coprime_head_facProd hf1).symm.coprime_dvd_right (by simp)
                exact hcf.coprime_dvd_left (Nat.div_dvd_of_dvd hr₀_f)
              rw [hdiv_eq, Nat.totient_mul hcop_rp, Nat.totient_prime hp, ← hmpd]
            have hres := ih hpair_rest hpr_rest ((p, 1) :: fac) v' (max_pd * (p - 1)) r0.1 r0.2 hf1 hlt1 huv1 hv'_pos hv'_rest hinv
            have hr1_eq : r1 = dfsAsc rest (facProd fac * p) (facTotient fac * (p - 1)) (max_pd * (p - 1))
                (facPhiRad fac * (p - 1)) (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac * 2)
                (fac.length + 1) rep_cnt ((p, 1) :: fac) r0.1 r0.2 := by
              dsimp only [r1]; simp [beq_false_of_ne hrc0, hmpd_le, hblind_le]
            rw [hfac_eqs.1, hfac_eqs.2.1, hfac_eqs.2.2.1, hfac_eqs.2.2.2.1, hfac_eqs.2.2.2.2.1,
                hfac_eqs.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.2.1,
                hfac_eqs.2.2.2.2.2.2.2.2, ← hr1_eq] at hres
            rcases hres with ⟨hq1, fac', hmem, hvf', hpf'⟩ | ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmem, hvf', hpf'⟩
            · exact .inl ⟨hq1, fac', hmono_2.1 fac' hmem, hvf', hpf'⟩
            · exact .inr ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmono_2.2 _ hmem, hvf', hpf'⟩
        · -- Branch e ≥ 2: handled by dfsLoop with fuel = 16!
          have he_ge2 : 2 ≤ e := by omega
          -- First prove e ≤ 16 (since p^(e-2)*(p-1) ≤ (u/p).totient ≤ 16800 and 2^15 = 32768 > 16800!)
          have he_le16 : e ≤ 16 := by
            by_contra hgt16
            have h17 : 17 ≤ e := by omega
            have hp2u : p ^ 2 ∣ u := huv_new ▸ dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p he_ge2) _) _
            have hrb_p := hrb p hp hp2u
            have hp_e1 : p ^ (e - 1) ∣ u / p := by
              have hpe_u : p ^ e ∣ u := huv_new ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
              rcases hpe_u with ⟨c, hc⟩
              have hsplit : p ^ e = p * p ^ (e - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hepos, pow_succ']
              exact ⟨c, by rw [hc, hsplit, mul_assoc, Nat.mul_div_right _ hp.pos]⟩
            have hup_pos : 0 < u / p := Nat.div_pos (Nat.le_of_dvd hu_pos (dvd_trans (dvd_pow_self p (by decide)) hp2u)) hp.pos
            have htot_le := totient_le_of_dvd hup_pos hp_e1
            rw [Nat.totient_prime_pow hp (by omega)] at htot_le
            have hpow : 2 ^ 15 ≤ p ^ (e - 1 - 1) * (p - 1) := by
              have h1 : 2 ^ 15 ≤ p ^ 15 := Nat.pow_le_pow_left hp.two_le 15
              have h2 : p ^ 15 ≤ p ^ (e - 1 - 1) := Nat.pow_le_pow_right hp.pos (by omega)
              have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
              exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_mul_of_pos_right _ h3)
            have h2 : (u / p).totient ≤ (u / p).totient * q.totient := Nat.le_mul_of_pos_right _ hq_tot_pos
            have h32768 : 2 ^ 15 = 32768 := by decide
            omega
          -- General helper: for ANY j with 2 ≤ j ≤ e, the loop step at exponent j does NOT break!
          have hstep_ok : ∀ j, 2 ≤ j → j ≤ e →
              let n_K := facK fac * p ^ (j - 1)
              let n_sig := facSigmaK fac * sigmaPow p (j - 1)
              let n_tauK := facTauK fac * j
              let n_pd := if rep_cnt == 0 then facTotient fac * (p ^ (j - 2) * (p - 1))
                          else max (max_pd * (p ^ (j - 1) * (p - 1))) (facTotient fac * (p ^ (j - 2) * (p - 1)))
              facPhiRad fac * (p - 1) * (n_sig - n_K) ≤ 16799 + (n_tauK - 1) ∧ n_pd ≤ 16800 := by
            intro j hj2 hje
            have hfj : ValidFac ((p, j) :: fac) := by
              refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hp_not_fac, hf.2⟩⟩
              rcases List.mem_cons.mp hx with rfl | hxr
              · exact ⟨hp, by omega⟩
              · exact hf.1 x hxr
            -- u * q = facProd ((p, j) :: fac) * (p ^ (e - j) * v' * q)
            -- Note: blind_le_D needs Coprime (facProd ((p, j) :: fac)) w — wait: if j < e, p divides p^(e-j)!
            -- So instead bound via blindDivs ((p, j) :: fac) ⊆ (u * q).divisors.erase (u * q) directly!
            -- Even simpler: EVERY d ∈ blindDivs ((p, j) :: fac) has d * (p ^ (e - j) * v' * q) blind in u * q!!
            -- Wait: let w := p ^ (e - j) * v' * q! Does d * w have totient ≥ d.totient?!
            -- YES! Because d ∣ d * w → d.totient ≤ (d * w).totient!
            have huq_pos : 0 < u * q := Nat.mul_pos hu_pos (by
              rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos)
            have huq_gt1 : 1 < u * q := by
              have h1 : 1 < u := by
                rcases hrep_ex with ⟨r, hr, hr2⟩
                have h4 : 4 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hr.two_le hr.two_le
                exact Nat.lt_of_lt_of_le (by decide) (Nat.le_trans h4 (Nat.le_of_dvd hu_pos hr2))
              have hq_pos : 0 < q := by rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos
              exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right u hq_pos)
            set w := p ^ (e - j) * v' * q
            have hw_pos : 0 < w := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hv'_pos) (by
              rcases hq_case with rfl | ⟨hq, _⟩; exact Nat.zero_lt_one; exact hq.pos)
            have huq_split : facProd ((p, j) :: fac) * w = u * q := by
              simp only [facProd, w]
              rw [huv_new]; simp only [facProd]
              have hpow_add : p ^ j * p ^ (e - j) = p ^ e := by rw [← pow_add, Nat.add_sub_cancel' hje]
              calc p ^ j * facProd fac * (p ^ (e - j) * v' * q)
                  = (p ^ j * p ^ (e - j)) * facProd fac * v' * q := by ring
                _ = p ^ e * facProd fac * v' * q := by rw [hpow_add]
            have hbl_j : facPhiRad fac * (p - 1) * (facSigmaK fac * sigmaPow p (j - 1) - facK fac * p ^ (j - 1)) ≤
                16799 + (facTauK fac * j - 1) := by
              have hinj : Set.InjOn (· * w) (blindDivs ((p, j) :: fac) : Set ℕ) :=
                fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hw_pos h
              have hsub : (blindDivs ((p, j) :: fac)).image (· * w) ⊆ (u * q).divisors.erase (u * q) := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
                have hd' := Finset.mem_erase.mp hd
                have hfull := (mem_fullDivs hfj d).mp hd'.2
                rw [Finset.mem_erase, Nat.mem_divisors]
                exact ⟨fun h => hd'.1 (Nat.eq_of_mul_eq_mul_right hw_pos (h.trans huq_split.symm)),
                  huq_split ▸ Nat.mul_dvd_mul_right hfull.1 w, Nat.ne_of_gt huq_pos⟩
              have hterm : ∀ d ∈ blindDivs ((p, j) :: fac),
                  d.totient ≤ (MissStratum (u * q) (d * w)).card + 1 := by
                intro d hd
                have hd' := Finset.mem_erase.mp hd
                have hfull := (mem_fullDivs hfj d).mp hd'.2
                have hmem : d * w ∈ (u * q).divisors.erase (u * q) :=
                  hsub (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
                have hhit1 : (HitStratum (u * q) (d * w)).card = 1 := by
                  apply hitStratum_card_blind huq_gt1 hmem
                  intro r hr hrn
                  rw [← huq_split] at hrn
                  rcases hr.dvd_mul.mp hrn with hrf | hrw
                  · obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac _ (fun y hy => (hfj.1 y hy).1) r hr hrf
                    exact dvd_mul_of_dvd_left (hfull.2 pe hpe) w
                  · exact dvd_mul_of_dvd_right hrw d
                have htot := hit_add_miss_eq_totient (n := u * q) (m := d * w)
                have hd_le : d.totient ≤ (d * w).totient :=
                  totient_le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos hfull.1 (facProd_pos hfj)) hw_pos) (dvd_mul_right d w)
                rw [hhit1] at htot
                omega
              have hsum_le := Finset.sum_le_sum hterm
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                  blindDivs_card hfj, blindDivs_sum_totient hfj] at hsum_le
              have hD_le : ∑ d ∈ blindDivs ((p, j) :: fac), (MissStratum (u * q) (d * w)).card ≤ 16799 := by
                rw [← hD, D_eq_sum_strata huq_gt1, ← Finset.sum_image (f := fun x => (MissStratum (u * q) x).card) hinj]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
              simp only [facPhiRad, facSigmaK, facK, facTauK] at hsum_le
              have heq1 : (p - 1) * facPhiRad fac = facPhiRad fac * (p - 1) := mul_comm _ _
              have heq2 : sigmaPow p (j - 1) * facSigmaK fac = facSigmaK fac * sigmaPow p (j - 1) := mul_comm _ _
              have heq3 : p ^ (j - 1) * facK fac = facK fac * p ^ (j - 1) := mul_comm _ _
              have heq4 : j * facTauK fac = facTauK fac * j := mul_comm _ _
              rw [heq1, heq2, heq3, heq4] at hsum_le
              omega
            -- Bound n_pd ≤ 16800!
            have hpd_this : facTotient fac * (p ^ (j - 2) * (p - 1)) ≤ 16800 := by
              have hp2u : p ^ 2 ∣ u := huv_new ▸ dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p he_ge2) _) _
              have hrb_p := hrb p hp hp2u
              have hdvd_up : facProd fac * p ^ (j - 1) ∣ u / p := by
                have hpe_split : p ^ e = p * p ^ (e - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hepos, pow_succ']
                have hu_div : u / p = p ^ (e - 1) * facProd fac * v' := by
                  rw [huv_new]; simp only [facProd]
                  rw [hpe_split, mul_assoc, mul_assoc, Nat.mul_div_right _ hp.pos]; ring
                rw [hu_div]
                have h1 : p ^ (j - 1) ∣ p ^ (e - 1) := Nat.pow_dvd_pow p (by omega)
                rcases h1 with ⟨c, hc⟩
                exact ⟨c * v', by rw [hc]; ring⟩
              have hup_pos : 0 < u / p := Nat.div_pos (Nat.le_of_dvd hu_pos (dvd_trans (dvd_pow_self p (by decide)) hp2u)) hp.pos
              have htot_le := totient_le_of_dvd hup_pos hdvd_up
              have hcop_fp : Nat.Coprime (facProd fac) (p ^ (j - 1)) := (coprime_head_facProd hfj).symm.coprime_dvd_right (Nat.pow_dvd_pow p (by omega))
              rw [Nat.totient_mul hcop_fp, Nat.totient_prime_pow hp (by omega), ← facTotient_eq hf] at htot_le
              have heq_j : j - 1 - 1 = j - 2 := by omega
              rw [heq_j] at htot_le
              have h2 : (u / p).totient ≤ (u / p).totient * q.totient := Nat.le_mul_of_pos_right _ hq_tot_pos
              omega
            refine ⟨hbl_j, ?_⟩
            by_cases hrc0 : rep_cnt = 0
            · simp [hrc0, hpd_this]
            · simp only [beq_false_of_ne hrc0, Bool.false_eq_true, ↓reduceIte, max_le_iff]
              refine ⟨?_, hpd_this⟩
              obtain ⟨r₀, hr₀, hr₀2, hmpd⟩ := hmax_pd (by omega)
              have hr₀2_u : r₀ ^ 2 ∣ u := huv ▸ dvd_mul_of_dvd_left hr₀2 v
              have hr₀_f : r₀ ∣ facProd fac := dvd_trans (dvd_pow_self r₀ (by decide)) hr₀2
              have hrb0 := hrb r₀ hr₀ hr₀2_u
              have hdvd_ur : (facProd fac / r₀) * p ^ j ∣ u / r₀ := by
                have hu_div : u / r₀ = (facProd fac / r₀) * v := by
                  rw [huv, mul_comm (facProd fac) v, Nat.mul_div_assoc v hr₀_f, mul_comm]
                rw [hu_div]
                exact Nat.mul_dvd_mul_left _ (dvd_trans (Nat.pow_dvd_pow p hje) hpe_dvd)
              have hur_pos : 0 < u / r₀ := Nat.div_pos (Nat.le_of_dvd hu_pos (dvd_trans (dvd_pow_self r₀ (by decide)) hr₀2_u)) hr₀.pos
              have htot_le := totient_le_of_dvd hur_pos hdvd_ur
              have hcop_rp : Nat.Coprime (facProd fac / r₀) (p ^ j) :=
                (coprime_head_facProd hfj).symm.coprime_dvd_left (Nat.div_dvd_of_dvd hr₀_f)
              rw [Nat.totient_mul hcop_rp, Nat.totient_prime_pow hp (by omega), ← hmpd] at htot_le
              have h2 : (u / r₀).totient ≤ (u / r₀).totient * q.totient := Nat.le_mul_of_pos_right _ hq_tot_pos
              omega
          -- Induct on loop steps from j = 2 to j = e inside dfsLoop!
          have hloop_walk : ∀ (fuel j : ℕ) (c1 : List (List (ℕ × ℕ))) (cg : List (List (ℕ × ℕ) × ℕ × ℕ)),
              2 ≤ j → j ≤ e → e - j < fuel →
              let res := dfsLoop p (dfsAsc rest) (facProd fac) (facTotient fac) max_pd
                (facPhiRad fac * (p - 1)) (facK fac) (facSigmaK fac) (facTauK fac) (facTau fac)
                fac.length rep_cnt fac fuel j (p ^ j) (p ^ (j - 1)) (sigmaPow p (j - 1))
                (p ^ (j - 1) * (p - 1)) (p ^ (j - 2) * (p - 1)) c1 cg
              (q = 1 ∧ ∃ fac' ∈ res.1, ValidFac fac' ∧ facProd fac' = u) ∨
              (∃ fac' lo hi, q.Prime ∧ 127 < q ∧ lo ≤ q ∧ q ≤ hi ∧
                (fac', lo, hi) ∈ res.2 ∧ ValidFac fac' ∧ facProd fac' = u) := by
            intro fuel
            induction fuel with
            | zero => intro j _ _ _ _ hlt; omega
            | succ f ihf =>
              intro j c1 cg hj2 hje hlt
              simp only [dfsLoop]
              obtain ⟨hbl_ok, hpd_ok⟩ := hstep_ok j hj2 hje
              have hnot_brk : (decide (facPhiRad fac * (p - 1) * (facSigmaK fac * sigmaPow p (j - 1) - facK fac * p ^ (j - 1)) >
                  16799 + (facTauK fac * j - 1)) ||
                  decide ((if rep_cnt == 0 then facTotient fac * (p ^ (j - 2) * (p - 1))
                    else max (max_pd * (p ^ (j - 1) * (p - 1))) (facTotient fac * (p ^ (j - 2) * (p - 1)))) > 16800)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
                exact ⟨hbl_ok, hpd_ok⟩
              rw [hnot_brk]; simp only [Bool.false_eq_true, ↓reduceIte]
              rcases Nat.eq_or_lt_of_le hje with rfl | hjlt
              · -- Reached j = e! Apply `ih` to the `cont` call, then transport via `dfsLoop_mono`!
                set n_pd := if rep_cnt == 0 then facTotient fac * (p ^ (e - 2) * (p - 1))
                            else max (max_pd * (p ^ (e - 1) * (p - 1))) (facTotient fac * (p ^ (e - 2) * (p - 1)))
                have hinv_e : 0 < (((p, e) :: fac).filter (fun pe => decide (2 ≤ pe.2))).length →
                    ∃ r, r.Prime ∧ r ^ 2 ∣ facProd ((p, e) :: fac) ∧ n_pd = (facProd ((p, e) :: fac) / r).totient := by
                  intro _
                  have hthis_eq : facTotient fac * (p ^ (e - 2) * (p - 1)) = (facProd ((p, e) :: fac) / p).totient := by
                    have hsplit : p ^ e = p * p ^ (e - 1) := by
                      conv_lhs => rw [← Nat.sub_add_cancel hepos, pow_succ']
                    have hdiv_eq : facProd ((p, e) :: fac) / p = p ^ (e - 1) * facProd fac := by
                      simp only [facProd]; rw [hsplit, mul_assoc, Nat.mul_div_right _ hp.pos]
                    have hcop_pf : Nat.Coprime (p ^ (e - 1)) (facProd fac) :=
                      (coprime_head_facProd hf_new).coprime_dvd_left (Nat.pow_dvd_pow p (by omega))
                    rw [hdiv_eq, Nat.totient_mul hcop_pf, Nat.totient_prime_pow hp (by omega), ← facTotient_eq hf]
                    have heq_e : e - 1 - 1 = e - 2 := by omega
                    rw [heq_e]; ring
                  by_cases hrc0 : rep_cnt = 0
                  · refine ⟨p, hp, by simp only [facProd]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hj2) _, ?_⟩
                    simp only [n_pd, hrc0, beq_self_eq_true, ↓reduceIte]
                    exact hthis_eq
                  · simp only [n_pd, beq_false_of_ne hrc0, Bool.false_eq_true, ↓reduceIte]
                    rcases le_total (max_pd * (p ^ (e - 1) * (p - 1))) (facTotient fac * (p ^ (e - 2) * (p - 1))) with hle | hle
                    · rw [max_eq_right hle]
                      exact ⟨p, hp, by simp only [facProd]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hj2) _, hthis_eq⟩
                    · rw [max_eq_left hle]
                      obtain ⟨r₀, hr₀, hr₀2, hmpd⟩ := hmax_pd (by omega)
                      refine ⟨r₀, hr₀, by simp only [facProd]; exact dvd_mul_of_dvd_right hr₀2 _, ?_⟩
                      have hr₀_f : r₀ ∣ facProd fac := dvd_trans (dvd_pow_self r₀ (by decide)) hr₀2
                      have hdiv_eq : facProd ((p, e) :: fac) / r₀ = p ^ e * (facProd fac / r₀) := by
                        simp only [facProd]; rw [Nat.mul_div_assoc _ hr₀_f]
                      have hcop_pr : Nat.Coprime (p ^ e) (facProd fac / r₀) :=
                        (coprime_head_facProd hf_new).coprime_dvd_right (Nat.div_dvd_of_dvd hr₀_f)
                      rw [hdiv_eq, Nat.totient_mul hcop_pr, Nat.totient_prime_pow hp hepos, ← hmpd, mul_comm]
                have hfac_eqs :
                    facProd ((p, e) :: fac) = facProd fac * p ^ e ∧
                    facTotient ((p, e) :: fac) = facTotient fac * (p ^ (e - 1) * (p - 1)) ∧
                    facPhiRad ((p, e) :: fac) = facPhiRad fac * (p - 1) ∧
                    facK ((p, e) :: fac) = facK fac * p ^ (e - 1) ∧
                    facSigmaK ((p, e) :: fac) = facSigmaK fac * sigmaPow p (e - 1) ∧
                    facTauK ((p, e) :: fac) = facTauK fac * e ∧
                    facTau ((p, e) :: fac) = facTau fac * (e + 1) ∧
                    ((p, e) :: fac).length = fac.length + 1 ∧
                    (((p, e) :: fac).filter (fun pe => decide (2 ≤ pe.2))).length = rep_cnt + 1 := by
                  simp [facProd, facTotient, facPhiRad, facK, facSigmaK, facTauK, facTau, rep_cnt, he_ge2, mul_comm]
                have hres := ih hpair_rest hpr_rest ((p, e) :: fac) v' n_pd c1 cg hf_new hlt_new huv_new hv'_pos hv'_rest hinv_e
                rw [hfac_eqs.1, hfac_eqs.2.1, hfac_eqs.2.2.1, hfac_eqs.2.2.2.1, hfac_eqs.2.2.2.2.1,
                    hfac_eqs.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.1, hfac_eqs.2.2.2.2.2.2.2.1,
                    hfac_eqs.2.2.2.2.2.2.2.2] at hres
                set re := dfsAsc rest (facProd fac * p ^ e) (facTotient fac * (p ^ (e - 1) * (p - 1))) n_pd
                  (facPhiRad fac * (p - 1)) (facK fac * p ^ (e - 1)) (facSigmaK fac * sigmaPow p (e - 1))
                  (facTauK fac * e) (facTau fac * (e + 1)) (fac.length + 1) (rep_cnt + 1) ((p, e) :: fac) c1 cg
                have htail_m := dfsLoop_mono (p := p) (dfsAsc_mono rest)
                  (u := facProd fac) (phi_u := facTotient fac) (max_pd := max_pd) (n_phi_rad := facPhiRad fac * (p - 1))
                  (K := facK fac) (sigma_K := facSigmaK fac) (tau_K := facTauK fac) (tau_u := facTau fac)
                  (omega := fac.length) (rep_cnt := rep_cnt) (fac := fac)
                  f (e + 1) (p ^ e * p) (p ^ (e - 1) * p) (sigmaPow p (e - 1) + p ^ (e - 1) * p)
                  (p ^ (e - 1) * (p - 1) * p) (p ^ (e - 2) * (p - 1) * p) re.1 re.2
                rcases hres with ⟨hq1, fac', hmem, hvf', hpf'⟩ | ⟨fac', lo, hi, hq, hq127, hlo, hhi, hmem, hvf', hpf'⟩
                · exact .inl ⟨hq1, fac', htail_m.1 fac' hmem, hvf', hpf'⟩
                · exact .inr ⟨fac', lo, hi, hq, hq127, hlo, hhi, htail_m.2 _ hmem, hvf', hpf'⟩
              · -- Step to j + 1 via ihf!
                have hstep_eqs :
                    p ^ j * p = p ^ (j + 1) ∧
                    p ^ (j - 1) * p = p ^ (j + 1 - 1) ∧
                    sigmaPow p (j - 1) + p ^ (j - 1) * p = sigmaPow p (j + 1 - 1) ∧
                    p ^ (j - 1) * (p - 1) * p = p ^ (j + 1 - 1) * (p - 1) ∧
                    p ^ (j - 2) * (p - 1) * p = p ^ (j + 1 - 2) * (p - 1) := by
                  have h1 : p ^ (j - 1) * p = p ^ j := by
                    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), pow_succ]
                  have h2 : p ^ (j - 2) * p = p ^ (j - 1) := by
                    conv_rhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]
                  have h3 : sigmaPow p j = sigmaPow p (j - 1) + p ^ j := by
                    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), sigmaPow]
                    rw [show j - 1 + 1 = j by omega]
                  refine ⟨(pow_succ p j).symm, by simpa using h1, by rw [Nat.add_sub_cancel, h1, h3], ?_, ?_⟩
                  · rw [Nat.add_sub_cancel]; calc p ^ (j - 1) * (p - 1) * p = (p ^ (j - 1) * p) * (p - 1) := by ring
                      _ = p ^ j * (p - 1) := by rw [h1]
                  · rw [show j + 1 - 2 = j - 1 by omega]
                    calc p ^ (j - 2) * (p - 1) * p = (p ^ (j - 2) * p) * (p - 1) := by ring
                      _ = p ^ (j - 1) * (p - 1) := by rw [h2]
                rw [hstep_eqs.2.2.1, hstep_eqs.2.2.2.1, hstep_eqs.2.2.2.2, hstep_eqs.1, hstep_eqs.2.1]
                exact ihf (j + 1) _ _ (by omega) (by omega) (by omega)
          have hbase_eqs :
              p * p = p ^ 2 ∧ p = p ^ (2 - 1) ∧ 1 + p = sigmaPow p (2 - 1) ∧
              p * (p - 1) = p ^ (2 - 1) * (p - 1) ∧ p - 1 = p ^ (2 - 2) * (p - 1) := by
            simp [pow_two, sigmaPow]
          have hfin := hloop_walk 16 2 r1.1 r1.2 (le_refl 2) he_ge2 (by omega)
          rw [← hbase_eqs.2.2.2.1, ← hbase_eqs.2.2.2.2, ← hbase_eqs.2.2.1, ← hbase_eqs.1, ← hbase_eqs.2.1] at hfin
          exact hfin

/-! ### Top-Level Case 3 Enumeration Completeness Theorem -/

private theorem primes127_pairwise : primes127.Pairwise (· < ·) := by decide

private theorem primes127_all_prime : ∀ p ∈ primes127, p.Prime := by
  have h : primes127.all isPrimeTrial = true := by rfl
  intro p hp
  exact prime_of_isPrimeTrial (List.all_eq_true.mp h p hp)

theorem case3_in_resCase3 {n : ℕ} (hc3 : IsCase3 n) (hD : D n = 16799) :
    (∃ fac ∈ resCase3.1, ValidFac fac ∧ facProd fac = n) ∨
    (∃ fac lo hi q, (fac, lo, hi) ∈ resCase3.2 ∧ q.Prime ∧ 127 < q ∧ lo ≤ q ∧ q ≤ hi ∧
      ValidFac ((q, 1) :: fac) ∧ facProd ((q, 1) :: fac) = n) := by
  obtain ⟨u, q, hnuq, hu_pos, hu_smooth, hrep_ex, htwo, hq_case, hrb, hq1_c3⟩ :=
    case3_smooth_decomp hc3 hD
  have hD_uq : D (u * q) = 16799 := hnuq ▸ hD
  have haux := dfsAsc_complete_aux u q hu_pos hrep_ex htwo hq_case hu_smooth hrb hq1_c3 hD_uq
    primes127 primes127_pairwise primes127_all_prime [] u 0 [] []
    ⟨by simp, by simp⟩ (by simp) (by simp [facProd]) hu_pos
    (fun r hr hru => primes127_complete r hr (hu_smooth r hr hru)) (by simp)
  rcases haux with ⟨hq1, fac, hmem, hvf, hpf⟩ | ⟨fac, lo, hi, hq, hq127, hlo, hhi, hmem, hvf, hpf⟩
  · left
    refine ⟨fac, hmem, hvf, ?_⟩
    rw [hnuq, hq1, mul_one, hpf]
  · right
    have hq_not_fac : q ∉ fac.map Prod.fst := by
      intro hm
      rcases List.mem_map.mp hm with ⟨pe, hpe, hqeq⟩
      have hqu : q ∣ u := hpf ▸ hqeq ▸ (((mem_fullDivs hvf (facProd fac)).mp (facProd_mem_fullDivs hvf)).2 pe hpe)
      have := hu_smooth q hq hqu; omega
    refine ⟨fac, lo, hi, q, hmem, hq, hq127, hlo, hhi, ?_, ?_⟩
    · refine ⟨fun pe hpe => ?_, List.nodup_cons.mpr ⟨hq_not_fac, hvf.2⟩⟩
      rcases List.mem_cons.mp hpe with rfl | htail
      · exact ⟨hq, Nat.zero_lt_one⟩
      · exact hvf.1 pe htail
    · simp only [facProd, pow_one, hpf, hnuq, mul_comm]

end A381803.Case3
