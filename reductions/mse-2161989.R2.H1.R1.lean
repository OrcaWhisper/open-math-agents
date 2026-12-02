import OMAReductions.R_mse_2161989_R2

namespace OMA.R_mse_2161989_R2_H1_R1

open OMA.S_mse_2161989

private theorem minimum_mem {d : ℕ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < f d ∧ IsSquare (d * (f d)^2 + 1) := by
  obtain ⟨unit, _, positive⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < d by exact_mod_cast hd) (fun h => hns (Int.isSquare_natCast_iff.mp h))
  apply Nat.sInf_mem (s := {c : ℕ | 0 < c ∧ IsSquare (d * c^2 + 1)})
  refine ⟨unit.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨unit.x, ?_⟩⟩
  push_cast
  rw [Int.toNat_of_nonneg positive.le, ← sq, unit.prop_x, add_comm]

private theorem minimum_le {d c : ℕ} (hp : 0 < c) (hs : IsSquare (d * c^2 + 1)) :
    f d ≤ c :=
  Nat.sInf_le (show c ∈ {n : ℕ | 0 < n ∧ IsSquare (d * n^2 + 1)} from ⟨hp, hs⟩)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
private theorem finite_cutoff {s : ℕ} (hlo : 61 < s) (hhi : s ≤ 213)
    (hp : ¬ s.Prime) (hn : ¬ IsSquare s) : f s < 226153980 := by
  let denominators : List ℕ :=
    [8, 1, 0, 16, 8, 0, 4, 936, 30, 0, 2, 0, 430, 3, 6630, 40,
      6, 0, 1, 0, 18, 0, 6, 30996, 1122, 3, 21, 0, 2, 165, 120, 1260,
      221064, 4, 5, 0, 10, 1, 0, 0, 10, 0, 5, 4, 3115890, 0, 130, 0,
      2, 28, 12, 0, 96, 105, 910, 60, 28254, 11, 1, 0, 22, 11, 414960, 83204,
      40, 0, 51, 1484, 570, 0, 2, 224460, 12606, 21, 3, 0, 4, 0, 6, 8,
      12, 1, 0, 24, 12, 8, 6, 0, 4, 0, 3, 176, 1716, 20, 2, 0,
      616, 105, 57, 928, 1540, 0, 160, 84, 132015642, 0, 1, 0, 26, 13, 1848942, 0,
      110, 153, 15, 4692, 120, 0, 12, 0, 2, 36, 1794, 680, 550, 123, 336, 4,
      3774, 0, 7, 0, 14, 1, 0, 0, 14, 0, 7, 36332, 1388322, 4, 350, 2772,
      4148, 80, 45, 3220, 2, 0, 4550, 13320]
  have certificate : ∀ j : Fin 152, (j.val + 62).Prime ∨ IsSquare (j.val + 62) ∨
      (0 < denominators[j.val]! ∧ IsSquare ((j.val + 62) * denominators[j.val]!^2 + 1)
        ∧ denominators[j.val]! < 226153980) := by
    decide +kernel
  let index : Fin 152 := ⟨s - 62, by omega⟩
  have same : index.val + 62 = s := by
    change s - 62 + 62 = s
    omega
  have checked := certificate index
  rw [same] at checked
  rcases checked with prime | square | ⟨positive, solution, limit⟩
  · exact (hp prime).elim
  · exact (hn square).elim
  · exact (minimum_le positive solution).trans_lt limit


private theorem factor_properties {s d t : ℕ} (hs : 0 < s) (hn : ¬ IsSquare s)
    (ht : 1 < t) (heq : s = d * t^2) :
    0 < d ∧ ¬ IsSquare d ∧ d < s := by
  have hd : 0 < d := by
    by_contra! h
    have zero : d = 0 := by omega
    simp [zero] at heq
    omega
  have htSq : 1 < t^2 := by
    have bound := Nat.pow_le_pow_left (show 2 ≤ t by omega) 2
    omega
  have smaller : d < s := by
    rw [heq]
    simpa only [mul_one] using mul_lt_mul_of_pos_left htSq hd
  have nd : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    exact hn ⟨r * t, by rw [heq, hr]; ring⟩
  exact ⟨hd, nd, smaller⟩

private theorem smaller_of_scaled_solution {s d t c : ℕ} (ht : 1 < t) (heq : s = d * t^2)
    (hn : ¬ IsSquare d) (hd : d < s) (hc : 0 < c) (hsol : IsSquare (d * c^2 + 1))
    (hle : c ≤ t * f d) (hdiv : t ∣ c) :
    ∃ n < s, ¬ IsSquare n ∧ f s ≤ f n := by
  obtain ⟨b, hb⟩ := hdiv
  have bpos : 0 < b := by
    by_contra! h
    have zero : b = 0 := by omega
    simp [zero] at hb
    omega
  have sb : IsSquare (s * b^2 + 1) := by
    have eq : s * b^2 + 1 = d * c^2 + 1 := by
      rw [heq, hb]
      ring
    rw [eq]
    exact hsol
  have ble : b ≤ f d := by
    rw [hb] at hle
    by_contra! h
    have impossible := mul_lt_mul_of_pos_left h (show 0 < t by omega)
    omega
  exact ⟨d, hd, hn, (minimum_le bpos sb).trans ble⟩

private theorem square_of_solution {d x y : ℕ} (h : d * y^2 + 1 = x*x) :
    IsSquare (d * (2*x*y)^2 + 1) := by
  refine ⟨x*x + d*y^2, ?_⟩
  calc
    d * (2*x*y)^2 + 1 = 4 * (x*x) * (d*y^2) + 1 := by ring
    _ = 4 * (d*y^2 + 1) * (d*y^2) + 1 := by rw [← h]
    _ = (x*x + d*y^2) * (x*x + d*y^2) := by rw [← h]; ring

section PellTwo

variable (twoUnit : Pell.Solution₁ (2 : ℤ))

private theorem twoFundamental (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) :
    Pell.IsFundamental twoUnit := by
  refine ⟨by rw [twoUnitX]; decide, by rw [twoUnitY]; decide, ?_⟩
  intro u hu
  rw [twoUnitX]
  by_contra! small
  have eq : u.x = 2 := by omega
  have norm := u.prop
  rw [eq] at norm
  norm_num at norm
  omega

private theorem twoUnit_add_one (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) (n : ℕ) :
    (twoUnit^(n+1)).x = 3*(twoUnit^n).x + 4*(twoUnit^n).y ∧
    (twoUnit^(n+1)).y = 2*(twoUnit^n).x + 3*(twoUnit^n).y := by
  rw [pow_succ', Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, twoUnitX, twoUnitY]
  constructor <;> ring

private theorem twoUnit_mod (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) (n : ℕ) :
    (twoUnit^n).x % 2 = 1 ∧ (twoUnit^n).y % 4 = (2*(n : ℤ)) % 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨hx, hy⟩ := twoUnit_add_one twoUnit twoUnitX twoUnitY n
    rw [hx, hy]
    constructor <;> omega

private theorem twoUnit_nonneg (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) (n : ℕ) :
    0 < (twoUnit^n).x ∧ 0 ≤ (twoUnit^n).y := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨hx, hy⟩ := twoUnit_add_one twoUnit twoUnitX twoUnitY n
    rw [hx, hy]
    constructor <;> omega

private theorem twoUnit_y_double (n : ℕ) :
    (twoUnit^(2*n)).y = 2*(twoUnit^n).x*(twoUnit^n).y := by
  rw [mul_comm 2 n, pow_mul, pow_two, Pell.Solution₁.y_mul]
  ring

-- Clearing one more factor of 2 in the y-coordinate forces one more factor of 2 in the exponent.
private theorem twoUnit_index (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) (k n : ℕ)
    (h : (2 : ℤ)^(k+1) ∣ (twoUnit^n).y) : (2 : ℕ)^k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have four : (4 : ℤ) ∣ (2 : ℤ)^(k+2) := by
      simpa only [show (2 : ℤ)^2 = 4 by norm_num] using
        (pow_dvd_pow (2 : ℤ) (show (2 : ℕ) ≤ k+2 by omega))
    have hyzero := Int.emod_eq_zero_of_dvd (dvd_trans four h)
    have hymod := (twoUnit_mod twoUnit twoUnitX twoUnitY n).2
    have hnEven : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, hm⟩ := hnEven
    have cancel : (2 : ℤ)^(k+1) ∣ (twoUnit^m).x * (twoUnit^m).y := by
      apply (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp
      rw [← pow_succ', ← mul_assoc, ← twoUnit_y_double twoUnit, ← hm]
      exact h
    have prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have oddX : ¬ (2 : ℤ) ∣ (twoUnit^m).x := by
      intro hdiv
      have zero := Int.emod_eq_zero_of_dvd hdiv
      have one := (twoUnit_mod twoUnit twoUnitX twoUnitY m).1
      omega
    have hmy := prime.pow_dvd_of_dvd_mul_left (k+1) oddX cancel
    rw [hm, pow_succ']
    exact mul_dvd_mul_left 2 (ih m hmy)

private theorem twoUnit_y_mono (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2)
    {m n : ℕ} (h : m ≤ n) :
    (twoUnit^m).y ≤ (twoUnit^n).y := by
  by_contra! less
  have less' : (twoUnit^(n : ℤ)).y < (twoUnit^(m : ℤ)).y := by
    simpa only [zpow_natCast] using less
  have orders := ((twoFundamental twoUnit twoUnitX twoUnitY).zpow_y_lt_iff_lt (n : ℤ) (m : ℤ)).mp less'
  omega

private theorem twoUnit_y_lower (twoUnitX : twoUnit.x = 3) (twoUnitY : twoUnit.y = 2) (k : ℕ) :
    (2 : ℤ)^(2^(k+1)) ≤ 2*(twoUnit^(2^k)).y := by
  induction k with
  | zero => norm_num [twoUnitY]
  | succ k ih =>
    have hnonneg := twoUnit_nonneg twoUnit twoUnitX twoUnitY (2^k)
    have norm := (twoUnit^(2^k)).prop_x
    have hxy : (twoUnit^(2^k)).y ≤ (twoUnit^(2^k)).x :=
      (sq_le_sq₀ hnonneg.2 hnonneg.1.le).mp (by nlinarith only [norm, sq_nonneg (twoUnit^(2^k)).y])
    have hmul := mul_le_mul_of_nonneg_right hxy hnonneg.2
    calc
      (2 : ℤ)^(2^(k+2)) = ((2 : ℤ)^(2^(k+1)))^2 := by
        simpa only [pow_succ (2 : ℕ) (k+1)] using (pow_mul (2 : ℤ) (2^(k+1)) 2)
      _ ≤ (2*(twoUnit^(2^k)).y)^2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ 2*(twoUnit^(2^(k+1))).y := by
        rw [pow_succ' (2 : ℕ) k, twoUnit_y_double twoUnit]
        nlinarith only [hmul]

end PellTwo

private theorem dyadicRadicand_pos (k : ℕ) : 0 < 2 * ((2 : ℕ)^(k+1))^2 := by
  positivity

private theorem dyadicRadicand_nonsquare (k : ℕ) : ¬ IsSquare (2 * ((2 : ℕ)^(k+1))^2) := by
  rintro ⟨r, eq⟩
  have powEq : r^2 = (2 : ℕ)^(1+(k+1)*2) := by
    rw [pow_add, pow_one, pow_mul]
    simpa only [pow_two] using eq.symm
  have fact := congrArg (fun n : ℕ => n.factorization 2) powEq
  change (r^2).factorization 2 = ((2 : ℕ)^(1+(k+1)*2)).factorization 2 at fact
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow] at fact
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at fact
  omega

private theorem twoPowerMajorizes (k : ℕ) (hk : 2 ≤ k) : k+2 ≤ (2 : ℕ)^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : k = 1
    · subst k
      decide
    · have step := ih (by omega)
      rw [Nat.pow_succ]
      omega

-- Lift a solution at the larger radicand to the norm-one group for d = 2.
private theorem dyadicRadicand_denominator (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℕ)^(2^k) ≤ f (2 * ((2 : ℕ)^(k+1))^2) := by
  obtain ⟨hy, x, hx⟩ := minimum_mem (dyadicRadicand_pos k) (dyadicRadicand_nonsquare k)
  have hx2 : x^2 = (2 * ((2 : ℕ)^(k+1))^2) * (f (2 * ((2 : ℕ)^(k+1))^2))^2 + 1 := by
    simpa only [pow_two] using hx.symm
  have hpx : 0 < x := by
    by_contra! contradiction
    have eq : x = 0 := by omega
    simp [eq] at hx2
  have hxInt := congrArg (fun m : ℕ => (m : ℤ)) hx2
  push_cast at hxInt
  let y : ℤ := (2 : ℤ)^(k+1) * (f (2 * ((2 : ℕ)^(k+1))^2) : ℤ)
  have ypos : 0 < y := by
    have h : 0 < (f (2 * ((2 : ℕ)^(k+1))^2) : ℤ) := by exact_mod_cast hy
    unfold y
    positivity
  let twoUnit : Pell.Solution₁ (2 : ℤ) := Pell.Solution₁.mk 3 2 (by norm_num)
  have twoUnitX : twoUnit.x = 3 := rfl
  have twoUnitY : twoUnit.y = 2 := rfl
  let unit : Pell.Solution₁ (2 : ℤ) := Pell.Solution₁.mk x y (by
    dsimp only [y]
    linear_combination hxInt)
  have positiveX : (0 : ℤ) < unit.x := by
    change (0 : ℤ) < (x : ℤ)
    exact_mod_cast hpx
  obtain ⟨n, hn⟩ := (twoFundamental twoUnit twoUnitX twoUnitY).eq_pow_of_nonneg (a := unit) positiveX ypos.le
  have hny : (twoUnit^n).y = y := by rw [← hn]; rfl
  have hdiv : (2 : ℤ)^(k+1) ∣ (twoUnit^n).y := by
    rw [hny]
    exact dvd_mul_right _ _
  have npos : 0 < n := by
    by_contra! h
    have eq : n = 0 := by omega
    simp [eq] at hny
    omega
  have nlo := Nat.le_of_dvd npos (twoUnit_index twoUnit twoUnitX twoUnitY k n hdiv)
  have yl := twoUnit_y_lower twoUnit twoUnitX twoUnitY k
  have ym := mul_le_mul_of_nonneg_left (twoUnit_y_mono twoUnit twoUnitX twoUnitY nlo) (by norm_num : (0 : ℤ) ≤ 2)
  rw [hny] at ym
  have hkpow := twoPowerMajorizes k hk
  have hpow : (2 : ℤ)^(k+2+2^k) ≤ (2 : ℤ)^(2^(k+1)) := by
    apply pow_le_pow_right₀ (by norm_num)
    rw [pow_succ (2 : ℕ) k]
    omega
  have bound : (2 : ℤ)^(k+2) * (2 : ℤ)^(2^k) ≤
      (2 : ℤ)^(k+2) * (f (2 * ((2 : ℕ)^(k+1))^2) : ℤ) := by
    rw [← pow_add, pow_succ' (2 : ℤ) (k+1), mul_assoc]
    exact hpow.trans (yl.trans ym)
  exact_mod_cast (le_of_mul_le_mul_left bound (by positivity : (0 : ℤ) < (2 : ℤ)^(k+2)))

private theorem dyadicRadicand_succ (k : ℕ) :
    2 * ((2 : ℕ)^(k+1+1))^2 = 4 * (2 * ((2 : ℕ)^(k+1))^2) := by
  rw [pow_succ (2 : ℕ) (k+1)]
  ring

private theorem dyadic_bracket (s : ℕ) (hs : 128 < s) :
    ∃ k ≥ 2, (2 * ((2 : ℕ)^(k+1))^2) < s ∧ s ≤ (2 * ((2 : ℕ)^(k+1+1))^2) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases start : s = 128
    · subst s
      exact ⟨2, by decide, by decide, by decide⟩
    · obtain ⟨k, hk, lo, hi⟩ := ih (by omega)
      by_cases inner : s < (2 * ((2 : ℕ)^(k+1+1))^2)
      · exact ⟨k, hk, by omega, by omega⟩
      · refine ⟨k+1, by omega, by omega, ?_⟩
        rw [dyadicRadicand_succ (k+1)]
        have pos := dyadicRadicand_pos (k+1)
        omega

private theorem earlier_of_small_pell {s : ℕ} (hs : 128 < s) (hf : f s ≤ 2^(s.sqrt/6)) :
    ∃ n < s, ¬ IsSquare n ∧ f s ≤ f n := by
  obtain ⟨k, hk, lo, hi⟩ := dyadic_bracket s hs
  have h32 : (2 * ((2 : ℕ)^(k+1+1))^2) = 32 * ((2 : ℕ)^k)^2 := by
    rw [pow_succ (2 : ℕ) (k+1), pow_succ (2 : ℕ) k]
    ring
  have cap : s ≤ (6*(2 : ℕ)^k)^2 := by
    rw [h32] at hi
    nlinarith only [hi, sq_nonneg ((2 : ℕ)^k)]
  have root : s.sqrt ≤ 6*(2 : ℕ)^k := (Nat.sqrt_le_sqrt cap).trans_eq (Nat.sqrt_eq' _)
  have e : s.sqrt/6 ≤ (2 : ℕ)^k := by omega
  exact ⟨(2 * ((2 : ℕ)^(k+1))^2), lo, dyadicRadicand_nonsquare k,
    hf.trans ((pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) e).trans (dyadicRadicand_denominator k hk))⟩

def H1 : Prop :=
  ∀ s : ℕ, 213 < s → ¬ s.Prime → ¬ IsSquare s → Squarefree s →
    226153980 ≤ f s → s ≤ 2 * (f s)^2 + 4 → 2^(s.sqrt / 6) < f s →
    ∃ n < s, ¬ IsSquare n ∧ f s ≤ f n

def H2 : Prop :=
  ∀ d t : ℕ, Squarefree d → 1 < t →
    213 < d * t^2 → ¬ (d * t^2).Prime → ¬ IsSquare (d * t^2) →
    226153980 ≤ f (d * t^2) → d * t^2 ≤ 2 * (f (d * t^2))^2 + 4 →
    2^((d * t^2).sqrt / 6) < f (d * t^2) →
    (∀ e u : ℕ, 1 < u → d * t^2 = e * u^2 → ¬ (u ∣ f e)) →
    (∀ e u x : ℕ, 1 < u → d * t^2 = e * u^2 →
      e * (f e)^2 + 1 = x*x → 2*x ≤ u → ¬ (u ∣ 2*x*f e)) →
    ∃ n < d * t^2, ¬ IsSquare n ∧ f (d * t^2) ≤ f n

theorem main : H1 → H2 → OMA.R_mse_2161989_R2.H1 := by
  intro squarefreeCase powerCase s cutoff composite nonsquare denomLower range
  have cutoff' : 213 < s := by
    by_contra! h
    exact (not_lt_of_ge denomLower) (finite_cutoff cutoff h composite nonsquare)
  by_cases small : f s ≤ 2^(s.sqrt / 6)
  · exact earlier_of_small_pell (by omega : 128 < s) small
  have high : 2^(s.sqrt / 6) < f s := Nat.lt_of_not_ge small
  by_cases squarefree : Squarefree s
  · exact squarefreeCase s cutoff' composite nonsquare squarefree denomLower range high
  by_contra missing
  have spos : 0 < s := by omega
  have indiv : ∀ e u : ℕ, 1 < u → s = e * u^2 → ¬ (u ∣ f e) := by
    intro e u hu heq hdiv
    obtain ⟨epos, ens, elt⟩ := factor_properties spos nonsquare hu heq
    obtain ⟨positive, solution⟩ := minimum_mem epos ens
    have lower : f e ≤ u * f e := by
      simpa only [one_mul] using Nat.mul_le_mul_right (f e) (show 1 ≤ u by omega)
    exact missing (smaller_of_scaled_solution hu heq ens elt positive solution lower hdiv)
  have indiv2 : ∀ e u x : ℕ, 1 < u → s = e * u^2 →
      e * (f e)^2 + 1 = x*x → 2*x ≤ u → ¬ (u ∣ 2*x*f e) := by
    intro e u x hu heq hx hbound hdiv
    obtain ⟨epos, ens, elt⟩ := factor_properties spos nonsquare hu heq
    have positive := (minimum_mem epos ens).1
    have xpos : 0 < x := by
      by_contra! h
      have zero : x = 0 := by omega
      simp [zero] at hx
    have cpos : 0 < 2*x*f e := by positivity
    have cle := Nat.mul_le_mul_right (f e) hbound
    exact missing (smaller_of_scaled_solution hu heq ens elt cpos (square_of_solution hx) cle hdiv)
  obtain ⟨d, t, _, ht, heq, hd⟩ := Nat.sq_mul_squarefree_of_pos spos
  have ht' : 1 < t := by
    by_contra! h
    have one : t = 1 := by omega
    have deq : d = s := by simpa [one] using heq
    exact squarefree (deq ▸ hd)
  have heq' : s = d * t^2 := by simpa only [mul_comm] using heq.symm
  rw [heq'] at cutoff' composite nonsquare denomLower range high indiv indiv2 missing
  exact missing (powerCase d t hd ht' cutoff' composite nonsquare denomLower range high indiv indiv2)

end OMA.R_mse_2161989_R2_H1_R1
