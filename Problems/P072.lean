import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace P072

def poch (a b : RatFunc ℚ) (m : ℕ) : RatFunc ℚ :=
  ∏ i ∈ Finset.range m, (1 - a * b ^ i)

def S (q : RatFunc ℚ) (N d : ℕ) : RatFunc ℚ :=
  ∑ k ∈ Finset.range ((N - 1) / d + 1),
    (1 + q ^ (4*k + 1)) * poch (q^2) (q^4) k ^ 3 /
      ((1 + q) * poch (q^4) (q^4) k ^ 3) * q^k

def prefactor (q : RatFunc ℚ) (n r : ℕ) : RatFunc ℚ :=
  let h := (n^r - 1) / 2
  let t := (n^(r-1) - 1) / 2
  ((∑ i ∈ Finset.range n, q^(2*i)) * poch (q^3) (q^4) h *
    poch (q^(5*n)) (q^(4*n)) t) /
    (poch (q^5) (q^4) h * poch (q^(3*n)) (q^(4*n)) t) /
    q^((n-1)/2)

def modulus (n r : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.Icc 1 r, Polynomial.cyclotomic (n^j) ℚ ^ 2

def congruence (n r d : ℕ) : Prop :=
  let q : RatFunc ℚ := RatFunc.X
  let Δ := S q (n^r) d - prefactor q n r * S (q^n) (n^(r-1)) d
  modulus n r ∣ Δ.num ∧ IsCoprime Δ.denom (modulus n r)

lemma poch_succ (a b : RatFunc ℚ) (k : ℕ) :
    poch a b (k+1) = poch a b k * (1 - a*b^k) := by
  simp only [poch, Finset.prod_range_succ]

lemma poch_shift (a b : RatFunc ℚ) (k : ℕ) :
    (1-a) * poch (a*b) b k = poch a b k * (1-a*b^k) := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ, ← mul_assoc, ih, poch_succ, pow_succ]
    ring

lemma poch_split (a b : RatFunc ℚ) (k s : ℕ) :
    poch a b (k+s) = poch a b k * poch (a*b^k) b s := by
  induction s with
  | zero => simp [poch]
  | succ s ih =>
    rw [← Nat.add_assoc, poch_succ, ih, poch_succ, pow_add]
    ring

lemma poch_terminates (b : RatFunc ℚ) (hb : b ≠ 0) (h k : ℕ) (hk : h < k) :
    poch (b^h)⁻¹ b k = 0 := by
  unfold poch
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
  rw [inv_mul_cancel₀ (pow_ne_zero h hb), sub_self]

lemma local_to_global (n r : ℕ) (hn : 1 < n) (f : RatFunc ℚ)
    (h : ∀ j ∈ Finset.Icc 1 r, Polynomial.cyclotomic (n^j) ℚ ^ 2 ∣ f.num) :
    modulus n r ∣ f.num ∧ IsCoprime f.denom (modulus n r) := by
  have hd : modulus n r ∣ f.num := by
    unfold modulus
    apply Finset.prod_dvd_of_coprime _ h
    intro i _ j _ hij
    exact (Polynomial.cyclotomic.isCoprime_rat
      ((pow_right_strictMono₀ hn).injective.ne hij)).pow
  exact ⟨hd, f.isCoprime_num_denom.symm.of_isCoprime_of_dvd_right hd⟩

lemma block_induction {R : Type*} [CommRing R] (F : ℕ → ℕ → R)
    (C : ℕ → R) (P : R) (diag : ∀ t, IsUnit (F t t))
    (eqn : ∀ t, ∑ b ∈ Finset.range (t+1), F t b * (C b - P) = 0) :
    ∀ t, C t = P := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have e := eqn t
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun b hb => by
      rw [ih b (Finset.mem_range.mp hb), sub_self, mul_zero]), zero_add] at e
    exact sub_eq_zero.mp ((diag t).mul_left_cancel (e.trans (mul_zero _).symm))

lemma parameter_pair {R : Type*} [CommRing R] (a x : R) :
    (1 - a*x) * (a - x) - a * (1-x)^2 = -x * (a-1)^2 := by
  ring

lemma poch_reverse (x b : RatFunc ℚ) (hx : x ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    poch (x / b^k) b k = (-x)^k / b^(k*(k+1)/2) * poch (b/x) b k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    have he : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
      rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
      omega
    have h1 : poch (x / b^(k+1)) b (k+1) = (1 - x / b^(k+1)) * poch (x / b^k) b k := by
      rw [Nat.add_comm k 1, poch_split, Nat.add_comm 1 k,
        show x / b^(k+1) * b^1 = x / b^k by rw [pow_succ, pow_one]; field_simp]
      simp [poch]
    rw [h1, ih, he, pow_add b _ (k+1), poch_succ (b/x), pow_succ (-x), pow_succ b k]
    have hk : b^k ≠ 0 := pow_ne_zero _ hb
    have hT : b^(k*(k+1)/2) ≠ 0 := pow_ne_zero _ hb
    generalize b^(k*(k+1)/2) = B at *
    generalize b^k = c at *
    generalize poch (b/x) b k = P
    generalize (-x)^k = Y
    field_simp
    ring

lemma dixon_telescope (q : RatFunc ℚ) (h : ℕ) :
    (1-q^2) * poch (q^6) (q^4) h =
      poch (q^2) (q^4) h * (1-q^(2*(2*h+1))) := by
  rw [show q^6 = q^2 * q^4 by ring, poch_shift, ← pow_mul, ← pow_add,
    show 2+4*h = 2*(2*h+1) by omega]

lemma dixon_tail (q : RatFunc ℚ) (hq : q ≠ 0) (h k : ℕ) (hk : h < k) :
    poch ((q^(2*(2*h+1)))⁻¹ * q^2) (q^4) k = 0 := by
  rw [show 2*(2*h+1) = 4*h+2 by omega, pow_add, pow_mul,
    mul_inv_rev, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_mul]
  exact poch_terminates _ (pow_ne_zero 4 hq) h k hk

def F (q a : RatFunc ℚ) (k : ℕ) : RatFunc ℚ :=
  (1 + q^(4*k+1)) / (1+q) * q^k *
    (poch (q^2) (q^4) k / poch (q^4) (q^4) k) *
    (poch (a*q^2) (q^4) k / poch (a*q^4) (q^4) k) *
    (poch (a⁻¹*q^2) (q^4) k / poch (a⁻¹*q^4) (q^4) k)

lemma F_tail (q : RatFunc ℚ) (hq : q ≠ 0) (h k : ℕ) (hk : h < k) :
    F q (q^(2*(2*h+1))) k = 0 := by
  unfold F
  rw [dixon_tail q hq h k hk, zero_div, mul_zero]

lemma S_eq_sum_F (q : RatFunc ℚ) (N d : ℕ) :
    S q N d = ∑ k ∈ Finset.range ((N-1)/d+1), F q 1 k := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [F, inv_one, one_mul, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-! ### Generic field development -/

section generic
variable {K : Type*} [Field K]

def N (x : K) (J e : ℤ) : K := (1 - x^e) * (1 - x^(e+J)) * (1 - x^(e-J))

def g (x : K) (J : ℤ) (k : ℕ) : K :=
  ∏ i ∈ Finset.range k, N x J (4*i+2) / N x J (4*i+4)

def tt (x : K) (J : ℤ) (k : ℕ) : K :=
  (1 + x^(4*k+1)) / (1+x) * x^k * g x J k

def PP (x : K) (H : ℕ) : K :=
  (x^H)⁻¹ * ((1 - x^(4*H+2)) / (1 - x^2)) *
    ∏ i ∈ Finset.range H, (1 - x^(4*i+3)) / (1 - x^(4*i+5))

lemma g_succ (x : K) (J : ℤ) (k : ℕ) :
    g x J (k+1) = g x J k * (N x J (4*k+2) / N x J (4*k+4)) := by
  simp only [g, Finset.prod_range_succ]

lemma ne_nat {x : K} (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (e : ℕ) (he : e ≠ 0) : 1 - x^e ≠ 0 := by
  have := ne e (by exact_mod_cast he)
  rw [zpow_natCast] at this
  exact sub_ne_zero.mpr this.symm

/-- explicit form of the ratio with J = 4H+2 -/
lemma N_ratio {x : K} (hx : x ≠ 0) (H k : ℕ) :
    N x (4*H+2) (4*k+2) / N x (4*H+2) (4*k+4) =
      ((1 - x^(4*k)*x^2) * (1 - x^(4*k)*x^(4*H)*x^4) * (x^(4*H) - x^(4*k))) /
      ((1 - x^(4*k)*x^4) * (1 - x^(4*k)*x^(4*H)*x^6) * (x^(4*H) - x^(4*k)*x^2)) := by
  have hz : x^(4*H) ≠ 0 := pow_ne_zero _ hx
  have h1 : N x (4*H+2) (4*k+2) = (1 - x^(4*k)*x^2) * (1 - x^(4*k)*x^(4*H)*x^4) *
      ((x^(4*H) - x^(4*k)) / x^(4*H)) := by
    rw [N, sub_div, div_self hz,
      show (4*k+2:ℤ) = ((4*k+2:ℕ):ℤ) by push_cast; rfl,
      show (((4*k+2:ℕ):ℤ) + (4*H+2):ℤ) = ((4*k+4*H+4:ℕ):ℤ) by push_cast; ring,
      show (((4*k+2:ℕ):ℤ) - (4*H+2):ℤ) = ((4*k:ℕ):ℤ) - ((4*H:ℕ):ℤ) by push_cast; ring,
      zpow_sub₀ hx, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  have h2 : N x (4*H+2) (4*k+4) = (1 - x^(4*k)*x^4) * (1 - x^(4*k)*x^(4*H)*x^6) *
      ((x^(4*H) - x^(4*k)*x^2) / x^(4*H)) := by
    rw [N, sub_div, div_self hz,
      show (4*k+4:ℤ) = ((4*k+4:ℕ):ℤ) by push_cast; rfl,
      show (((4*k+4:ℕ):ℤ) + (4*H+2):ℤ) = ((4*k+4*H+6:ℕ):ℤ) by push_cast; ring,
      show (((4*k+4:ℕ):ℤ) - (4*H+2):ℤ) = ((4*k+2:ℕ):ℤ) - ((4*H:ℕ):ℤ) by push_cast; ring,
      zpow_sub₀ hx, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  rw [h1, h2, ← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ hz]

lemma pow_sub_ne {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (a b : ℕ) (h : a ≠ b) :
    x^a - x^b ≠ 0 := by
  intro h0
  apply ne ((a:ℤ)-b) (by omega)
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, sub_eq_zero.mp h0, div_self (pow_ne_zero _ hx)]

lemma g_shift {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H k : ℕ) (hk : k ≤ H) :
    g x (4*((H+1:ℕ):ℤ)+2) k * ((x^(4*H)*x^4 - x^(4*k)) * (1 - x^(4*k)*x^(4*H)*x^6) *
        (1 - x^(4*H)*x^2)) =
      g x (4*H+2) k * ((1 - x^(4*k)*x^(4*H)*x^4) * (x^(4*H)*x^2 - x^(4*k)) *
        (1 - x^(4*H)*x^6)) := by
  induction k with
  | zero => simp [g]; ring
  | succ k ih =>
    have ih := ih (by omega)
    rw [g_succ, g_succ, N_ratio hx, N_ratio hx]
    have e1 : x^(4*(k+1)) = x^(4*k)*x^4 := by ring
    have e2 : x^(4*(H+1)) = x^(4*H)*x^4 := by ring
    rw [e1, e2]
    have n1 : 1 - x^(4*k)*x^4 ≠ 0 := by
      have h := ne_nat ne (4*k+4) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n2 : 1 - x^(4*k)*x^(4*H)*x^6 ≠ 0 := by
      have h := ne_nat ne (4*k+4*H+6) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n3 : 1 - x^(4*k)*x^(4*H)*x^10 ≠ 0 := by
      have h := ne_nat ne (4*k+4*H+10) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n4 : x^(4*H) - x^(4*k)*x^2 ≠ 0 := by
      have h := pow_sub_ne hx ne (4*H) (4*k+2) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n5 : x^(4*H)*x^4 - x^(4*k)*x^2 ≠ 0 := by
      have h := pow_sub_ne hx ne (4*H+4) (4*k+2) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n6 : x^(4*H)*x^4 - x^(4*k) ≠ 0 := by
      have h := pow_sub_ne hx ne (4*H+4) (4*k) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n7 : 1 - x^(4*H)*x^2 ≠ 0 := by
      have h := ne_nat ne (4*H+2) (by omega)
      intro h0; apply h; rw [← h0]; ring
    generalize x^(4*k) = y at *
    generalize x^(4*H) = z at *
    have ih' : g x (4*((H+1:ℕ):ℤ)+2) k = g x (4*H+2) k * ((1 - y*z*x^4) * (z*x^2 - y) *
        (1 - z*x^6)) / ((z*x^4 - y) * (1 - y*z*x^6) * (1 - z*x^2)) := by
      rw [eq_div_iff (by simp only [ne_eq, mul_eq_zero, not_or]; exact ⟨⟨n6, n2⟩, n7⟩), ih]
    rw [ih']
    have n8 := pow_ne_zero 2 hx
    rw [show z*x^4 - y*x^2 = x^2*(z*x^2-y) by ring] at n5
    replace n5 := (mul_ne_zero_iff.mp n5).2
    rw [show 1 - y*(z*x^4)*x^4 = 1 - y*z*x^8 by ring,
      show 1 - y*(z*x^4)*x^6 = 1 - y*z*x^10 by ring,
      show z*x^4 - y*x^2 = x^2*(z*x^2-y) by ring,
      show z*x^2 - y*x^4 = x^2*(z-y*x^2) by ring,
      show z*x^4 - y*x^4 = x^2*x^2*(z-y) by ring,
      show 1 - y*x^4*z*x^6 = 1 - y*z*x^10 by ring,
      show 1 - y*x^4*z*x^4 = 1 - y*z*x^8 by ring]
    generalize 1 - y*x^2 = a at *
    generalize 1 - y*x^4 = b at *
    generalize 1 - y*z*x^4 = c at *
    generalize 1 - y*z*x^6 = d at *
    generalize 1 - y*z*x^8 = e at *
    generalize 1 - y*z*x^10 = f at *
    generalize z*x^4-y = p at *
    generalize z*x^2-y = u at *
    generalize z-y*x^2 = v at *
    generalize z-y = w at *
    generalize 1-z*x^2 = r at *
    generalize 1-z*x^6 = s at *
    generalize x^2 = t at *
    generalize g x (4*H+2) k = G at *
    clear ih ih' ne
    field_simp

lemma one_add_ne {x : K} (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) : 1 + x ≠ 0 := by
  intro h
  apply ne_nat ne 2 (by omega)
  linear_combination (1-x)*h

lemma dixon_partial {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H k : ℕ) (hk : k ≤ H) :
    ∑ j ∈ Finset.range k, tt x (4*((H+1:ℕ):ℤ)+2) j =
      x⁻¹*((1-x^(4*H)*x^6)*(1-x^(4*H)*x^3)/((1-x^(4*H)*x^2)*(1-x^(4*H)*x^5))) *
        ∑ j ∈ Finset.range k, tt x (4*H+2) j -
      (1+x^(4*H)*x^4)*(1-x^(4*H)*x^6)*(1-x^(4*k))*(x^(4*H)*x^2-x^(4*k)) /
        ((1-x^(4*H)*x^2)*(1-x^(4*H)*x^5)*(x^(4*H)*x^4-x^(4*k))*(1+x)) * x^k * g x (4*H+2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have gs := g_shift hx ne H k (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, g_succ, N_ratio hx, tt, tt]
    have e1 : x^(4*(k+1)) = x^(4*k)*x^4 := by ring
    have e3 : x^(4*k+1) = x^(4*k)*x := by ring
    rw [e1, e3, pow_succ x k]
    have n1 : 1 - x^(4*k)*x^4 ≠ 0 := by
      have h := ne_nat ne (4*k+4) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n2 : 1 - x^(4*k)*x^(4*H)*x^6 ≠ 0 := by
      have h := ne_nat ne (4*k+4*H+6) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n4 : x^(4*H) - x^(4*k)*x^2 ≠ 0 := by
      have h := pow_sub_ne hx ne (4*H) (4*k+2) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n5 : x^(4*H) - x^(4*k) ≠ 0 := pow_sub_ne hx ne (4*H) (4*k) (by omega)
    have n6 : x^(4*H)*x^4 - x^(4*k) ≠ 0 := by
      have h := pow_sub_ne hx ne (4*H+4) (4*k) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n7 : 1 - x^(4*H)*x^2 ≠ 0 := by
      have h := ne_nat ne (4*H+2) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n8 : 1 - x^(4*H)*x^5 ≠ 0 := by
      have h := ne_nat ne (4*H+5) (by omega)
      intro h0; apply h; rw [← h0]; ring
    have n9 := one_add_ne ne
    generalize x^(4*k) = y at *
    generalize x^(4*H) = z at *
    generalize x^k = w at *
    generalize ∑ j ∈ Finset.range k, tt x (4*H+2) j = T at *
    have gs' : g x (4*((H+1:ℕ):ℤ)+2) k = g x (4*H+2) k * ((1 - y*z*x^4) * (z*x^2 - y) *
        (1 - z*x^6)) / ((z*x^4 - y) * (1 - y*z*x^6) * (1 - z*x^2)) := by
      rw [eq_div_iff (by simp only [ne_eq, mul_eq_zero, not_or]; exact ⟨⟨n6, n2⟩, n7⟩), gs]
    rw [gs']
    generalize g x (4*H+2) k = G at *
    have R : (1+z*x^4)*(1-z*x^6)*(1-y*x^4)*(z*x^2-y*x^4) /
        ((1-z*x^2)*(1-z*x^5)*(z*x^4-y*x^4)*(1+x)) * (w*x) *
        (G * ((1-y*x^2)*(1-y*z*x^4)*(z-y)/((1-y*x^4)*(1-y*z*x^6)*(z-y*x^2)))) =
        (1+z*x^4)*(1-z*x^6)*(1-y*x^2)*(1-y*z*x^4)/((1-z*x^2)*(1-z*x^5)*(1-y*z*x^6)*(1+x)*x)*w*G := by
      rw [show z*x^2 - y*x^4 = x^2*(z-y*x^2) by ring, show z*x^4 - y*x^4 = x^4*(z-y) by ring]
      generalize 1 - y*x^4 = b at *
      generalize 1 - y*z*x^6 = d at *
      generalize z-y*x^2 = v at *
      generalize z-y = t at *
      generalize 1-z*x^2 = r at *
      generalize 1-z*x^5 = s at *
      generalize 1+x = o at *
      clear ih gs gs' n6
      field_simp
    rw [R]
    clear R ih gs gs' n1 n4 n5 ne
    have key : (1+y*x)*((1 - y*z*x^4) * (z*x^2 - y) * (1 - z*x^6)) * ((1-z*x^5)*x)
        - (1-z*x^6)*(1-z*x^3)*(1+y*x)*((z*x^4 - y) * (1 - y*z*x^6))
        - (1+z*x^4)*(1-z*x^6)*(1-y)*(z*x^2-y)*x*(1 - y*z*x^6)
        + (1+z*x^4)*(1-z*x^6)*(1-y*x^2)*(1-y*z*x^4)*(z*x^4-y) = 0 := by ring
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (show w*G*((1+y*x)*((1 - y*z*x^4) * (z*x^2 - y) * (1 - z*x^6)) * ((1-z*x^5)*x)
        - (1-z*x^6)*(1-z*x^3)*(1+y*x)*((z*x^4 - y) * (1 - y*z*x^6))
        - (1+z*x^4)*(1-z*x^6)*(1-y)*(z*x^2-y)*x*(1 - y*z*x^6)
        + (1+z*x^4)*(1-z*x^6)*(1-y*x^2)*(1-y*z*x^4)*(z*x^4-y)) /
        ((1-z*x^2)*(1-z*x^5)*(z*x^4-y)*(1-y*z*x^6)*(1+x)*x) = 0 by rw [key]; simp)
    clear key
    generalize 1 - y*z*x^6 = d at *
    generalize z*x^4-y = p at *
    generalize 1-z*x^2 = r at *
    generalize 1-z*x^5 = s at *
    generalize 1+x = o at *
    generalize 1-z*x^6 = a1 at *
    generalize 1-z*x^3 = a2 at *
    generalize 1-y*z*x^4 = a3 at *
    generalize z*x^2-y = a4 at *
    field_simp
    ring

lemma dixon_step {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H : ℕ) :
    ∑ j ∈ Finset.range (H+1+1), tt x (4*((H+1:ℕ):ℤ)+2) j =
      x⁻¹*((1-x^(4*H)*x^6)*(1-x^(4*H)*x^3)/((1-x^(4*H)*x^2)*(1-x^(4*H)*x^5))) *
        ∑ j ∈ Finset.range (H+1), tt x (4*H+2) j := by
  have ih := dixon_partial hx ne H H le_rfl
  have gs := g_shift hx ne H H le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, tt, tt, tt,
    g_succ, N_ratio hx]
  have e1 : x^(4*(H+1)) = x^(4*H)*x^4 := by ring
  have e3 : x^(4*H+1) = x^(4*H)*x := by ring
  have e4 : x^(4*(H+1)+1) = x^(4*H)*x^5 := by ring
  rw [e4, e1, e3, pow_succ x H]
  have n1 : 1 - x^(4*H)*x^4 ≠ 0 := by
    have h := ne_nat ne (4*H+4) (by omega)
    intro h0; apply h; rw [← h0]; ring
  have n2 : 1 - x^(4*H)*x^(4*H)*x^6 ≠ 0 := by
    have h := ne_nat ne (4*H+4*H+6) (by omega)
    intro h0; apply h; rw [← h0]; ring
  have n3 : 1 - x^(4*H)*x^(4*H)*x^10 ≠ 0 := by
    have h := ne_nat ne (4*H+4*H+10) (by omega)
    intro h0; apply h; rw [← h0]; ring
  have n7 : 1 - x^(4*H)*x^2 ≠ 0 := by
    have h := ne_nat ne (4*H+2) (by omega)
    intro h0; apply h; rw [← h0]; ring
  have n8 : 1 - x^(4*H)*x^5 ≠ 0 := by
    have h := ne_nat ne (4*H+5) (by omega)
    intro h0; apply h; rw [← h0]; ring
  have n9 := one_add_ne ne
  have n10 : x^2 - 1 ≠ 0 := by
    have h := ne_nat ne 2 (by omega)
    intro h0; apply h; linear_combination -h0
  have n11 : x^4 - 1 ≠ 0 := by
    have h := ne_nat ne 4 (by omega)
    intro h0; apply h; linear_combination -h0
  have n12 : x^(4*H) ≠ 0 := pow_ne_zero _ hx
  generalize ∑ j ∈ Finset.range H, tt x (4*H+2) j = T at *
  generalize x^(4*H) = z at *
  generalize x^H = w at *
  have gs' : g x (4*((H+1:ℕ):ℤ)+2) H = g x (4*H+2) H * ((1 - z*z*x^4) * (x^2 - 1) *
      (1 - z*x^6)) / ((x^4 - 1) * (1 - z*z*x^6) * (1 - z*x^2)) := by
    rw [eq_div_iff (by simp only [ne_eq, mul_eq_zero, not_or]; exact ⟨⟨n11, n2⟩, n7⟩)]
    apply mul_left_cancel₀ n12
    linear_combination gs
  rw [gs']
  generalize g x (4*H+2) H = G at *
  clear ih gs gs' ne
  rw [show z*x^2 - z = z*(x^2-1) by ring, show z*x^4 - z = z*(x^4-1) by ring,
    show z*x^4 - z*x^2 = z*x^2*(x^2-1) by ring,
    show 1 - z*(z*x^4)*x^4 = 1 - z*z*x^8 by ring,
    show 1 - z*(z*x^4)*x^6 = 1 - z*z*x^10 by ring]
  have f1 : x^4 - 1 = (x^2-1)*(x^2+1) := by ring
  have f2 : 1 - z*z*x^6 = (1-z*x^3)*(1+z*x^3) := by ring
  have f3 : 1 - z*z*x^4 = (1-z*x^2)*(1+z*x^2) := by ring
  have f4 : 1 - z*z*x^8 = (1-z*x^4)*(1+z*x^4) := by ring
  have f5 : 1 - z*z*x^10 = (1-z*x^5)*(1+z*x^5) := by ring
  rw [f1] at n11 ⊢
  rw [f2] at n2 ⊢
  rw [f5] at n3 ⊢
  rw [f3, f4]
  have m1 := (mul_ne_zero_iff.mp n11).2
  have m2 := (mul_ne_zero_iff.mp n2).1
  have m3 := (mul_ne_zero_iff.mp n2).2
  have m4 := (mul_ne_zero_iff.mp n3).2
  clear n11 n2 n3 f1 f2 f3 f4 f5
  have key : -((1+z*x^4)*(1-z)*(1-z*x^3)*(1+z*x^3)*x) + (1+z*x)*(1+z*x^2)*(1-z*x^2)*(1-z*x^5)*x
      + (1+z*x^2)*(1-z*x^2)^2*(1+z*x^4)*(x^2+1)
      - (1-z*x^3)*(1+z*x)*(x^2+1)*(1-z*x^3)*(1+z*x^3) = 0 := by ring
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (show w*G*(1-z*x^6)*(-((1+z*x^4)*(1-z)*(1-z*x^3)*(1+z*x^3)*x)
      + (1+z*x)*(1+z*x^2)*(1-z*x^2)*(1-z*x^5)*x
      + (1+z*x^2)*(1-z*x^2)^2*(1+z*x^4)*(x^2+1)
      - (1-z*x^3)*(1+z*x)*(x^2+1)*(1-z*x^3)*(1+z*x^3)) /
      ((1-z*x^2)*(1-z*x^5)*(x^2+1)*(1-z*x^3)*(1+z*x^3)*x*(1+x)) = 0 by rw [key]; simp)
  clear key
  generalize 1-z*x^2 = r at *
  generalize 1-z*x^5 = s at *
  generalize 1-z*x^3 = u at *
  generalize 1+z*x^3 = v at *
  generalize 1+x = o at *
  generalize x^2+1 = q2 at *
  generalize x^2-1 = l at *
  generalize 1+z*x^5 = m5 at *
  generalize 1-z*x^4 = m6 at *
  generalize 1+z*x^2 = a1 at *
  generalize 1+z*x^4 = a2 at *
  generalize 1-z*x^6 = a3 at *
  generalize 1+z*x = a4 at *
  field_simp
  ring

lemma PP_succ {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H : ℕ) :
    PP x (H+1) = x⁻¹*((1-x^(4*H)*x^6)*(1-x^(4*H)*x^3)/((1-x^(4*H)*x^2)*(1-x^(4*H)*x^5))) *
      PP x H := by
  rw [PP, PP, Finset.prod_range_succ]
  have n7 := ne_nat ne (4*H+2) (by omega)
  rw [pow_add] at n7
  rw [show 4*(H+1)+2 = 4*H+6 by ring, pow_add x (4*H) 6, pow_add x (4*H) 2, pow_add x (4*H) 3,
    pow_add x (4*H) 5, pow_succ x H]
  have n12 : x^H ≠ 0 := pow_ne_zero _ hx
  generalize x^(4*H) = z at *
  generalize x^H = w at *
  generalize 1-z*x^2 = r at *
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem dixon {x : K} (hx : x ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H : ℕ) :
    ∑ j ∈ Finset.range (H+1), tt x (4*H+2) j = PP x H := by
  induction H with
  | zero =>
    have := one_add_ne ne
    have := ne_nat ne 2 (by omega)
    simp [tt, g, PP, *]
  | succ H ih => rw [dixon_step hx ne, ih, PP_succ hx ne]


/-! ### Units and second-order congruence -/

def U (O : Subring K) (f : K) : Prop := f ≠ 0 ∧ f ∈ O ∧ f⁻¹ ∈ O

def E (O : Subring K) (π f h : K) : Prop := ∃ u ∈ O, f - h = π^2 * u

section calculus
variable {O : Subring K} {π : K}

lemma U.mem {f : K} (h : U O f) : f ∈ O := h.2.1

lemma U.one : U O (1:K) := ⟨one_ne_zero, O.one_mem, by rw [inv_one]; exact O.one_mem⟩

lemma U.mul {f h : K} (hf : U O f) (hh : U O h) : U O (f*h) :=
  ⟨mul_ne_zero hf.1 hh.1, O.mul_mem hf.2.1 hh.2.1, by
    rw [mul_inv]; exact O.mul_mem hf.2.2 hh.2.2⟩

lemma U.inv {f : K} (hf : U O f) : U O f⁻¹ :=
  ⟨inv_ne_zero hf.1, hf.2.2, by rw [inv_inv]; exact hf.2.1⟩

lemma U.div {f h : K} (hf : U O f) (hh : U O h) : U O (f/h) := by
  rw [div_eq_mul_inv]; exact hf.mul hh.inv

lemma U.pow {f : K} (hf : U O f) (n : ℕ) : U O (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact U.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma U.zpow {f : K} (hf : U O f) (n : ℤ) : U O (f^n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hf.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hf.pow _).inv

lemma U.prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, U O (f i)) :
    U O (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact U.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma E.refl (f : K) : E O π f f := ⟨0, O.zero_mem, by ring⟩

lemma E.of_eq {f h : K} (e : f = h) : E O π f h := e ▸ E.refl f

lemma E.symm {f h : K} (e : E O π f h) : E O π h f := by
  obtain ⟨u, hu, e⟩ := e
  exact ⟨-u, O.neg_mem hu, by linear_combination -e⟩

lemma E.trans {f h k : K} (e : E O π f h) (e' : E O π h k) : E O π f k := by
  obtain ⟨u, hu, e⟩ := e
  obtain ⟨v, hv, e'⟩ := e'
  exact ⟨u+v, O.add_mem hu hv, by linear_combination e+e'⟩

lemma E.add {f h f' h' : K} (e : E O π f h) (e' : E O π f' h') : E O π (f+f') (h+h') := by
  obtain ⟨u, hu, e⟩ := e
  obtain ⟨v, hv, e'⟩ := e'
  exact ⟨u+v, O.add_mem hu hv, by linear_combination e+e'⟩

lemma E.sub {f h f' h' : K} (e : E O π f h) (e' : E O π f' h') : E O π (f-f') (h-h') := by
  obtain ⟨u, hu, e⟩ := e
  obtain ⟨v, hv, e'⟩ := e'
  exact ⟨u-v, O.sub_mem hu hv, by linear_combination e-e'⟩

lemma E.mul {f h f' h' : K} (e : E O π f h) (e' : E O π f' h') (hf : f ∈ O) (hh : h' ∈ O) :
    E O π (f*f') (h*h') := by
  obtain ⟨u, hu, e⟩ := e
  obtain ⟨v, hv, e'⟩ := e'
  exact ⟨f*v+u*h', O.add_mem (O.mul_mem hf hv) (O.mul_mem hu hh), by
    linear_combination f*e'+h'*e⟩

lemma E.mul_left {f h c : K} (e : E O π f h) (hc : c ∈ O) : E O π (c*f) (c*h) := by
  obtain ⟨u, hu, e⟩ := e
  exact ⟨c*u, O.mul_mem hc hu, by linear_combination c*e⟩

lemma E.inv {f h : K} (e : E O π f h) (hf : U O f) (hh : U O h) : E O π f⁻¹ h⁻¹ := by
  obtain ⟨u, hu, e⟩ := e
  refine ⟨-(u*f⁻¹*h⁻¹), O.neg_mem (O.mul_mem (O.mul_mem hu hf.2.2) hh.2.2), ?_⟩
  have h1 := hf.1
  have h2 := hh.1
  field_simp
  linear_combination -e

lemma E.div {f h f' h' : K} (e : E O π f h) (e' : E O π f' h') (hf : f ∈ O)
    (hf' : U O f') (hh : U O h') : E O π (f/f') (h/h') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact e.mul (e'.inv hf' hh) hf hh.2.2

lemma E.sum {ι : Type*} (s : Finset ι) (f h : ι → K) (H : ∀ i ∈ s, E O π (f i) (h i)) :
    E O π (∑ i ∈ s, f i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact E.refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

lemma E.prod {ι : Type*} (s : Finset ι) (f h : ι → K) (H : ∀ i ∈ s, E O π (f i) (h i))
    (hf : ∀ i ∈ s, f i ∈ O) (hh : ∀ i ∈ s, h i ∈ O) :
    E O π (∏ i ∈ s, f i) (∏ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact E.refl _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => H i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hh i (Finset.mem_insert_of_mem hi)))
      (hf a (Finset.mem_insert_self _ _))
      (O.prod_mem fun i hi => hh i (Finset.mem_insert_of_mem hi))

end calculus

/-- `x` behaves like `q` near a primitive `m`-th root of unity, `m = 4μ+1`. -/
structure Loc (O : Subring K) (π x : K) (μ : ℕ) : Prop where
  hx : U O x
  hπ : π ∈ O
  ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1
  nd : ∀ e : ℤ, ¬ ((4*μ+1 : ℕ) : ℤ) ∣ e → U O (1 - x^e)
  pl : ∀ e : ℕ, U O (1 + x^e)
  dv : ∀ e : ℤ, ∃ u ∈ O, 1 - (x^(4*μ+1))^e = π * u
  rt : ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → U O ((1 - (x^(4*μ+1))^u) / (1 - (x^(4*μ+1))^v))

lemma N_scale (x : K) (m : ℕ) (J e : ℤ) : N x (m*J) (m*e) = N (x^m) J e := by
  have h : ∀ f : ℤ, (x^m)^f = x^((m:ℤ)*f) := fun f => by rw [zpow_mul, zpow_natCast]
  rw [N, N, h, h, h, mul_add (m:ℤ), mul_sub (m:ℤ)]

section blocks
variable {O : Subring K} {π x : K} {μ : ℕ}

lemma Loc.N_unit (L : Loc O π x μ) (J e : ℤ) (he : ¬ ((4*μ+1 : ℕ) : ℤ) ∣ e) :
    U O (N x (((4*μ+1 : ℕ) : ℤ)*J) e) := by
  refine ((L.nd _ he).mul (L.nd _ ?_)).mul (L.nd _ ?_)
  · rwa [dvd_add_left (dvd_mul_right _ _)]
  · rwa [dvd_sub_left (dvd_mul_right _ _)]

lemma Loc.N_E (L : Loc O π x μ) (J e : ℤ) :
    E O π (N x (((4*μ+1 : ℕ) : ℤ)*J) e) (N x (((4*μ+1 : ℕ) : ℤ)*0) e) := by
  have h1 : 1 - x^e ∈ O := O.sub_mem O.one_mem (L.hx.zpow _).mem
  obtain ⟨u, hu, hu'⟩ := L.dv J
  have ha : x^(((4*μ+1 : ℕ) : ℤ)*J) = (x^(4*μ+1))^J := by rw [zpow_mul, zpow_natCast]
  have hA : U O ((x^(4*μ+1))^J) := (L.hx.pow _).zpow _
  refine ⟨-((1-x^e)*x^e*((x^(4*μ+1))^J)⁻¹*u^2), O.neg_mem (O.mul_mem (O.mul_mem
    (O.mul_mem h1 (L.hx.zpow _).mem) hA.2.2) (O.pow_mem hu 2)), ?_⟩
  rw [N, N, mul_zero, add_zero, sub_zero, zpow_add₀ L.hx.1, zpow_sub₀ L.hx.1, ha]
  have hA0 := hA.1
  generalize (x^(4*μ+1))^J = a at *
  generalize x^e = y at *
  have : (π*u)^2 = (1-a)^2 := by rw [hu']
  field_simp
  linear_combination ((1-y)*y)*this

lemma Loc.N_small (L : Loc O π x μ) (J e : ℤ) :
    E O π (N x (((4*μ+1 : ℕ) : ℤ)*J) (((4*μ+1 : ℕ) : ℤ)*e)) 0 := by
  rw [N_scale, N]
  obtain ⟨u, hu, h1⟩ := L.dv e
  obtain ⟨v, hv, h2⟩ := L.dv (e+J)
  have h3 : 1 - (x^(4*μ+1))^(e-J) ∈ O := O.sub_mem O.one_mem ((L.hx.pow _).zpow _).mem
  refine ⟨u*v*(1 - (x^(4*μ+1))^(e-J)), O.mul_mem (O.mul_mem hu hv) h3, ?_⟩
  rw [h1, h2]; ring

lemma Loc.N_mem (L : Loc O π x μ) (J e : ℤ) : N x J e ∈ O :=
  O.mul_mem (O.mul_mem (O.sub_mem O.one_mem (L.hx.zpow _).mem)
    (O.sub_mem O.one_mem (L.hx.zpow _).mem)) (O.sub_mem O.one_mem (L.hx.zpow _).mem)

lemma ndvd_num (μ b i : ℕ) (hi : i < 4*μ+1) (h : i ≠ 2*μ) :
    ¬ ((4*μ+1 : ℕ) : ℤ) ∣ 4*(((4*μ+1)*b+i : ℕ):ℤ)+2 := by
  rintro ⟨c, hc⟩
  push_cast at hc
  have h1 : (4*(i:ℤ)+2) = (4*μ+1)*(c-4*b) := by linear_combination hc
  generalize c-4*(b:ℤ) = c' at h1
  have hi' : (i:ℤ) < 4*μ+1 := by exact_mod_cast hi
  have h2 : 0 < c' := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ -c' by omega)
    linarith [Int.natCast_nonneg i]
  have h3 : c' < 4 := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ c'-4 by omega)
    linarith
  interval_cases c' <;> omega

lemma ndvd_den (μ b i : ℕ) (hi : i < 4*μ+1) (h : i ≠ 4*μ) :
    ¬ ((4*μ+1 : ℕ) : ℤ) ∣ 4*(((4*μ+1)*b+i : ℕ):ℤ)+4 := by
  rintro ⟨c, hc⟩
  push_cast at hc
  have h1 : (4*(i:ℤ)+4) = (4*μ+1)*(c-4*b) := by linear_combination hc
  generalize c-4*(b:ℤ) = c' at h1
  have hi' : (i:ℤ) < 4*μ := by omega
  have h2 : 0 < c' := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ -c' by omega)
    linarith [Int.natCast_nonneg i]
  have h3 : c' < 4 := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ c'-4 by omega)
    linarith
  interval_cases c' <;> omega

/-- one ratio of the summand, at parameter `x^(mJ)` -/
def RR (x : K) (μ : ℕ) (J : ℤ) (k : ℕ) : K :=
  N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(k:ℤ)+2) / N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(k:ℤ)+4)

/-- the unmarked part of a full block -/
def VV (x : K) (μ : ℕ) (J : ℤ) (b : ℕ) : K :=
  (∏ i ∈ (Finset.range (4*μ+1)).erase (2*μ),
      N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(((4*μ+1)*b+i : ℕ):ℤ)+2)) /
    ∏ i ∈ (Finset.range (4*μ+1)).erase (4*μ),
      N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(((4*μ+1)*b+i : ℕ):ℤ)+4)

lemma block_prod (x : K) (μ : ℕ) (J : ℤ) (b : ℕ) :
    ∏ i ∈ Finset.range (4*μ+1), RR x μ J ((4*μ+1)*b+i) =
      N (x^(4*μ+1)) J (4*b+2) / N (x^(4*μ+1)) J (4*b+4) * VV x μ J b := by
  simp only [RR]
  rw [Finset.prod_div_distrib,
    ← Finset.mul_prod_erase (Finset.range (4*μ+1)) _ (Finset.mem_range.mpr (by omega : 2*μ < 4*μ+1)),
    ← Finset.mul_prod_erase (Finset.range (4*μ+1))
      (fun i => N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(((4*μ+1)*b+i : ℕ):ℤ)+4))
      (Finset.mem_range.mpr (by omega : 4*μ < 4*μ+1)),
    VV, mul_div_mul_comm,
    show 4*(((4*μ+1)*b+2*μ : ℕ):ℤ)+2 = ((4*μ+1 : ℕ) : ℤ)*(4*b+2) by push_cast; ring,
    show 4*(((4*μ+1)*b+4*μ : ℕ):ℤ)+4 = ((4*μ+1 : ℕ) : ℤ)*(4*b+4) by push_cast; ring,
    N_scale, N_scale]

lemma g_block (x : K) (μ : ℕ) (J : ℤ) (b s : ℕ) :
    g x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s) =
      g (x^(4*μ+1)) J b * ((∏ j ∈ Finset.range b, VV x μ J j) *
        ∏ i ∈ Finset.range s, RR x μ J ((4*μ+1)*b+i)) := by
  have h : ∀ k, g x (((4*μ+1 : ℕ) : ℤ)*J) k = ∏ i ∈ Finset.range k, RR x μ J i := fun _ => rfl
  rw [h, Finset.prod_range_add, ← mul_assoc]
  congr 1
  induction b with
  | zero => simp [g]
  | succ b ih =>
    rw [mul_add, mul_one, Finset.prod_range_add, ih, block_prod, g_succ, Finset.prod_range_succ]
    ring

/-- the cofactor of a term in block `b` -/
def UU (x : K) (μ : ℕ) (J : ℤ) (b s : ℕ) : K :=
  (1 + x^(4*((4*μ+1)*b+s)+1)) / (1+x) * x^s /
      ((1 + (x^(4*μ+1))^(4*b+1)) / (1 + x^(4*μ+1))) *
    ((∏ j ∈ Finset.range b, VV x μ J j) *
        ∏ i ∈ Finset.range s, RR x μ J ((4*μ+1)*b+i))

lemma Loc.tt_block (L : Loc O π x μ) (J : ℤ) (b s : ℕ) :
    tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s) = tt (x^(4*μ+1)) J b * UU x μ J b s := by
  rw [tt, g_block, tt, UU, pow_add x ((4*μ+1)*b) s, pow_mul x (4*μ+1) b]
  have h1 : 1 + (x^(4*μ+1))^(4*b+1) ≠ 0 := by rw [← pow_mul]; exact (L.pl _).1
  have h2 := (L.pl (4*μ+1)).1
  generalize 1 + (x^(4*μ+1))^(4*b+1) = A at *
  generalize 1 + x^(4*μ+1) = B at *
  generalize (∏ j ∈ Finset.range b, VV x μ J j) *
        ∏ i ∈ Finset.range s, RR x μ J ((4*μ+1)*b+i) = M
  generalize (1 + x^(4*((4*μ+1)*b+s)+1)) / (1+x) = Z
  field_simp

lemma Loc.num_U (L : Loc O π x μ) (J : ℤ) (b : ℕ) :
    ∀ i ∈ (Finset.range (4*μ+1)).erase (2*μ),
      U O (N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(((4*μ+1)*b+i : ℕ):ℤ)+2)) := fun i hi => by
  rw [Finset.mem_erase, Finset.mem_range] at hi
  exact L.N_unit _ _ (ndvd_num μ b i hi.2 hi.1)

lemma Loc.den_U (L : Loc O π x μ) (J : ℤ) (b : ℕ) :
    ∀ i ∈ (Finset.range (4*μ+1)).erase (4*μ),
      U O (N x (((4*μ+1 : ℕ) : ℤ)*J) (4*(((4*μ+1)*b+i : ℕ):ℤ)+4)) := fun i hi => by
  rw [Finset.mem_erase, Finset.mem_range] at hi
  exact L.N_unit _ _ (ndvd_den μ b i hi.2 hi.1)

lemma Loc.VV_U (L : Loc O π x μ) (J : ℤ) (b : ℕ) : U O (VV x μ J b) :=
  (U.prod _ _ (L.num_U J b)).div (U.prod _ _ (L.den_U J b))

lemma Loc.VV_E (L : Loc O π x μ) (J : ℤ) (b : ℕ) : E O π (VV x μ J b) (VV x μ 0 b) :=
  E.div (E.prod _ _ _ (fun i _ => L.N_E _ _) (fun _ hi => (L.num_U J b _ hi).mem)
      (fun _ hi => (L.num_U 0 b _ hi).mem))
    (E.prod _ _ _ (fun i _ => L.N_E _ _) (fun _ hi => (L.den_U J b _ hi).mem)
      (fun _ hi => (L.den_U 0 b _ hi).mem))
    (U.prod _ _ (L.num_U J b)).mem (U.prod _ _ (L.den_U J b)) (U.prod _ _ (L.den_U 0 b))

lemma Loc.RR_mem (L : Loc O π x μ) (J : ℤ) (b i : ℕ) (hi : i < 4*μ) :
    RR x μ J ((4*μ+1)*b+i) ∈ O := by
  rw [RR, div_eq_mul_inv]
  exact O.mul_mem (L.N_mem _ _) (L.N_unit _ _ (ndvd_den μ b i (by omega) (by omega))).2.2

lemma Loc.RR_E (L : Loc O π x μ) (J : ℤ) (b i : ℕ) (hi : i < 4*μ) :
    E O π (RR x μ J ((4*μ+1)*b+i)) (RR x μ 0 ((4*μ+1)*b+i)) :=
  E.div (L.N_E _ _) (L.N_E _ _) (L.N_mem _ _)
    (L.N_unit _ _ (ndvd_den μ b i (by omega) (by omega)))
    (L.N_unit _ _ (ndvd_den μ b i (by omega) (by omega)))

lemma Loc.pre_U (L : Loc O π x μ) (b s : ℕ) :
    U O ((1 + x^(4*((4*μ+1)*b+s)+1)) / (1+x) * x^s /
      ((1 + (x^(4*μ+1))^(4*b+1)) / (1 + x^(4*μ+1)))) := by
  have h1 : U O (1+x) := by simpa using L.pl 1
  have h2 : U O (1 + (x^(4*μ+1))^(4*b+1)) := by rw [← pow_mul]; exact L.pl _
  exact (((L.pl _).div h1).mul (L.hx.pow s)).div (h2.div (L.pl _))

lemma Loc.UU_E (L : Loc O π x μ) (J : ℤ) (b s : ℕ) (hs : s ≤ 4*μ) :
    E O π (UU x μ J b s) (UU x μ 0 b s) := by
  have hb : ∀ J : ℤ, ∀ i ∈ Finset.range s, RR x μ J ((4*μ+1)*b+i) ∈ O := fun J i hi =>
    L.RR_mem J b i (by have := Finset.mem_range.mp hi; omega)
  exact (E.mul (E.prod _ _ _ (fun j _ => L.VV_E J j) (fun j _ => (L.VV_U J j).mem)
      (fun j _ => (L.VV_U 0 j).mem))
    (E.prod _ _ _ (fun i hi => L.RR_E J b i (by have := Finset.mem_range.mp hi; omega))
      (hb J) (hb 0))
    (O.prod_mem fun j _ => (L.VV_U J j).mem) (O.prod_mem (hb 0))).mul_left (L.pre_U b s).mem

lemma Loc.UU_tail (L : Loc O π x μ) (J : ℤ) (b s : ℕ) (h1 : 2*μ < s) (hs : s ≤ 4*μ) :
    E O π (UU x μ J b s) 0 := by
  have hb : ∀ i ∈ (Finset.range s).erase (2*μ), RR x μ J ((4*μ+1)*b+i) ∈ O := fun i hi =>
    L.RR_mem J b i (by
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega)
  have key : E O π (RR x μ J ((4*μ+1)*b+2*μ)) 0 := by
    have h := L.N_small J (4*b+2)
    rw [show ((4*μ+1 : ℕ) : ℤ)*(4*b+2) = 4*(((4*μ+1)*b+2*μ : ℕ):ℤ)+2 by push_cast; ring] at h
    have := h.mul_left (L.N_unit J _ (ndvd_den μ b (2*μ) (by omega) (by omega))).2.2
    rwa [mul_zero, ← div_eq_inv_mul] at this
  rw [UU, ← Finset.mul_prod_erase (Finset.range s) _ (Finset.mem_range.mpr h1)]
  have := key.mul_left (O.mul_mem (O.mul_mem (L.pre_U b s).mem
    (O.prod_mem fun j (_ : j ∈ Finset.range b) => (L.VV_U J j).mem)) (O.prod_mem hb))
  rw [mul_zero] at this
  refine E.trans (E.of_eq ?_) this
  ring

/-- admissible parameters: the denominators in the variable `Q` never vanish -/
def Adm (J : ℤ) : Prop := ∀ j : ℕ, 4*(j:ℤ)+4+J ≠ 0 ∧ 4*(j:ℤ)+4-J ≠ 0

lemma Loc.rt' (L : Loc O π x μ) (u v : ℤ) (hv : v ≠ 0) :
    (1 - (x^(4*μ+1))^u) / (1 - (x^(4*μ+1))^v) ∈ O := by
  by_cases hu : u = 0
  · rw [hu, zpow_zero, sub_self, zero_div]; exact O.zero_mem
  · exact (L.rt u v hu hv).mem

lemma N_div (x : K) (J e f : ℤ) : N x J e / N x J f =
    (1-x^e)/(1-x^f) * ((1-x^(e+J))/(1-x^(f+J))) * ((1-x^(e-J))/(1-x^(f-J))) := by
  rw [N, N, mul_div_mul_comm, mul_div_mul_comm]

lemma Loc.ttQ_pre (L : Loc O π x μ) (b : ℕ) :
    U O ((1 + (x^(4*μ+1))^(4*b+1)) / (1 + x^(4*μ+1)) * (x^(4*μ+1))^b) := by
  have h2 : U O (1 + (x^(4*μ+1))^(4*b+1)) := by rw [← pow_mul]; exact L.pl _
  exact (h2.div (L.pl _)).mul ((L.hx.pow _).pow _)

lemma Loc.ttQ_mem (L : Loc O π x μ) (J : ℤ) (hJ : Adm J) (b : ℕ) :
    tt (x^(4*μ+1)) J b ∈ O := by
  refine O.mul_mem (L.ttQ_pre b).mem (O.prod_mem fun j _ => ?_)
  rw [N_div]
  exact O.mul_mem (O.mul_mem (L.rt' _ _ (by omega)) (L.rt' _ _ (hJ j).1)) (L.rt' _ _ (hJ j).2)

lemma Loc.ttQ_U (L : Loc O π x μ) (t : ℕ) : U O (tt (x^(4*μ+1)) (4*t+2) t) := by
  refine (L.ttQ_pre t).mul (U.prod _ _ fun j hj => ?_)
  have := Finset.mem_range.mp hj
  rw [N_div]
  exact ((L.rt _ _ (by omega) (by omega)).mul (L.rt _ _ (by omega) (by omega))).mul
    (L.rt _ _ (by omega) (by omega))

def CC (x : K) (μ b : ℕ) : K := ∑ s ∈ Finset.range (2*μ+1), UU x μ 0 b s

lemma Loc.half_block (L : Loc O π x μ) (J : ℤ) (hJ : Adm J) (b : ℕ) :
    E O π (∑ s ∈ Finset.range (2*μ+1), tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s))
      (tt (x^(4*μ+1)) J b * CC x μ b) := by
  rw [CC, Finset.mul_sum]
  refine E.sum _ _ _ fun s hs => ?_
  have := Finset.mem_range.mp hs
  rw [L.tt_block]
  exact (L.UU_E J b s (by omega)).mul_left (L.ttQ_mem J hJ b)

lemma Loc.full_block (L : Loc O π x μ) (J : ℤ) (hJ : Adm J) (b : ℕ) :
    E O π (∑ s ∈ Finset.range (4*μ+1), tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s))
      (tt (x^(4*μ+1)) J b * CC x μ b) := by
  have e : ∑ s ∈ Finset.range (4*μ+1), tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s) =
      ∑ s ∈ Finset.range (2*μ+1), tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s) +
      ∑ s ∈ Finset.range (2*μ), tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+(2*μ+1+s)) := by
    rw [← Finset.sum_range_add (fun s => tt x (((4*μ+1 : ℕ) : ℤ)*J) ((4*μ+1)*b+s))]
    congr 2; ring
  rw [e, ← add_zero (tt (x^(4*μ+1)) J b * CC x μ b)]
  refine (L.half_block J hJ b).add ?_
  refine E.trans (E.sum _ _ (fun _ => 0) fun s hs => ?_) (E.of_eq (by simp))
  have := Finset.mem_range.mp hs
  rw [L.tt_block]
  have h := (L.UU_tail J b (2*μ+1+s) (by omega) (by omega)).mul_left (L.ttQ_mem J hJ b)
  rwa [mul_zero] at h

lemma Loc.full_sum (L : Loc O π x μ) (J : ℤ) (hJ : Adm J) (B : ℕ) :
    E O π (∑ k ∈ Finset.range ((4*μ+1)*B), tt x (((4*μ+1 : ℕ) : ℤ)*J) k)
      (∑ b ∈ Finset.range B, tt (x^(4*μ+1)) J b * CC x μ b) := by
  induction B with
  | zero => exact E.of_eq (by simp)
  | succ B ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ _ B]
    exact ih.add (L.full_block J hJ B)

lemma Loc.half_sum (L : Loc O π x μ) (J : ℤ) (hJ : Adm J) (B : ℕ) :
    E O π (∑ k ∈ Finset.range ((4*μ+1)*B+(2*μ+1)), tt x (((4*μ+1 : ℕ) : ℤ)*J) k)
      (∑ b ∈ Finset.range (B+1), tt (x^(4*μ+1)) J b * CC x μ b) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ _ B]
  exact (L.full_sum J hJ B).add (L.half_block J hJ B)

end blocks

/-! ### Product comparison (Lemma 2) -/

section products
variable {O : Subring K} {π x : K} {μ : ℕ}

lemma pair_even (F : ℕ → K) (n : ℕ) :
    ∏ i ∈ Finset.range (2*n), F i = ∏ i ∈ Finset.range n, F i * F (2*n-1-i) := by
  rw [Finset.prod_mul_distrib, two_mul, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1; omega

lemma pair_odd (F : ℕ → K) (n : ℕ) :
    ∏ i ∈ Finset.range (2*n+1), F i = F n * ∏ i ∈ Finset.range n, F (n-1-i) * F (n+1+i) := by
  rw [Finset.prod_mul_distrib, show 2*n+1 = n+1+n by ring, Finset.prod_range_add,
    Finset.prod_range_succ, Finset.prod_range_reflect F n]
  ring

lemma Loc.f_mem (L : Loc O π x μ) (e : ℕ) : 1 - x^e ∈ O :=
  O.sub_mem O.one_mem (L.hx.pow _).mem

lemma Loc.pair_E (L : Loc O π x μ) (e e' w : ℕ) (h : e + e' = (4*μ+1)*w) :
    E O π ((1 - x^(e+2*(4*μ+1))) * (1 - x^(e'+2*(4*μ+1))))
      ((x^(4*μ+1))^2 * ((1 - x^e) * (1 - x^e'))) := by
  obtain ⟨u, hu, h1⟩ := L.dv 2
  obtain ⟨v, hv, h2⟩ := L.dv ((w+2 : ℕ) : ℤ)
  refine ⟨u*v, O.mul_mem hu hv, ?_⟩
  rw [zpow_natCast, pow_add, ← pow_mul x _ w, ← h, pow_add x e] at h2
  have h1' : 1 - (x^(4*μ+1))^2 = π*u := by rw [← h1]; norm_cast
  rw [show π^2*(u*v) = (π*u)*(π*v) by ring, ← h1', ← h2, pow_add, pow_add, mul_comm 2 (4*μ+1),
    pow_mul]
  ring

lemma Loc.prod_E (L : Loc O π x μ) (A w₁ w₂ : ℕ)
    (h1 : 2*A+8*μ = (4*μ+1)*w₁) (h2 : 2*A+8*μ = (4*μ+1)*w₂) :
    E O π ((∏ i ∈ Finset.range μ, (1-x^(A+4*(μ-1-i))) * (1-x^(A+4*(μ+1+i)))) *
        ∏ i ∈ Finset.range μ, (1-x^(A+4*(2*μ+1+i))) * (1-x^(A+4*(2*μ+1+(2*μ-1-i)))))
      ((∏ i ∈ Finset.range μ, (1-x^(A+2+4*i)) * (1-x^(A+2+4*(2*μ-1-i)))) *
        ∏ i ∈ Finset.range μ, (1-x^(A+2+4*(2*μ+(μ-1-i)))) * (1-x^(A+2+4*(2*μ+(μ+1+i))))) := by
  have m2 : ∀ a b : ℕ, (1-x^a)*(1-x^b) ∈ O := fun a b => O.mul_mem (L.f_mem a) (L.f_mem b)
  have hQ : (x^(4*μ+1))^2 ∈ O := ((L.hx.pow _).pow _).mem
  have a2 : E O π (∏ i ∈ Finset.range μ, (1-x^(A+4*(2*μ+1+i))) * (1-x^(A+4*(2*μ+1+(2*μ-1-i)))))
      (∏ i ∈ Finset.range μ, (x^(4*μ+1))^2 * ((1-x^(A+2+4*i)) * (1-x^(A+2+4*(2*μ-1-i))))) := by
    refine E.prod _ _ _ (fun i hi => ?_) (fun i _ => m2 _ _) (fun i _ => O.mul_mem hQ (m2 _ _))
    have := Finset.mem_range.mp hi
    have h := L.pair_E (A+2+4*i) (A+2+4*(2*μ-1-i)) w₁ (by omega)
    rwa [show A+2+4*i+2*(4*μ+1) = A+4*(2*μ+1+i) by ring,
      show A+2+4*(2*μ-1-i)+2*(4*μ+1) = A+4*(2*μ+1+(2*μ-1-i)) by ring] at h
  have b2 : E O π (∏ i ∈ Finset.range μ,
        (1-x^(A+2+4*(2*μ+(μ-1-i)))) * (1-x^(A+2+4*(2*μ+(μ+1+i)))))
      (∏ i ∈ Finset.range μ, (x^(4*μ+1))^2 * ((1-x^(A+4*(μ-1-i))) * (1-x^(A+4*(μ+1+i))))) := by
    refine E.prod _ _ _ (fun i hi => ?_) (fun i _ => m2 _ _) (fun i _ => O.mul_mem hQ (m2 _ _))
    have := Finset.mem_range.mp hi
    have h := L.pair_E (A+4*(μ-1-i)) (A+4*(μ+1+i)) w₂ (by omega)
    rwa [show A+4*(μ-1-i)+2*(4*μ+1) = A+2+4*(2*μ+(μ-1-i)) by ring,
      show A+4*(μ+1+i)+2*(4*μ+1) = A+2+4*(2*μ+(μ+1+i)) by ring] at h
  rw [Finset.prod_mul_distrib (f := fun _ => (x^(4*μ+1))^2)] at a2 b2
  refine (a2.mul_left (O.prod_mem fun i _ => m2 _ _)).trans (E.trans (E.of_eq ?_)
    (b2.symm.mul_left (O.prod_mem fun i _ => m2 _ _)))
  ring

lemma ndvd_B (μ t i : ℕ) (hi : i < 4*μ+1) (h : i ≠ 3*μ) :
    ¬ ((4*μ+1 : ℕ) : ℤ) ∣ ((4*((4*μ+1)*t+2*μ)+3+2+4*i : ℕ):ℤ) := by
  rintro ⟨c, hc⟩
  push_cast at hc
  have h1 : (4*(i:ℤ)+3) = (4*μ+1)*(c-4*t-2) := by linear_combination hc
  generalize c-4*(t:ℤ)-2 = c' at h1
  have hi' : (i:ℤ) < 4*μ+1 := by exact_mod_cast hi
  have h2 : 0 < c' := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ -c' by omega)
    linarith [Int.natCast_nonneg i]
  have h3 : c' < 4 := by
    by_contra h0
    have := mul_nonneg (show (0:ℤ) ≤ 4*μ+1 by omega) (show 0 ≤ c'-4 by omega)
    linarith
  interval_cases c' <;> omega

lemma Loc.nd' (L : Loc O π x μ) (e : ℕ) (h : ¬ ((4*μ+1 : ℕ) : ℤ) ∣ (e:ℤ)) : U O (1 - x^e) := by
  have := L.nd e h
  rwa [zpow_natCast] at this

lemma Loc.rtn (L : Loc O π x μ) (u v : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    U O ((1 - (x^(4*μ+1))^u) / (1 - (x^(4*μ+1))^v)) := by
  have := L.rt u v (by exact_mod_cast hu) (by exact_mod_cast hv)
  rwa [zpow_natCast, zpow_natCast] at this

lemma Loc.ratio_E (L : Loc O π x μ) (t : ℕ) :
    E O π (∏ i ∈ Finset.range (4*μ+1),
        (1 - x^(4*((4*μ+1)*t+2*μ)+3+4*i)) / (1 - x^(4*((4*μ+1)*t+2*μ)+3+2+4*i)))
      ((1 - (x^(4*μ+1))^(4*t+3)) / (1 - (x^(4*μ+1))^(4*t+5))) := by
  have hn := L.prod_E (4*((4*μ+1)*t+2*μ)+3) (8*t+6) (8*t+6) (by ring) (by ring)
  have hB := fun i hi h => L.nd' _ (ndvd_B μ t i hi h)
  generalize hA : 4*((4*μ+1)*t+2*μ)+3 = A at *
  have eA : ∏ i ∈ Finset.range (4*μ+1), (1 - x^(A+4*i)) = (1 - (x^(4*μ+1))^(4*t+3)) *
      ((∏ i ∈ Finset.range μ, (1-x^(A+4*(μ-1-i))) * (1-x^(A+4*(μ+1+i)))) *
        ∏ i ∈ Finset.range μ, (1-x^(A+4*(2*μ+1+i))) * (1-x^(A+4*(2*μ+1+(2*μ-1-i))))) := by
    rw [show 4*μ+1 = (2*μ+1)+2*μ by ring, Finset.prod_range_add,
      pair_odd (fun i => 1 - x^(A+4*i)), pair_even (fun i => 1 - x^(A+4*(2*μ+1+i))),
      ← pow_mul, show (2*μ+1+2*μ)*(4*t+3) = A+4*μ by rw [← hA]; ring]
    ring
  have eB : ∏ i ∈ Finset.range (4*μ+1), (1 - x^(A+2+4*i)) = (1 - (x^(4*μ+1))^(4*t+5)) *
      ((∏ i ∈ Finset.range μ, (1-x^(A+2+4*i)) * (1-x^(A+2+4*(2*μ-1-i)))) *
        ∏ i ∈ Finset.range μ, (1-x^(A+2+4*(2*μ+(μ-1-i)))) * (1-x^(A+2+4*(2*μ+(μ+1+i))))) := by
    rw [show 4*μ+1 = 2*μ+(2*μ+1) by ring, Finset.prod_range_add,
      pair_even (fun i => 1 - x^(A+2+4*i)), pair_odd (fun i => 1 - x^(A+2+4*(2*μ+i))),
      ← pow_mul, show (2*μ+(2*μ+1))*(4*t+5) = A+2+4*(2*μ+μ) by rw [← hA]; ring]
    ring
  have uB : U O ((∏ i ∈ Finset.range μ, (1-x^(A+2+4*i)) * (1-x^(A+2+4*(2*μ-1-i)))) *
        ∏ i ∈ Finset.range μ, (1-x^(A+2+4*(2*μ+(μ-1-i)))) * (1-x^(A+2+4*(2*μ+(μ+1+i))))) := by
    refine (U.prod _ _ fun i hi => ?_).mul (U.prod _ _ fun i hi => ?_)
    · have := Finset.mem_range.mp hi
      exact (hB _ (by omega) (by omega)).mul (hB _ (by omega) (by omega))
    · have := Finset.mem_range.mp hi
      exact (hB _ (by omega) (by omega)).mul (hB _ (by omega) (by omega))
  rw [Finset.prod_div_distrib, eA, eB, mul_div_mul_comm]
  have h1 := hn.mul_left uB.2.2
  rw [inv_mul_cancel₀ uB.1, ← div_eq_inv_mul] at h1
  have h2 := h1.mul_left (L.rtn (4*t+3) (4*t+5) (by omega) (by omega)).mem
  rwa [mul_one] at h2

lemma Loc.PPQ_U (L : Loc O π x μ) (t : ℕ) : U O (PP (x^(4*μ+1)) t) :=
  (((L.hx.pow _).pow _).inv.mul (L.rtn _ _ (by omega) (by omega))).mul
    (U.prod _ _ fun _ _ => L.rtn _ _ (by omega) (by omega))

lemma Loc.PP0_U (L : Loc O π x μ) : U O (PP x (2*μ)) := by
  rcases Nat.eq_zero_or_pos μ with h | h
  · subst h
    have : PP x (2*0) = 1 := by
      simp [PP, div_self (ne_nat L.ne 2 (by omega))]
    rw [this]; exact U.one
  · have h2 : U O (1 - x^2) := L.nd' 2 (by
      intro hd
      have := Int.le_of_dvd (by norm_num) hd
      push_cast at this; omega)
    have hn : U O (∏ i ∈ Finset.range (2*μ), (1 - x^(4*i+3))) := U.prod _ _ fun i hi => by
      have hi := Finset.mem_range.mp hi
      refine L.nd' _ ?_
      intro hd
      rw [Int.natCast_dvd_natCast] at hd
      obtain ⟨c, hc⟩ := hd
      have : c < 2 := by
        by_contra h0
        have := Nat.mul_le_mul_left (4*μ+1) (show 2 ≤ c by omega)
        omega
      interval_cases c <;> omega
    have hd : U O (∏ i ∈ (Finset.range (2*μ)).erase (μ-1), (1 - x^(4*i+5))) :=
      U.prod _ _ fun i hi => by
        rw [Finset.mem_erase, Finset.mem_range] at hi
        refine L.nd' _ ?_
        intro hd
        rw [Int.natCast_dvd_natCast] at hd
        obtain ⟨c, hc⟩ := hd
        have : c < 2 := by
          by_contra h0
          have := Nat.mul_le_mul_left (4*μ+1) (show 2 ≤ c by omega)
          omega
        interval_cases c <;> omega
    have e : PP x (2*μ) = (x^(2*μ))⁻¹ * ((1 - (x^(4*μ+1))^2) / (1 - (x^(4*μ+1))^1)) *
        ((∏ i ∈ Finset.range (2*μ), (1 - x^(4*i+3))) /
          ((1-x^2) * ∏ i ∈ (Finset.range (2*μ)).erase (μ-1), (1 - x^(4*i+5)))) := by
      rw [PP, Finset.prod_div_distrib, ← Finset.mul_prod_erase (Finset.range (2*μ))
        (fun i => 1 - x^(4*i+5)) (Finset.mem_range.mpr (by omega : μ-1 < 2*μ)),
        show 4*(μ-1)+5 = 4*μ+1 by omega, ← pow_mul,
        show 4*(2*μ)+2 = (4*μ+1)*2 by ring, pow_one]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [e]
    exact ((L.hx.pow _).inv.mul (L.rtn _ _ (by omega) (by omega))).mul (hn.div (h2.mul hd))

lemma E.mem {f h : K} (e : E O π f h) (hπ : π ∈ O) (hh : h ∈ O) : f ∈ O := by
  obtain ⟨u, hu, e⟩ := e
  rw [show f = h + π^2*u by linear_combination e]
  exact O.add_mem hh (O.mul_mem (O.pow_mem hπ 2) hu)

lemma PP_add {x : K} (ne : ∀ e : ℤ, e ≠ 0 → x^e ≠ 1) (H n : ℕ) :
    PP x (H+n) = PP x H * ((x^n)⁻¹ * ((1 - x^(4*(H+n)+2)) / (1 - x^(4*H+2))) *
      ∏ i ∈ Finset.range n, (1 - x^(4*H+3+4*i)) / (1 - x^(4*H+3+2+4*i))) := by
  have h : ∏ i ∈ Finset.range n, (1 - x^(4*(H+i)+3)) / (1 - x^(4*(H+i)+5)) =
      ∏ i ∈ Finset.range n, (1 - x^(4*H+3+4*i)) / (1 - x^(4*H+3+2+4*i)) :=
    Finset.prod_congr rfl fun i _ => by
      rw [show 4*(H+i)+3 = 4*H+3+4*i by ring, show 4*(H+i)+5 = 4*H+3+2+4*i by ring]
  rw [PP, PP, Finset.prod_range_add, h, pow_add x H n, mul_inv]
  have h1 := ne_nat ne (4*H+2) (by omega)
  generalize ∏ i ∈ Finset.range n, (1 - x^(4*H+3+4*i)) / (1 - x^(4*H+3+2+4*i)) = X
  generalize ∏ i ∈ Finset.range H, (1 - x^(4*i+3)) / (1 - x^(4*i+5)) = Y
  generalize 1 - x^(4*H+2) = r at *
  generalize 1 - x^(4*(H+n)+2) = r'
  simp only [div_eq_mul_inv]
  have : r * r⁻¹ = 1 := mul_inv_cancel₀ h1
  linear_combination (-((x^H)⁻¹ * (x^n)⁻¹ * r' * (1-x^2)⁻¹ * X * Y)) * this

theorem Loc.PP_E (L : Loc O π x μ) (t : ℕ) :
    E O π (PP x ((4*μ+1)*t+2*μ)) (PP x (2*μ) * PP (x^(4*μ+1)) t) := by
  induction t with
  | zero =>
    refine E.of_eq ?_
    have h1 := ne_nat L.ne ((4*μ+1)*2) (by omega)
    rw [pow_mul] at h1
    rw [mul_zero, zero_add, show PP (x^(4*μ+1)) 0 = 1 by simp [PP, div_self h1], mul_one]
  | succ t ih =>
    have hQ : ∀ e : ℤ, e ≠ 0 → (x^(4*μ+1))^e ≠ 1 := fun e he => by
      rw [← zpow_natCast, ← zpow_mul]
      exact L.ne _ (mul_ne_zero (by exact_mod_cast (by omega : 4*μ+1 ≠ 0)) he)
    rw [show (4*μ+1)*(t+1)+2*μ = ((4*μ+1)*t+2*μ)+(4*μ+1) by ring, PP_add L.ne,
      PP_add hQ t 1, ← mul_assoc (PP x (2*μ))]
    have hp : ((x^(4*μ+1))^1)⁻¹ *
        ((1 - (x^(4*μ+1))^(4*(t+1)+2)) / (1 - (x^(4*μ+1))^(4*t+2))) ∈ O :=
      (((L.hx.pow _).pow _).inv.mul (L.rtn _ _ (by omega) (by omega))).mem
    refine E.mul ih ?_ (ih.mem L.hπ (L.PP0_U.mul (L.PPQ_U t)).mem) ?_
    · have := (L.ratio_E t).mul_left hp
      rw [Finset.prod_range_one, mul_zero, add_zero, add_zero,
        show 4*((4*μ+1)*t+2*μ+(4*μ+1))+2 = (4*μ+1)*(4*(t+1)+2) by ring,
        show 4*((4*μ+1)*t+2*μ)+2 = (4*μ+1)*(4*t+2) by ring, pow_mul x _ (4*(t+1)+2),
        pow_mul x _ (4*t+2)]
      rw [pow_one] at this ⊢
      exact this
    · refine O.mul_mem hp ?_
      rw [Finset.prod_range_one]
      exact (L.rtn _ _ (by omega) (by omega)).mem

lemma Loc.neQ (L : Loc O π x μ) : ∀ e : ℤ, e ≠ 0 → (x^(4*μ+1))^e ≠ 1 := fun e he => by
  rw [← zpow_natCast, ← zpow_mul]
  exact L.ne _ (mul_ne_zero (by exact_mod_cast (by omega : 4*μ+1 ≠ 0)) he)

theorem Loc.CC_E (L : Loc O π x μ) (t : ℕ) : E O π (CC x μ t) (PP x (2*μ)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hJ : Adm (4*(t:ℤ)+2) := fun j => ⟨by omega, by omega⟩
    have h1 := L.half_sum _ hJ t
    have h2 := dixon L.hx.1 L.ne ((4*μ+1)*t+2*μ)
    rw [show 4*(((4*μ+1)*t+2*μ : ℕ):ℤ)+2 = ((4*μ+1 : ℕ):ℤ)*(4*(t:ℤ)+2) by push_cast; ring,
      add_assoc] at h2
    rw [h2] at h1
    have h3 := h1.symm.trans (L.PP_E t)
    rw [← dixon (L.hx.pow _).1 L.neQ t, Finset.mul_sum, Finset.sum_range_succ,
      Finset.sum_range_succ] at h3
    have h4 : E O π (∑ b ∈ Finset.range t, tt (x^(4*μ+1)) (4*(t:ℤ)+2) b * CC x μ b)
        (∑ b ∈ Finset.range t, PP x (2*μ) * tt (x^(4*μ+1)) (4*(t:ℤ)+2) b) :=
      E.sum _ _ _ fun b hb => by
        rw [mul_comm (PP x (2*μ))]
        exact (ih b (Finset.mem_range.mp hb)).mul_left (L.ttQ_mem _ hJ b)
    have h5 := (h3.sub h4).mul_left (L.ttQ_U t).2.2
    have h0 := (L.ttQ_U t).1
    rw [add_sub_cancel_left, add_sub_cancel_left, inv_mul_cancel_left₀ h0,
      mul_comm (PP x (2*μ)), inv_mul_cancel_left₀ h0] at h5
    exact h5

lemma Adm_zero : Adm 0 := fun j => ⟨by omega, by omega⟩

lemma Loc.collect (L : Loc O π x μ) (B : ℕ) :
    E O π (∑ b ∈ Finset.range B, tt (x^(4*μ+1)) 0 b * CC x μ b)
      (PP x (2*μ) * ∑ b ∈ Finset.range B, tt (x^(4*μ+1)) 0 b) := by
  rw [Finset.mul_sum]
  refine E.sum _ _ _ fun b _ => ?_
  rw [mul_comm (PP x (2*μ))]
  exact (L.CC_E b).mul_left (L.ttQ_mem _ Adm_zero b)

theorem Loc.S_full (L : Loc O π x μ) (B : ℕ) :
    E O π (∑ k ∈ Finset.range ((4*μ+1)*B), tt x 0 k)
      (PP x (2*μ) * ∑ b ∈ Finset.range B, tt (x^(4*μ+1)) 0 b) := by
  have h := L.full_sum 0 Adm_zero B
  rw [mul_zero] at h
  exact h.trans (L.collect B)

theorem Loc.S_half (L : Loc O π x μ) (B : ℕ) :
    E O π (∑ k ∈ Finset.range ((4*μ+1)*B+(2*μ+1)), tt x 0 k)
      (PP x (2*μ) * ∑ b ∈ Finset.range (B+1), tt (x^(4*μ+1)) 0 b) := by
  have h := L.half_sum 0 Adm_zero B
  rw [mul_zero] at h
  exact h.trans (L.collect (B+1))

end products

end generic

/-! ### The local ring at a cyclotomic polynomial -/

section concrete
open Polynomial

local notation "φ" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

lemma φ_inj : Function.Injective φ := RatFunc.algebraMap_injective ℚ

/-- rational functions regular at the prime `Φ` -/
def OO (Φ : ℚ[X]) (h : Prime Φ) : Subring (RatFunc ℚ) where
  carrier := {f | ∃ a b : ℚ[X], ¬ Φ ∣ b ∧ f * φ b = φ a}
  mul_mem' := by
    rintro f f' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
    refine ⟨a*a', b*b', h.not_dvd_mul hb hb', ?_⟩
    rw [map_mul, map_mul]; linear_combination f' * φ b' * e + φ a * e'
  one_mem' := ⟨1, 1, fun h1 => h.not_isUnit (isUnit_of_dvd_one h1), by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
    refine ⟨a*b'+a'*b, b*b', h.not_dvd_mul hb hb', ?_⟩
    simp only [map_mul, map_add]; linear_combination φ b' * e + φ b * e'
  zero_mem' := ⟨0, 1, fun h1 => h.not_isUnit (isUnit_of_dvd_one h1), by simp⟩
  neg_mem' := by
    rintro f ⟨a, b, hb, e⟩
    exact ⟨-a, b, hb, by rw [map_neg]; linear_combination -e⟩

variable {Φ : ℚ[X]} {h : Prime Φ}

lemma OO_poly (p : ℚ[X]) : φ p ∈ OO Φ h :=
  ⟨p, 1, fun h1 => h.not_isUnit (isUnit_of_dvd_one h1), by simp⟩

lemma OO_unit (p : ℚ[X]) (hp : ¬ Φ ∣ p) : U (OO Φ h) (φ p) := by
  have h0 : φ p ≠ 0 := by
    intro h0
    apply hp
    rw [φ_inj (h0.trans (map_zero _).symm)]
    exact dvd_zero _
  exact ⟨h0, OO_poly p, 1, p, hp, by rw [inv_mul_cancel₀ h0, map_one]⟩

lemma OO_local (f k : RatFunc ℚ) (hf : U (OO Φ h) f) (e : E (OO Φ h) (φ Φ) k f) :
    U (OO Φ h) k := by
  obtain ⟨f0, ⟨a, b, hb, e1⟩, ⟨c, d, hd, e2⟩⟩ := hf
  obtain ⟨u, ⟨a', b', hb', e3⟩, e4⟩ := e
  have ha : ¬ Φ ∣ a := by
    intro ha
    have : a * c = b * d := φ_inj (by
      rw [map_mul, map_mul, ← e1, ← e2]; field_simp)
    exact h.not_dvd_mul hb hd (this ▸ Dvd.dvd.mul_right ha c)
  have hn : ¬ Φ ∣ a*b' + Φ^2*a'*b := by
    intro hn
    exact h.not_dvd_mul ha hb' ((dvd_add_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (dvd_pow_self Φ two_ne_zero) a') b)).mp hn)
  have u1 := OO_unit (h := h) _ hn
  have u2 := OO_unit (h := h) _ (h.not_dvd_mul hb hb')
  have : k = φ (a*b' + Φ^2*a'*b) / φ (b*b') := by
    rw [eq_div_iff u2.1]
    simp only [map_mul, map_add, map_pow]
    linear_combination φ b * φ b' * e4 + φ b' * e1 + (φ Φ)^2 * φ b * e3
  rw [this]; exact u1.div u2

lemma OO_num (f : RatFunc ℚ) (e : E (OO Φ h) (φ Φ) f 0) : Φ^2 ∣ f.num := by
  obtain ⟨u, ⟨a, b, hb, e1⟩, e2⟩ := e
  have hd : φ f.denom ≠ 0 := by
    intro h0
    exact f.denom_ne_zero (φ_inj (h0.trans (map_zero _).symm))
  have e3 : φ f.num = f * φ f.denom := by
    rw [← div_eq_iff hd, RatFunc.num_div_denom]
  have e4 : f.num * b = Φ^2 * (a * f.denom) := φ_inj (by
    simp only [map_mul, map_pow]
    rw [e3]
    linear_combination φ f.denom * φ b * e2 + (φ Φ)^2 * φ f.denom * e1)
  have hc : IsCoprime (Φ^2) b := (h.irreducible.coprime_iff_not_dvd.mpr hb).pow_left
  exact hc.dvd_of_dvd_mul_right (Dvd.intro _ e4.symm)

lemma inv_form (y : RatFunc ℚ) (hy : y ≠ 0) (k : ℕ) :
    1 - y^(-(k:ℤ)) = -(y^k)⁻¹ * (1 - y^k) := by
  have := pow_ne_zero k hy
  rw [zpow_neg, zpow_natCast]
  field_simp
  ring

lemma concrete_loc (c μ : ℕ) (hc : 0 < c) (hodd : Odd (c*(4*μ+1)))
    (h : Prime (cyclotomic (c*(4*μ+1)) ℚ)) :
    Loc (OO _ h) (φ (cyclotomic (c*(4*μ+1)) ℚ)) ((RatFunc.X : RatFunc ℚ)^c) μ := by
  have hM : c*(4*μ+1) ≠ 0 := by positivity
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (c*(4*μ+1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hM⟩
  have hdv : ∀ p : ℚ[X], aeval z p ≠ 0 → ¬ cyclotomic (c*(4*μ+1)) ℚ ∣ p := by
    rintro p hp ⟨w, rfl⟩
    apply hp
    have : aeval z (cyclotomic (c*(4*μ+1)) ℚ) = 0 := by
      rw [aeval_def, ← eval_map, map_cyclotomic]
      exact hz.isRoot_cyclotomic (Nat.pos_of_ne_zero hM)
    rw [map_mul, this, zero_mul]
  have hX : φ X = (RatFunc.X : RatFunc ℚ) := RatFunc.algebraMap_X
  have hz0 : z ≠ 0 := hz.ne_zero hM
  have ux : U (OO _ h) ((RatFunc.X : RatFunc ℚ)^c) := by
    rw [← hX]
    exact (OO_unit _ (hdv _ (by simpa using hz0))).pow c
  have nek : ∀ k : ℕ, k ≠ 0 → ((RatFunc.X : RatFunc ℚ)^c)^k ≠ 1 := by
    intro k hk h1
    rw [← pow_mul, ← hX, ← map_pow, ← map_one φ] at h1
    have := congrArg natDegree (φ_inj h1)
    rw [natDegree_X_pow, natDegree_one] at this
    exact (mul_ne_zero hc.ne' hk) this
  have neZ : ∀ e : ℤ, e ≠ 0 → ((RatFunc.X : RatFunc ℚ)^c)^e ≠ 1 := by
    intro e he h1
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · rw [zpow_natCast] at h1; exact nek k (by omega) h1
    · rw [zpow_neg, zpow_natCast, inv_eq_one] at h1; exact nek k (by omega) h1
  have hQ : ∀ k : ℕ, ((RatFunc.X : RatFunc ℚ)^c)^k = φ (X^(c*k)) := by
    intro k; rw [map_pow, hX, pow_mul]
  have neg_one_mem : U (OO _ h) (-1 : RatFunc ℚ) :=
    ⟨by norm_num, (OO _ h).neg_mem (OO _ h).one_mem, by
      rw [show (-1 : RatFunc ℚ)⁻¹ = -1 by norm_num]
      exact (OO _ h).neg_mem (OO _ h).one_mem⟩
  have rt1 : ∀ u : ℤ, u ≠ 0 → U (OO _ h)
      ((1 - (((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))^u) /
        (1 - ((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))) := by
    have base : ∀ k : ℕ, k ≠ 0 → U (OO _ h)
      ((1 - (((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))^k) /
        (1 - ((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))) := by
      intro k hk
      have h1 : 1 - ((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1) ≠ 0 :=
        sub_ne_zero.mpr (nek _ (by omega)).symm
      have : (1 - (((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))^k) /
          (1 - ((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1)) =
          φ (∑ i ∈ Finset.range k, (X^(c*(4*μ+1)))^i) := by
        rw [div_eq_iff h1, hQ, map_sum]
        simp only [map_pow φ (X^(c*(4*μ+1)))]
        have := geom_sum_mul (φ (X^(c*(4*μ+1)))) k
        linear_combination this
      rw [this]
      refine OO_unit _ (hdv _ ?_)
      simp [hz.pow_eq_one, hk]
    intro u hu
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg u
    · rw [zpow_natCast]; exact base k (by omega)
    · rw [inv_form _ (pow_ne_zero _ ux.1), mul_div_assoc]
      refine U.mul ?_ (base k (by omega))
      rw [neg_eq_neg_one_mul]
      exact neg_one_mem.mul ((ux.pow _).pow _).inv
  refine ⟨ux, OO_poly _, neZ, ?_, ?_, ?_, ?_⟩
  · have base : ∀ k : ℕ, ¬ (4*μ+1) ∣ k → U (OO _ h) (1 - ((RatFunc.X : RatFunc ℚ)^c)^k) := by
      intro k hk
      rw [hQ, ← map_one φ, ← map_sub]
      refine OO_unit _ (hdv _ ?_)
      simp only [map_sub, map_one, map_pow, aeval_X]
      intro h0
      have := (hz.pow_eq_one_iff_dvd (c*k)).mp (sub_eq_zero.mp h0).symm
      exact hk (Nat.dvd_of_mul_dvd_mul_left hc this)
    intro e he
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · rw [zpow_natCast]; exact base k (by rwa [Int.natCast_dvd_natCast] at he)
    · rw [inv_form _ ux.1, neg_eq_neg_one_mul]
      exact (neg_one_mem.mul (ux.pow _).inv).mul
        (base k (by rwa [Int.dvd_neg, Int.natCast_dvd_natCast] at he))
  · intro k
    rw [hQ, ← map_one φ, ← map_add]
    refine OO_unit _ (hdv _ ?_)
    simp only [map_add, map_one, map_pow, aeval_X]
    intro h0
    have h1 : z^(c*k) = -1 := by linear_combination h0
    have h2 : (z^(c*k))^(c*(4*μ+1)) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [h1, hodd.neg_one_pow] at h2
    norm_num at h2
  · have base : ∀ k : ℕ, ∃ u ∈ OO _ h, 1 - (((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))^k =
        φ (cyclotomic (c*(4*μ+1)) ℚ) * u := by
      intro k
      have hd : cyclotomic (c*(4*μ+1)) ℚ ∣ 1 - (X^(c*(4*μ+1)))^k := by
        rw [← dvd_neg, neg_sub]
        refine (cyclotomic.dvd_X_pow_sub_one _ ℚ).trans ?_
        simpa using sub_dvd_pow_sub_pow (X^(c*(4*μ+1)) : ℚ[X]) 1 k
      obtain ⟨w, hw⟩ := hd
      refine ⟨φ w, OO_poly w, ?_⟩
      rw [← map_mul, ← hw, hQ, map_sub, map_one, map_pow φ (X^(c*(4*μ+1)))]
    intro e
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · rw [zpow_natCast]; exact base k
    · obtain ⟨u, hu, e⟩ := base k
      refine ⟨-((((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1))^k)⁻¹ * u,
        (OO _ h).mul_mem ((OO _ h).neg_mem ((ux.pow _).pow _).inv.mem) hu, ?_⟩
      rw [inv_form _ (pow_ne_zero _ ux.1), e]; ring
  · intro u v hu hv
    have h1 : 1 - ((RatFunc.X : RatFunc ℚ)^c)^(4*μ+1) ≠ 0 :=
        sub_ne_zero.mpr (nek _ (by omega)).symm
    have := (rt1 u hu).div (rt1 v hv)
    rwa [div_div_div_cancel_right₀ h1] at this

end concrete

/-! ### Assembly -/

lemma poch_pow (q : RatFunc ℚ) (a b k : ℕ) :
    poch (q^a) (q^b) k = ∏ i ∈ Finset.range k, (1 - q^(a+b*i)) := by
  rw [poch]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_add]

lemma S_eq_tt (q : RatFunc ℚ) (N' d : ℕ) :
    S q N' d = ∑ k ∈ Finset.range ((N'-1)/d+1), tt q 0 k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : g q 0 k = poch (q^2) (q^4) k ^ 3 / poch (q^4) (q^4) k ^ 3 := by
    rw [poch_pow, poch_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : N q 0 (4*(i:ℤ)+2) = (1 - q^(2+4*i))^3 := by
      rw [N, add_zero, sub_zero, show 4*(i:ℤ)+2 = ((2+4*i : ℕ):ℤ) by push_cast; ring,
        zpow_natCast]; ring
    have e2 : N q 0 (4*(i:ℤ)+4) = (1 - q^(4+4*i))^3 := by
      rw [N, add_zero, sub_zero, show 4*(i:ℤ)+4 = ((4+4*i : ℕ):ℤ) by push_cast; ring,
        zpow_natCast]; ring
    rw [e1, e2]
  rw [tt, h, mul_div_mul_comm]
  ring

lemma prefactor_eq (q : RatFunc ℚ) (hq : q ≠ 0) (ne : ∀ e : ℤ, e ≠ 0 → q^e ≠ 1)
    (n r t ν : ℕ) (hn : n = 2*ν+1) (ht : (n^(r-1)-1)/2 = t) (hh : (n^r-1)/2 = n*t+ν) :
    prefactor q n r = PP q (n*t+ν) / PP (q^n) t := by
  have hν : (n-1)/2 = ν := by omega
  have h2 := ne_nat ne 2 (by omega)
  have hbig := ne_nat ne (n*(4*t+2)) (by subst hn; positivity)
  have geo : ∑ i ∈ Finset.range n, q^(2*i) = (1 - q^(2*n)) / (1 - q^2) := by
    rw [eq_div_iff h2, pow_mul]
    have := geom_sum_mul (q^2) n
    simp only [pow_mul]
    linear_combination -this
  have p1 : ∏ i ∈ Finset.range t, (1 - (q^n)^(4*i+3)) = poch (q^(3*n)) (q^(4*n)) t := by
    rw [poch_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul]; congr 2; ring
  have p2 : ∏ i ∈ Finset.range t, (1 - (q^n)^(4*i+5)) = poch (q^(5*n)) (q^(4*n)) t := by
    rw [poch_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul]; congr 2; ring
  have p3 : ∏ i ∈ Finset.range (n*t+ν), (1 - q^(4*i+3)) = poch (q^3) (q^4) (n*t+ν) := by
    rw [poch_pow]
    exact Finset.prod_congr rfl fun i _ => by congr 2; ring
  have p4 : ∏ i ∈ Finset.range (n*t+ν), (1 - q^(4*i+5)) = poch (q^5) (q^4) (n*t+ν) := by
    rw [poch_pow]
    exact Finset.prod_congr rfl fun i _ => by congr 2; ring
  simp only [prefactor]
  rw [ht, hh, hν, geo, PP, PP, Finset.prod_div_distrib, Finset.prod_div_distrib, p1, p2, p3, p4,
    show 4*(n*t+ν)+2 = n*(4*t+2) by subst hn; ring, ← pow_mul q n (4*t+2), ← pow_mul q n t,
    ← pow_mul q n 2, mul_comm n 2, pow_add q (n*t) ν]
  have a1 : q^(n*t) ≠ 0 := pow_ne_zero _ hq
  have hb : (1 - q^(n*(4*t+2))) * (1 - q^(n*(4*t+2)))⁻¹ = 1 := mul_inv_cancel₀ hbig
  have ha : q^(n*t) * (q^(n*t))⁻¹ = 1 := mul_inv_cancel₀ a1
  generalize poch (q^(3*n)) (q^(4*n)) t = P1
  generalize poch (q^(5*n)) (q^(4*n)) t = P2
  generalize poch (q^3) (q^4) (n*t+ν) = P3
  generalize poch (q^5) (q^4) (n*t+ν) = P4
  generalize 1 - q^(n*(4*t+2)) = Z at *
  generalize q^(n*t) = Y at *
  generalize q^ν = W
  generalize 1 - q^(2*n) = V
  generalize 1 - q^2 = R
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (-(V*R⁻¹*P3*P2*P4⁻¹*P1⁻¹*W⁻¹)) * hb +
    (-(V*R⁻¹*P3*P2*P4⁻¹*P1⁻¹*W⁻¹*Z*Z⁻¹)) * ha

lemma Loc.S_E {O : Subring (RatFunc ℚ)} {π x : RatFunc ℚ} {μ : ℕ} (L : Loc O π x μ)
    (T d : ℕ) (hd : d = 1 ∨ d = 2) :
    E O π (S x ((4*μ+1)*(2*T+1)) d) (PP x (2*μ) * S (x^(4*μ+1)) (2*T+1) d) := by
  rw [S_eq_tt, S_eq_tt]
  rcases hd with rfl | rfl
  · have h1 : 0 < (4*μ+1)*(2*T+1) := by positivity
    rw [Nat.div_one, Nat.div_one, Nat.sub_add_cancel h1, Nat.sub_add_cancel (by omega)]
    exact L.S_full _
  · have h1 : ((4*μ+1)*(2*T+1)-1)/2+1 = (4*μ+1)*T+(2*μ+1) := by
      rw [show (4*μ+1)*(2*T+1) = 2*((4*μ+1)*T+2*μ)+1 by ring]; omega
    rw [h1, show (2*T+1-1)/2 = T by omega]
    exact L.S_half _

lemma pow_mod4 (n : ℕ) (hn : n % 4 = 1) (j : ℕ) : ∃ μ, n^j = 4*μ+1 := by
  refine ⟨n^j/4, ?_⟩
  have : n^j % 4 = 1 := by simp [Nat.pow_mod, hn]
  omega

theorem local_dvd (n r d j : ℕ) (hn : 1 < n) (hn4 : n % 4 = 1) (hd : d = 1 ∨ d = 2)
    (hj : 1 ≤ j) (hjr : j ≤ r) :
    Polynomial.cyclotomic (n^j) ℚ ^ 2 ∣
      (S RatFunc.X (n^r) d - prefactor RatFunc.X n r * S (RatFunc.X^n) (n^(r-1)) d).num := by
  obtain ⟨μ, hμ⟩ := pow_mod4 n hn4 j
  obtain ⟨μ', hμ'⟩ := pow_mod4 n hn4 (j-1)
  obtain ⟨T', hT'⟩ := pow_mod4 n hn4 (r-j)
  obtain ⟨T, hT⟩ : ∃ T, n^(r-j) = 2*T+1 := ⟨2*T', by omega⟩
  obtain ⟨ν, hν⟩ : ∃ ν, n = 2*ν+1 := ⟨n/2, by omega⟩
  have hnm : n*(4*μ'+1) = n^j := by
    rw [← hμ', ← pow_succ', Nat.sub_add_cancel hj]
  have e1 : n^r = (4*μ+1)*(2*T+1) := by rw [← hμ, ← hT, ← pow_add]; congr 1; omega
  have e2 : n^(r-1) = (4*μ'+1)*(2*T+1) := by rw [← hμ', ← hT, ← pow_add]; congr 1; omega
  have hodd : Odd (n^j) := ⟨2*μ, by omega⟩
  have hp : Prime (Polynomial.cyclotomic (n^j) ℚ) :=
    (Polynomial.cyclotomic.irreducible_rat (by positivity)).prime
  have L1 : Loc (OO _ hp) (algebraMap _ _ (Polynomial.cyclotomic (n^j) ℚ))
      (RatFunc.X : RatFunc ℚ) μ := by
    have key : ∀ M (hM : M = 1*(4*μ+1)) (hp : Prime (Polynomial.cyclotomic M ℚ)), Odd M →
        Loc (OO _ hp) (algebraMap _ _ (Polynomial.cyclotomic M ℚ))
          (RatFunc.X : RatFunc ℚ) μ := by
      rintro M rfl hp ho
      have := concrete_loc 1 μ one_pos ho hp
      rwa [pow_one] at this
    exact key _ (by omega) hp hodd
  have L2 : Loc (OO _ hp) (algebraMap _ _ (Polynomial.cyclotomic (n^j) ℚ))
      ((RatFunc.X : RatFunc ℚ)^n) μ' := by
    have key : ∀ M (hM : M = n*(4*μ'+1)) (hp : Prime (Polynomial.cyclotomic M ℚ)), Odd M →
        Loc (OO _ hp) (algebraMap _ _ (Polynomial.cyclotomic M ℚ))
          ((RatFunc.X : RatFunc ℚ)^n) μ' := by
      rintro M rfl hp ho
      exact concrete_loc n μ' (by omega) ho hp
    exact key _ hnm.symm hp hodd
  have hQ : ((RatFunc.X : RatFunc ℚ)^n)^(4*μ'+1) = RatFunc.X^(4*μ+1) := by
    rw [← pow_mul, hnm, hμ]
  have ht : (n^(r-1)-1)/2 = (4*μ'+1)*T+2*μ' := by
    rw [e2, show (4*μ'+1)*(2*T+1) = 2*((4*μ'+1)*T+2*μ')+1 by ring]; omega
  have hh0 : (n^r-1)/2 = (4*μ+1)*T+2*μ := by
    rw [e1, show (4*μ+1)*(2*T+1) = 2*((4*μ+1)*T+2*μ)+1 by ring]; omega
  have hh1 : (4*μ+1)*T+2*μ = n*((4*μ'+1)*T+2*μ')+ν := by
    have a : n*(4*μ'+1) = 4*μ+1 := by rw [hnm, hμ]
    have b : 2*(n*(2*μ')+ν) = 2*(2*μ) := by
      have : n*(4*μ'+1) = 2*(n*(2*μ'))+n := by ring
      omega
    have c : n*((4*μ'+1)*T+2*μ') = (n*(4*μ'+1))*T+n*(2*μ') := by ring
    rw [c, a]; omega
  rw [prefactor_eq RatFunc.X L1.hx.1 L1.ne n r _ ν hν ht (hh0.trans hh1), ← hh1, e1, e2]
  have s1 := L1.S_E T d hd
  have s2 := L2.S_E T d hd
  have p1 := L1.PP_E T
  have p2 := L2.PP_E T
  rw [hQ] at s2 p2
  have uq := L1.PPQ_U T
  have u1 := L1.PP0_U
  have u2 := L2.PP0_U
  have u3 := OO_local _ _ (u2.mul uq) p2
  have hsQ : S (RatFunc.X^(4*μ+1)) (2*T+1) d ∈ OO _ hp := by
    rw [S_eq_tt]
    exact (OO _ hp).sum_mem fun b _ => L1.ttQ_mem 0 Adm_zero b
  have q1 := p1.div p2 (p1.mem L1.hπ (u1.mul uq).mem) u3 (u2.mul uq)
  rw [mul_div_mul_right _ _ uq.1] at q1
  have q2 := q1.mul s2 (q1.mem L1.hπ (u1.div u2).mem) ((OO _ hp).mul_mem u2.mem hsQ)
  rw [← mul_assoc, div_mul_cancel₀ _ u2.1] at q2
  have q3 := s1.sub q2
  rw [sub_self] at q3
  exact OO_num _ q3

theorem main_theorem : ∀ n r d : ℕ, 1 < n → n % 4 = 1 → 1 ≤ r →
    (d = 1 ∨ d = 2) → congruence n r d := by
  intro n r d hn hn4 hr hd
  apply local_to_global n r hn
  intro j hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  exact local_dvd n r d j hn hn4 hd h1 h2

lemma hypotheses_satisfiable : ∃ n r d : ℕ,
    1 < n ∧ n % 4 = 1 ∧ 1 ≤ r ∧ (d = 1 ∨ d = 2) := by
  exact ⟨5, 1, 1, by decide⟩

lemma five_full : congruence 5 1 1 :=
  main_theorem 5 1 1 (by decide) (by decide) (by decide) (Or.inl rfl)

lemma five_half : congruence 5 1 2 :=
  main_theorem 5 1 2 (by decide) (by decide) (by decide) (Or.inr rfl)

end P072
