import OMAStatements.S_oeis_a090496
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace BacherWitness

theorem witness_of_twice (n m p : ℕ) (hm : 2 * n = m)
    (h : Nat.gcd ((bernoulli m / (m : ℚ)).num.natAbs) (m - 1) = p) :
    OMA.S_oeis_a090496.q n = p := by
  have hcast : (2 : ℚ) * (n : ℚ) = (m : ℚ) := by exact_mod_cast hm
  unfold OMA.S_oeis_a090496.q OMA.S_oeis_a090496.N1
  rw [hm, hcast]
  exact h

theorem no_progression (hlow : OMA.S_oeis_a090496.q 4789 = 157)
    (hhigh : OMA.S_oeis_a090496.q 8557 = 157) :
    ¬ (type_of% @OMA.S_oeis_a090496.main) := by
  intro h
  obtain ⟨start, hs⟩ := h 157 (by norm_num)
  obtain ⟨k, hk⟩ := hs 4789 hlow
  obtain ⟨j, hj⟩ := hs 8557 hhigh
  change 4789 = start + 12246 * k at hk
  change 8557 = start + 12246 * j at hj
  have rk : (4789 : ℕ) % 12246 = start % 12246 :=
    (congrArg (· % 12246) hk).trans (Nat.add_mul_mod_self_left start 12246 k)
  have rj : (8557 : ℕ) % 12246 = start % 12246 :=
    (congrArg (· % 12246) hj).trans (Nat.add_mul_mod_self_left start 12246 j)
  exact (by decide : (4789 : ℕ) % 12246 ≠ 8557 % 12246) (rk.trans rj.symm)

end BacherWitness

/-!
The localized Faulhaber argument generalizes the prime 37 calculation in
@bdolan02's Apache-2.0 proof for A092291, PR 99609. In this problem both
directions are needed, since the other prime factor must be excluded.
-/

namespace BacherWitness

open Finset

noncomputable abbrev integral (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (Rat.padicValuation p).integer

theorem inv_mem {p a : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hpa : ¬ p ∣ a) :
    (1 / (a : ℚ)) ∈ integral p := by
  apply Rat.padicValuation_le_one_iff.mpr
  simpa [ha, one_div] using hpa

theorem scaled_recip {p q : ℕ} [Fact p.Prime] (hq : q.Prime) :
    (p : ℚ) * (1 / q) ∈ integral p := by
  by_cases h : p = q
  · subst q
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [mul_one_div_cancel hp0]
    exact (integral p).one_mem
  · have hnpq : ¬ p ∣ q := fun hdiv =>
      (hq.eq_one_or_self_of_dvd p hdiv).elim (Fact.out : p.Prime).ne_one h
    exact (integral p).mul_mem (natCast_mem _ _) (inv_mem hq.ne_zero hnpq)

theorem scaled_bernoulli {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : ℕ) :
    (p : ℚ) * bernoulli i ∈ integral p := by
  let A := integral p
  rcases i.even_or_odd with h | h
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp h
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let ps := (range (2 * k + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * k
    change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ ps, (1 : ℚ) / q at hz
    have hs : (p : ℚ) * (∑ q ∈ ps, (1 : ℚ) / q) ∈ A := by
      rw [Finset.mul_sum]
      exact A.sum_mem fun q hq => scaled_recip (Finset.mem_filter.mp hq).2.1
    have hres := A.sub_mem (A.mul_mem (natCast_mem A p) (intCast_mem A z)) hs
    rw [hz] at hres
    convert hres using 1 <;> ring
  · by_cases hi : i = 1
    · subst i
      have hnp : ¬ p ∣ 2 := fun hd =>
        (Nat.prime_two.eq_one_or_self_of_dvd p hd).elim (Fact.out : p.Prime).ne_one hp2
      rw [bernoulli_one]
      convert A.mul_mem (natCast_mem A p) (A.neg_mem (inv_mem (p := p) (a := 2) (by decide) hnp)) using 1 <;>
        norm_num
    · rw [bernoulli_eq_zero_of_odd h (by rcases h with ⟨k, hk⟩; omega), mul_zero]
      exact A.zero_mem

theorem faulhaber_iff {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 < k + 1) (ho : Odd (k + 1)) (hd : ¬ p ∣ k + 2 + 1) :
    ((∑ i ∈ range p, (i : ℚ) ^ (k + 2)) / (p : ℚ)^2) ∈ integral p ↔
      bernoulli (k + 2) / (p : ℚ) ∈ integral p := by
  let A := integral p
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let term (i : ℕ) : ℚ := bernoulli i * ((k + 2 + 1).choose i) *
    (p : ℚ) ^ (k + 2 + 1 - i) / (↑(k + 2 + 1) : ℚ)
  have hz : term (k + 1) = 0 := by simp [term, bernoulli_eq_zero_of_odd ho hk]
  have hlast : term (k + 2) = bernoulli (k + 2) * p := by
    dsimp [term]
    rw [Nat.choose_succ_self_right, show k + 2 + 1 - (k + 2) = 1 by omega, pow_one]
    have hne : (↑(k + 2 + 1) : ℚ) ≠ 0 := by positivity
    field_simp
  have hlow : ((∑ i ∈ range (k + 1), term i) / (p : ℚ)^2) ∈ A := by
    rw [Finset.sum_div]
    apply A.sum_mem
    intro i hi
    have hle := Finset.mem_range.mp hi
    have he : k + 2 + 1 - i = (k - i) + 3 := by omega
    have ht : term i / (p : ℚ)^2 = (p * bernoulli i) * (↑((k + 2 + 1).choose i) : ℚ) *
        (p : ℚ) ^ (k - i) * (1 / (↑(k + 2 + 1) : ℚ)) := by
      dsimp [term]
      rw [he, pow_add]
      field_simp
    rw [ht]
    exact A.mul_mem (A.mul_mem (A.mul_mem (scaled_bernoulli hp2 i) (natCast_mem A _))
      (A.pow_mem (natCast_mem A p) _)) (inv_mem (by omega) hd)
  have hf : (∑ i ∈ range p, (i : ℚ) ^ (k + 2)) =
      (∑ i ∈ range (k + 1), term i) + bernoulli (k + 2) * p := by
    rw [sum_range_pow, ← Nat.cast_add_one]
    change (∑ i ∈ range (k + 2 + 1), term i) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz, add_zero, hlast]
  rw [hf, add_div, show bernoulli (k + 2) * p / (p : ℚ)^2 = bernoulli (k + 2) / p by
    field_simp]
  exact ⟨fun h => by simpa using A.sub_mem h hlow, A.add_mem hlow⟩

theorem num_dvd_of_div_mem {p : ℕ} [Fact p.Prime] (x : ℚ)
    (h : x / p ∈ integral p) : (p : ℤ) ∣ x.num := by
  let v := Rat.padicValuation p
  have hv : v (x / p) ≤ 1 := h
  have hp : v (p : ℚ) < 1 := (Int.padicValuation_lt_one_iff (p := p) (x := p)).mpr (dvd_refl _)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx : v x < 1 := calc
    v x = v (x / p) * v p := by rw [← v.map_mul, div_mul_cancel₀ _ hp0]
    _ ≤ 1 * v p := mul_le_mul_left hv _
    _ < 1 := by simpa using hp
  have heq : (x.num : ℚ) = x * x.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den
  apply (Int.padicValuation_lt_one_iff (p := p)).mp
  change v (x.num : ℚ) < 1
  rw [heq, v.map_mul]
  have hden : v (x.den : ℚ) ≤ 1 := natCast_mem (integral p) x.den
  exact (mul_le_mul_right hden (v x)).trans_lt (by simpa using hx)

theorem div_mem_of_num_dvd {p : ℕ} [Fact p.Prime] (x : ℚ)
    (hx : (p : ℤ) ∣ x.num) : x / p ∈ integral p := by
  have hpd : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hx
  have hnd : ¬ p ∣ x.den := fun hd =>
    (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpd hd))
  obtain ⟨z, hz⟩ := hx
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hnum : (x.num : ℚ) = p * (z : ℚ) := by exact_mod_cast hz
  have hred : x / (p : ℚ) = (z : ℚ) * (1 / x.den) := by
    conv_lhs => rw [← x.num_div_den, hnum]
    field_simp
  rw [hred]
  exact (integral p).mul_mem (intCast_mem _ _) (inv_mem x.den_ne_zero hnd)

theorem quotient_iff {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 < k + 1) (ho : Odd (k + 1)) (hn : ¬ p ∣ k + 2) (hd : ¬ p ∣ k + 2 + 1) :
    (p : ℤ) ∣ (bernoulli (k + 2) / (↑(k + 2) : ℚ)).num ↔
      ((∑ i ∈ range p, (i : ℚ) ^ (k + 2)) / (p : ℚ)^2) ∈ integral p := by
  rw [faulhaber_iff hp2 hk ho hd]
  let A := integral p
  have hn0 : (↑(k + 2) : ℚ) ≠ 0 := by positivity
  have hi := inv_mem (p := p) (a := k + 2) (by omega) hn
  constructor
  · intro h
    have hdvd := div_mem_of_num_dvd _ h
    convert A.mul_mem hdvd (natCast_mem A (k + 2)) using 1 <;> field_simp
  · intro h
    apply num_dvd_of_div_mem
    convert A.mul_mem h hi using 1 <;> ring

theorem residue_to_integral {p n : ℕ} [Fact p.Prime] {r : ℤ}
    (hs : (∑ i ∈ range p, (i : ZMod (p^2)) ^ n) = (r : ZMod (p^2))) :
    ((∑ i ∈ range p, (i : ℚ) ^ n) / (p : ℚ)^2) ∈ integral p ↔
      ((r : ℚ) / (p : ℚ)^2) ∈ integral p := by
  have hzmod : ((∑ i ∈ range p, (i : ℤ) ^ n : ℤ) : ZMod (p^2)) = (r : ZMod (p^2)) := by
    push_cast
    exact hs
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hzmod
  have hcast : (r : ℚ) - ∑ i ∈ range p, (i : ℚ)^n = (p : ℚ)^2 * (z : ℚ) := by
    exact_mod_cast hz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsum : (∑ i ∈ range p, (i : ℚ)^n) = (r : ℚ) - (p : ℚ)^2 * (z : ℚ) := by
    apply (eq_sub_iff_add_eq).mpr
    rw [add_comm]
    exact ((sub_eq_iff_eq_add).mp hcast).symm
  rw [hsum, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp0)]
  let A := integral p
  exact ⟨fun h => by simpa using A.add_mem h (intCast_mem A z),
    fun h => A.sub_mem h (intCast_mem A z)⟩

theorem prime_factor {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 < k + 1)
    (ho : Odd (k + 1)) (hn : ¬ p ∣ k + 2) (hd : ¬ p ∣ k + 2 + 1) {r : ℤ}
    (hs : (∑ i ∈ range p, (i : ZMod (p^2)) ^ (k + 2)) = (r : ZMod (p^2))) :
    (p ∣ (bernoulli (k + 2) / (↑(k + 2) : ℚ)).num.natAbs) ↔
      ¬ p ∣ ((r : ℚ) / (p : ℚ)^2).den := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Int.ofNat_dvd_left, quotient_iff hp2 hk ho hn hd, residue_to_integral hs]
  exact Rat.padicValuation_le_one_iff

theorem gcd_prime_pair {a p q : ℕ} (hq : q.Prime) (hp : p ∣ a) (hn : ¬ q ∣ a) :
    Nat.gcd a (p * q) = p := by
  have hcop : (Nat.gcd a (p * q)).Coprime q :=
    ((hq.coprime_iff_not_dvd.mpr hn).coprime_dvd_right (Nat.gcd_dvd_left _ _)).symm
  exact Nat.dvd_antisymm (hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd hp (dvd_mul_right _ _))

end BacherWitness

namespace BacherWitness

open Finset

/-- Evaluate a power by reading its binary exponent from left to right. -/
def powerWord {M : Type*} [Monoid M] (x : M) : List Bool → M → M
  | [], y => y
  | b :: bs, y => powerWord x bs (y * y * (if b then x else 1))

def exponentWord : List Bool → ℕ → ℕ
  | [], e => e
  | b :: bs, e => exponentWord bs (2 * e + (if b then 1 else 0))

theorem powerWord_eq {M : Type*} [Monoid M] (x : M) (bs : List Bool) (e : ℕ) :
    powerWord x bs (x ^ e) = x ^ exponentWord bs e := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    simp only [powerWord, exponentWord]
    rw [← ih]
    congr 1
    cases b <;> simp [pow_add, two_mul]

def bitsLow : List Bool :=
  [true, false, false, true, false, true, false, true, true, false, true, false, true, false]

def bitsHigh : List Bool :=
  [true, false, false, false, false, true, false, true, true, false, true, true, false, true, false]

theorem residueLow157 : (∑ i ∈ range 157, (i : ZMod (157^2)) ^ 9578) = (0 : ℤ) := by
  have eval (x : ZMod (157^2)) : x ^ 9578 = powerWord x bitsLow 1 := by
    simpa only [pow_zero, show exponentWord bitsLow 0 = 9578 by decide] using
      (powerWord_eq x bitsLow 0).symm
  simp only [eval]
  decide +kernel

theorem residueLow61 : (∑ i ∈ range 61, (i : ZMod (61^2)) ^ 9578) = (1464 : ℤ) := by
  have eval (x : ZMod (61^2)) : x ^ 9578 = powerWord x bitsLow 1 := by
    simpa only [pow_zero, show exponentWord bitsLow 0 = 9578 by decide] using
      (powerWord_eq x bitsLow 0).symm
  simp only [eval]
  decide +kernel

theorem residueHigh157 : (∑ i ∈ range 157, (i : ZMod (157^2)) ^ 17114) = (0 : ℤ) := by
  have eval (x : ZMod (157^2)) : x ^ 17114 = powerWord x bitsHigh 1 := by
    simpa only [pow_zero, show exponentWord bitsHigh 0 = 17114 by decide] using
      (powerWord_eq x bitsHigh 0).symm
  simp only [eval]
  decide +kernel

theorem residueHigh109 : (∑ i ∈ range 109, (i : ZMod (109^2)) ^ 17114) = (6758 : ℤ) := by
  have eval (x : ZMod (109^2)) : x ^ 17114 = powerWord x bitsHigh 1 := by
    simpa only [pow_zero, show exponentWord bitsHigh 0 = 17114 by decide] using
      (powerWord_eq x bitsHigh 0).symm
  simp only [eval]
  decide +kernel

end BacherWitness

namespace BacherWitness

theorem witnessLow : Nat.gcd ((bernoulli 9578 / ((9578 : ℕ) : ℚ)).num.natAbs) (9578 - 1) = 157 := by
  have hp : 157 ∣ (bernoulli 9578 / ((9578 : ℕ) : ℚ)).num.natAbs :=
    (prime_factor (p := 157) (k := 9576) (r := 0) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide) residueLow157).mpr (by decide +kernel)
  have hq : ¬ 61 ∣ (bernoulli 9578 / ((9578 : ℕ) : ℚ)).num.natAbs := by
    intro h
    have hbad : 61 ∣ (((1464 : ℤ) : ℚ) / (61 : ℚ)^2).den := by decide +kernel
    exact (prime_factor (p := 61) (k := 9576) (r := 1464) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) residueLow61).mp h hbad
  rw [show (9578 : ℕ) - 1 = 157 * 61 by decide]
  exact gcd_prime_pair (by norm_num) hp hq

theorem qLow : OMA.S_oeis_a090496.q 4789 = 157 :=
  witness_of_twice 4789 9578 157 (by decide) witnessLow

end BacherWitness

namespace BacherWitness

theorem witnessHigh : Nat.gcd ((bernoulli 17114 / ((17114 : ℕ) : ℚ)).num.natAbs) (17114 - 1) = 157 := by
  have hp : 157 ∣ (bernoulli 17114 / ((17114 : ℕ) : ℚ)).num.natAbs :=
    (prime_factor (p := 157) (k := 17112) (r := 0) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide) residueHigh157).mpr (by decide +kernel)
  have hq : ¬ 109 ∣ (bernoulli 17114 / ((17114 : ℕ) : ℚ)).num.natAbs := by
    intro h
    have hbad : 109 ∣ (((6758 : ℤ) : ℚ) / (109 : ℚ)^2).den := by decide +kernel
    exact (prime_factor (p := 109) (k := 17112) (r := 6758) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) residueHigh109).mp h hbad
  rw [show (17114 : ℕ) - 1 = 157 * 109 by decide]
  exact gcd_prime_pair (by norm_num) hp hq

theorem qHigh : OMA.S_oeis_a090496.q 8557 = 157 :=
  witness_of_twice 8557 17114 157 (by decide) witnessHigh

end BacherWitness

/-- Two published occurrences of 157 are in different residue classes. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090496.main) :=
  BacherWitness.no_progression BacherWitness.qLow BacherWitness.qHigh
