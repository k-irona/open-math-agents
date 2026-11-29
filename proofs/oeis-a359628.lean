import OMAStatements.S_oeis_a359628
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- TailPolynomials
open Polynomial

namespace TailPolynomials

def PositiveCoeffs (P : ℤ[X]) : Prop :=
  (∀ k, 0 ≤ P.coeff k) ∧ 1 ≤ P.coeff 0

private theorem positive_linear (c : ℤ) (hc : 1 ≤ c) :
    PositiveCoeffs (C c + X) := by
  refine ⟨?_,by simpa using hc⟩
  intro k
  rcases k with _ | k
  · simp only [coeff_add,coeff_C_zero,coeff_X_zero,add_zero]
    omega
  · simp only [coeff_add,coeff_C,coeff_X,Nat.succ_ne_zero,if_false,zero_add]
    split_ifs <;> omega

private theorem one_positive : PositiveCoeffs (1 : ℤ[X]) := by
  refine ⟨?_,by simp⟩
  intro k
  rw [coeff_one]
  split_ifs <;> omega

theorem positive_recurrence (U : ℕ → ℤ[X]) (c q : ℤ) (error : ℕ → ℤ)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (herror : ∀ n, 1 ≤ c+q+error n)
    (h0 : PositiveCoeffs (U 0)) (h1 : PositiveCoeffs (U 1))
    (step : ∀ n, U (n+2) = (C c+X)*U (n+1) + C q*U n + C (error n)) :
    ∀ n, PositiveCoeffs (U n) := by
  refine Nat.twoStepInduction h0 h1 (fun n a b => ?_)
  have c0 : c ≤ c*(U (n+1)).coeff 0 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left b.2 hc
  have q0 : q ≤ q*(U n).coeff 0 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left a.2 hq
  have base : 1 ≤ (U (n+2)).coeff 0 := by
    simp only [step n,add_mul,coeff_add,coeff_C_mul,coeff_X_mul_zero,coeff_C_zero,add_zero]
    have room := herror n
    omega
  refine ⟨?_,base⟩
  intro k
  rcases k with _ | k
  · omega
  · simp only [step n,add_mul,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C,
      Nat.succ_ne_zero,if_false,add_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hc (b.1 _)) (b.1 _)) (mul_nonneg hq (a.1 _))

def epsilon (n : ℕ) : ℤ := if n%2=0 then 1 else -1

noncomputable def tailT (q : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (q-2)+X
  | n+2 => (C (q-1)+X)*tailT q (n+1) + C q*tailT q n + C (epsilon n)

noncomputable def tailV (q : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (q-3)+X
  | n+2 => (C (q-1)+X)*tailV q (n+1) + C q*tailV q n + C (2*epsilon n)

theorem tailT_positive (q : ℤ) (hq : 3 ≤ q) : ∀ n, PositiveCoeffs (tailT q n) := by
  apply positive_recurrence (tailT q) (q-1) q epsilon (by omega) (by omega)
  · intro n
    unfold epsilon
    split_ifs <;> omega
  · exact one_positive
  · exact positive_linear (q-2) (by omega)
  · intro n
    rfl

theorem tailV_positive (q : ℤ) (hq : 4 ≤ q) : ∀ n, PositiveCoeffs (tailV q n) := by
  apply positive_recurrence (tailV q) (q-1) q (fun n => 2*epsilon n) (by omega) (by omega)
  · intro n
    unfold epsilon
    split_ifs <;> omega
  · exact one_positive
  · exact positive_linear (q-3) (by omega)
  · intro n
    rfl

noncomputable def paths (q : ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => (C (q-1)+X)*paths q (n+1) + C q*paths q n

private theorem epsilon_add_two (n : ℕ) : epsilon (n+2)=epsilon n := by
  simp only [epsilon,show (n+2)%2=n%2 by omega]

private theorem epsilon_succ (n : ℕ) : epsilon (n+1)= -epsilon n := by
  unfold epsilon
  split_ifs <;> omega

theorem tailT_identity (q : ℤ) (n : ℕ) :
    X*tailT q n=paths q (n+2)-C q*paths q (n+1)+C (epsilon n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [paths,tailT,show epsilon 0=1 by decide,map_sub,map_one]
    ring
  | one =>
    simp only [paths,tailT,show epsilon 1=-1 by decide,map_neg,map_sub,map_one,map_ofNat]
    ring
  | more n a b =>
    have p0 : paths q (n+2+1)=(C (q-1)+X)*paths q (n+2)+C q*paths q (n+1) := rfl
    have p1 : paths q (n+2+2)=(C (q-1)+X)*paths q (n+1+2)+C q*paths q (n+2) := rfl
    calc
      X*tailT q (n+2)=(C (q-1)+X)*(X*tailT q (n+1))+C q*(X*tailT q n)+X*C (epsilon n) := by
        rw [tailT]
        ring
      _ = _ := by
        rw [a,b,p1,p0,epsilon_add_two,epsilon_succ]
        simp only [map_neg,map_sub,map_one]
        ring

noncomputable def tailTStartingAtOne (q : ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => tailT q n

private theorem tailT_from_one_step (q : ℤ) (n : ℕ) :
    tailTStartingAtOne q (n+2)=(C (q-1)+X)*tailTStartingAtOne q (n+1)+
      C q*tailTStartingAtOne q n+C (epsilon (n+1)) := by
  cases n with
  | zero =>
    simp only [tailTStartingAtOne,tailT,show epsilon 1=-1 by decide,map_neg,map_sub,map_one,map_ofNat]
    ring
  | succ n =>
    change tailT q (n+2)=(C (q-1)+X)*tailT q (n+1)+C q*tailT q n+C (epsilon (n+2))
    rw [epsilon_add_two,tailT]

theorem tailV_identity (q : ℤ) (n : ℕ) :
    tailV q n=paths q (n+1)-2*tailTStartingAtOne q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [paths,tailV,tailTStartingAtOne]
  | one =>
    simp only [paths,tailV,tailTStartingAtOne,tailT,map_sub,map_one,map_ofNat]
    ring
  | more n a b =>
    have p0 : paths q (n+2+1)=(C (q-1)+X)*paths q (n+1+1)+C q*paths q (n+1) := rfl
    rw [tailV,a,b,p0,tailT_from_one_step,epsilon_succ]
    simp only [map_neg,map_mul,map_ofNat]
    ring

noncomputable def tailGain (q : ℤ) (l : ℕ) : ℕ → ℤ[X]
  | 0 => tailT q l + tailT q l
  | 1 => tailV q (l+1)
  | j+2 => (C (q-1)+X)*tailGain q l (j+1) + C q*tailGain q l j

theorem tailGain_zero_positive (q : ℤ) (l : ℕ) (hq : 3 ≤ q) :
    PositiveCoeffs (tailGain q l 0) := by
  have h := tailT_positive q hq l
  change PositiveCoeffs (tailT q l + tailT q l)
  refine ⟨?_,?_⟩
  · intro k
    rw [coeff_add]
    exact add_nonneg (h.1 k) (h.1 k)
  · rw [coeff_add]
    have c := h.2
    omega

theorem tailGain_positive (q : ℤ) (l : ℕ) (hq : 4 ≤ q) :
    ∀ j, PositiveCoeffs (tailGain q l j) := by
  apply positive_recurrence (tailGain q l) (q-1) q (fun _ => 0) (by omega) (by omega)
  · intro j
    omega
  · exact tailGain_zero_positive q l (by omega)
  · exact tailV_positive q hq (l+1)
  · intro j
    simp only [tailGain,map_zero,add_zero]

noncomputable def tailS (q : ℤ) : ℕ → ℤ[X]
  | 0 => -1
  | 1 => 1
  | j+2 => (C (q-1)+X)*tailS q (j+1) + C q*tailS q j

noncomputable def bareCycle (q : ℤ) (l : ℕ) : ℤ[X] :=
  paths q (l+3) + C q*paths q (l+1) - C (2*epsilon l)

theorem tailGain_identity (q : ℤ) (l j : ℕ) :
    X*tailGain q l j =
      tailS q j*(bareCycle q l-(C q+X)*paths q (l+2)) + tailS q (j+1)*paths q (l+2) := by
  have pStep : paths q (l+3)=(C (q-1)+X)*paths q (l+2)+C q*paths q (l+1) := rfl
  have h := tailT_identity q l
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [tailGain,tailS,bareCycle,mul_add,h]
    rw [pStep]
    simp only [map_sub,map_mul,map_one,map_ofNat]
    ring
  | one =>
    simp only [tailGain,tailV_identity,tailTStartingAtOne,tailS,bareCycle]
    rw [mul_sub,mul_left_comm X (2 : ℤ[X]),h,pStep]
    simp only [map_sub,map_mul,map_one,map_ofNat]
    ring
  | more j a b =>
    have s0 : tailS q (j+2)=(C (q-1)+X)*tailS q (j+1)+C q*tailS q j := rfl
    have s1 : tailS q (j+2+1)=(C (q-1)+X)*tailS q (j+2)+C q*tailS q (j+1) := rfl
    calc
      X*tailGain q l (j+2)=(C (q-1)+X)*(X*tailGain q l (j+1))+C q*(X*tailGain q l j) := by
        rw [tailGain]
        ring
      _ = _ := by
        rw [a,b,s1,s0]
        ring

end TailPolynomials

-- ScorePolynomials
open Polynomial
open scoped BigOperators

namespace TailPolynomials

noncomputable def correction (terms : ℕ) (P : ℤ[X]) : ℤ :=
  ∑ k ∈ Finset.range terms, (k.factorial : ℤ) * P.coeff (k+2)

theorem correction_sub (terms : ℕ) (P Q : ℤ[X]) :
    correction terms (P-Q)=correction terms P-correction terms Q := by
  simp only [correction,Polynomial.coeff_sub,mul_sub,Finset.sum_sub_distrib]

theorem improves_score (terms : ℕ) (nonempty : 0 < terms) (old new : ℤ[X])
    (oldBase newBase : ℤ)
    (coeffNonnegative : ∀ k < terms, 0 ≤ (old-new).coeff (k+2))
    (constantLoss : oldBase-newBase ≤ (old-new).coeff 2) :
    oldBase-correction terms old ≤ newBase-correction terms new := by
  have h : (old-new).coeff 2 ≤ correction terms (old-new) := by
    unfold correction
    simpa only [Nat.factorial_zero,Int.natCast_one,one_mul,Nat.zero_add] using
      (Finset.single_le_sum (f := fun k : ℕ => (k.factorial : ℤ)*(old-new).coeff (k+2))
        (fun k hk => mul_nonneg (Int.natCast_nonneg _) (coeffNonnegative k (Finset.mem_range.mp hk)))
        (Finset.mem_range.mpr nonempty))
  rw [correction_sub] at h
  omega

theorem tail_score (terms : ℕ) (nonempty : 0 < terms) (q : ℤ) (l j : ℕ)
    (hq : 3 ≤ q) (long : 0 < j → 4 ≤ q) (scale old new : ℤ[X])
    (scaleNonnegative : ∀ k, 0 ≤ scale.coeff k)
    (delta : old-new = X^2 * (scale * tailGain q l j))
    (oldBase newBase : ℤ) (loss : oldBase-newBase ≤ scale.coeff 0) :
    oldBase-correction terms old ≤ newBase-correction terms new := by
  have gain : PositiveCoeffs (tailGain q l j) := by
    cases j with
    | zero => exact tailGain_zero_positive q l hq
    | succ j => exact tailGain_positive q l (long (by omega)) (j+1)
  apply improves_score terms nonempty old new oldBase newBase
  · intro k _
    rw [delta,coeff_X_pow_mul,coeff_mul]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (scaleNonnegative p.1) (gain.1 p.2))
  · rw [delta,show (2 : ℕ)=0+2 from rfl,coeff_X_pow_mul,mul_coeff_zero]
    exact loss.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left gain.2 (scaleNonnegative 0))

end TailPolynomials

-- BareCycles
namespace TailPolynomials

open Polynomial

private theorem constantOne : PositiveCoeffs (1 : ℤ[X]) := by
  refine ⟨?_, by simp⟩
  intro k
  rw [coeff_one]
  split_ifs <;> omega

private theorem epsilon_add_two' (l : ℕ) : epsilon (l+2)=epsilon l := by
  simp only [epsilon, show (l+2)%2=l%2 by omega]

private theorem epsilon_succ' (l : ℕ) : epsilon (l+1)= -epsilon l := by
  unfold epsilon
  split_ifs <;> omega

theorem epsilon_abs (l : ℕ) : |epsilon l|=1 := by
  unfold epsilon
  split_ifs <;> norm_num

theorem coeffs_mul_nonneg {P Q : ℤ[X]} (p : ∀ k, 0 ≤ P.coeff k) (q : ∀ k, 0 ≤ Q.coeff k)
    (k : ℕ) : 0 ≤ (P*Q).coeff k := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (p ij.1) (q ij.2)

theorem coeffs_C_nonneg {c : ℤ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ (C c).coeff i := by
  rw [coeff_C]
  split_ifs <;> omega

theorem coeffs_linear_nonneg {c : ℤ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ (C c+X).coeff i := by
  rw [coeff_add, coeff_X]
  exact add_nonneg (coeffs_C_nonneg hc i) (by split_ifs <;> omega)

theorem coeffs_pow_nonneg {P : ℤ[X]} (p : ∀ k, 0 ≤ P.coeff k) (s : ℕ) (k : ℕ) :
    0 ≤ (P^s).coeff k := by
  induction s generalizing k with
  | zero => simp only [pow_zero, coeff_one]; split_ifs <;> omega
  | succ s ih => rw [pow_succ]; exact coeffs_mul_nonneg ih p k

theorem paths_nonneg (q : ℤ) (hq : 1 ≤ q) : ∀ l k, 0 ≤ (paths q l).coeff k := by
  refine Nat.twoStepInduction (by simp [paths]) ((fun _ => constantOne.1 _) :
    ∀ k, 0 ≤ (paths q 1).coeff k) (fun l hl hnext k => ?_)
  rw [paths, coeff_add]
  exact add_nonneg (coeffs_mul_nonneg (coeffs_linear_nonneg (by omega)) hnext k)
    (coeffs_mul_nonneg (coeffs_C_nonneg (by omega)) hl k)

theorem paths_constant (q : ℤ) : ∀ l, (q+1)*(paths q l).coeff 0=q^l-epsilon l := by
  refine Nat.twoStepInduction ?_ ?_ (fun l h0 h1 => ?_)
  · simp [paths, epsilon]
  · simp only [paths, coeff_one_zero, epsilon, pow_one]
    norm_num
  · have recurrence : (paths q (l+2)).coeff 0=(q-1)*(paths q (l+1)).coeff 0+q*(paths q l).coeff 0 := by
      simp [paths, mul_coeff_zero, coeff_add]
    rw [recurrence, mul_add, ← mul_left_comm (q-1), ← mul_left_comm q, h0, h1,
      epsilon_succ', epsilon_add_two', pow_succ q (l+1), pow_succ q l]
    ring

theorem bare_constant (q : ℤ) (hq : 1 ≤ q) (l : ℕ) :
    (bareCycle q l).coeff 0=q^(l+2)-epsilon l := by
  apply mul_left_cancel₀ (show q+1 ≠ 0 by omega)
  have h0 := paths_constant q (l+1)
  have h1 := paths_constant q (l+3)
  have sign0 : epsilon (l+1)= -epsilon l := epsilon_succ' l
  have sign1 : epsilon (l+3)= -epsilon l := by rw [show l+3=l+1+2 by omega,epsilon_add_two',sign0]
  rw [sign0] at h0
  rw [sign1] at h1
  simp only [bareCycle, coeff_sub, coeff_add, coeff_C_mul, coeff_C_zero]
  calc
    _ = (q+1)*(paths q (l+3)).coeff 0+q*((q+1)*(paths q (l+1)).coeff 0)-(q+1)*(2*epsilon l) := by ring
    _ = _ := by
      rw [h0,h1, pow_succ q (l+2), pow_succ q (l+1)]
      ring

theorem bare_positive (q : ℤ) (hq : 2 ≤ q) (l : ℕ) : PositiveCoeffs (bareCycle q l) := by
  have constant : 1 ≤ (bareCycle q l).coeff 0 := by
    rw [bare_constant q (by omega)]
    have hpow : q ≤ q^(l+2) := le_self_pow₀ (by omega) (by omega)
    have sign : epsilon l ≤ 1 := by unfold epsilon; split_ifs <;> omega
    omega
  refine ⟨?_,constant⟩
  intro k
  cases k with
  | zero => omega
  | succ k =>
    simp only [bareCycle, coeff_sub, coeff_add, coeff_C_mul, coeff_C, Nat.succ_ne_zero, if_false, sub_zero]
    exact add_nonneg (paths_nonneg q (by omega) _ _) (mul_nonneg (by omega) (paths_nonneg q (by omega) _ _))

noncomputable def cycleProduct (q : ℤ) (cycles : List ℕ) : ℤ[X] :=
  (cycles.map (bareCycle q)).prod

theorem cycleProduct_positive (q : ℤ) (hq : 2 ≤ q) (cycles : List ℕ) :
    PositiveCoeffs (cycleProduct q cycles) := by
  induction cycles with
  | nil => exact constantOne
  | cons l cycles ih =>
    change PositiveCoeffs (bareCycle q l*cycleProduct q cycles)
    have current := bare_positive q hq l
    refine ⟨coeffs_mul_nonneg current.1 ih.1, ?_⟩
    rw [mul_coeff_zero]
    exact one_le_mul_of_one_le_of_one_le current.2 ih.2

end TailPolynomials

-- ShorteningTail
namespace ShorteningTail

open Polynomial TailPolynomials

noncomputable def attached (q p : ℤ) : ℕ → ℤ[X]
  | 0 => C (p*(q-2)+q-4)+C (p+1)*X
  | 1 => C (p*(q^2-2*q+3)+q^2-3*q+5)+C (2*p*q-3*p+2*q-3)*X+C (p+1)*X^2
  | j+2 => (C (q-1)+X)*attached q p (j+1)+C q*attached q p j+
      C (epsilon j)*(C (q*((j : ℤ)+2)-p-1)-C 2*X)

private theorem const_step (q p : ℤ) (j : ℕ) :
    (attached q p (j+2)).coeff 0 =
      (q-1)*(attached q p (j+1)).coeff 0+q*(attached q p j).coeff 0+
        epsilon j*(q*((j : ℤ)+2)-p-1) := by
  simp [attached, mul_coeff_zero]

private theorem attached_zero_const (q p : ℤ) :
    (attached q p 0).coeff 0 = p*(q-2)+q-4 := by
  simp [attached,mul_coeff_zero]

private theorem attached_one_const (q p : ℤ) :
    (attached q p 1).coeff 0 = p*(q^2-2*q+3)+q^2-3*q+5 := by
  simp [attached,mul_coeff_zero,pow_two]

private theorem signs (j : ℕ) : epsilon j = 1 ∨ epsilon j = -1 := by
  unfold epsilon
  split_ifs <;> simp

theorem attached_constant_lower (q p : ℤ) (hp : 1 ≤ p) (hq : p+3 ≤ q) :
    ∀ j : ℕ, (j : ℤ)+2 ≤ (attached q p j).coeff 0 ∧
      (q-2)*(attached q p j).coeff 0 ≤ (attached q p (j+1)).coeff 0 := by
  have q4 : 4 ≤ q := by omega
  have base : (2 : ℤ) ≤ (attached q p 0).coeff 0 := by
    rw [attached_zero_const]
    nlinarith [mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ q-2 by omega)]
  have growth : (q-2)*(attached q p 0).coeff 0 ≤ (attached q p 1).coeff 0 := by
    rw [attached_zero_const,attached_one_const]
    nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ 2*q-1 by omega)]
  refine Nat.rec (by simpa only [Nat.cast_zero,zero_add] using And.intro base growth) ?_
  intro j before
  have nextLower : (j : ℤ)+3 ≤ (attached q p (j+1)).coeff 0 := by
    have available := mul_le_mul_of_nonneg_left before.1 (show 0 ≤ q-2 by omega)
    have margin := mul_nonneg (show 0 ≤ q-4 by omega) (show 0 ≤ (j : ℤ)+2 by positivity)
    nlinarith [available,margin,before.2]
  have errorNonnegative : 0 ≤ q*((j : ℤ)+2)-p-1 := by
    nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ (j : ℤ) by positivity)]
  have absorbs : 0 ≤ q*(attached q p j).coeff 0+epsilon j*(q*((j : ℤ)+2)-p-1) := by
    have enough := mul_le_mul_of_nonneg_left before.1 (show 0 ≤ q by omega)
    rcases signs j with sign | sign <;> rw [sign] <;> nlinarith
  constructor
  · simpa only [Nat.cast_succ,add_assoc,show (1:ℤ)+2=3 by norm_num] using nextLower
  · rw [const_step q p j]
    nlinarith

theorem attached_nonnegative (q p : ℤ) (hp : 1 ≤ p) (hq : p+3 ≤ q) :
    ∀ j k : ℕ, 0 ≤ (attached q p j).coeff k := by
  have low := attached_constant_lower q p hp hq
  have qnonneg : 0 ≤ q := by omega
  refine Nat.twoStepInduction ?_ ?_ (fun j current next k => ?_)
  · intro k
    have c0 : 0 ≤ p*(q-2)+q-4 := by
      have h := (low 0).1
      rw [attached_zero_const] at h
      omega
    rw [attached,coeff_add,coeff_C_mul,coeff_X]
    exact add_nonneg (coeffs_C_nonneg c0 k) (mul_nonneg (by omega) (by split_ifs <;> omega))
  · intro k
    have c0 : 0 ≤ p*(q^2-2*q+3)+q^2-3*q+5 := by
      have h := (low 1).1
      rw [attached_one_const] at h
      omega
    have c1 : 0 ≤ 2*p*q-3*p+2*q-3 := by
      nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ 2*q-3 by omega)]
    rw [attached,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X_pow]
    exact add_nonneg (add_nonneg (coeffs_C_nonneg c0 k)
      (mul_nonneg c1 (by split_ifs <;> omega)))
      (mul_nonneg (by omega) (by split_ifs <;> omega))
  · rcases k with _ | k
    · have h := (low (j+2)).1
      have nonneg : 0 ≤ ((j+2 : ℕ) : ℤ) := by positivity
      omega
    rcases k with _ | k
    · have c : 3 ≤ (attached q p (j+1)).coeff 0 := by
        have h := (low (j+1)).1
        have nonneg : 0 ≤ (j : ℤ) := by positivity
        simp only [Nat.cast_add,Nat.cast_one] at h
        omega
      have there : 0 ≤ (q-1)*(attached q p (j+1)).coeff 1 :=
        mul_nonneg (by omega) (next 1)
      have here : 0 ≤ q*(attached q p j).coeff 1 := mul_nonneg qnonneg (current 1)
      simp only [attached,add_mul,coeff_add,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_C,coeff_X,
        Nat.reduceEqDiff,if_false,if_true,zero_sub,mul_one]
      rcases signs j with sign | sign <;> rw [sign] <;> linarith
    · have noError : (C (epsilon j)*(C (q*((j : ℤ)+2)-p-1)-C 2*X)).coeff (k+1+1) = 0 := by
        have notConstant : k+1+1 ≠ 0 := by omega
        have notLinear : 1 ≠ k+1+1 := by omega
        simp only [coeff_C_mul,coeff_sub,coeff_C,coeff_X,if_neg notConstant,if_neg notLinear,
          mul_zero,sub_zero]
      rw [attached,coeff_add,noError,add_zero,add_mul,coeff_add,coeff_add,
        coeff_C_mul,coeff_C_mul,coeff_X_mul]
      exact add_nonneg (add_nonneg (mul_nonneg (by omega) (next _)) (next _))
        (mul_nonneg qnonneg (current _))

end ShorteningTail

-- PartitionMasks
namespace PartitionMasks

open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

theorem sum_by_parts {M : Type*} [AddCommMonoid M] (A B : Finset α)
    (apart : Disjoint A B) (cover : A ∪ B = Finset.univ) (weight : Finset α → M) :
    (∑ mask : Finset α, weight mask) =
      ∑ left ∈ A.powerset, ∑ right ∈ B.powerset, weight (left ∪ right) := by
  classical
  have recover (mask : Finset α) : mask ∩ A ∪ mask ∩ B = mask := by
    rw [← Finset.inter_union_distrib_left, cover, Finset.inter_univ]
  rw [← Finset.sum_product A.powerset B.powerset (fun p : Finset α × Finset α => weight (p.1 ∪ p.2))]
  refine Finset.sum_bij (fun mask _ => (mask ∩ A,mask ∩ B)) ?_ ?_ ?_ ?_
  · intro mask _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro m _ u _ same
    exact (recover m).symm.trans
      ((congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) same).trans (recover u))
  · rintro ⟨a,b⟩ mem
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp mem
    have aSub := Finset.mem_powerset.mp ha
    have bSub := Finset.mem_powerset.mp hb
    refine ⟨a ∪ b,Finset.mem_univ _,Prod.ext ?_ ?_⟩
    · ext v
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h => h.1.elim id (fun hv => (Finset.disjoint_left.mp apart h.2 (bSub hv)).elim),
        fun hv => ⟨Or.inl hv,aSub hv⟩⟩
    · ext v
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h => h.1.elim (fun hv => (Finset.disjoint_left.mp apart (aSub hv) h.2).elim) id,
        fun hv => ⟨Or.inr hv,bSub hv⟩⟩
  · intro mask _
    rw [recover]

end PartitionMasks

-- ComponentWeights
open Polynomial
open scoped BigOperators

namespace ComponentWeights

noncomputable def components {α : Type*} (s : Finset α) (n : ℤ) (size : α → ℤ) : ℤ[X] :=
  ∏ i ∈ s, (C n + C (size i)*X)

def elementary {α R : Type*} [CommSemiring R] (s : Finset α) (size : α → R) (k : ℕ) : R :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, size i

theorem elementary_zero {α R : Type*} [CommSemiring R] (s : Finset α) (size : α → R) :
    elementary s size 0=1 := by
  simp [elementary,Finset.powersetCard_zero]

theorem elementary_one {α R : Type*} [CommSemiring R] (s : Finset α) (size : α → R) :
    elementary s size 1 = ∑ i ∈ s, size i := by
  simp [elementary,Finset.powersetCard_one,Finset.sum_map]

theorem elementary_above {α R : Type*} [CommSemiring R]
    (s : Finset α) (size : α → R) (k : ℕ) (hk : s.card < k) :
    elementary s size k=0 := by
  rw [elementary,Finset.powersetCard_eq_empty.mpr hk,Finset.sum_empty]

theorem expand {α : Type*} [DecidableEq α] (s : Finset α) (n : ℤ) (size : α → ℤ) :
    components s n size =
      ∑ t ∈ s.powerset, C (n^(s.card-t.card) * ∏ i ∈ t, size i) * X^t.card := by
  simp only [components,add_comm (C n)]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  have subset := Finset.mem_powerset.mp ht
  rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset subset, ← map_pow]
  rw [map_mul]
  ring

theorem coeff_components {α : Type*} [DecidableEq α] (s : Finset α)
    (n : ℤ) (size : α → ℤ) (k : ℕ) :
    (components s n size).coeff k =
      ∑ t ∈ s.powerset, if k = t.card then n^(s.card-t.card)*(∏ i ∈ t, size i) else 0 := by
  rw [expand,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff_C_mul_X_pow]

theorem coeff_eq_elementary {α : Type*} [DecidableEq α] (s : Finset α)
    (n : ℤ) (size : α → ℤ) (k : ℕ) :
    (components s n size).coeff k=n^(s.card-k)*elementary s size k := by
  rw [coeff_components,elementary,Finset.mul_sum,Finset.powersetCard_eq_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : k=t.card
  · simp [h]
  · simp [h,Ne.symm h]

theorem sum_marked_complement {α R : Type*} [DecidableEq α] [CommSemiring R] (s : Finset α)
    (size : α → R) (k : ℕ) :
    (∑ t ∈ s.powersetCard k, ∑ i ∈ s \ t, size i*(∏ j ∈ t, size j)) =
      (k+1 : R)*(∑ t ∈ s.powersetCard (k+1), ∏ j ∈ t, size j) := by
  calc
    _ = ∑ t ∈ s.powersetCard (k+1), ∑ _i ∈ t, ∏ j ∈ t, size j := by
      rw [Finset.sum_sigma',Finset.sum_sigma']
      refine Finset.sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
        (fun b _ => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t,i⟩ hi
        simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hi ⊢
        obtain ⟨⟨subset,count⟩,inside,fresh⟩ := hi
        exact ⟨⟨Finset.insert_subset_iff.mpr ⟨inside,subset⟩,
          by rw [Finset.card_insert_of_notMem fresh,count]⟩,Finset.mem_insert_self _ _⟩
      · rintro ⟨t,i⟩ hi
        simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hi ⊢
        obtain ⟨⟨subset,count⟩,inside⟩ := hi
        exact ⟨⟨(Finset.erase_subset i t).trans subset,by simp [Finset.card_erase_of_mem inside,count]⟩,
          subset inside,Finset.notMem_erase i t⟩
      · rintro ⟨t,i⟩ hi
        have fresh := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hi).2).2
        change (⟨(insert i t).erase i,i⟩ : Σ _ : Finset α, α) = ⟨t,i⟩
        rw [Finset.erase_insert fresh]
      · rintro ⟨t,i⟩ hi
        have inside := (Finset.mem_sigma.mp hi).2
        change (⟨insert i (t.erase i),i⟩ : Σ _ : Finset α, α) = ⟨t,i⟩
        rw [Finset.insert_erase inside]
      · rintro ⟨t,i⟩ hi
        exact (Finset.prod_insert (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hi).2).2).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_const,(Finset.mem_powersetCard.mp ht).2,nsmul_eq_mul]
      simp only [Nat.cast_add,Nat.cast_one]

theorem cycle_count_formula {R : Type*} [CommRing R] (t : ℕ) (n : R) (e : ℕ → R)
    (sumWeights : e 1 = n) (tooLarge : e (t+1)=0) :
    (∑ j ∈ Finset.range t, ((j.factorial : R)*n^(t-(j+1))*e (j+1) -
      (j.factorial : R)*(j+2)*n^(t-(j+2))*e (j+2))) - n^(t-1) =
    (n-1)*n^(t-1) - ∑ j ∈ Finset.range t, (j.factorial : R)*n^(t-(j+2))*e (j+2) := by
  let F (j : ℕ) := (j.factorial : R)*n^(t-(j+1))*e (j+1)
  let D (j : ℕ) := (j.factorial : R)*n^(t-(j+2))*e (j+2)
  have entry (j : ℕ) :
      (j.factorial : R)*n^(t-(j+1))*e (j+1) -
        (j.factorial : R)*(j+2)*n^(t-(j+2))*e (j+2) = F j - F (j+1) - D j := by
    dsimp [F,D]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have telescope (r : ℕ) : (∑ j ∈ Finset.range r, (F j-F (j+1)))=F 0-F r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  have head : F 0 = n^(t-1)*n := by simp [F,sumWeights]
  have tail : F t = 0 := by simp [F,tooLarge]
  rw [Finset.sum_congr rfl (fun j _ => entry j),Finset.sum_sub_distrib,telescope t,head,tail]
  change n^(t-1)*n-0-(∑ j ∈ Finset.range t, D j)-n^(t-1) = (n-1)*n^(t-1)-_
  ring

end ComponentWeights

-- CycleSupports
namespace CycleSupports

open Equiv.Perm
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private def restrict (s : Finset α) (g : Equiv.Perm α) (support : g.support=s) : Equiv.Perm ↥s :=
  g.subtypePerm (isInvariant_of_support_le support.le)

private theorem extend_restrict (s : Finset α) (g : Equiv.Perm α) (support : g.support=s) :
    ofSubtype (restrict s g support)=g := by
  unfold restrict
  apply ofSubtype_subtypePerm
  intro x hx
  rw [← support]
  exact mem_support.mpr hx

private theorem support_extension (s : Finset α) (g : Equiv.Perm ↥s)
    (cycleType : g.cycleType={s.card}) : (ofSubtype g).support=s := by
  have count : g.support.card=Fintype.card ↥s := by
    rw [← sum_cycleType,cycleType,Multiset.sum_singleton,Fintype.card_coe]
  have full : g.support=Finset.univ := Finset.eq_univ_of_card g.support count
  have moves (b : ↥s) : g b ≠ b := mem_support.mp (by rw [full]; exact Finset.mem_univ _)
  ext a
  rw [mem_support]
  by_cases ha : a ∈ s
  · rw [ofSubtype_apply_of_mem g ha]
    exact ⟨fun _ => ha,fun _ eq => moves ⟨a,ha⟩ (Subtype.ext eq)⟩
  · rw [ofSubtype_apply_of_not_mem g ha]
    simp [ha]

private def cycleSupportEquiv (s : Finset α) :
    {g : Equiv.Perm α // g.IsCycle ∧ g.support=s} ≃
      {g : Equiv.Perm ↥s // g.cycleType={s.card}} where
  toFun g := ⟨restrict s g.val g.property.2,by
    rw [← cycleType_ofSubtype,extend_restrict,g.property.1.cycleType,g.property.2]⟩
  invFun g := ⟨ofSubtype g.val,by
    refine ⟨?_,support_extension s g.val g.property⟩
    apply card_cycleType_eq_one.mp
    rw [cycleType_ofSubtype,g.property]
    simp⟩
  left_inv g := Subtype.ext (extend_restrict s g.val g.property.2)
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change ofSubtype g.val x.val=(g.val x).val
    exact ofSubtype_apply_of_mem g.val x.property

theorem cycles_on_support_card (s : Finset α) (h : 2 ≤ s.card) :
    Nat.card {g : Equiv.Perm α // g.IsCycle ∧ g.support=s}=(s.card-1).factorial := by
  rw [Nat.card_congr (cycleSupportEquiv s)]
  have count : Nat.card {g : Equiv.Perm ↥s // g.cycleType={s.card}} =
      (Finset.univ.filter (fun g : Equiv.Perm ↥s => g.cycleType={s.card})).card :=
    Nat.subtype_card _ (by simp)
  rw [count]
  simpa only [Fintype.card_coe,Nat.choose_self,mul_one] using
    (card_of_cycleType_singleton (α := ↥s) h (by simp))

end CycleSupports

-- Attachment
namespace AttachmentCertificate

def weakGraph {α : Type*} (f : α → α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => f x = y

def attach {α : Type*} (g : α → α) (a : α) : Option α → Option α
  | none => some a
  | some x => some (g x)

private theorem some_reachable {α : Type*} (g : α → α) (a x y : α)
    (h : (weakGraph g).Reachable x y) :
    (weakGraph (attach g a)).Reachable (some x) (some y) := by
  let e : weakGraph g →g weakGraph (attach g a) :=
    ⟨some, by
      intro x y hadj
      simpa [weakGraph, SimpleGraph.fromRel, attach] using hadj⟩
  exact h.map e

private theorem retract_adj {α : Type*} (g : α → α) (a : α)
    {x y : Option α} (h : (weakGraph (attach g a)).Adj x y) :
    (weakGraph g).Reachable (x.getD a) (y.getD a) := by
  cases x <;> cases y <;> simp [weakGraph, SimpleGraph.fromRel, attach] at h
  · subst_vars
    exact SimpleGraph.Reachable.rfl
  · subst_vars
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable h

private theorem retract_reachable {α : Type*} (g : α → α) (a : α)
    {x y : Option α} (h : (weakGraph (attach g a)).Reachable x y) :
    (weakGraph g).Reachable (x.getD a) (y.getD a) := by
  have hwalk := ((weakGraph (attach g a)).reachable_iff_reflTransGen x y).1 h
  clear h
  induction hwalk with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ hstep ih => exact ih.trans (retract_adj g a hstep)

theorem connected_attach_iff {α : Type*} (g : α → α) (a : α) :
    (weakGraph (attach g a)).Connected ↔ (weakGraph g).Connected := by
  constructor
  · intro h
    let _ : Nonempty α := ⟨a⟩
    exact ⟨fun x y => retract_reachable g a (h (some x) (some y))⟩
  · intro h
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨some a, fun y => ?_⟩
    cases y with
    | none =>
      apply SimpleGraph.Adj.reachable
      simp [weakGraph, SimpleGraph.fromRel, attach]
    | some y =>
      exact some_reachable g a a y (h a y)

def Core (α : Type*) :=
  {g : α → α // (∀ x, g x ≠ x) ∧ (weakGraph g).Connected}

noncomputable instance {α : Type*} [Fintype α] : Fintype (Core α) := by
  classical
  unfold Core
  infer_instance

def WithLeaf {α : Type*} (banned : α) :=
  {f : Option α → Option α //
    (∃ x, f none = some x ∧ x ≠ banned) ∧
      (∀ x : α, ∃ y : α, f (some x) = some y ∧ y ≠ x) ∧
      (weakGraph f).Connected}

private def coreOf {α : Type*} (f : Option α → Option α) (x : α) : α :=
  (f (some x)).getD x

private theorem attach_coreOf {α : Type*} {banned : α} (f : WithLeaf banned) :
    attach (coreOf f.val) ((f.val none).getD banned) = f.val := by
  funext x
  cases x with
  | none =>
    obtain ⟨target, htarget, _⟩ := f.property.1
    simp [attach, htarget]
  | some x =>
    obtain ⟨y, hy, _⟩ := f.property.2.1 x
    simp [attach, coreOf, hy]

def attachEquiv {α : Type*} (banned : α) :
    Core α × {x : α // x ≠ banned} ≃ WithLeaf banned where
  toFun pair :=
    ⟨attach pair.1.val pair.2.val,
      ⟨pair.2.val, rfl, pair.2.property⟩,
      fun x => ⟨pair.1.val x, rfl, pair.1.property.1 x⟩,
      (connected_attach_iff _ _).2 pair.1.property.2⟩
  invFun f := by
    refine ⟨⟨coreOf f.val, ?_, ?_⟩, ⟨(f.val none).getD banned, ?_⟩⟩
    · intro x
      obtain ⟨y, hy, hne⟩ := f.property.2.1 x
      simpa [coreOf, hy] using hne
    · apply (connected_attach_iff _ ((f.val none).getD banned)).1
      simpa only [attach_coreOf f] using f.property.2.2
    · obtain ⟨target, htarget, hne⟩ := f.property.1
      simpa [htarget] using hne
  left_inv := by
    intro pair
    rcases pair with ⟨⟨g, hg⟩, ⟨a, ha⟩⟩
    rfl
  right_inv := by
    intro f
    exact Subtype.ext (attach_coreOf f)

theorem card_attach {α : Type*} (banned : α) :
    Nat.card (WithLeaf banned) =
      Nat.card (Core α) * Nat.card {x : α // x ≠ banned} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (attachEquiv banned).symm

end AttachmentCertificate

-- Orbit
namespace EndomapOrbit

open AttachmentCertificate Function

def Meet {α : Type*} (f : α → α) (x y : α) : Prop :=
  ∃ i j : ℕ, f^[i] x = f^[j] y

theorem meet_refl {α : Type*} (f : α → α) (x : α) : Meet f x x :=
  ⟨0, 0, rfl⟩

theorem meet_symm {α : Type*} {f : α → α} {x y : α} :
    Meet f x y → Meet f y x := by
  rintro ⟨i, j, eq⟩
  exact ⟨j, i, eq.symm⟩

theorem meet_trans {α : Type*} {f : α → α} {x y z : α} :
    Meet f x y → Meet f y z → Meet f x z := by
  rintro ⟨i, j, hij⟩ ⟨u, v, huv⟩
  refine ⟨u + i, j + v, ?_⟩
  calc
    f^[u + i] x = f^[u] (f^[i] x) := iterate_add_apply f u i x
    _ = f^[u] (f^[j] y) := by rw [hij]
    _ = f^[j] (f^[u] y) := by
      rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm u j]
    _ = f^[j] (f^[v] z) := by rw [huv]
    _ = f^[j + v] z := (iterate_add_apply f j v z).symm

private theorem meet_of_adj {α : Type*} {f : α → α} {x y : α}
    (h : (weakGraph f).Adj x y) : Meet f x y := by
  simp only [weakGraph, SimpleGraph.fromRel] at h
  rcases h.2 with h | h
  · exact ⟨1, 0, h⟩
  · exact ⟨0, 1, h.symm⟩

theorem reach_next {α : Type*} (f : α → α) (x : α) :
    (weakGraph f).Reachable x (f x) := by
  by_cases h : x = f x
  · rw [← h]
  · apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl rfl⟩

theorem reach_iterate {α : Type*} (f : α → α) (x : α) (i : ℕ) :
    (weakGraph f).Reachable x (f^[i] x) := by
  induction i with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (reach_next f _)

theorem reachable_iff_meet {α : Type*} {f : α → α} {x y : α} :
    (weakGraph f).Reachable x y ↔ Meet f x y := by
  constructor
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact meet_refl f _
    | tail _ hstep ih => exact meet_trans ih (meet_of_adj hstep)
  · rintro ⟨i, j, h⟩
    exact (reach_iterate f x i).trans (h ▸ (reach_iterate f y j).symm)

theorem connected_iff_meet {α : Type*} [Nonempty α] {f : α → α} :
    (weakGraph f).Connected ↔ ∀ x y, Meet f x y := by
  exact ⟨fun h x y => reachable_iff_meet.mp (h x y),
    fun h => ⟨fun x y => reachable_iff_meet.mpr (h x y)⟩⟩

theorem eventually_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ i : ℕ, f^[i] x ∈ Function.periodicPts f := by
  have hrep : ∃ i j : ℕ, f^[i] x = f^[j] x ∧ i ≠ j := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  have hperiod (i j : ℕ) (hij : i < j) (h : f^[i] x = f^[j] x) :
      f^[i] x ∈ Function.periodicPts f := by
    apply Function.mk_mem_periodicPts (n := j - i) (by omega)
    change f^[j - i] (f^[i] x) = f^[i] x
    rwa [← iterate_add_apply, Nat.sub_add_cancel hij.le, eq_comm]
  obtain ⟨i, j, heq, hne⟩ := hrep
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · exact ⟨i, hperiod i j hlt heq⟩
  · exact ⟨j, hperiod j i hlt heq.symm⟩

theorem connected_iff_reaches_periodic {α : Type*} {f : α → α} {a : α}
    (ha : a ∈ Function.periodicPts f) :
    (weakGraph f).Connected ↔ ∀ x, ∃ k : ℕ, f^[k] x = a := by
  let _ : Nonempty α := ⟨a⟩
  rw [connected_iff_meet]
  constructor
  · intro h x
    obtain ⟨i, j, heq⟩ := h x a
    obtain ⟨p, hp, ha'⟩ := Function.mem_periodicPts.mp ha
    have hj : j ≤ j * p := Nat.le_mul_of_pos_right _ hp
    refine ⟨j * p - j + i, ?_⟩
    rw [iterate_add_apply, heq, ← iterate_add_apply, Nat.sub_add_cancel hj]
    exact ha'.const_mul j
  · intro h x y
    obtain ⟨i, hi⟩ := h x
    obtain ⟨j, hj⟩ := h y
    exact ⟨i, j, hi.trans hj.symm⟩

end EndomapOrbit

-- CoreDecomp
namespace CoreDecomp

open AttachmentCertificate EndomapOrbit Function
open scoped Classical

noncomputable def cyclePart {α : Type*} (f : α → α) : Equiv.Perm α :=
  Equiv.Perm.ofSubtype ((Function.bijOn_periodicPts f).equiv f)

theorem cyclePart_apply_of_mem {α : Type*} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) : cyclePart f x = f x := by
  rw [cyclePart, Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  rfl

theorem cyclePart_apply_of_not_mem {α : Type*} {f : α → α} {x : α}
    (hx : x ∉ Function.periodicPts f) : cyclePart f x = x := by
  rw [cyclePart, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]

theorem cyclePart_moves_iff {α : Type*} {f : α → α} {x : α}
    (hfree : ∀ x, f x ≠ x) :
    cyclePart f x ≠ x ↔ x ∈ Function.periodicPts f := by
  by_cases hx : x ∈ Function.periodicPts f
  · rw [cyclePart_apply_of_mem hx]
    exact iff_of_true (hfree x) hx
  · rw [cyclePart_apply_of_not_mem hx]
    exact iff_of_false (not_not_intro rfl) hx

theorem cyclePart_iterate_of_mem {α : Type*} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) (k : ℕ) :
    (cyclePart f)^[k] x = f^[k] x := by
  obtain ⟨m, hm, hp⟩ := Function.mem_periodicPts.mp hx
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact cyclePart_apply_of_mem (Function.mk_mem_periodicPts hm (hp.apply_iterate k))

theorem isCycle_cyclePart {α : Type*} [Finite α] {f : α → α}
    (hfree : ∀ x, f x ≠ x) (hconn : (weakGraph f).Connected) :
    (cyclePart f).IsCycle := by
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨k, hx⟩ := eventually_periodic f x
  let a := f^[k] x
  have ha : a ∈ Function.periodicPts f := hx
  refine ⟨a, (cyclePart_moves_iff hfree).2 ha, ?_⟩
  intro y hy
  have hy' : y ∈ Function.periodicPts f := (cyclePart_moves_iff hfree).1 hy
  obtain ⟨i, hi⟩ := (connected_iff_reaches_periodic ha).1 hconn y
  apply Equiv.Perm.SameCycle.symm
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, cyclePart_iterate_of_mem hy', hi]

noncomputable def glue {α : Type*} (p : Equiv.Perm α) (rest : {x // p x = x} → α)
    (x : α) : α :=
  if h : p x = x then rest ⟨x, h⟩ else p x

private theorem glue_moves {α : Type*} {p : Equiv.Perm α} {rest : {x // p x = x} → α}
    {x : α} (hx : p x ≠ x) :
    p (glue p rest x) ≠ glue p rest x := by
  simp only [glue, dif_neg hx]
  exact fun h => hx (p.injective h)

private theorem iterate_glue_moves {α : Type*} {p : Equiv.Perm α} {rest : {x // p x = x} → α}
    {x : α} (hx : p x ≠ x) (i : ℕ) :
    p ((glue p rest)^[i] x) ≠ (glue p rest)^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    exact glue_moves ih

private theorem iterate_glue_eq {α : Type*} {p : Equiv.Perm α} {rest : {x // p x = x} → α}
    {x : α} (hx : p x ≠ x) (i : ℕ) :
    (glue p rest)^[i] x = p^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    rw [glue, dif_neg (iterate_glue_moves hx i), ih]

def EventuallyMoves {α : Type*} (p : Equiv.Perm α) (rest : {x // p x = x} → α) : Prop :=
  ∀ x : α, ∃ i : ℕ, p ((glue p rest)^[i] x) ≠ (glue p rest)^[i] x

private theorem glue_ne_self {α : Type*} {p : Equiv.Perm α} {rest : {x // p x = x} → α}
    (hrest : EventuallyMoves p rest) (x : α) : glue p rest x ≠ x := by
  intro h
  have hfix (i : ℕ) : (glue p rest)^[i] x = x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, h]
  obtain ⟨i, hi⟩ := hrest x
  have hp : p x ≠ x := by simpa [hfix] using hi
  simp [glue, hp] at h

private theorem glue_connected {α : Type*} [Finite α] {p : Equiv.Perm α}
    {rest : {x // p x = x} → α} (hp : p.IsCycle) (hrest : EventuallyMoves p rest) :
    (weakGraph (glue p rest)).Connected := by
  have hex := hp
  obtain ⟨a, ha, _⟩ := hex
  let _ : Nonempty α := ⟨a⟩
  have horbit (x : α) : ∃ k : ℕ, (glue p rest)^[k] x = a := by
    obtain ⟨i, hi⟩ := hrest x
    obtain ⟨j, hj⟩ := (hp.sameCycle hi ha).exists_nat_pow_eq
    refine ⟨j + i, ?_⟩
    rw [iterate_add_apply, iterate_glue_eq hi, ← Equiv.Perm.coe_pow]
    exact hj
  apply connected_iff_meet.mpr
  intro x y
  obtain ⟨i, hi⟩ := horbit x
  obtain ⟨j, hj⟩ := horbit y
  exact ⟨i, j, hi.trans hj.symm⟩

private theorem periodic_glue_iff {α : Type*} [Finite α] {p : Equiv.Perm α}
    {rest : {x // p x = x} → α} (hrest : EventuallyMoves p rest) (x : α) :
    x ∈ Function.periodicPts (glue p rest) ↔ p x ≠ x := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hrest x
    obtain ⟨j, hj, hper⟩ := Function.mem_periodicPts.mp hx
    have hlarge : i ≤ i * j := Nat.le_mul_of_pos_right i hj
    have hii : (glue p rest)^[i * j] x = x := hper.const_mul i
    have hmove := iterate_glue_moves (rest := rest) hi (i * j - i)
    rwa [← iterate_add_apply, Nat.sub_add_cancel hlarge, hii] at hmove
  · intro hx
    obtain ⟨i, hi, hper⟩ := Function.mem_periodicPts.mp (p.injective.mem_periodicPts x)
    apply Function.mk_mem_periodicPts hi
    exact (iterate_glue_eq hx i).trans hper

private theorem cyclePart_glue {α : Type*} [Finite α] {p : Equiv.Perm α}
    {rest : {x // p x = x} → α} (hrest : EventuallyMoves p rest) :
    cyclePart (glue p rest) = p := by
  ext x
  by_cases hx : p x = x
  · rw [cyclePart_apply_of_not_mem (mt (periodic_glue_iff hrest x).mp (not_not_intro hx)), hx]
  · rw [cyclePart_apply_of_mem ((periodic_glue_iff hrest x).mpr hx), glue, dif_neg hx]

private theorem glue_eq {α : Type*} {f : α → α} (hfree : ∀ x, f x ≠ x) :
    glue (cyclePart f) (fun x => f x) = f := by
  funext x
  by_cases hx : cyclePart f x = x
  · rw [glue, dif_pos hx]
  · rw [glue, dif_neg hx, cyclePart_apply_of_mem ((cyclePart_moves_iff hfree).mp hx)]

private theorem glue_eq_of_cyclePart_eq {α : Type*} {f : α → α} {p : Equiv.Perm α}
    (hfree : ∀ x, f x ≠ x) (hp : cyclePart f = p) : glue p (fun x => f x) = f := by
  subst p
  exact glue_eq hfree

noncomputable def cycleFibreEquiv {α : Type*} [Finite α] (p : Equiv.Perm α) (hp : p.IsCycle) :
    {f : α → α // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f = p} ≃
      {rest : {x // p x = x} → α // EventuallyMoves p rest} where
  toFun f := by
    refine ⟨fun x => f.val x, ?_⟩
    intro x
    obtain ⟨i, hi⟩ := eventually_periodic f.val x
    have hg := glue_eq_of_cyclePart_eq f.property.1.1 f.property.2
    have hm := (cyclePart_moves_iff f.property.1.1).mpr hi
    rw [f.property.2] at hm
    exact ⟨i, by simpa only [hg] using hm⟩
  invFun rest := ⟨glue p rest.val, ⟨glue_ne_self rest.property, glue_connected hp rest.property⟩,
    cyclePart_glue rest.property⟩
  left_inv := by
    intro f
    exact Subtype.ext (glue_eq_of_cyclePart_eq f.property.1.1 f.property.2)
  right_inv := by
    intro rest
    apply Subtype.ext
    funext x
    change glue p rest.val x = rest.val x
    rw [glue, dif_pos x.property]

end CoreDecomp

-- ForestDet
namespace ForestDet

open Function Matrix
open scoped BigOperators

def step {α : Type*} (f : α → Option α) : Option α → Option α
  | none => none
  | some x => f x

def ReachesRoot {α : Type*} (f : α → Option α) (x : α) : Prop :=
  ∃ k : ℕ, (step f)^[k] (some x) = none

private theorem iterate_none {α : Type*} (f : α → Option α) (k : ℕ) :
    (step f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, show step f none = none from rfl, ih]

private theorem reaches_iff {α : Type*} {f : α → Option α} {x y : α} (h : f x = some y) :
    ReachesRoot f x ↔ ReachesRoot f y := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      refine ⟨k, ?_⟩
      simpa [iterate_succ_apply, step, h] using hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    simpa [iterate_succ_apply, step, h] using hk

def pmat {α : Type*} [DecidableEq α] (f : α → Option α) : Matrix α α ℚ :=
  fun i j => if f i = some j then 1 else 0

private theorem pmat_pow {α : Type*} [Fintype α] [DecidableEq α] (f : α → Option α)
    (k : ℕ) (i j : α) :
    (pmat f ^ k) i j = if (step f)^[k] (some i) = some j then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, iterate_succ_apply]
    cases h : f i with
    | none => simp [pmat, h, step, iterate_none]
    | some b =>
      classical
      rw [Finset.sum_eq_single b]
      · simp [pmat, step, h, ih]
      · intro a _ ha
        simp [pmat, h, Ne.symm ha]
      · simp

private theorem pmat_nilpotent {α : Type*} [Fintype α] [DecidableEq α] (f : α → Option α)
    (h : ∀ i, ReachesRoot f i) : IsNilpotent (pmat f) := by
  classical
  choose t ht using h
  let k := (Finset.univ : Finset α).sup t
  refine ⟨k, ?_⟩
  ext i j
  have hi : t i ≤ k := Finset.le_sup (Finset.mem_univ i)
  have hk : (step f)^[k] (some i) = none := by
    rw [show k = k - t i + t i by omega, iterate_add_apply, ht i, iterate_none]
  simp [pmat_pow, hk]

private theorem det_pmat_good {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α) (h : ∀ i, ReachesRoot f i) :
    (1 - pmat f).det = 1 := by
  have hchar := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (pmat_nilpotent f h)
  have hchar' := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hchar)
  have he := congrArg (Polynomial.eval (1 : ℚ)) hchar'
  simpa [Matrix.eval_charpoly] using he

private theorem det_pmat_bad {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α) {i : α} (hi : ¬ ReachesRoot f i) :
    (1 - pmat f).det = 0 := by
  classical
  let u : α → ℚ := fun a => if ReachesRoot f a then 0 else 1
  have hp : pmat f *ᵥ u = u := by
    ext a
    rw [Matrix.mulVec, dotProduct]
    cases h : f a with
    | none =>
      have hr : ReachesRoot f a := ⟨1, h⟩
      simp [pmat, h, u, hr]
    | some b =>
      rw [Finset.sum_eq_single b]
      · simp [pmat, h, u, reaches_iff h]
      · intro j _ hj
        simp [pmat, h, Ne.symm hj]
      · simp
  have hz : (1 - pmat f) *ᵥ u = 0 := by rw [sub_mulVec, one_mulVec, hp, sub_self]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := i)
  simp [u, hi]

open scoped Classical in
theorem det_pmat {α : Type*} [Fintype α] [DecidableEq α] (f : α → Option α) :
    (1 - pmat f).det = if ∀ i, ReachesRoot f i then 1 else 0 := by
  classical
  split_ifs with h
  · exact det_pmat_good f h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact det_pmat_bad f hi

private theorem det_row_formula {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) :
    M.det = ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private theorem det_sum_rows {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : α → β → α → ℚ) :
    (Matrix.of fun i j => ∑ b, A i b j).det =
      ∑ f : α → β, (Matrix.of fun i j => A i (f i) j).det := by
  simp only [det_row_formula, Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem det_rank_one {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℚ) (W : ℚ) (hW : W ≠ 0) :
    (Matrix.of fun i j => W * (1 : Matrix α α ℚ) i j - w j).det =
      W ^ Fintype.card α * (1 - (∑ i, w i) / W) := by
  let A : Matrix α Unit ℚ := Matrix.of fun _ _ => 1
  let B : Matrix Unit α ℚ := Matrix.of fun _ j => w j / W
  have hAB (i j : α) : (A * B) i j = w j / W := by
    rw [Matrix.mul_apply]
    simp [A, B]
  have hBA : (B * A) (default : Unit) default = (∑ i, w i) / W := by
    rw [Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply, mul_one, div_eq_mul_inv, ← Finset.sum_mul]
  have heq : (Matrix.of fun i j => W * (1 : Matrix α α ℚ) i j - w j) =
      W • (1 - A * B) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, hAB]
    rw [mul_sub]
    field_simp [hW]
  rw [heq, Matrix.det_smul, Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, hBA]

private def weightedRow {α : Type*} [DecidableEq α] (w : Option α → ℚ)
    (i : α) (target : Option α) (j : α) : ℚ :=
  w target * ((1 : Matrix α α ℚ) i j - if target = some j then 1 else 0)

private theorem sum_weightedRow {α : Type*} [Fintype α] [DecidableEq α]
    (w : Option α → ℚ) (i j : α) :
    ∑ target : Option α, weightedRow w i target j =
      (∑ target : Option α, w target) * (1 : Matrix α α ℚ) i j - w (some j) := by
  simp only [weightedRow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem det_weightedRows {α : Type*} [Fintype α] [DecidableEq α]
    (w : Option α → ℚ) (f : α → Option α) :
    (Matrix.of fun i j => weightedRow w i (f i) j).det =
      (∏ i, w (f i)) * (1 - pmat f).det := by
  simp only [det_row_formula, Matrix.of_apply, weightedRow, Finset.prod_mul_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.sub_apply, pmat]
  ring

open scoped Classical in
theorem weightedForest {α : Type*} [Fintype α] [DecidableEq α]
    (w : Option α → ℚ) (hW : (∑ target, w target) ≠ 0) :
    (∑ f : α → Option α, if ∀ i, ReachesRoot f i then ∏ i, w (f i) else 0) =
      (∑ target, w target) ^ Fintype.card α *
        (1 - (∑ i, w (some i)) / (∑ target, w target)) := by
  classical
  calc
    _ = ∑ f : α → Option α, (∏ i, w (f i)) * (1 - pmat f).det := by
      apply Finset.sum_congr rfl
      intro f _
      rw [det_pmat]
      split_ifs <;> simp
    _ = (Matrix.of fun i j => ∑ b : Option α, weightedRow w i b j).det := by
      rw [det_sum_rows]
      exact Finset.sum_congr rfl fun f _ => (det_weightedRows w f).symm
    _ = _ := by
      simp_rw [sum_weightedRow]
      exact det_rank_one (fun i => w (some i)) _ hW

end ForestDet

-- CoreForests
namespace CoreForests

open CoreDecomp ForestDet Function
open AttachmentCertificate (weakGraph)
open scoped Classical

private abbrev Free {α : Type*} (p : Equiv.Perm α) := {x : α // p x = x}
private abbrev Root {α : Type*} (p : Equiv.Perm α) := {x : α // p x ≠ x}

private noncomputable def target {α : Type*} (p : Equiv.Perm α) (x : α) : Option (Free p) :=
  if h : p x = x then some ⟨x, h⟩ else none

private noncomputable def collapse {α : Type*} (p : Equiv.Perm α) (rest : Free p → α) :
    Free p → Option (Free p) :=
  fun x => target p (rest x)

private theorem target_none_iff {α : Type*} {p : Equiv.Perm α} {x : α} :
    target p x = none ↔ p x ≠ x := by
  by_cases h : p x = x <;> simp [target, h]

private theorem target_some_iff {α : Type*} {p : Equiv.Perm α} {x : α} {y : Free p} :
    target p x = some y ↔ x = y.val := by
  by_cases h : p x = x
  · rw [target, dif_pos h, Option.some.injEq, Subtype.ext_iff]
  · have hx : x ≠ y.val := fun he => h (he ▸ y.property)
    simp [target, h, hx]

private theorem collapse_semiconj {α : Type*} (p : Equiv.Perm α) (rest : Free p → α) :
    Semiconj (target p) (glue p rest) (step (collapse p rest)) := by
  intro x
  by_cases h : p x = x
  · simp [target, h, glue, step, collapse]
  · have h' : p (p x) ≠ p x := fun eq => h (p.injective eq)
    simp [target, h, h', glue, step]

private theorem eventually_iff {α : Type*} (p : Equiv.Perm α) (rest : Free p → α) :
    EventuallyMoves p rest ↔ ∀ x : Free p, ReachesRoot (collapse p rest) x := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := h x.val
    refine ⟨i, ?_⟩
    have he := (collapse_semiconj p rest).iterate_right i x.val
    have hx : target p x.val = some x := target_some_iff.mpr rfl
    rw [target_none_iff.mpr hi, hx] at he
    exact he.symm
  · intro h x
    by_cases hx : p x = x
    · obtain ⟨i, hi⟩ := h ⟨x, hx⟩
      refine ⟨i, target_none_iff.mp ?_⟩
      have hc : target p x = some ⟨x, hx⟩ := target_some_iff.mpr rfl
      have he := (collapse_semiconj p rest).iterate_right i x
      rw [hc, hi] at he
      exact he
    · exact ⟨0, hx⟩

private noncomputable def weight {α : Type*} (p : Equiv.Perm α) :
    Option (Free p) → ℕ
  | none => Nat.card (Root p)
  | some _ => 1

private theorem target_fibre_card {α : Type*} (p : Equiv.Perm α)
    (t : Option (Free p)) : Nat.card {x : α // target p x = t} = weight p t := by
  cases t with
  | none =>
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => target_none_iff)
  | some y =>
    let e : {x : α // target p x = some y} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨y.val, target_some_iff.mpr rfl⟩
        left_inv := fun x => Subtype.ext (target_some_iff.mp x.property).symm
        right_inv := fun _ => rfl }
    simpa [weight] using Nat.card_congr e

private def collapseFibreEquiv {α : Type*} (p : Equiv.Perm α)
    (f : Free p → Option (Free p)) :
    {g : Free p → α // collapse p g = f} ≃
      ∀ x : Free p, {y : α // target p y = f x} where
  toFun g x := ⟨g.val x, congrArg (fun function => function x) g.property⟩
  invFun g := ⟨fun x => (g x).val, funext fun x => (g x).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def goodFibreEquiv {α : Type*} (p : Equiv.Perm α) (f : Free p → Option (Free p))
    (hf : ∀ x : Free p, ReachesRoot f x) :
    {g : {r : Free p → α // EventuallyMoves p r} // collapse p g.val = f} ≃
      ∀ x : Free p, {y : α // target p y = f x} := by
  let e : {g : {r : Free p → α // EventuallyMoves p r} // collapse p g.val = f} ≃
      {g : Free p → α // collapse p g = f} :=
    { toFun := fun g => ⟨g.val.val,g.property⟩
      invFun := fun g => ⟨⟨g.val,(eventually_iff _ _).mpr (g.property.symm ▸ hf)⟩,g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (collapseFibreEquiv p f)

private theorem good_fibre_card {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (f : Free p → Option (Free p)) :
    Nat.card {g : {r : Free p → α // EventuallyMoves p r} // collapse p g.val = f} =
      if ∀ x : Free p, ReachesRoot f x then ∏ x, weight p (f x) else 0 := by
  split_ifs with h
  · rw [Nat.card_congr (goodFibreEquiv p f h), Nat.card_pi]
    exact Finset.prod_congr rfl fun x _ => target_fibre_card p (f x)
  · have : IsEmpty {g : {r : Free p → α // EventuallyMoves p r} // collapse p g.val = f} :=
      ⟨fun g => h (g.property ▸ (eventually_iff _ _).mp g.val.property)⟩
    exact Nat.card_of_isEmpty

theorem attachment_card_eq_weighted {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) :
    Nat.card {r : Free p → α // EventuallyMoves p r} =
      ∑ f : Free p → Option (Free p),
        if ∀ x : Free p, ReachesRoot f x then ∏ x, weight p (f x) else 0 := by
  let project : {r : Free p → α // EventuallyMoves p r} → (Free p → Option (Free p)) :=
    fun r => collapse p r.val
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv project).symm]
  have hsum :
      Nat.card (Σ f, {g // project g = f}) = ∑ f, Nat.card {g // project g = f} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hsum]
  exact Finset.sum_congr rfl fun f _ => good_fibre_card p f

private noncomputable def targetWeight {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (w : α → ℚ) (f : Option (Free p)) : ℚ :=
  ∑ t : {v : α // target p v=f}, w t.val

private theorem attachment_weighted_sum {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (w : α → ℚ) :
    (∑ r : {g : Free p → α // EventuallyMoves p g}, ∏ x : Free p, w (r.val x)) =
      ∑ f : Free p → Option (Free p), if ∀ x : Free p, ReachesRoot f x then
        ∏ x, targetWeight p w (f x) else 0 := by
  let project : {g : Free p → α // EventuallyMoves p g} → (Free p → Option (Free p)) :=
    fun r => collapse p r.val
  calc
    _ = ∑ u : Σ f, {r // project r=f}, ∏ x : Free p, w (u.2.val.val x) :=
      (Fintype.sum_equiv (Equiv.sigmaFiberEquiv project) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs with allowed
      · simp only [targetWeight,Fintype.prod_sum]
        exact Fintype.sum_equiv (goodFibreEquiv p f allowed) _ _ (fun _ => rfl)
      · have : IsEmpty {r // project r=f} :=
          ⟨fun g => allowed (g.property ▸ (eventually_iff _ _).mp g.val.property)⟩
        simp [Finset.univ_eq_empty]

theorem attachment_weighted_mul {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (w : α → ℚ)
    (hW : (∑ a, w a) ≠ 0) :
    (∑ r : {g : Free p → α // EventuallyMoves p g}, ∏ x : Free p, w (r.val x)) * (∑ a, w a) =
      (∑ x : Root p, w x.val) * (∑ a, w a) ^ Fintype.card (Free p) := by
  let W := ∑ a, w a
  have nonzero : W ≠ 0 := hW
  have total : (∑ t, targetWeight p w t)=W := by
    let e : (Σ t : Option (Free p), {v : α // target p v=t}) ≃ α :=
      Equiv.sigmaFiberEquiv (target p)
    calc
      _ = ∑ u : Σ t : Option (Free p), {v : α // target p v=t}, w u.2.val := by
        simp only [targetWeight,Fintype.sum_sigma]
      _ = W := Fintype.sum_equiv e (fun u => w u.2.val) w (fun _ => rfl)
  have inside : targetWeight p w none = ∑ x : Root p, w x.val := by
    unfold targetWeight
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => target_none_iff)) _ _ (fun _ => rfl)
  have freeWeight : (∑ x : Free p, targetWeight p w (some x))=W-targetWeight p w none := by
    rw [Fintype.sum_option] at total
    linarith
  have form := weightedForest (targetWeight p w) (by rwa [total])
  rw [total,freeWeight] at form
  change _*W=_*W ^ _
  rw [attachment_weighted_sum,form,← inside]
  field_simp [nonzero] <;> ring

private theorem weighted_glue {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (w : α → ℚ)
    (rest : Free p → α) :
    (∏ x, w (glue p rest x)) = (∏ x : Free p, w (rest x)) * ∏ x : Root p, w x.val := by
  let e : Equiv.Perm (Root p) := p.subtypePerm (fun _ => p.injective.ne_iff)
  have cycleWeight : (∏ x : Root p, w (p x.val)) = ∏ x : Root p, w x.val :=
    Fintype.prod_equiv e _ _ (fun _ => rfl)
  calc
    _ = (∏ x : Free p, w (glue p rest x.val)) * ∏ x : Root p, w (glue p rest x.val) :=
      (Fintype.prod_subtype_mul_prod_subtype (fun x => p x=x) (fun x => w (glue p rest x))).symm
    _ = (∏ x : Free p, w (rest x)) * ∏ x : Root p, w (p x.val) := by
      congr 1
      · exact Finset.prod_congr rfl (fun x _ => by rw [glue,dif_pos x.property])
      · exact Finset.prod_congr rfl (fun x _ => by rw [glue,dif_neg x.property])
    _ = _ := by rw [cycleWeight]

theorem cycle_fibre_weighted_mul {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (hp : p.IsCycle)
    (w : α → ℚ) (hW : (∑ a, w a) ≠ 0) :
    (∑ f : {f : α → α // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f=p},
      ∏ x, w (f.val x)) * (∑ a, w a) =
      (∏ x : Root p, w x.val) * (∑ x : Root p, w x.val) * (∑ a, w a) ^ Fintype.card (Free p) := by
  have sumRest :
      (∑ f : {f : α → α // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f=p},
        ∏ x, w (f.val x)) =
      (∑ r : {g : Free p → α // EventuallyMoves p g}, ∏ x : Free p, w (r.val x)) *
        ∏ x : Root p, w x.val := by
    calc
      _ = ∑ r : {g : Free p → α // EventuallyMoves p g}, ∏ x, w (glue p r.val x) :=
        (Fintype.sum_equiv (cycleFibreEquiv p hp).symm _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun r _ => weighted_glue p w r.val)
  rw [sumRest, mul_right_comm, attachment_weighted_mul p w hW]
  ring

theorem attachment_card_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hN : Fintype.card α ≠ 0) :
    Nat.card {r : Free p → α // EventuallyMoves p r} * Fintype.card α =
      p.support.card * Fintype.card α ^ (Fintype.card α - p.support.card) := by
  let N := Fintype.card α
  let k := p.support.card
  have hk : k ≤ N := Finset.card_le_univ p.support
  have hroot : Nat.card (Root p) = k :=
    Nat.subtype_card p.support (by simp [Equiv.Perm.mem_support])
  have hfreeNat : Nat.card (Free p) = N - k := by
    refine (Nat.subtype_card p.supportᶜ (by simp [Equiv.Perm.mem_support])).trans ?_
    exact Finset.card_compl p.support
  have hfree : Fintype.card (Free p) = N - k := by simpa using hfreeNat
  let w : Option (Free p) → ℚ := fun u => weight p u
  have htotal : ∑ u, w u = (N : ℚ) := by
    rw [Fintype.sum_option]
    change (Nat.card (Root p) : ℚ) + (∑ _ : Free p, (1 : ℚ)) = (N : ℚ)
    simp only [hroot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hfree]
    exact_mod_cast Nat.add_sub_of_le hk
  have hsome : ∑ i : Free p, w (some i) = (N - k : ℕ) := by simp [w, weight, hfree]
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hf := weightedForest w (by rwa [htotal])
  rw [htotal, hsome, hfree] at hf
  have hcast : (Nat.card {r : Free p → α // EventuallyMoves p r} : ℚ) =
      (N : ℚ) ^ (N - k) * (1 - (↑(N - k) : ℚ) / (N : ℚ)) := by
    rw [attachment_card_eq_weighted]
    simpa [w] using hf
  apply_mod_cast show (Nat.card {r : Free p → α // EventuallyMoves p r} : ℚ) * (N : ℚ) =
      (k : ℚ) * (N : ℚ) ^ (N - k) by
    rw [hcast, Nat.cast_sub hk]
    field_simp
    ring

end CoreForests

-- WeightedMaps
namespace WeightedMaps

open AttachmentCertificate CoreDecomp CoreForests
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Cycle (α : Type*) := {p : Equiv.Perm α // p.IsCycle}

noncomputable def coreMass (w : α → ℚ) : ℚ :=
  ∑ f : Core α, ∏ x, w (f.val x)

private noncomputable def coreCycle (f : Core α) : Cycle α :=
  ⟨cyclePart f.val,isCycle_cyclePart f.property.1 f.property.2⟩

private def unwrapFibre (p : Cycle α) :
    {f : Core α // coreCycle f=p} ≃
      {f : α → α // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f=p.val} where
  toFun f := ⟨f.val.val,f.val.property,congrArg Subtype.val f.property⟩
  invFun f := ⟨⟨f.val,f.property.1⟩,Subtype.ext f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1500000 in
theorem coreMass_by_cycle (w : α → ℚ) (hW : (∑ a, w a) ≠ 0) :
    coreMass w*(∑ a,w a)=
      ∑ p : Cycle α, (∏ x ∈ p.val.support,w x)*(∑ x ∈ p.val.support,w x)*
        (∑ a,w a)^(Fintype.card α-p.val.support.card) := by
  let project : Core α → Cycle α := coreCycle
  have grouping : coreMass w = ∑ p : Cycle α,
      ∑ f : {g : Core α // project g=p}, ∏ x, w (f.val.val x) := by
    unfold coreMass
    calc
      _ = ∑ u : Σ p : Cycle α, {f : Core α // project f=p}, ∏ x, w (u.2.val.val x) :=
        (Fintype.sum_equiv (Equiv.sigmaFiberEquiv project) _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_sigma]
  rw [grouping,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  have castFibre :
      (∑ f : {g : Core α // project g=p}, ∏ x, w (f.val.val x)) =
        (∑ f : {f : α → α // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f=p.val},
          ∏ x, w (f.val x)) := Fintype.sum_equiv (unwrapFibre p) _ _ (fun _ => rfl)
  have prodMoved : (∏ x : {x : α // p.val x ≠ x}, w x.val) = ∏ x ∈ p.val.support,w x :=
    (Finset.prod_subtype p.val.support (fun _ => Equiv.Perm.mem_support) w).symm
  have sumMoved : (∑ x : {x : α // p.val x ≠ x}, w x.val) = ∑ x ∈ p.val.support,w x :=
    (Finset.sum_subtype p.val.support (fun _ => Equiv.Perm.mem_support) w).symm
  have freeSize : Fintype.card {x : α // p.val x=x} = Fintype.card α-p.val.support.card := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.subtype_card p.val.supportᶜ (by simp [Equiv.Perm.mem_support])).trans
      (Finset.card_compl p.val.support)
  simpa only [castFibre,prodMoved,sumMoved,freeSize] using
    (cycle_fibre_weighted_mul p.val p.property w hW)

end WeightedMaps

-- WeightedSupports
namespace WeightedMaps

open CycleSupports
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev CycleFibre (s : Finset α) := {p : Cycle α // p.val.support=s}

private def asSupport (s : Finset α) :
    CycleFibre s ≃ {p : Equiv.Perm α // p.IsCycle ∧ p.support=s} where
  toFun p := ⟨p.val.val,p.val.property,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def contribution (w : α → ℚ) (s : Finset α) : ℚ :=
  (∏ x ∈ s,w x)*(∑ x ∈ s,w x)*(∑ a,w a)^(Fintype.card α-s.card)

private theorem sum_on_support (w : α → ℚ) (s : Finset α) :
    (∑ p : CycleFibre s, contribution w p.val.val.support)=
      if 2 ≤ s.card then ((s.card-1).factorial : ℚ)*contribution w s else 0 := by
  have same (p : CycleFibre s) : contribution w p.val.val.support=contribution w s := by
    rw [p.property]
  simp only [same]
  split_ifs with h
  · have count : Fintype.card (CycleFibre s)=(s.card-1).factorial := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.card_congr (asSupport s)).trans (cycles_on_support_card s h)
    rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
  · have : IsEmpty (CycleFibre s) := ⟨fun p => h (p.property ▸ p.val.property.two_le_card_support)⟩
    simp [Finset.univ_eq_empty]

set_option maxHeartbeats 1200000 in
theorem coreMass_by_support (w : α → ℚ) (hW : (∑ a, w a) ≠ 0) :
    coreMass w*(∑ a,w a)=
      ∑ s : Finset α, if 2 ≤ s.card then ((s.card-1).factorial : ℚ)*
        ((∏ x ∈ s,w x)*(∑ x ∈ s,w x)*(∑ a,w a)^(Fintype.card α-s.card)) else 0 := by
  rw [coreMass_by_cycle w hW]
  change (∑ p : Cycle α, contribution w p.val.support)=_
  let project (p : Cycle α) : Finset α := p.val.support
  calc
    _ = ∑ u : Σ s : Finset α, {p : Cycle α // project p=s}, contribution w u.2.val.val.support :=
      (Fintype.sum_equiv (Equiv.sigmaFiberEquiv project) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun s _ => sum_on_support w s)

end WeightedMaps

-- ClosedWeights
namespace ClosedWeights

open ComponentWeights WeightedMaps
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev e (w : α → ℚ) (k : ℕ) : ℚ := elementary (Finset.univ : Finset α) w k

theorem weight_sum_by_size (w : α → ℚ) (k : ℕ) :
    (∑ s ∈ (Finset.univ : Finset α).powersetCard k,
      (∏ x ∈ s,w x)*(∑ x ∈ s,w x))=(∑ a,w a)*e w k-(k+1 : ℚ)*e w (k+1) := by
  have term (s : Finset α) :
      (∏ x ∈ s,w x)*(∑ x ∈ s,w x) =
        ((∑ a,w a)*(∏ x ∈ s,w x) -
          ∑ y ∈ (Finset.univ : Finset α) \ s, w y*(∏ x ∈ s,w x)) := by
    have total : (∑ y ∈ (Finset.univ : Finset α) \ s,w y)+(∑ x ∈ s,w x)=∑ a,w a :=
      Finset.sum_sdiff (Finset.subset_univ s)
    rw [← Finset.sum_mul,← total]
    ring
  rw [Finset.sum_congr rfl (fun s _ => term s),Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_marked_complement]
  rfl

def cycleMass (w : α → ℚ) (k : ℕ) : ℚ :=
  ((k-1).factorial : ℚ)*(∑ a,w a)^(Fintype.card α-k)*
    ((∑ a,w a)*e w k-(k+1 : ℚ)*e w (k+1))

set_option maxHeartbeats 1500000 in
theorem core_by_size (w : α → ℚ) (hW : (∑ a,w a) ≠ 0) :
    coreMass w*(∑ a,w a)=
      ∑ k ∈ Finset.range (Fintype.card α+1), if 2 ≤ k then cycleMass w k else 0 := by
  rw [coreMass_by_support w hW]
  let t := Fintype.card α
  let f (s : Finset α) : ℚ := if 2 ≤ s.card then ((s.card-1).factorial : ℚ)*
    ((∏ x ∈ s,w x)*(∑ x ∈ s,w x)*(∑ a,w a)^(t-s.card)) else 0
  have mapsTo (s : Finset α) (_ : s∈Finset.univ) : s.card∈Finset.range (t+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  change (∑ s : Finset α,f s)=_
  rw [← Finset.sum_fiberwise_of_maps_to mapsTo f]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have fibre : (Finset.univ.filter (fun s : Finset α => s.card=k)) =
      (Finset.univ : Finset α).powersetCard k := by
    rw [Finset.powersetCard_eq_filter,Finset.powerset_univ]
  rw [fibre]
  by_cases hk : 2 ≤ k
  · rw [if_pos hk,cycleMass,← weight_sum_by_size,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have card := (Finset.mem_powersetCard.mp hs).2
    simp only [f,card,if_pos hk,t]
    ring
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro s hs
    simp only [f,(Finset.mem_powersetCard.mp hs).2,if_neg hk]

end ClosedWeights

-- FixedWeighted
namespace FixedWeighted

open AttachmentCertificate EndomapOrbit ForestDet Function
open scoped BigOperators Classical

variable {α : Type*} [DecidableEq α]

abbrev OffRoot (r : α) := {x : α // x ≠ r}

private def dropRoot (r : α) (f : α → α) : OffRoot r → Option (OffRoot r) :=
  fun i => (Equiv.optionSubtypeNe r).symm (f i.val)

private def putRoot (r : α) (g : OffRoot r → Option (OffRoot r)) : α → α :=
  fun v => Equiv.optionSubtypeNe r (step g ((Equiv.optionSubtypeNe r).symm v))

private theorem semiconj_drop (r : α) (f : α → α) (fixed : f r=r) :
    Semiconj (Equiv.optionSubtypeNe r) (step (dropRoot r f)) f := by
  intro a
  cases a with
  | none => exact fixed.symm
  | some i =>
    change (Equiv.optionSubtypeNe r) ((Equiv.optionSubtypeNe r).symm (f i.val))=f i.val
    exact (Equiv.optionSubtypeNe r).apply_symm_apply _

private theorem drop_connected_iff (r : α) (f : α → α) (fixed : f r=r) :
    (weakGraph f).Connected ↔ ∀ i, ReachesRoot (dropRoot r f) i := by
  have periodic : r∈periodicPts f := mk_mem_periodicPts (n := 1) (by decide) fixed
  rw [connected_iff_reaches_periodic periodic]
  let e := Equiv.optionSubtypeNe r
  have track := semiconj_drop r f fixed
  constructor
  · intro reached i
    obtain ⟨k,hk⟩ := reached i.val
    refine ⟨k,e.injective ?_⟩
    exact (track.iterate_right k (some i)).trans hk
  · intro reached a
    obtain ⟨v,rfl⟩ := e.surjective a
    cases v with
    | none => exact ⟨0,rfl⟩
    | some i =>
      obtain ⟨k,hk⟩ := reached i
      exact ⟨k,(track.iterate_right k (some i)).symm.trans (congrArg e hk)⟩

private theorem drop_put (r : α) (g : OffRoot r → Option (OffRoot r)) :
    dropRoot r (putRoot r g)=g := by
  funext i
  have repr : (Equiv.optionSubtypeNe r).symm i.val=some i :=
    (Equiv.optionSubtypeNe r).symm_apply_apply (some i)
  change (Equiv.optionSubtypeNe r).symm
    ((Equiv.optionSubtypeNe r) (step g ((Equiv.optionSubtypeNe r).symm i.val)))=g i
  rw [Equiv.symm_apply_apply,repr]
  rfl

private def fixedEquiv (r : α) :
    {f : α → α // f r=r ∧ (weakGraph f).Connected} ≃
      {g : OffRoot r → Option (OffRoot r) // ∀ i, ReachesRoot g i} where
  toFun f := ⟨dropRoot r f.val,(drop_connected_iff r f.val f.property.1).mp f.property.2⟩
  invFun g := by
    have fixed : putRoot r g.val r=r := by simp [putRoot,step]
    refine ⟨putRoot r g.val,fixed,(drop_connected_iff r _ fixed).mpr ?_⟩
    rw [drop_put]
    exact g.property
  left_inv f := by
    apply Subtype.ext
    funext v
    change putRoot r (dropRoot r f.val) v=f.val v
    rw [putRoot,semiconj_drop r f.val f.property.1]
    exact congrArg f.val ((Equiv.optionSubtypeNe r).apply_symm_apply v)
  right_inv g := Subtype.ext (drop_put r g.val)

omit [DecidableEq α] in
theorem unique_fixed (r : α) (f : α → α) (hc : (weakGraph f).Connected) (fixed : f r=r)
    (x : α) (other : f x=x) : x=r := by
  have : Nonempty α := ⟨r⟩
  obtain ⟨i,j,equal⟩ := connected_iff_meet.mp hc x r
  exact ((show IsFixedPt f x from other).iterate i).symm.trans
    (equal.trans ((show IsFixedPt f r from fixed).iterate j))

theorem fixed_attachment_mass [Fintype α] (r : α) (w : α → ℚ) (hW : (∑ a,w a) ≠ 0) :
    (∑ f : {f : α → α // f r=r ∧ (weakGraph f).Connected}, ∏ i : OffRoot r, w (f.val i.val)) *
        (∑ a,w a) = w r * (∑ a,w a)^Fintype.card (OffRoot r) := by
  let e := Equiv.optionSubtypeNe r
  let v (a : Option (OffRoot r)) := w (e a)
  let W := ∑ a,w a
  have nonzero : W ≠ 0 := hW
  have total : (∑ a,v a)=W := Fintype.sum_equiv e v w (fun _ => rfl)
  have moving : (∑ a : OffRoot r,v (some a))=W-w r := by
    rw [Fintype.sum_option] at total
    change w r + (∑ a : OffRoot r,v (some a))=W at total
    linarith
  have sumFibre :
      (∑ f : {f : α → α // f r=r ∧ (weakGraph f).Connected}, ∏ i : OffRoot r, w (f.val i.val)) =
        ∑ g : {g : OffRoot r → Option (OffRoot r) // ∀ i, ReachesRoot g i}, ∏ i, v (g.val i) := by
    apply Fintype.sum_equiv (fixedEquiv r)
    intro f
    exact Finset.prod_congr rfl (fun i _ => by
      change w (f.val i.val)=w (e (e.symm (f.val i.val)))
      rw [e.apply_symm_apply])
  have sumIf :
      (∑ g : {g : OffRoot r → Option (OffRoot r) // ∀ i, ReachesRoot g i}, ∏ i, v (g.val i)) =
        ∑ g : OffRoot r → Option (OffRoot r), if ∀ i, ReachesRoot g i then ∏ i, v (g i) else 0 := by
    rw [← Finset.sum_filter]
    let good := (Finset.univ : Finset (OffRoot r → Option (OffRoot r))).filter
      (fun g => ∀ i, ReachesRoot g i)
    exact (Finset.sum_subtype good
      (fun _ => by simp only [good,Finset.mem_filter,Finset.mem_univ,true_and])
      (fun g => ∏ i, v (g i))).symm
  have form := weightedForest v (by rwa [total])
  rw [total,moving] at form
  change _*W=w r*W^_
  rw [sumFibre,sumIf,form]
  field_simp [nonzero] <;> ring

end FixedWeighted

-- ConnectedWeights
namespace ConnectedWeights

open AttachmentCertificate WeightedMaps FixedWeighted
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev ConnectedMap (α : Type*) := {f : α → α // (weakGraph f).Connected}
private abbrev FixedMap (r : α) := {f : α → α // f r=r ∧ (weakGraph f).Connected}

def rowWeight (w : α → ℚ) (f : α → α) (x : α) : ℚ :=
  w (f x) - if f x=x then 1 else 0

noncomputable def adjustedMass (w : α → ℚ) : ℚ :=
  ∑ f : ConnectedMap α, ∏ x, rowWeight w f.val x

private noncomputable def fixedIndex (f : α → α) : Option α :=
  if h : ∃ r, f r=r then some (Classical.choose h) else none

private theorem fixedIndex_none (f : α → α) : fixedIndex f=none ↔ ∀ x, f x ≠ x := by
  unfold fixedIndex
  split_ifs with existsFixed
  · constructor
    · intro impossible
      exact impossible.elim
    · intro noFixed
      exact (noFixed _ (Classical.choose_spec existsFixed)).elim
  · exact ⟨fun _ x hx => existsFixed ⟨x,hx⟩,fun _ => rfl⟩

private theorem fixedIndex_some (f : α → α) (hc : (weakGraph f).Connected) (r : α) :
    fixedIndex f=some r ↔ f r=r := by
  unfold fixedIndex
  split_ifs with existsFixed
  · constructor
    · intro h
      rw [← Option.some.inj h]
      exact Classical.choose_spec existsFixed
    · intro hr
      exact congrArg some (unique_fixed r f hc hr _ (Classical.choose_spec existsFixed))
  · constructor
    · intro impossible
      exact impossible.elim
    · intro hr
      exact (existsFixed ⟨r,hr⟩).elim

private def asCore : {f : ConnectedMap α // fixedIndex f.val=none} ≃ Core α where
  toFun f := ⟨f.val.val,(fixedIndex_none f.val.val).mp f.property,f.val.property⟩
  invFun f := ⟨⟨f.val,f.property.2⟩,(fixedIndex_none f.val).mpr f.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def asFixed (r : α) : {f : ConnectedMap α // fixedIndex f.val=some r} ≃ FixedMap r where
  toFun f := ⟨f.val.val,(fixedIndex_some f.val.val f.val.property r).mp f.property,f.val.property⟩
  invFun f := ⟨⟨f.val,f.property.2⟩,(fixedIndex_some f.val f.property.2 r).mpr f.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fixed_row_product (w : α → ℚ) (r : α) (f : FixedMap r) :
    (∏ x, rowWeight w f.val x)=(w r-1)*(∏ x : OffRoot r,w (f.val x.val)) := by
  have moving : (∏ x : OffRoot r, rowWeight w f.val x.val)=∏ x : OffRoot r, w (f.val x.val) := by
    apply Finset.prod_congr rfl
    intro x _
    have off : f.val x.val ≠ x.val := fun h =>
      x.property (unique_fixed r f.val f.property.2 f.property.1 x.val h)
    simp [rowWeight,off]
  calc
    _ = rowWeight w f.val r*(∏ x : OffRoot r, rowWeight w f.val x.val) :=
      Fintype.prod_eq_mul_prod_subtype_ne (rowWeight w f.val) r
    _ = _ := by rw [moving]; simp [rowWeight,f.property.1]

set_option maxHeartbeats 1500000 in
theorem adjustedMass_mul (w : α → ℚ) (hW : (∑ a,w a) ≠ 0) :
    adjustedMass w*(∑ a,w a)=coreMass w*(∑ a,w a)+
      ∑ r, (w r-1)*(w r*(∑ a,w a)^Fintype.card (OffRoot r)) := by
  let W := ∑ a,w a
  let project (f : ConnectedMap α) := fixedIndex f.val
  let rootMass (r : α) := ∑ f : FixedMap r, ∏ x : OffRoot r, w (f.val x.val)
  have split : adjustedMass w = ∑ t : Option α,
      ∑ f : {g : ConnectedMap α // project g=t}, ∏ x, rowWeight w f.val.val x := by
    unfold adjustedMass
    calc
      _ = ∑ u : Σ t : Option α, {g : ConnectedMap α // project g=t},
            ∏ x, rowWeight w u.2.val.val x :=
        (Fintype.sum_equiv (Equiv.sigmaFiberEquiv project) _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_sigma]
  have noneTerm : (∑ f : {g : ConnectedMap α // project g=none},
      ∏ x, rowWeight w f.val.val x)=coreMass w := by
    unfold coreMass
    apply Fintype.sum_equiv asCore
    intro f
    exact Finset.prod_congr rfl (fun x _ => by
      change rowWeight w f.val.val x=w (f.val.val x)
      simp [rowWeight,(fixedIndex_none f.val.val).mp f.property x])
  have someTerm (r : α) : (∑ f : {g : ConnectedMap α // project g=some r},
      ∏ x, rowWeight w f.val.val x)=(w r-1)*rootMass r := by
    calc
      _ = ∑ f : FixedMap r, ∏ x, rowWeight w f.val x :=
        Fintype.sum_equiv (asFixed r) _ _ (fun _ => rfl)
      _ = _ := by
        unfold rootMass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun f _ => fixed_row_product w r f)
  change adjustedMass w*W=coreMass w*W+_
  rw [split,Fintype.sum_option,noneTerm]
  simp only [someTerm,add_mul,Finset.sum_mul,mul_assoc]
  have rooted (r : α) : rootMass r*W=w r*W^Fintype.card (OffRoot r) :=
    fixed_attachment_mass r w hW
  simp only [rooted,W]

end ConnectedWeights

-- AdjustedFormula
namespace AdjustedFormula

open ClosedWeights ComponentWeights ConnectedWeights
open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem add_first_cycle (C : ℕ → ℚ) (t : ℕ) (positive : 0 < t) :
    (∑ k ∈ Finset.range (t+1), if 2 ≤ k then C k else 0)+C 1 =
      ∑ j ∈ Finset.range t, C (j+1) := by
  cases t with
  | zero => omega
  | succ t =>
    have enough (j : ℕ) : 2 ≤ j+1+1 := by omega
    change (∑ k ∈ Finset.range (t+1+1), if 2 ≤ k then C k else 0)+C 1 =
      ∑ j ∈ Finset.range (t+1), C (j+1)
    simp only [Finset.sum_range_succ',if_neg (by decide : ¬ 2 ≤ 0),
      if_neg (by decide : ¬ 2 ≤ 0+1),if_pos (enough _),add_zero]

set_option maxHeartbeats 2400000 in
theorem adjusted_closed (w : α → ℚ) (hW : (∑ a, w a) ≠ 0) :
    adjustedMass w = ((∑ a,w a)-1)*(∑ a,w a)^(Fintype.card α-1) -
      ∑ j ∈ Finset.range (Fintype.card α), (j.factorial : ℚ)*
        (∑ a,w a)^(Fintype.card α-(j+2))*elementary (Finset.univ : Finset α) w (j+2) := by
  let W : ℚ := ∑ a,w a
  let t := Fintype.card α
  let E (k : ℕ) := elementary (Finset.univ : Finset α) w k
  have nonzero : W ≠ 0 := hW
  have positive : 0 < t := by
    by_contra! empty
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
    exact hW (by simp [Finset.univ_eq_empty])
  have firstWeight : E 1=W := elementary_one _ w
  have beyond : E (t+1)=0 := elementary_above _ w _ (by simp [t])
  have rootSize (r : α) : Fintype.card (FixedWeighted.OffRoot r)=t-1 := by
    have he := Fintype.card_congr (Equiv.optionSubtypeNe r)
    rw [Fintype.card_option] at he
    change Fintype.card (FixedWeighted.OffRoot r)+1=t at he
    omega
  have firstCycle : cycleMass w 1=(∑ r, w r*w r)*W^(t-1) := by
    rw [cycleMass,← weight_sum_by_size w 1]
    simp only [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,one_mul,
      Finset.powersetCard_one,Finset.sum_map,Function.Embedding.coeFn_mk,
      Finset.prod_singleton,Finset.sum_singleton]
    ring
  have power : W^t=W*W^(t-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have fixedSum : (∑ r, (w r-1)*(w r*W^Fintype.card (FixedWeighted.OffRoot r)))=
      cycleMass w 1-W^t := by
    simp only [rootSize]
    have row (r : α) : (w r-1)*(w r*W^(t-1))=(w r*w r)*W^(t-1)-w r*W^(t-1) := by ring
    rw [Finset.sum_congr rfl (fun r _ => row r),Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.sum_mul,← firstCycle,power]
  have productCount : adjustedMass w*W=(∑ j ∈ Finset.range t, cycleMass w (j+1))-W^t := by
    rw [adjustedMass_mul w hW,core_by_size w hW]
    change (∑ k ∈ Finset.range (t+1), if 2 ≤ k then cycleMass w k else 0)+
      (∑ r, (w r-1)*(w r*W^Fintype.card (FixedWeighted.OffRoot r))) = _
    rw [fixedSum,← add_first_cycle (cycleMass w) t positive]
    ring
  let R (j : ℕ) : ℚ := (j.factorial : ℚ)*W^(t-(j+1))*E (j+1)-
    (j.factorial : ℚ)*(j+2)*W^(t-(j+2))*E (j+2)
  have term (j : ℕ) (hj : j < t) : cycleMass w (j+1)=W*R j := by
    change ((j+1-1).factorial : ℚ)*W^(t-(j+1))*
      (W*E (j+1)-((j+1 : ℕ)+1 : ℚ)*E (j+2)) = W*R j
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,R]
    by_cases last : j+1=t
    · have zero : E (j+2)=0 := by rw [show j+2=t+1 by omega,beyond]
      simp only [zero,mul_zero,sub_zero]
      ring
    · have exp : t-(j+1)=t-(j+2)+1 := by omega
      simp only [exp,pow_succ]
      ring
  have cycles : (∑ j ∈ Finset.range t, cycleMass w (j+1))=W*(∑ j ∈ Finset.range t,R j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => term j (Finset.mem_range.mp hj))
  have telescope : (∑ j ∈ Finset.range t,R j)-W^(t-1)=
      (W-1)*W^(t-1)-∑ j ∈ Finset.range t, (j.factorial : ℚ)*W^(t-(j+2))*E (j+2) :=
    cycle_count_formula t W E firstWeight beyond
  change adjustedMass w=(W-1)*W^(t-1)-∑ j ∈ Finset.range t, (j.factorial : ℚ)*W^(t-(j+2))*E (j+2)
  apply mul_right_cancel₀ nonzero
  rw [productCount,cycles,power,← mul_sub,telescope]
  ring

end AdjustedFormula

-- Reduction
namespace A359628Reduction

open OMA.S_oeis_a359628
open AttachmentCertificate

def fromForbidden {n : ℕ} (h : Fin n → Fin n) (v : Fin n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).erase v).erase (h v)

private theorem fromForbidden_valid {n : ℕ} {h : Fin n → Fin n} (hh : ∀ x, h x ≠ x) :
    ∀ v, v ∉ fromForbidden h v ∧ (fromForbidden h v).card = n - 2 := by
  intro v
  constructor
  · simp [fromForbidden]
  · unfold fromForbidden
    rw [Finset.card_erase_of_mem (by simpa using hh v), Finset.card_erase_of_mem (by simp)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega

private theorem exists_forbidden {n : ℕ} (hn : 2 < n) (out : Fin n → Finset (Fin n))
    (hout : ∀ v, v ∉ out v ∧ (out v).card = n - 2) :
    ∃ h : Fin n → Fin n, (∀ v, h v ≠ v) ∧ fromForbidden h = out := by
  classical
  have hlocal : ∀ v, ∃ w : Fin n, w ≠ v ∧ ((Finset.univ.erase v).erase w) = out v := by
    intro v
    let s : Finset (Fin n) := (out v)ᶜ
    have hv : v ∈ s := by simpa [s] using (hout v).1
    have hc : (s.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv]
      change ((out v)ᶜ).card - 1 = 1
      rw [Finset.card_compl, (hout v).2, Fintype.card_fin]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hwmem : w ∈ s.erase v := by rw [hw]; simp
    have hwne := (Finset.mem_erase.mp hwmem).1
    refine ⟨w, hwne, ?_⟩
    ext x
    have hx : (x ≠ v ∧ x ∉ out v) ↔ x = w := by
      simpa [s] using (show x ∈ s.erase v ↔ x ∈ ({w} : Finset (Fin n)) by rw [hw])
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hnot_v : v ∉ out v := (hout v).1
    have hnot_w : w ∉ out v := by simpa [s] using (Finset.mem_erase.mp hwmem).2
    grind
  choose h hne heq using hlocal
  exact ⟨h, hne, funext heq⟩

theorem T_eq_sup_forbidden {n : ℕ} (hn : 2 < n) :
    T n (n - 2) = (Finset.univ.filter (fun h : Fin n → Fin n => ∀ x, h x ≠ x)).sup
      (fun h => countConn (fromForbidden h)) := by
  classical
  unfold T
  apply le_antisymm
  · apply Finset.sup_le
    intro out hout
    obtain ⟨h, hh, rfl⟩ := exists_forbidden hn out (Finset.mem_filter.mp hout).2
    exact Finset.le_sup (f := fun h => countConn (fromForbidden h))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)
  · apply Finset.sup_le
    intro h hh
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fromForbidden_valid (Finset.mem_filter.mp hh).2⟩)

private def optionOut {m : ℕ} (banned : Fin m) (v : Option (Fin m)) :
    Finset (Option (Fin m)) :=
  (Finset.univ.erase none).erase (some (v.getD banned))

private theorem option_mem_iff {m : ℕ} (banned : Fin m)
    (f : Option (Fin m) → Option (Fin m)) :
    (∀ v, f v ∈ optionOut banned v) ↔
    (∃ x, f none = some x ∧ x ≠ banned) ∧
      (∀ x, ∃ y, f (some x) = some y ∧ y ≠ x) := by
  constructor
  · intro h
    constructor
    · cases e : f none with
      | none => simpa [optionOut, e] using h none
      | some x => exact ⟨x, rfl, by simpa [optionOut, e] using h none⟩
    · intro x
      cases e : f (some x) with
      | none => simpa [optionOut, e] using h (some x)
      | some y => exact ⟨y, rfl, by simpa [optionOut, e] using h (some x)⟩
  · rintro ⟨⟨x, hx, hxne⟩, hf⟩ v
    cases v with
    | none => simp [optionOut, hx, hxne]
    | some v =>
      obtain ⟨y, hy, hyne⟩ := hf v
      simp [optionOut, hy, hyne]

private def starOut {m : ℕ} (banned : Fin m) (v : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  (optionOut banned (finSuccEquiv m v)).map (finSuccEquiv m).symm.toEmbedding

private theorem mem_starOut_iff {m : ℕ} {banned : Fin m} {v w : Fin (m + 1)} :
    w ∈ starOut banned v ↔ finSuccEquiv m w ∈ optionOut banned (finSuccEquiv m v) := by
  simp [starOut]

private theorem starOut_valid {m : ℕ} (banned : Fin m) :
    ∀ v, v ∉ starOut banned v ∧ (starOut banned v).card = m - 1 := by
  intro v
  constructor
  · rw [mem_starOut_iff]
    cases finSuccEquiv m v <;> simp [optionOut]
  · rw [starOut, Finset.card_map, optionOut, Finset.card_erase_of_mem (by simp),
      Finset.card_erase_of_mem (by simp)]
    simp

private def graphIso {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) :
    funGraph f ≃g weakGraph (Equiv.arrowCongr (finSuccEquiv m) (finSuccEquiv m) f) where
  toEquiv := finSuccEquiv m
  map_rel_iff' := by
    intro x y
    simp [funGraph, weakGraph, SimpleGraph.fromRel, Equiv.arrowCongr]

private theorem count_star {m : ℕ} (banned : Fin m) :
    countConn (starOut banned) = Nat.card (Core (Fin m)) * (m - 1) := by
  classical
  have hcard : Nat.card {f : Fin (m + 1) → Fin (m + 1) //
      (∀ v, f v ∈ starOut banned v) ∧ (funGraph f).Connected} = countConn (starOut banned) := by
    unfold countConn
    apply Nat.subtype_card
    simp
  let e := finSuccEquiv m
  let move := Equiv.arrowCongr e e
  have hmove (f : Fin (m + 1) → Fin (m + 1)) :
      (∀ v, f v ∈ starOut banned v) ↔ (∀ v, move f v ∈ optionOut banned v) := by
    constructor
    · intro h v
      simpa [e, move, Equiv.arrowCongr] using
        (mem_starOut_iff.mp (h (e.symm v)))
    · intro h v
      apply mem_starOut_iff.mpr
      simpa [e, move, Equiv.arrowCongr] using h (e v)
  have hequiv := move.subtypeEquiv (q := fun f =>
      (∃ x, f none = some x ∧ x ≠ banned) ∧
      (∀ x, ∃ y, f (some x) = some y ∧ y ≠ x) ∧ (weakGraph f).Connected)
    (p := fun f => (∀ v, f v ∈ starOut banned v) ∧ (funGraph f).Connected) (fun f => by
      have hc := (graphIso f).connected_iff
      change (funGraph f).Connected ↔ (weakGraph (move f)).Connected at hc
      rw [hmove f, option_mem_iff, hc, and_assoc])
  have htarget : Nat.card {x : Fin m // x ≠ banned} = m - 1 := by
    refine (Nat.subtype_card (Finset.univ.erase banned) (by simp)).trans ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ banned)]
  calc
    countConn (starOut banned) = Nat.card (WithLeaf banned) :=
      hcard.symm.trans (Nat.card_congr hequiv)
    _ = Nat.card (Core (Fin m)) * (m - 1) := by rw [card_attach, htarget]

def forbiddenStar {m : ℕ} (banned : Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases banned.succ (fun _ => 0)

theorem count_forbiddenStar {m : ℕ} (banned : Fin m) :
    countConn (fromForbidden (forbiddenStar banned)) = Nat.card (Core (Fin m))*(m-1) := by
  have same : fromForbidden (forbiddenStar banned) = starOut banned := by
    funext v
    ext w
    rw [mem_starOut_iff]
    induction v using Fin.cases with
    | zero => induction w using Fin.cases <;> simp [forbiddenStar,fromForbidden,optionOut]
    | succ v => induction w using Fin.cases <;> simp [forbiddenStar,fromForbidden,optionOut]
  rw [same,count_star]

theorem core_lower_bound {m : ℕ} (hm : 0 < m) :
    Nat.card (Core (Fin m)) * (m - 1) ≤ T (m + 1) (m - 1) := by
  classical
  let banned : Fin m := ⟨0, hm⟩
  rw [← count_star banned]
  unfold T
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, starOut_valid banned⟩)

end A359628Reduction

-- Inclusion
namespace A359628Inclusion

open AttachmentCertificate A359628Reduction OMA.S_oeis_a359628 EndomapOrbit Function
open scoped Classical BigOperators

noncomputable def forced {n : ℕ} (h : Fin n → Fin n) (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun f : Core (Fin n) => ∀ i ∈ s, f.val i = h i)).card

private theorem avoids_card {n : ℕ} (h : Fin n → Fin n) :
    (Finset.univ.filter (fun f : Core (Fin n) => ∀ i, f.val i ≠ h i)).card =
      countConn (fromForbidden h) := by
  have hl : Nat.card {f : Core (Fin n) // ∀ i, f.val i ≠ h i} =
      (Finset.univ.filter (fun f : Core (Fin n) => ∀ i, f.val i ≠ h i)).card :=
    Nat.subtype_card _ (by simp)
  have hr : Nat.card {f : Fin n → Fin n //
      (∀ i, f i ∈ fromForbidden h i) ∧ (funGraph f).Connected} =
      countConn (fromForbidden h) :=
    Nat.subtype_card _ (by simp)
  rw [← hl, ← hr]
  let e : {f : Core (Fin n) // ∀ i, f.val i ≠ h i} ≃
      {f : Fin n → Fin n // (∀ i, f i ∈ fromForbidden h i) ∧ (funGraph f).Connected} :=
    { toFun := fun f =>
        ⟨f.val.val, fun i => by simp [fromForbidden, f.property i, f.val.property.1 i],
          f.val.property.2⟩
      invFun := fun f => by
        have hf (i : Fin n) : f.val i ≠ h i ∧ f.val i ≠ i := by
          simpa [fromForbidden] using f.property.1 i
        exact ⟨⟨f.val, fun i => (hf i).2, f.property.2⟩, fun i => (hf i).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem countConn_inclusion {n : ℕ} (h : Fin n → Fin n) :
    (countConn (fromForbidden h) : ℤ) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ)^s.card * (forced h s : ℤ) := by
  let bad : Fin n → Finset (Core (Fin n)) := fun i =>
    Finset.univ.filter (fun f => f.val i = h i)
  have hgood :
      (Finset.univ : Finset (Fin n)).inf (fun i => (bad i)ᶜ) =
        Finset.univ.filter (fun f : Core (Fin n) => ∀ i, f.val i ≠ h i) := by
    rw [← Finset.compl_sup]
    ext f
    simp only [Finset.mem_compl, Finset.mem_sup, bad, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists]
  have hbad (s : Finset (Fin n)) : (s.inf bad).card = forced h s := by
    unfold forced
    apply congrArg Finset.card
    have hcompl : s.inf bad = (s.sup fun i => (bad i)ᶜ)ᶜ := by
      rw [Finset.compl_sup]
      simp
    rw [hcompl]
    ext f
    simp only [Finset.mem_compl, Finset.mem_sup, bad, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and, not_not]
  have hh := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin n)) bad
  rw [hgood, avoids_card] at hh
  simpa only [hbad] using hh

private theorem trapped_iterate {n : ℕ} {h f : Fin n → Fin n} {s : Finset (Fin n)}
    (hfill : ∀ i ∈ s, f i = h i) {x : Fin n} (hx : ∀ i : ℕ, h^[i] x ∈ s) (k : ℕ) :
    f^[k] x = h^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hfill _ (hx k)]

theorem forced_eq_zero_of_two_trapped {n : ℕ} (h : Fin n → Fin n) (s : Finset (Fin n))
    (x y : Fin n) (hx : ∀ i : ℕ, h^[i] x ∈ s) (hy : ∀ i : ℕ, h^[i] y ∈ s)
    (hsep : ¬Meet h x y) : forced h s = 0 := by
  unfold forced
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hfill
  obtain ⟨a, b, hab⟩ := reachable_iff_meet.mp (f.property.2 x y)
  rw [trapped_iterate hfill hx, trapped_iterate hfill hy] at hab
  exact hsep ⟨a, b, hab⟩

end A359628Inclusion

-- Contraction
namespace EndomapContraction

open AttachmentCertificate EndomapOrbit Function

private theorem preserves_reachability {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (map : α → β) (hedge : ∀ ⦃x y⦄, G.Adj x y → H.Reachable (map x) (map y))
    {x y : α} (h : G.Reachable x y) : H.Reachable (map x) (map y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ hstep ih => exact ih.trans (hedge hstep)

theorem connected_iff_contracted {α β : Type*} (f : α → α) (g : β → β)
    (root : α → β) (rep : β → α)
    (hrep : ∀ i, root (rep i) = i)
    (hreach : ∀ x, (weakGraph f).Reachable x (rep (root x)))
    (hfroot : ∀ x, root (f x) = root x ∨ root (f x) = g (root x))
    (hgroot : ∀ i, root (f (rep i)) = g i) :
    (weakGraph f).Connected ↔ (weakGraph g).Connected := by
  have hproject (x : α) : (weakGraph g).Reachable (root x) (root (f x)) := by
    rcases hfroot x with h | h
    · rw [h]
    · rw [h]
      exact reach_next g _
  have hprojectPair {x y : α} (h : (weakGraph f).Adj x y) :
      (weakGraph g).Reachable (root x) (root y) := by
    rcases h.2 with h | h
    · rw [← h]
      exact hproject x
    · rw [← h]
      exact (hproject y).symm
  have hlift (i : β) : (weakGraph f).Reachable (rep i) (rep (g i)) := by
    have h := (reach_next f (rep i)).trans (hreach (f (rep i)))
    rwa [hgroot i] at h
  have hliftPair {i j : β} (h : (weakGraph g).Adj i j) :
      (weakGraph f).Reachable (rep i) (rep j) := by
    rcases h.2 with h | h
    · rw [← h]
      exact hlift i
    · rw [← h]
      exact (hlift j).symm
  constructor
  · intro h
    let _ : Nonempty β := h.nonempty.map root
    refine ⟨fun i j => ?_⟩
    have hp := preserves_reachability (G := weakGraph f) (H := weakGraph g) root
      (fun _ _ edge => hprojectPair edge) (h (rep i) (rep j))
    simpa only [hrep] using hp
  · intro h
    let _ : Nonempty α := h.nonempty.map rep
    refine ⟨fun x y => ?_⟩
    have hl := preserves_reachability (G := weakGraph g) (H := weakGraph f) rep
      (fun _ _ edge => hliftPair edge) (h (root x) (root y))
    exact (hreach x).trans (hl.trans (hreach y).symm)

theorem connected_two_targets {α : Type*} (g : α → α) (a b : α)
    (himage : ∀ x, g x = a ∨ g x = b) :
    (weakGraph g).Connected ↔ a = b ∨ g a = b ∨ g b = a := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨hab, hgab, hgba⟩ := hh
    have ha : IsFixedPt g a := (himage a).resolve_right hgab
    have hb : IsFixedPt g b := (himage b).resolve_left hgba
    obtain ⟨i, j, hij⟩ := reachable_iff_meet.mp (h a b)
    exact hab ((ha.iterate i).symm.trans (hij.trans (hb.iterate j)))
  · intro h
    have hab : (weakGraph g).Reachable a b := by
      rcases h with he | he | he
      · rw [he]
      · rw [← he]
        exact reach_next g a
      · rw [← he]
        exact (reach_next g b).symm
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨a, fun x => ?_⟩
    have hx := (reach_next g x).symm
    rcases himage x with ha | hb
    · rwa [ha] at hx
    · rw [hb] at hx
      exact hab.trans hx

end EndomapContraction

-- PartialForest
namespace PartialForest

open AttachmentCertificate EndomapOrbit EndomapContraction Function
open scoped Classical

def StopsAt {α : Type*} (h : α → α) (s : Finset α) (v : α) (k : ℕ) : Prop :=
  (∀ i < k, h^[i] v ∈ s) ∧ h^[k] v ∉ s

def Forest {α : Type*} (h : α → α) (s : Finset α) : Prop :=
  ∀ v, ∃ k, StopsAt h s v k

theorem stop_unique {α : Type*} {h : α → α} {s : Finset α} {v : α} {i j : ℕ}
    (hi : StopsAt h s v i) (hj : StopsAt h s v j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hi.2 (hj.1 i hlt)
  · exact hj.2 (hi.1 j hlt)

noncomputable def root {α : Type*} {h : α → α} {s : Finset α}
    (forest : Forest h s) (v : α) : {x : α // x ∉ s} :=
  ⟨h^[(forest v).choose] v, (forest v).choose_spec.2⟩

private theorem root_eq_at {α : Type*} {h : α → α} {s : Finset α}
    (forest : Forest h s) {v : α} {k : ℕ} (stop : StopsAt h s v k) :
    (root forest v).val = h^[k] v := by
  change h^[(forest v).choose] v = h^[k] v
  exact congrArg (fun i : ℕ => h^[i] v) (stop_unique (forest v).choose_spec stop)

theorem stops_zero {α : Type*} {h : α → α} {s : Finset α} {v : α}
    (hv : v ∉ s) : StopsAt h s v 0 := by
  exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, hv⟩

private theorem root_free {α : Type*} {h : α → α} {s : Finset α}
    (forest : Forest h s) (v : {x : α // x ∉ s}) : root forest v.val = v := by
  exact Subtype.ext (root_eq_at forest (stops_zero v.property))

private theorem root_frozen {α : Type*} {h : α → α} {s : Finset α}
    (forest : Forest h s) {v : α} (hv : v ∈ s) : root forest (h v) = root forest v := by
  obtain ⟨k, hk⟩ := forest v
  cases k with
  | zero => exact (hk.2 hv).elim
  | succ k =>
    have hnext : StopsAt h s (h v) k := by
      constructor
      · intro i hi
        rw [← iterate_succ_apply]
        exact hk.1 _ (by omega)
      · rw [← iterate_succ_apply]
        exact hk.2
    apply Subtype.ext
    rw [root_eq_at forest hnext, root_eq_at forest hk, iterate_succ_apply]

noncomputable def contracted {α : Type*} {h : α → α} {s : Finset α}
    (forest : Forest h s) (f : α → α) (v : {x : α // x ∉ s}) : {x : α // x ∉ s} :=
  root forest (f v.val)

theorem iterate_completion {α : Type*} {h f : α → α} {s : Finset α}
    (hfill : ∀ v ∈ s, f v = h v) {v : α} {k : ℕ}
    (hk : ∀ i < k, h^[i] v ∈ s) : f^[k] v = h^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (fun i hi => hk i (by omega))]
    exact hfill _ (hk k (by omega))

theorem connected_completion_iff {α : Type*} {h f : α → α} {s : Finset α}
    (forest : Forest h s) (hfill : ∀ v ∈ s, f v = h v) :
    (weakGraph f).Connected ↔ (weakGraph (contracted forest f)).Connected := by
  refine connected_iff_contracted f (contracted forest f) (root forest) Subtype.val
    (root_free forest) ?_ ?_ (fun _ => rfl)
  · intro v
    obtain ⟨k, hk⟩ := forest v
    rw [root_eq_at forest hk, ← iterate_completion hfill hk.1]
    exact reach_iterate f v k
  · intro v
    by_cases hv : v ∈ s
    · left
      rw [hfill v hv]
      exact root_frozen forest hv
    · right
      rw [root_free forest ⟨v, hv⟩]
      rfl

end PartialForest

-- RootedContraction
namespace RootedContraction

open AttachmentCertificate EndomapOrbit EndomapContraction ForestDet Function

theorem connected_step_iff {α : Type*} (f : α → Option α) :
    (weakGraph (step f)).Connected ↔ ∀ i, ReachesRoot f i := by
  have hn : (none : Option α) ∈ periodicPts (step f) :=
    mk_mem_periodicPts (n := 1) (by decide) rfl
  rw [connected_iff_reaches_periodic hn]
  constructor
  · intro h i
    exact h (some i)
  · intro h i
    cases i with
    | none => exact ⟨0, rfl⟩
    | some i => exact h i

private theorem all_reach_two_targets {α : Type*} (f : α → Option α) (b : α)
    (h : ∀ i, f i = none ∨ f i = some b) :
    (∀ i, ReachesRoot f i) ↔ f b = none := by
  constructor
  · intro hr
    rcases h b with hb | hb
    · exact hb
    · obtain ⟨k, hk⟩ := hr b
      have hfixed : IsFixedPt (step f) (some b) := hb
      exact (Option.some_ne_none _ ((hfixed.iterate k).symm.trans hk)).elim
  · intro hb i
    rcases h i with hi | hi
    · exact ⟨1, hi⟩
    · refine ⟨2, ?_⟩
      rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply]
      change step f (f i) = none
      rw [hi]
      exact hb

private theorem has_no_root_if_all_some {α : Type*} (f : α → Option α)
    (hall : ∀ i, ∃ j, f i = some j) (i : α) : ¬ReachesRoot f i := by
  have hnever (k : ℕ) : ∃ j, (step f)^[k] (some i) = some j := by
    induction k with
    | zero => exact ⟨i, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨u, hu⟩ := hall j
      refine ⟨u, ?_⟩
      rw [iterate_succ_apply', hj]
      exact hu
  rintro ⟨k, hk⟩
  obtain ⟨j, hj⟩ := hnever k
  exact Option.some_ne_none j (hj.symm.trans hk)

theorem connected_step_two_targets {α : Type*} (f : α → Option α) (a b : Option α)
    (h : ∀ i, f i = a ∨ f i = b) :
    (weakGraph (step f)).Connected ↔
      match a, b with
      | none, none => True
      | none, some j => f j = none
      | some i, none => f i = none
      | some _, some _ => False := by
  rw [connected_step_iff]
  cases a with
  | none =>
    cases b with
    | none =>
      refine ⟨fun _ => trivial, fun _ i => ⟨1, ?_⟩⟩
      exact (h i).elim id id
    | some j => exact all_reach_two_targets f j h
  | some i =>
    cases b with
    | none => exact all_reach_two_targets f i (fun j => (h j).symm)
    | some j =>
      refine iff_false_intro fun hr => ?_
      apply has_no_root_if_all_some f (fun x => (h x).elim (fun hx => ⟨i, hx⟩)
        (fun hx => ⟨j, hx⟩)) i
      exact hr i

end RootedContraction

-- PartialTrap
namespace PartialTrap

open AttachmentCertificate EndomapOrbit EndomapContraction ForestDet
open PartialForest RootedContraction Function
open scoped Classical

def Trapped {α : Type*} (h : α → α) (s : Finset α) (v : α) : Prop :=
  ∀ k : ℕ, h^[k] v ∈ s

theorem stops_of_not_trapped {α : Type*} {h : α → α} {s : Finset α} {v : α}
    (hv : ¬Trapped h s v) : ∃ k, StopsAt h s v k := by
  have hex : ∃ k : ℕ, h^[k] v ∉ s := not_forall.mp hv
  exact ⟨Nat.find hex, fun _ hi => not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

private theorem trapped_apply {α : Type*} {h : α → α} {s : Finset α} {v : α}
    (hv : Trapped h s v) : Trapped h s (h v) := by
  intro k
  simpa only [iterate_succ_apply] using hv (k + 1)

noncomputable def slot {α : Type*} (h : α → α) (s : Finset α) (v : α) :
    Option {x : α // x ∉ s} :=
  if he : ∃ k, StopsAt h s v k then some ⟨h^[he.choose] v, he.choose_spec.2⟩ else none

theorem slot_trapped {α : Type*} {h : α → α} {s : Finset α} {v : α}
    (hv : Trapped h s v) : slot h s v = none := by
  unfold slot
  rw [dif_neg]
  rintro ⟨k, hk⟩
  exact hk.2 (hv k)

private theorem slot_at {α : Type*} {h : α → α} {s : Finset α} {v : α}
    {k : ℕ} (hk : StopsAt h s v k) :
    slot h s v = some ⟨h^[k] v, hk.2⟩ := by
  have he : ∃ i, StopsAt h s v i := ⟨k, hk⟩
  unfold slot
  rw [dif_pos he]
  apply congrArg some
  apply Subtype.ext
  exact congrArg (fun i => h^[i] v) (stop_unique he.choose_spec hk)

theorem slot_free {α : Type*} {h : α → α} {s : Finset α} (v : {x : α // x ∉ s}) :
    slot h s v = some v := by
  rw [slot_at (stops_zero v.property)]
  rfl

theorem slot_none_iff {α : Type*} {h : α → α} {s : Finset α} {v : α} :
    slot h s v = none ↔ Trapped h s v := by
  refine ⟨fun hnone => ?_, slot_trapped⟩
  by_contra hnot
  obtain ⟨k, hk⟩ := stops_of_not_trapped hnot
  rw [slot_at hk] at hnone
  contradiction

private theorem slot_frozen {α : Type*} {h : α → α} {s : Finset α} {v : α} (hv : v ∈ s) :
    slot h s (h v) = slot h s v := by
  by_cases ht : Trapped h s v
  · rw [slot_trapped ht, slot_trapped (trapped_apply ht)]
  · obtain ⟨k, hk⟩ := stops_of_not_trapped ht
    cases k with
    | zero => exact (hk.2 hv).elim
    | succ k =>
      have hnext : StopsAt h s (h v) k := by
        constructor
        · intro i hi
          rw [← iterate_succ_apply]
          exact hk.1 _ (by omega)
        · rw [← iterate_succ_apply]
          exact hk.2
      rw [slot_at hnext, slot_at hk]
      apply congrArg some
      exact Subtype.ext (iterate_succ_apply h k v).symm

theorem connected_completion_iff_rooted {α : Type*} {h f : α → α} {s : Finset α} {w : α}
    (hw : Trapped h s w) (honly : ∀ v, Trapped h s v → Meet h v w)
    (hfill : ∀ v ∈ s, f v = h v) :
    (weakGraph f).Connected ↔ ∀ v : {x : α // x ∉ s}, ReachesRoot (fun i => slot h s (f i)) v := by
  let rep : Option {x : α // x ∉ s} → α := fun o => o.elim w Subtype.val
  have hc := connected_iff_contracted f (step (fun i => slot h s (f i))) (slot h s) rep
  refine (hc ?_ ?_ ?_ ?_).trans (connected_step_iff _)
  · intro o
    cases o with
    | none => exact slot_trapped hw
    | some v => exact slot_free v
  · intro v
    by_cases hv : Trapped h s v
    · rw [slot_trapped hv]
      change (weakGraph f).Reachable v w
      obtain ⟨i, j, hij⟩ := honly v hv
      apply reachable_iff_meet.mpr
      exact ⟨i, j, (iterate_completion hfill (fun k _ => hv k)).trans
        (hij.trans (iterate_completion hfill (fun k _ => hw k)).symm)⟩
    · obtain ⟨k, hk⟩ := stops_of_not_trapped hv
      rw [slot_at hk]
      change (weakGraph f).Reachable v (h^[k] v)
      rw [← iterate_completion hfill hk.1]
      exact reach_iterate f v k
  · intro v
    by_cases hv : v ∈ s
    · exact Or.inl (by rw [hfill v hv, slot_frozen hv])
    · exact Or.inr (by rw [slot_free (h := h) ⟨v, hv⟩]; rfl)
  · intro o
    cases o with
    | none =>
      change slot h s (f w) = none
      rw [hfill w (hw 0), slot_trapped (trapped_apply hw)]
    | some _ => rfl

end PartialTrap

-- ForcedForest
namespace ForcedForest

open AttachmentCertificate A359628Inclusion PartialForest PartialTrap ForestDet EndomapOrbit
open scoped Classical BigOperators

private abbrev Free {α : Type*} (s : Finset α) := {v : α // v ∉ s}

private noncomputable def fill {α : Type*} (h : α → α) (s : Finset α) (r : Free s → α)
    (v : α) : α :=
  if hv : v ∈ s then h v else r ⟨v, hv⟩

private def projectRows {α β : Type*} {s : Finset α} (project : α → β) (r : Free s → α)
    (v : Free s) : β := project (r v)

private theorem agree {α : Type*} (h : α → α) (s : Finset α) (r : Free s → α) :
    ∀ v ∈ s, fill h s r v = h v := by
  intro v hv
  simp [fill, hv]

private theorem extend_restrict {α : Type*} {h f : α → α} {s : Finset α}
    (hf : ∀ v ∈ s, f v = h v) :
    fill h s (fun v => f v) = f := by
  funext v
  by_cases hv : v ∈ s <;> simp [fill, hv, hf]

private abbrev Rows {α β : Type*} {s : Finset α} (project : α → β)
    (valid : (Free s → β) → Prop) :=
  {r : Free s → α // (∀ v, r v ≠ v.val) ∧ valid (projectRows project r)}

private noncomputable def forcedEquiv {n : ℕ} {β : Type*} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (project : Fin n → β) (valid : (Free s → β) → Prop) (hloop : ∀ i, h i ≠ i)
    (classifies : ∀ f, (∀ i ∈ s, f i = h i) → ((weakGraph f).Connected ↔
      valid (fun i : Free s => project (f i)))) :
    {f : Core (Fin n) // ∀ i ∈ s, f.val i = h i} ≃ Rows project valid where
  toFun f := ⟨fun v => f.val.val v, fun v => f.val.property.1 v,
    (classifies _ f.property).mp f.val.property.2⟩
  invFun r := by
    refine ⟨⟨fill h s r.val, ?_, ?_⟩, agree h s r.val⟩
    · intro v
      by_cases hv : v ∈ s
      · simp [fill, hv, hloop]
      · simpa [fill, hv] using r.property.1 ⟨v, hv⟩
    · apply (classifies _ (agree h s r.val)).mpr
      have he : (fun v : Free s => project (fill h s r.val v)) = projectRows project r.val := by
        funext v
        simp [projectRows, fill, v.property]
      rw [he]
      exact r.property.2
  left_inv f := Subtype.ext (Subtype.ext (extend_restrict f.property))
  right_inv r := Subtype.ext (by
    funext v
    exact dif_neg v.property)

private def choiceFibreEquiv {α β : Type*} {s : Finset α}
    (project : α → β) (valid : (Free s → β) → Prop) (g : Free s → β) (hg : valid g) :
    {r : Rows project valid // projectRows project r.val = g} ≃
      ∀ i : Free s, {v : α // project v = g i ∧ v ≠ i.val} where
  toFun r i := ⟨r.val.val i, congrArg (fun t => t i) r.property, r.val.property.1 i⟩
  invFun r := by
    let f : Free s → α := fun i => (r i).val
    have he : projectRows project f = g := funext fun i => (r i).property.1
    exact ⟨⟨f, fun i => (r i).property.2, he.symm ▸ hg⟩, he⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem forced_sum_card {n : ℕ} {β : Type*} [Fintype β]
    {h : Fin n → Fin n} {s : Finset (Fin n)}
    (project : Fin n → β) (valid : (Free s → β) → Prop) (hloop : ∀ i, h i ≠ i)
    (classifies : ∀ f, (∀ i ∈ s, f i = h i) → ((weakGraph f).Connected ↔
      valid (fun i : Free s => project (f i)))) :
    forced h s =
      ∑ g : Free s → β, if valid g then
        ∏ i, Nat.card {v : Fin n // project v = g i ∧ v ≠ i.val} else 0 := by
  have hf : Nat.card {f : Core (Fin n) // ∀ i ∈ s, f.val i = h i} = forced h s :=
    Nat.subtype_card _ (by simp)
  rw [← hf, Nat.card_congr (forcedEquiv project valid hloop classifies)]
  let restrict : Rows project valid → (Free s → β) := fun r => projectRows project r.val
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv restrict).symm]
  have hsum : Nat.card (Σ g, {r // restrict r = g}) = ∑ g, Nat.card {r // restrict r = g} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with hg
  · rw [Nat.card_congr (choiceFibreEquiv project valid g hg), Nat.card_pi]
  · have : IsEmpty {r : Rows project valid // restrict r = g} :=
      ⟨fun r => hg (r.property ▸ r.val.property.2)⟩
    exact Nat.card_of_isEmpty

theorem forced_acyclic_sum_card {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (hloop : ∀ i, h i ≠ i) :
    forced h s =
      ∑ g : Free s → Free s, if (weakGraph g).Connected then
        ∏ i, Nat.card {v : Fin n // root forest v = g i ∧ v ≠ i.val} else 0 :=
  forced_sum_card (root forest) (fun g => (weakGraph g).Connected) hloop
    (fun _ hfill => connected_completion_iff forest hfill)

theorem forced_rooted_sum_card {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)} {w : Fin n}
    (hw : Trapped h s w) (honly : ∀ v, Trapped h s v → Meet h v w)
    (hloop : ∀ i, h i ≠ i) :
    forced h s =
      ∑ g : Free s → Option (Free s), if ∀ v, ReachesRoot g v then
        ∏ i, Nat.card {v : Fin n // slot h s v = g i ∧ v ≠ i.val} else 0 := by
  refine (forced_sum_card (slot h s) (fun g => ∀ v, ReachesRoot g v) hloop
    (fun _ hfill => connected_completion_iff_rooted hw honly hfill)).trans ?_
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : ∀ v, ReachesRoot g v <;> simp [hg]

private theorem pointed_fibre_card {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    ∑ t, Nat.card {x : α // f x = t} = Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

private theorem rooted_choice_card {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    {g : Free s → Option (Free s)} {i : Free s} (hg : ReachesRoot g i) :
    Nat.card {v : Fin n // slot h s v = g i ∧ v ≠ i.val} =
      Nat.card {v : Fin n // slot h s v = g i} := by
  have hnot : g i ≠ some i := by
    intro he
    obtain ⟨k, hk⟩ := hg
    have hfixed : Function.IsFixedPt (step g) (some i) := he
    exact Option.some_ne_none i ((hfixed.iterate k).symm.trans hk)
  apply Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
  rintro rfl
  exact hnot (hv.symm.trans (slot_free i))

theorem forced_rooted_mul {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)} {w : Fin n}
    (hw : Trapped h s w) (honly : ∀ v, Trapped h s v → Meet h v w)
    (hloop : ∀ i, h i ≠ i) :
    forced h s * n = Nat.card {v : Fin n // Trapped h s v} * n ^ Fintype.card (Free s) := by
  let choices : Option (Free s) → ℕ := fun y => Nat.card {v : Fin n // slot h s v = y}
  have hn : n ≠ 0 := fun he => Fin.elim0 (he ▸ w)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have htotal : ∑ y, choices y = n := by
    simpa only [Fintype.card_fin] using pointed_fibre_card (slot h s)
  have htotalQ : ∑ y, (choices y : ℚ) = (n : ℚ) := by exact_mod_cast htotal
  have hpart : (∑ y : Free s, (choices (some y) : ℚ)) = (n : ℚ) - choices none := by
    rw [Fintype.sum_option] at htotalQ
    linarith
  have heq : forced h s = ∑ g : Free s → Option (Free s),
      if ∀ v, ReachesRoot g v then ∏ i, choices (g i) else 0 := by
    rw [forced_rooted_sum_card hw honly hloop]
    apply Finset.sum_congr rfl
    intro g _
    split_ifs with hgood
    · exact Finset.prod_congr rfl fun i _ => rooted_choice_card (hgood i)
    · rfl
  have hformula := weightedForest (fun y => (choices y : ℚ)) (by rwa [htotalQ])
  rw [htotalQ, hpart] at hformula
  have hcast : (forced h s : ℚ) = (n : ℚ) ^ Fintype.card (Free s) *
      (1 - ((n : ℚ) - choices none) / (n : ℚ)) := by
    rw [heq]
    simpa using hformula
  have htrap : choices none = Nat.card {v : Fin n // Trapped h s v} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => slot_none_iff)
  rw [← htrap]
  apply_mod_cast show (forced h s : ℚ) * (n : ℚ) =
      (choices none : ℚ) * (n : ℚ) ^ Fintype.card (Free s) by
    rw [hcast]
    field_simp
    ring

end ForcedForest

-- ForcedWeights
namespace ForcedWeights

open AttachmentCertificate PartialForest A359628Inclusion ConnectedWeights Function
open scoped BigOperators Classical

private abbrev Free {n : ℕ} (s : Finset (Fin n)) := {x : Fin n // x ∉ s}

noncomputable def fibreSize {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (r : Free s) : ℕ :=
  Nat.card {v : Fin n // root forest v=r}

private theorem root_of_free {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (r : Free s) : root forest r.val=r := by
  apply Subtype.ext
  change h^[(forest r.val).choose] r.val=r.val
  rw [stop_unique (forest r.val).choose_spec (stops_zero r.property)]
  rfl

private theorem row_card {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (source target : Free s) :
    (Nat.card {v : Fin n // root forest v=target ∧ v ≠ source.val} : ℚ) =
      (fibreSize forest target : ℚ) - if target=source then 1 else 0 := by
  by_cases same : target=source
  · subst target
    let F : Finset (Fin n) := Finset.univ.filter (fun v => root forest v=source)
    have own : source.val ∈ F := by simp [F,root_of_free forest source]
    have before : fibreSize forest source = F.card := Nat.subtype_card F (by simp [F])
    have after : Nat.card {v : Fin n // root forest v=source ∧ v ≠ source.val} =
        (F.erase source.val).card := Nat.subtype_card _ (by simp [F,and_comm])
    have positive : 1 ≤ F.card := Finset.card_pos.mpr ⟨_,own⟩
    rw [if_pos rfl,before,after,Finset.card_erase_of_mem own,Nat.cast_sub positive,Nat.cast_one]
  · rw [if_neg same,sub_zero,fibreSize]
    apply congrArg (fun z : ℕ => (z : ℚ))
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun v => ⟨And.left,fun hv => ⟨hv,?_⟩⟩)
    intro eq
    exact same (by simpa only [eq,root_of_free forest source] using hv.symm)

theorem sum_fibreSize {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) : (∑ r : Free s, fibreSize forest r)=n := by
  calc
    _ = Fintype.card (Σ r : Free s, {v : Fin n // root forest v=r}) := by
      simp only [fibreSize,Nat.card_eq_fintype_card,Fintype.card_sigma]
    _ = Fintype.card (Fin n) := Fintype.card_congr (Equiv.sigmaFiberEquiv (root forest))
    _ = n := Fintype.card_fin n

set_option maxHeartbeats 1500000 in
theorem acyclic_as_adjusted_mass {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (hloop : ∀ i, h i ≠ i) :
    (forced h s : ℚ) = adjustedMass (fun r : Free s => (fibreSize forest r : ℚ)) := by
  let w (r : Free s) : ℚ := fibreSize forest r
  have fromCard : (forced h s : ℚ) = ∑ g : Free s → Free s,
      if (weakGraph g).Connected then
        ∏ i, (Nat.card {v : Fin n // root forest v=g i ∧ v ≠ i.val} : ℚ) else 0 := by
    rw [ForcedForest.forced_acyclic_sum_card forest hloop]
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> simp
  calc
    _ = ∑ g : Free s → Free s, if (weakGraph g).Connected then ∏ i,rowWeight w g i else 0 := by
      rw [fromCard]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs with good
      · exact Finset.prod_congr rfl (fun i _ => row_card forest i (g i))
      · rfl
    _ = _ := by
      unfold adjustedMass
      rw [← Finset.sum_filter]
      let good := (Finset.univ : Finset (Free s → Free s)).filter (fun g => (weakGraph g).Connected)
      exact Finset.sum_subtype good
        (fun _ => by simp only [good,Finset.mem_filter,Finset.mem_univ,true_and])
        (fun g => ∏ i,rowWeight w g i)

end ForcedWeights

-- ForcedFormula
namespace ForcedFormula

open A359628Inclusion AdjustedFormula ComponentWeights ForcedWeights PartialForest Polynomial
open scoped BigOperators Classical

private abbrev Free {n : ℕ} (s : Finset (Fin n)) := {x : Fin n // x ∉ s}

noncomputable def rootPolynomial {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) : ℤ[X] :=
  components (Finset.univ : Finset (Free s)) (n : ℤ) (fun r => (fibreSize forest r : ℤ))

theorem root_coeff {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (k : ℕ) :
    ((rootPolynomial forest).coeff k : ℚ)=(n : ℚ)^(Fintype.card (Free s)-k)*
      elementary (Finset.univ : Finset (Free s)) (fun r => (fibreSize forest r : ℚ)) k := by
  rw [rootPolynomial,coeff_eq_elementary,Int.cast_mul,Int.cast_pow]
  simp only [elementary,Int.cast_sum,Int.cast_prod,Int.cast_natCast,Finset.card_univ]

theorem forced_via_coeff {n : ℕ} (hn : 0 < n) {h : Fin n → Fin n} {s : Finset (Fin n)}
    (forest : Forest h s) (hloop : ∀ i, h i ≠ i) :
    (forced h s : ℚ)=((n : ℚ)-1)*(n : ℚ)^(Fintype.card (Free s)-1) -
      ∑ j ∈ Finset.range (Fintype.card (Free s)), (j.factorial : ℚ)*
        ((rootPolynomial forest).coeff (j+2) : ℚ) := by
  let w (r : Free s) : ℚ := fibreSize forest r
  have total : (∑ r,w r)=(n : ℚ) := by
    simpa only [w,Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℚ)) (sum_fibreSize forest)
  have nonzero : (∑ r,w r) ≠ 0 := by
    rw [total]
    exact_mod_cast (Nat.ne_of_gt hn)
  rw [acyclic_as_adjusted_mass forest hloop]
  change ConnectedWeights.adjustedMass w=_
  rw [adjusted_closed w nonzero,total]
  simp only [root_coeff,mul_assoc,w]

end ForcedFormula

-- DisjointRoots
namespace DisjointRoots

open ComponentWeights PartialForest PartialTrap Function Polynomial
open scoped BigOperators Classical

variable {α β : Type*}

abbrev Free {γ : Type*} (s : Finset γ) := {v : γ // v ∉ s}

theorem iterate_inl (f : α → α) (g : β → β) (v : α) (k : ℕ) :
    (Sum.map f g)^[k] (Sum.inl v)=Sum.inl (f^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl

theorem iterate_inr (f : α → α) (g : β → β) (v : β) (k : ℕ) :
    (Sum.map f g)^[k] (Sum.inr v)=Sum.inr (g^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl

theorem stops_inl_iff (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) (v : α) (k : ℕ) :
    StopsAt (Sum.map f g) (s.disjSum t) (.inl v) k ↔ StopsAt f s v k := by
  simp only [StopsAt, iterate_inl, Finset.inl_mem_disjSum]

theorem stops_inr_iff (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) (v : β) (k : ℕ) :
    StopsAt (Sum.map f g) (s.disjSum t) (.inr v) k ↔ StopsAt g t v k := by
  simp only [StopsAt, iterate_inr, Finset.inr_mem_disjSum]

theorem trap_inl_iff (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) (v : α) :
    Trapped (Sum.map f g) (s.disjSum t) (.inl v) ↔ Trapped f s v := by
  simp only [Trapped, iterate_inl, Finset.inl_mem_disjSum]

theorem trap_inr_iff (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) (v : β) :
    Trapped (Sum.map f g) (s.disjSum t) (.inr v) ↔ Trapped g t v := by
  simp only [Trapped, iterate_inr, Finset.inr_mem_disjSum]

theorem forest_disjSum (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    Forest (Sum.map f g) (s.disjSum t) ↔ Forest f s ∧ Forest g t := by
  constructor
  · intro comb
    exact ⟨fun v => (comb (.inl v)).imp fun k => (stops_inl_iff f g s t v k).mp,
      fun v => (comb (.inr v)).imp fun k => (stops_inr_iff f g s t v k).mp⟩
  · rintro ⟨hf, hg⟩ (v | v)
    · exact (hf v).imp fun k => (stops_inl_iff f g s t v k).mpr
    · exact (hg v).imp fun k => (stops_inr_iff f g s t v k).mpr

noncomputable def freeEquiv (s : Finset α) (t : Finset β) : Free s ⊕ Free t ≃ Free (s.disjSum t) :=
  (Equiv.sumCongr (Equiv.subtypeEquivRight fun v =>
    not_congr (show Sum.inl v ∈ s.disjSum t ↔ v ∈ s from Finset.inl_mem_disjSum).symm)
    (Equiv.subtypeEquivRight fun v =>
    not_congr (show Sum.inr v ∈ s.disjSum t ↔ v ∈ t from Finset.inr_mem_disjSum).symm)).trans
    (Equiv.subtypeSum (p := fun v : α ⊕ β => v ∉ s.disjSum t)).symm

theorem freeEquiv_inl (s : Finset α) (t : Finset β) (v : Free s) :
    (freeEquiv s t (.inl v)).val=Sum.inl v.val := rfl

theorem freeEquiv_inr (s : Finset α) (t : Finset β) (v : Free t) :
    (freeEquiv s t (.inr v)).val=Sum.inr v.val := rfl

private theorem root_value {γ : Type*} {f : γ → γ} {s : Finset γ} (hf : Forest f s)
    {v : γ} {k : ℕ} (hk : StopsAt f s v k) : (root hf v).val=f^[k] v := by
  have equal := stop_unique (hf v).choose_spec hk
  exact congrArg (fun j => f^[j] v) equal

theorem root_inl {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    {hf : Forest f s} {comb : Forest (Sum.map f g) (s.disjSum t)} (v : α) :
    root comb (.inl v)=freeEquiv s t (.inl (root hf v)) := by
  apply Subtype.ext
  have hk := (hf v).choose_spec
  rw [root_value comb ((stops_inl_iff f g s t v _).mpr hk), iterate_inl, freeEquiv_inl, root_value hf hk]

theorem root_inr {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    {hg : Forest g t} {comb : Forest (Sum.map f g) (s.disjSum t)} (v : β) :
    root comb (.inr v)=freeEquiv s t (.inr (root hg v)) := by
  apply Subtype.ext
  have hk := (hg v).choose_spec
  rw [root_value comb ((stops_inr_iff f g s t v _).mpr hk), iterate_inr, freeEquiv_inr, root_value hg hk]

noncomputable def rootSize {γ : Type*} {f : γ → γ} {s : Finset γ} (hf : Forest f s) (v : Free s) : ℕ :=
  Nat.card {x : γ // root hf x=v}

theorem size_inl {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    (hf : Forest f s) (hg : Forest g t) (comb : Forest (Sum.map f g) (s.disjSum t)) (v : Free s) :
    rootSize comb (freeEquiv s t (.inl v))=rootSize hf v := by
  let map : {x : α // root hf x=v} → {x : α ⊕ β // root comb x=freeEquiv s t (.inl v)} :=
    fun x => ⟨.inl x.val, by rw [root_inl (hf := hf), x.property]⟩
  have injective : Injective map := fun x y h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  have surjective : Surjective map := by
    intro y
    obtain ⟨x, hx⟩ := y
    cases x with
    | inl x =>
      rw [root_inl (hf := hf)] at hx
      exact ⟨⟨x, Sum.inl.inj ((freeEquiv s t).injective hx)⟩, rfl⟩
    | inr x =>
      rw [root_inr (hg := hg)] at hx
      exact (Sum.inr_ne_inl ((freeEquiv s t).injective hx)).elim
  exact (Nat.card_congr (Equiv.ofBijective map ⟨injective, surjective⟩)).symm

theorem size_inr {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    (hf : Forest f s) (hg : Forest g t) (comb : Forest (Sum.map f g) (s.disjSum t)) (v : Free t) :
    rootSize comb (freeEquiv s t (.inr v))=rootSize hg v := by
  let map : {x : β // root hg x=v} → {x : α ⊕ β // root comb x=freeEquiv s t (.inr v)} :=
    fun x => ⟨.inr x.val, by rw [root_inr (hg := hg), x.property]⟩
  have injective : Injective map := fun x y h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
  have surjective : Surjective map := by
    intro y
    obtain ⟨x, hx⟩ := y
    cases x with
    | inl x =>
      rw [root_inl (hf := hf)] at hx
      exact (Sum.inl_ne_inr ((freeEquiv s t).injective hx)).elim
    | inr x =>
      rw [root_inr (hg := hg)] at hx
      exact ⟨⟨x, Sum.inr.inj ((freeEquiv s t).injective hx)⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective map ⟨injective, surjective⟩)).symm

noncomputable def rootsAt {γ : Type*} [Fintype γ] (N : ℤ) {f : γ → γ} {s : Finset γ}
    (hf : Forest f s) : ℤ[X] :=
  components (Finset.univ : Finset (Free s)) N (fun r => (rootSize hf r : ℤ))

theorem rootsAt_fin {n : ℕ} {f : Fin n → Fin n} {s : Finset (Fin n)} (hf : Forest f s) :
    rootsAt (n : ℤ) hf=ForcedFormula.rootPolynomial hf := by
  unfold rootsAt ForcedFormula.rootPolynomial
  change components _ (n : ℤ) (fun r : Free s => (rootSize hf r : ℤ)) =
    components _ (n : ℤ) (fun r : Free s => (rootSize hf r : ℤ))
  congr 1
  ext v
  simp only [Finset.mem_univ]

theorem rootsAt_disjSum [Fintype α] [Fintype β] (N : ℤ) {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    (hf : Forest f s) (hg : Forest g t) (comb : Forest (Sum.map f g) (s.disjSum t)) :
    rootsAt N comb=rootsAt N hf*rootsAt N hg := by
  unfold rootsAt components
  dsimp only
  let weight (v : Free s ⊕ Free t) := C N+C (rootSize comb (freeEquiv s t v) : ℤ)*X
  calc
    _ = ∏ v, weight v := by
      apply Finset.prod_equiv (freeEquiv s t).symm
      · simp only [Finset.mem_univ, implies_true]
      · simp only [weight, Equiv.apply_symm_apply, implies_true]
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp only [weight, size_inl hf hg, size_inr hf hg]

end DisjointRoots

-- SignedCounts
namespace SignedCounts

open A359628Inclusion A359628Reduction ComponentWeights EndomapOrbit ForcedFormula
open OMA.S_oeis_a359628 PartialForest PartialTrap Polynomial
open scoped BigOperators Classical

private abbrev Free {n : ℕ} (s : Finset (Fin n)) := {x : Fin n // x ∉ s}

def OneTrap {n : ℕ} (h : Fin n → Fin n) (s : Finset (Fin n)) : Prop :=
  ∃ w, Trapped h s w ∧ ∀ v, Trapped h s v → Meet h v w

noncomputable def rowPolynomial {n : ℕ} (h : Fin n → Fin n) (s : Finset (Fin n)) : ℤ[X] :=
  if hf : Forest h s then rootPolynomial hf else 0

noncomputable def rowTrap {n : ℕ} (h : Fin n → Fin n) (s : Finset (Fin n)) : ℤ :=
  if OneTrap h s then
    (Nat.card {v : Fin n // Trapped h s v} : ℤ) * (n : ℤ)^Fintype.card (Free s)
  else 0

noncomputable def Q {n : ℕ} (h : Fin n → Fin n) : ℤ[X] :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    C ((-1 : ℤ)^s.card) * rowPolynomial h s

noncomputable def R {n : ℕ} (h : Fin n → Fin n) : ℤ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ)^s.card * rowTrap h s

private theorem forest_not_trapped {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hf : Forest h s) (v : Fin n) : ¬Trapped h s v := by
  intro hv
  obtain ⟨k, stop⟩ := hf v
  exact stop.2 (hv k)

private theorem exists_trapped {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hf : ¬Forest h s) : ∃ v, Trapped h s v := by
  by_contra! absent
  exact hf fun v => stops_of_not_trapped (absent v)

private theorem root_coeff_zero {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hf : Forest h s) : (rootPolynomial hf).coeff 0=(n : ℤ)^Fintype.card (Free s) := by
  simp only [rootPolynomial, coeff_eq_elementary, elementary_zero, Nat.sub_zero,
    Finset.card_univ, mul_one]

private theorem root_coeff_above {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hf : Forest h s) (k : ℕ) (hk : Fintype.card (Free s) < k) :
    (rootPolynomial hf).coeff k=0 := by
  rw [rootPolynomial, coeff_eq_elementary, elementary_above _ _ _ (by simpa only [Finset.card_univ] using hk), mul_zero]

private theorem root_range {n : ℕ} {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hf : Forest h s) :
    (∑ j ∈ Finset.range (Fintype.card (Free s)), (j.factorial : ℤ)*(rootPolynomial hf).coeff (j+2)) =
      ∑ j ∈ Finset.range n, (j.factorial : ℤ)*(rootPolynomial hf).coeff (j+2) := by
  have cap : Fintype.card (Free s) ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (fun _ _ => Subtype.ext : Function.Injective (Subtype.val : Free s → Fin n))
  apply Finset.sum_subset (Finset.range_mono cap)
  intro j _ absent
  have hj : Fintype.card (Free s) ≤ j := Nat.le_of_not_gt (fun h => absent (Finset.mem_range.mpr h))
  rw [root_coeff_above hf _ (by omega), mul_zero]

theorem row_formula {n : ℕ} (hn : 0 < n) {h : Fin n → Fin n} {s : Finset (Fin n)}
    (hloop : ∀ i, h i ≠ i) :
    (n : ℤ)*(forced h s : ℤ) =
      ((n : ℤ)-1)*(rowPolynomial h s).coeff 0 + rowTrap h s -
        (n : ℤ)*(∑ j ∈ Finset.range n, (j.factorial : ℤ)*(rowPolynomial h s).coeff (j+2)) := by
  by_cases hf : Forest h s
  · have notOne : ¬OneTrap h s := fun ⟨w, hw, _⟩ => forest_not_trapped hf w hw
    simp only [rowPolynomial, dif_pos hf, rowTrap, if_neg notOne, add_zero]
    rw [root_coeff_zero, ← root_range hf]
    have positive : 0 < Fintype.card (Free s) := Fintype.card_pos_iff.mpr ⟨root hf ⟨0, hn⟩⟩
    have hexp : (n : ℤ)^Fintype.card (Free s)=(n : ℤ)*(n : ℤ)^(Fintype.card (Free s)-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card (Free s))]
    have formula : (forced h s : ℤ)=((n : ℤ)-1)*(n : ℤ)^(Fintype.card (Free s)-1)-
        ∑ j ∈ Finset.range (Fintype.card (Free s)), (j.factorial : ℤ)*(rootPolynomial hf).coeff (j+2) := by
      exact_mod_cast (forced_via_coeff hn hf hloop)
    rw [formula, hexp]
    ring
  · by_cases one : OneTrap h s
    · obtain ⟨w, hw, all⟩ := one
      simp only [rowPolynomial, dif_neg hf, coeff_zero, mul_zero, Finset.sum_const_zero,
        zero_add, sub_zero, rowTrap, if_pos (show OneTrap h s from ⟨w, hw, all⟩)]
      exact_mod_cast (mul_comm n (forced h s)).trans (ForcedForest.forced_rooted_mul hw all hloop)
    · obtain ⟨w, hw⟩ := exists_trapped hf
      have other : ∃ v, Trapped h s v ∧ ¬Meet h v w := by
        by_contra! absent
        exact one ⟨w, hw, absent⟩
      obtain ⟨v, hv, hsep⟩ := other
      rw [forced_eq_zero_of_two_trapped h s v w hv hw hsep]
      simp [rowPolynomial, hf, rowTrap, one]

set_option maxHeartbeats 2400000 in
theorem count_via_Q_R {n : ℕ} (hn : 0 < n) (h : Fin n → Fin n) (hloop : ∀ i, h i ≠ i) :
    (n : ℤ)*(countConn (fromForbidden h) : ℤ) =
      ((n : ℤ)-1)*(Q h).coeff 0 + R h -
        (n : ℤ)*(∑ j ∈ Finset.range n, (j.factorial : ℤ)*(Q h).coeff (j+2)) := by
  simp only [countConn_inclusion, Q, R, finsetSum_coeff, coeff_C_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have exchange :
      (∑ j ∈ Finset.range n, ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (n : ℤ)*((j.factorial : ℤ)*((-1 : ℤ)^s.card*(rowPolynomial h s).coeff (j+2)))) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ)^s.card*((n : ℤ)*(∑ j ∈ Finset.range n, (j.factorial : ℤ)*(rowPolynomial h s).coeff (j+2))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Distribute both scaling factors before exchanging the two sums.
  simp only [Finset.mul_sum, exchange, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hs := row_formula hn (s := s) hloop
  have distribute :
      (-1 : ℤ)^s.card*((n : ℤ)*(∑ j ∈ Finset.range n,
          (j.factorial : ℤ)*(rowPolynomial h s).coeff (j+2))) =
        ∑ j ∈ Finset.range n,
          (-1 : ℤ)^s.card*((n : ℤ)*((j.factorial : ℤ)*(rowPolynomial h s).coeff (j+2))) := by
    simp only [Finset.mul_sum]
  calc
    _ = (-1 : ℤ)^s.card*((n : ℤ)*(forced h s : ℤ)) := by ring
    _ = _ := by
      rw [hs, mul_sub, distribute]
      ring

end SignedCounts

-- DisjointTraps
namespace DisjointTraps

open DisjointRoots EndomapOrbit PartialForest PartialTrap
open scoped Classical

variable {α β : Type*}

def HasOneOrbit {γ : Type*} (f : γ → γ) (s : Finset γ) : Prop :=
  ∃ w, Trapped f s w ∧ ∀ v, Trapped f s v → Meet f v w

theorem no_trap_iff_forest {γ : Type*} {f : γ → γ} {s : Finset γ} :
    (∀ v, ¬Trapped f s v) ↔ Forest f s := by
  refine ⟨fun absent v => stops_of_not_trapped (absent v), ?_⟩
  intro hf v hv
  obtain ⟨k, hk⟩ := hf v
  exact hk.2 (hv k)

theorem oneOrbit_fin {n : ℕ} {f : Fin n → Fin n} {s : Finset (Fin n)} :
    HasOneOrbit f s ↔ SignedCounts.OneTrap f s := Iff.rfl

theorem oneOrbit_not_forest {γ : Type*} {f : γ → γ} {s : Finset γ} :
    HasOneOrbit f s → ¬Forest f s := by
  rintro ⟨w, hw, _⟩ hf
  exact no_trap_iff_forest.mpr hf w hw

private theorem meet_inl (f : α → α) (g : β → β) (x y : α) :
    Meet (Sum.map f g) (.inl x) (.inl y) ↔ Meet f x y := by
  simp only [Meet, iterate_inl, Sum.inl.injEq]

private theorem meet_inr (f : α → α) (g : β → β) (x y : β) :
    Meet (Sum.map f g) (.inr x) (.inr y) ↔ Meet g x y := by
  simp only [Meet, iterate_inr, Sum.inr.injEq]

private theorem cannot_meet_lr (f : α → α) (g : β → β) (x : α) (y : β) :
    ¬Meet (Sum.map f g) (.inl x) (.inr y) := by
  rintro ⟨i, j, h⟩
  rw [iterate_inl, iterate_inr] at h
  exact Sum.inl_ne_inr h

private theorem cannot_meet_rl (f : α → α) (g : β → β) (x : β) (y : α) :
    ¬Meet (Sum.map f g) (.inr x) (.inl y) := by
  rintro ⟨i, j, h⟩
  rw [iterate_inr, iterate_inl] at h
  exact Sum.inr_ne_inl h

theorem oneOrbit_disjSum (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    HasOneOrbit (Sum.map f g) (s.disjSum t) ↔
      (HasOneOrbit f s ∧ Forest g t) ∨ (Forest f s ∧ HasOneOrbit g t) := by
  constructor
  · rintro ⟨w, hw, all⟩
    cases w with
    | inl w =>
      apply Or.inl
      refine ⟨⟨w, (trap_inl_iff f g s t w).mp hw, fun v hv => ?_⟩, ?_⟩
      · exact (meet_inl f g v w).mp (all (.inl v) ((trap_inl_iff f g s t v).mpr hv))
      · apply no_trap_iff_forest.mp
        exact fun v hv => cannot_meet_rl f g v w (all (.inr v) ((trap_inr_iff f g s t v).mpr hv))
    | inr w =>
      apply Or.inr
      refine ⟨?_, ⟨w, (trap_inr_iff f g s t w).mp hw, fun v hv => ?_⟩⟩
      · apply no_trap_iff_forest.mp
        exact fun v hv => cannot_meet_lr f g v w (all (.inl v) ((trap_inl_iff f g s t v).mpr hv))
      · exact (meet_inr f g v w).mp (all (.inr v) ((trap_inr_iff f g s t v).mpr hv))
  · rintro (⟨⟨w, hw, all⟩, hg⟩ | ⟨hf, ⟨w, hw, all⟩⟩)
    · refine ⟨.inl w, (trap_inl_iff f g s t w).mpr hw, ?_⟩
      rintro (v | v) hv
      · exact (meet_inl f g v w).mpr (all v ((trap_inl_iff f g s t v).mp hv))
      · exact (no_trap_iff_forest.mpr hg v ((trap_inr_iff f g s t v).mp hv)).elim
    · refine ⟨.inr w, (trap_inr_iff f g s t w).mpr hw, ?_⟩
      rintro (v | v) hv
      · exact (no_trap_iff_forest.mpr hf v ((trap_inl_iff f g s t v).mp hv)).elim
      · exact (meet_inr f g v w).mpr (all v ((trap_inr_iff f g s t v).mp hv))

noncomputable def trapsEquiv (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    {v : α ⊕ β // Trapped (Sum.map f g) (s.disjSum t) v} ≃
      ({v : α // Trapped f s v} ⊕ {v : β // Trapped g t v}) :=
  (Equiv.subtypeSum (p := fun v => Trapped (Sum.map f g) (s.disjSum t) v)).trans
    (Equiv.sumCongr (Equiv.subtypeEquivRight (trap_inl_iff f g s t))
      (Equiv.subtypeEquivRight (trap_inr_iff f g s t)))

theorem traps_card [Finite α] [Finite β] (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    Nat.card {v : α ⊕ β // Trapped (Sum.map f g) (s.disjSum t) v} =
      Nat.card {v : α // Trapped f s v} + Nat.card {v : β // Trapped g t v}
    := by rw [Nat.card_congr (trapsEquiv f g s t), Nat.card_sum]

theorem free_card [Finite α] [Finite β] (s : Finset α) (t : Finset β) :
    Nat.card (Free (s.disjSum t))=Nat.card (Free s)+Nat.card (Free t) := by
  rw [Nat.card_congr (freeEquiv s t).symm, Nat.card_sum]

end DisjointTraps

-- TransferStates
namespace TransferStates

open Polynomial TailPolynomials

abbrev State := ℤ[X] × ℤ[X]

noncomputable def scale (s : ℤ[X]) (x : State) : State := (s*x.1,s*x.2)

noncomputable def unitRoot : State := (1, 1)

noncomputable def attach (q : ℤ) (root child : State) : State :=
  let discard := C q*child.1+X*child.2
  (root.1*discard, root.2*discard-root.1*child.2)

noncomputable def step (q : ℤ) (child : State) : State := attach q unitRoot child

theorem step_fst (q : ℤ) (child : State) : (step q child).1=C q*child.1+X*child.2 := by
  simp [step, attach, unitRoot]

theorem step_snd (q : ℤ) (child : State) : (step q child).2=C q*child.1+(X-1)*child.2 := by
  simp only [step, attach, unitRoot, one_mul]
  ring

theorem step_sub (q : ℤ) (x y : State) : step q (x-y)=step q x-step q y := by
  apply Prod.ext
  · simp only [step_fst, Prod.fst_sub, Prod.snd_sub]
    ring
  · simp only [step_snd, Prod.fst_sub, Prod.snd_sub]
    ring

theorem step_scale (q : ℤ) (s : ℤ[X]) (x : State) : step q (scale s x)=scale s (step q x) := by
  apply Prod.ext
  · simp only [scale, step_fst]
    ring
  · simp only [scale, step_snd]
    ring

noncomputable def iter (q : ℤ) : ℕ → State → State
  | 0, x => x
  | j+1, x => step q (iter q j x)

theorem iter_sub (q : ℤ) (j : ℕ) (x y : State) : iter q j (x-y)=iter q j x-iter q j y := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iter, ih, step_sub]

theorem iter_scale (q : ℤ) (j : ℕ) (s : ℤ[X]) (x : State) :
    iter q j (scale s x)=scale s (iter q j x) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iter, ih, step_scale]

noncomputable def star (q : ℤ) : ℕ → State
  | 0 => unitRoot
  | p+1 => attach q (star q p) unitRoot

theorem star_fst (q : ℤ) (p : ℕ) : (star q p).1=(C q+X)^p := by
  induction p with
  | zero => simp [star, unitRoot]
  | succ p ih => simp [star, attach, unitRoot, ih, pow_succ]

theorem star_snd (q : ℤ) (p : ℕ) :
    (star q (p+1)).2=(C q+X)^(p+1)-C (p+1 : ℤ)*(C q+X)^p := by
  induction p with
  | zero => simp [star, attach, unitRoot]
  | succ p ih =>
    change (star q (p+1)).2*(C q*1+X*1)-(star q (p+1)).1*1 = _
    rw [ih, star_fst]
    simp only [mul_one, Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [pow_succ (C q+X) (p+1), pow_succ (C q+X) p]
    ring

noncomputable def shift (q : ℤ) : State := (-X, C (q+1))

theorem move_leaves (q : ℤ) (p : ℕ) :
    step q (star q (p+1))-star q (p+2) = scale (C (p+1 : ℤ)*(C q+X)^p) (shift q) := by
  apply Prod.ext
  · simp only [Prod.fst_sub, scale, step_fst, star_fst, star_snd, shift,
      map_add, map_one]
    rw [show p+2=p+1+1 by omega, pow_succ (C q+X) (p+1)]
    ring
  · simp only [Prod.snd_sub, scale, step_snd, star_fst, star_snd, shift,
      Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [pow_succ (C q+X) (p+1), pow_succ (C q+X) p]
    ring

private theorem step_fst_recurrence (q : ℤ) (x : State) :
    (step q (step q x)).1=(C (q-1)+X)*(step q x).1+C q*x.1 := by
  simp only [step_fst, step_snd, map_sub, map_one]
  ring

theorem shift_open (q : ℤ) (j : ℕ) : (iter q j (shift q)).1=X*tailS q j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [iter, shift, tailS]
  | one =>
    simp only [iter, shift, step_fst, tailS, mul_one, map_add, map_one]
    ring
  | more j hj hjnext =>
    change (step q (step q (iter q j (shift q)))).1=X*tailS q (j+2)
    rw [step_fst_recurrence]
    change (C (q-1)+X)*(iter q (j+1) (shift q)).1+C q*(iter q j (shift q)).1=_
    rw [hj, hjnext, tailS]
    ring

private theorem epsilon_succ (j : ℕ) : epsilon (j+1)= -epsilon j := by
  unfold epsilon
  split_ifs <;> omega

theorem shift_size_at_zero (q : ℤ) (j : ℕ) :
    ((iter q j (shift q)).2).coeff 0=epsilon j*(q+1) := by
  induction j with
  | zero => simp [iter, shift, epsilon]
  | succ j ih =>
    have openZero : ((iter q j (shift q)).1).coeff 0=0 := by rw [shift_open, coeff_X_mul_zero]
    simp [iter, step_snd, mul_coeff_zero, openZero, ih, epsilon_succ]

noncomputable def closeCycle (q : ℤ) (l : ℕ) (x : State) : ℤ[X] :=
  x.1*bareCycle q l+(x.2-x.1)*X*paths q (l+2)

theorem close_sub (q : ℤ) (l : ℕ) (x y : State) :
    closeCycle q l (x-y)=closeCycle q l x-closeCycle q l y := by
  simp only [closeCycle, Prod.fst_sub, Prod.snd_sub]
  ring

theorem close_scale (q : ℤ) (l : ℕ) (s : ℤ[X]) (x : State) :
    closeCycle q l (scale s x)=s*closeCycle q l x := by
  simp only [closeCycle, scale]
  ring

theorem close_shift (q : ℤ) (l j : ℕ) : closeCycle q l (iter q j (shift q))=X^2*tailGain q l j := by
  let x := iter q j (shift q)
  have hx : x.1=X*tailS q j := shift_open q j
  have hy : (step q x).1=X*tailS q (j+1) := shift_open q (j+1)
  have bridge : (x.2-x.1)*X=(step q x).1-(C q+X)*x.1 := by
    rw [step_fst]
    ring
  change x.1*bareCycle q l+(x.2-x.1)*X*paths q (l+2)=_
  rw [bridge, hx, hy, pow_two]
  calc
    _ = X*(tailS q j*(bareCycle q l-(C q+X)*paths q (l+2)) + tailS q (j+1)*paths q (l+2)) := by ring
    _ = _ := by rw [← tailGain_identity, mul_assoc]

theorem close_move (q : ℤ) (l j p : ℕ) :
    closeCycle q l (iter q j (step q (star q (p+1))))-
      closeCycle q l (iter q j (star q (p+2))) =
      X^2*(C (p+1 : ℤ)*(C q+X)^p*tailGain q l j) := by
  rw [← close_sub, ← iter_sub, move_leaves, iter_scale, close_scale, close_shift]
  ring

end TransferStates

-- TailScoreBridge
namespace TailScoreBridge

open Polynomial TailPolynomials TransferStates

structure Contribution where
  polynomial : ℤ[X]
  trapped : ℤ

noncomputable def combine (a b : Contribution) : Contribution :=
  ⟨a.polynomial*b.polynomial,
    a.trapped*b.polynomial.coeff 0+a.polynomial.coeff 0*b.trapped⟩

noncomputable def close (q : ℤ) (l : ℕ) (x : State) : Contribution :=
  ⟨closeCycle q l x, epsilon l*((l+1 : ℕ)*(x.1.coeff 0)+x.2.coeff 0)⟩

noncomputable def score (n : ℕ) (c : Contribution) : ℤ :=
  ((n : ℤ)-1)*c.polynomial.coeff 0+c.trapped-(n : ℤ)*correction n c.polynomial

theorem score_eq_actual {n : ℕ} (hn : 0 < n) (h : Fin n → Fin n) (loopless : ∀ i, h i ≠ i) :
    score n ⟨SignedCounts.Q h, SignedCounts.R h⟩ =
      (n : ℤ)*(OMA.S_oeis_a359628.countConn (A359628Reduction.fromForbidden h) : ℤ) :=
  (SignedCounts.count_via_Q_R hn h loopless).symm

theorem tail_move_improves (n : ℕ) (l j p : ℕ) (hn : 4 ≤ n) (long : 0 < j → 5 ≤ n)
    (ext : Contribution) (positive : ∀ k, 0 ≤ ext.polynomial.coeff k) :
    let q : ℤ := (n : ℤ)-1
    let old := close q l (iter q j (step q (star q (p+1))))
    let new := close q l (iter q j (star q (p+2)))
    score n (combine old ext) ≤ score n (combine new ext) := by
  dsimp only
  let q : ℤ := (n : ℤ)-1
  let source := iter q j (step q (star q (p+1)))
  let dest := iter q j (star q (p+2))
  let old := combine (close q l source) ext
  let new := combine (close q l dest) ext
  let leafScale := C (p+1 : ℤ)*(C q+X)^p
  let fullScale := leafScale*ext.polynomial
  have hq : 3 ≤ q := by dsimp [q]; omega
  have scalePos : ∀ k, 0 ≤ fullScale.coeff k :=
    coeffs_mul_nonneg (coeffs_mul_nonneg (coeffs_C_nonneg (by positivity))
      (coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) p)) positive
  have stateDiff : source-dest=scale leafScale (iter q j (shift q)) := by
    change iter q j (step q (star q (p+1)))-iter q j (star q (p+2))=_
    rw [← iter_sub, move_leaves, iter_scale]
  have diff : old.polynomial-new.polynomial=X^2*(fullScale*tailGain q l j) := by
    change closeCycle q l source*ext.polynomial-closeCycle q l dest*ext.polynomial=_
    rw [← sub_mul, show source=iter q j (step q (star q (p+1))) from rfl,
      show dest=iter q j (star q (p+2)) from rfl, close_move]
    dsimp [fullScale, leafScale]
    ring
  have equalConstant : old.polynomial.coeff 0=new.polynomial.coeff 0 := by
    have hz := congrArg (fun P : ℤ[X] => P.coeff 0) diff
    simpa only [coeff_sub, mul_coeff_zero, pow_succ, pow_zero, coeff_one_zero, coeff_X_zero, mul_zero, zero_mul,
      sub_eq_zero] using hz
  have openEqual : source.1.coeff 0=dest.1.coeff 0 := by
    have hz := congrArg (fun x : State => x.1.coeff 0) stateDiff
    simpa only [Prod.fst_sub, coeff_sub, scale, mul_coeff_zero, shift_open, coeff_X_zero,
      zero_mul, mul_zero, sub_eq_zero] using hz
  have closeEqual : (closeCycle q l source).coeff 0=(closeCycle q l dest).coeff 0 := by
    simp only [closeCycle, coeff_add, mul_coeff_zero, coeff_X_zero, mul_zero, zero_mul, add_zero, openEqual]
  have sizeDiff : source.2.coeff 0-dest.2.coeff 0=leafScale.coeff 0*(epsilon j*(q+1)) := by
    have hz := congrArg (fun x : State => x.2.coeff 0) stateDiff
    simpa only [Prod.snd_sub, coeff_sub, scale, mul_coeff_zero, shift_size_at_zero] using hz
  have trapDiff : old.trapped-new.trapped=(epsilon l*epsilon j)*((n : ℤ)*fullScale.coeff 0) := by
    change epsilon l*((l+1 : ℕ)*source.1.coeff 0+source.2.coeff 0)*ext.polynomial.coeff 0+
        (closeCycle q l source).coeff 0*ext.trapped-
        (epsilon l*((l+1 : ℕ)*dest.1.coeff 0+dest.2.coeff 0)*ext.polynomial.coeff 0+
          (closeCycle q l dest).coeff 0*ext.trapped)=_
    rw [openEqual,closeEqual]
    calc
      _ = epsilon l*(source.2.coeff 0-dest.2.coeff 0)*ext.polynomial.coeff 0 := by ring
      _ = _ := by rw [sizeDiff, show fullScale.coeff 0=leafScale.coeff 0*ext.polynomial.coeff 0 from mul_coeff_zero _ _]; dsimp [q]; ring
  have signs : epsilon l*epsilon j ≤ 1 := by unfold epsilon; split_ifs <;> norm_num
  have lost : old.trapped-new.trapped ≤ (n : ℤ)*fullScale.coeff 0 := by
    rw [trapDiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right signs
      (mul_nonneg (Int.natCast_nonneg _) (scalePos 0))
  have enough : fullScale.coeff 0 ≤ correction n old.polynomial-correction n new.polynomial := by
    have h := tail_score n (by omega) q l j hq (by intro hj; have h := long hj; dsimp [q]; omega)
      fullScale old.polynomial new.polynomial scalePos diff (fullScale.coeff 0) 0 (by omega)
    omega
  have payment := mul_le_mul_of_nonneg_left enough (Int.natCast_nonneg n)
  change score n old ≤ score n new
  unfold score
  rw [equalConstant]
  rw [mul_sub] at payment
  omega

end TailScoreBridge

-- DisjointCounts
namespace DisjointCounts

open ComponentWeights DisjointRoots DisjointTraps PartialForest PartialTrap Polynomial TailScoreBridge
open scoped BigOperators Classical

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def rowQ (N : ℤ) (f : α → α) (s : Finset α) : ℤ[X] :=
  if hs : Forest f s then rootsAt N hs else 0

noncomputable def rowR (N : ℤ) (f : α → α) (s : Finset α) : ℤ :=
  if HasOneOrbit f s then (Nat.card {v : α // Trapped f s v} : ℤ)*N^Nat.card (Free s) else 0

private theorem row_constant (N : ℤ) {f : α → α} {s : Finset α} (hs : Forest f s) :
    (rowQ N f s).coeff 0=N^Nat.card (Free s) := by
  simp only [rowQ,dif_pos hs,rootsAt,coeff_eq_elementary,elementary_zero,
    Finset.card_univ,Nat.sub_zero,mul_one,Nat.card_eq_fintype_card]

private theorem zero_traps {f : α → α} {s : Finset α} (hs : Forest f s) :
    Nat.card {v : α // Trapped f s v}=0 := by
  let : IsEmpty {v : α // Trapped f s v} := ⟨fun v => no_trap_iff_forest.mpr hs v.val v.property⟩
  simp

theorem rowQ_split (N : ℤ) (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    rowQ N (Sum.map f g) (s.disjSum t)=rowQ N f s*rowQ N g t := by
  by_cases hf : Forest f s <;> by_cases hg : Forest g t
  · have joined := (forest_disjSum f g s t).mpr ⟨hf,hg⟩
    simp only [rowQ,dif_pos hf,dif_pos hg,dif_pos joined]
    exact rootsAt_disjSum N hf hg joined
  · have no : ¬Forest (Sum.map f g) (s.disjSum t) := fun h => hg ((forest_disjSum f g s t).mp h).2
    simp [rowQ,hf,hg,no]
  · have no : ¬Forest (Sum.map f g) (s.disjSum t) := fun h => hf ((forest_disjSum f g s t).mp h).1
    simp [rowQ,hf,no]
  · have no : ¬Forest (Sum.map f g) (s.disjSum t) := fun h => hf ((forest_disjSum f g s t).mp h).1
    simp [rowQ,hf,no]

theorem rowR_split (N : ℤ) (f : α → α) (g : β → β) (s : Finset α) (t : Finset β) :
    rowR N (Sum.map f g) (s.disjSum t)=
      rowR N f s*(rowQ N g t).coeff 0+(rowQ N f s).coeff 0*rowR N g t := by
  have split := oneOrbit_disjSum f g s t
  by_cases hf : Forest f s <;> by_cases hg : Forest g t
  · have notF : ¬HasOneOrbit f s := fun h => oneOrbit_not_forest h hf
    have notG : ¬HasOneOrbit g t := fun h => oneOrbit_not_forest h hg
    have no : ¬HasOneOrbit (Sum.map f g) (s.disjSum t) := by simp [split,notF,notG]
    simp [rowR,no,notF,notG]
  · have notF : ¬HasOneOrbit f s := fun h => oneOrbit_not_forest h hf
    by_cases h : HasOneOrbit g t
    · have one := split.mpr (Or.inr ⟨hf,h⟩)
      rw [row_constant N hf]
      simp only [rowR,if_pos one,if_pos h,if_neg notF,zero_mul,zero_add,traps_card,
        zero_traps hf,zero_add,free_card,pow_add]
      ring
    · have no : ¬HasOneOrbit (Sum.map f g) (s.disjSum t) := by simp [split,notF,h]
      simp [rowR,no,notF,h]
  · have notG : ¬HasOneOrbit g t := fun h => oneOrbit_not_forest h hg
    by_cases h : HasOneOrbit f s
    · have one := split.mpr (Or.inl ⟨h,hg⟩)
      rw [row_constant N hg]
      simp only [rowR,if_pos one,if_pos h,if_neg notG,mul_zero,add_zero,traps_card,
        zero_traps hg,add_zero,free_card,pow_add]
      ring
    · have no : ¬HasOneOrbit (Sum.map f g) (s.disjSum t) := by simp [split,notG,h]
      simp [rowR,no,notG,h]
  · have no : ¬HasOneOrbit (Sum.map f g) (s.disjSum t) := by simp [split,hf,hg]
    simp [rowR,rowQ,hf,hg,no]

noncomputable def tally (N : ℤ) (f : α → α) : Contribution :=
  ⟨∑ s : Finset α, C ((-1 : ℤ)^s.card)*rowQ N f s,
    ∑ s : Finset α, (-1 : ℤ)^s.card*rowR N f s⟩

private theorem sum_masks {M : Type*} [AddCommMonoid M] (F : Finset (α ⊕ β) → M) :
    (∑ s : Finset (α ⊕ β), F s)=∑ s : Finset α, ∑ t : Finset β, F (s.disjSum t) := by
  calc
    _=∑ p : Finset α × Finset β, F (p.1.disjSum p.2) := by
      apply Finset.sum_equiv (Finset.sumEquiv (α := α) (β := β)).toEquiv
      · simp
      · intro s _
        exact congrArg F (Finset.toLeft_disjSum_toRight (u := s)).symm
    _=_ := by rw [Fintype.sum_prod_type]

theorem tally_split (N : ℤ) (f : α → α) (g : β → β) :
    tally N (Sum.map f g)=combine (tally N f) (tally N g) := by
  change Contribution.mk _ _=Contribution.mk _ _
  rw [Contribution.mk.injEq]
  constructor
  · change (∑ m : Finset (α ⊕ β), C ((-1 : ℤ)^m.card)*rowQ N (Sum.map f g) m)=_
    rw [sum_masks]
    change _=(∑ s : Finset α, C ((-1 : ℤ)^s.card)*rowQ N f s)*
      (∑ t : Finset β, C ((-1 : ℤ)^t.card)*rowQ N g t)
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [rowQ_split,Finset.card_disjSum,pow_add,map_mul]
    ring
  · change (∑ m : Finset (α ⊕ β), (-1 : ℤ)^m.card*rowR N (Sum.map f g) m)=_
    rw [sum_masks]
    simp only [tally,finsetSum_coeff,coeff_C_mul]
    have split (s : Finset α) (t : Finset β) :
        (-1 : ℤ)^(s.disjSum t).card*rowR N (Sum.map f g) (s.disjSum t)=
          ((-1 : ℤ)^s.card*rowR N f s)*((-1 : ℤ)^t.card*(rowQ N g t).coeff 0)+
            ((-1 : ℤ)^s.card*(rowQ N f s).coeff 0)*((-1 : ℤ)^t.card*rowR N g t) := by
      rw [rowR_split,Finset.card_disjSum,pow_add]
      ring
    simp only [split,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Finset α)))
      (t := (Finset.univ : Finset (Finset β)))]

theorem tally_original {n : ℕ} (h : Fin n → Fin n) :
    tally (n : ℤ) h=⟨SignedCounts.Q h,SignedCounts.R h⟩ := by
  have masks : (Finset.univ : Finset (Fin n)).powerset = (Finset.univ : Finset (Finset (Fin n))) := by
    ext s
    simp
  have qrow (s : Finset (Fin n)) : rowQ (n : ℤ) h s=SignedCounts.rowPolynomial h s := by
    by_cases forest : Forest h s
    · simp only [rowQ,SignedCounts.rowPolynomial,dif_pos forest,rootsAt_fin]
    · simp [rowQ,SignedCounts.rowPolynomial,forest]
  have rrow (s : Finset (Fin n)) : rowR (n : ℤ) h s=SignedCounts.rowTrap h s := by
    simp only [rowR,SignedCounts.rowTrap,oneOrbit_fin,Nat.card_eq_fintype_card]
  simp only [tally,SignedCounts.Q,SignedCounts.R,masks,qrow,rrow]

end DisjointCounts

-- FullSelection
namespace FullSelection

open DisjointCounts DisjointRoots DisjointTraps EndomapOrbit Function PartialForest PartialTrap
open scoped BigOperators Classical

variable {α : Type*} {f g : α → α} {s roots : Finset α}

private theorem stays_in_roots (closed : ∀ v ∈ roots, g v ∈ roots) {v : α} (hv : v ∈ roots)
    (k : ℕ) : g^[k] v ∈ roots := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [iterate_succ_apply']; exact closed _ ih

theorem trapped_iff_root (forest : Forest f s) (kept : ∀ v ∈ s, g v = f v)
    (closed : ∀ v ∈ roots, g v ∈ roots) (v : α) :
    Trapped g (s ∪ roots) v ↔ (root forest v).val ∈ roots := by
  let k := (forest v).choose
  have stopping : StopsAt f s v k := (forest v).choose_spec
  have reach : g^[k] v = (root forest v).val := iterate_completion kept stopping.1
  constructor
  · intro trapped
    have member := trapped k
    rw [reach,Finset.mem_union] at member
    exact member.resolve_left (root forest v).property
  · intro into j
    by_cases early : j < k
    · rw [iterate_completion kept (fun i hi => stopping.1 i (hi.trans early))]
      exact Finset.mem_union.mpr (Or.inl (stopping.1 j early))
    · rw [show j=(j-k)+k by omega,iterate_add_apply,reach]
      exact Finset.mem_union.mpr (Or.inr (stays_in_roots closed into (j-k)))

theorem one_trapped_orbit (forest : Forest f s) (kept : ∀ v ∈ s, g v = f v)
    (closed : ∀ v ∈ roots, g v ∈ roots) {c : α} (hc : c ∈ roots)
    (one : ∀ v ∈ roots, Meet g v c) : HasOneOrbit g (s ∪ roots) := by
  refine ⟨c, fun k => Finset.mem_union.mpr (Or.inr (stays_in_roots closed hc k)), ?_⟩
  intro v trapped
  have into := (trapped_iff_root forest kept closed v).mp trapped
  have first : Meet g v (root forest v).val :=
    ⟨(forest v).choose,0,iterate_completion kept (forest v).choose_spec.1⟩
  exact meet_trans first (one _ into)

theorem rowR_closed_roots [Fintype α] (N : ℤ) (forest : Forest f s)
    (kept : ∀ v ∈ s, g v = f v) (closed : ∀ v ∈ roots, g v ∈ roots)
    {c : α} (hc : c ∈ roots) (one : ∀ v ∈ roots, Meet g v c) :
    rowR N g (s ∪ roots) =
      (Nat.card {v : α // (root forest v).val ∈ roots} : ℤ)*N^Nat.card (Free (s ∪ roots)) := by
  have fibers := Equiv.subtypeEquivRight (trapped_iff_root forest kept closed)
  rw [rowR,if_pos (one_trapped_orbit forest kept closed hc one),Nat.card_congr fibers]

theorem card_preimage {γ δ : Type*} [Fintype γ] [Fintype δ] (label : γ → δ) (p : δ → Prop)
    [DecidablePred p] :
    Nat.card {v : γ // p (label v)} =
      ∑ r : {r : δ // p r}, Nat.card {v : γ // label v = r.val} := by
  let target (v : {v : γ // p (label v)}) : {r : δ // p r} := ⟨label v.val,v.property⟩
  let fiber (r : {r : δ // p r}) : {v // target v = r} ≃ {v : γ // label v = r.val} := by
    refine ⟨fun v => ⟨v.val.val,congrArg Subtype.val v.property⟩, ?_, ?_, ?_⟩
    · intro v
      refine ⟨⟨v.val,?_⟩,Subtype.ext v.property⟩
      rw [v.property]
      exact r.property
    · intro v
      rfl
    · intro v
      rfl
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv target),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (fiber r)]

theorem captured_card [Fintype α] (forest : Forest f s) (roots : Finset α) :
    Nat.card {v : α // (root forest v).val ∈ roots} =
      ∑ r : {r : Free s // r.val ∈ roots}, rootSize forest r.val :=
  card_preimage (root forest) (fun r => r.val ∈ roots)

def free_after_closing (s roots : Finset α) : Free (s ∪ roots) ≃ {v : Free s // v.val ∉ roots} where
  toFun v := ⟨⟨v.val,fun h => v.property (Finset.mem_union.mpr (Or.inl h))⟩,
    fun h => v.property (Finset.mem_union.mpr (Or.inr h))⟩
  invFun v := ⟨v.val.val,fun h => (Finset.mem_union.mp h).elim v.val.property v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowR_tallied_roots [Fintype α] (N : ℤ) (forest : Forest f s)
    (kept : ∀ v ∈ s, g v = f v) (closed : ∀ v ∈ roots, g v ∈ roots)
    {c : α} (hc : c ∈ roots) (one : ∀ v ∈ roots, Meet g v c) :
    rowR N g (s ∪ roots) =
      ((∑ r : {r : Free s // r.val ∈ roots}, rootSize forest r.val) : ℤ) *
        N^Nat.card {r : Free s // r.val ∉ roots} := by
  rw [rowR_closed_roots N forest kept closed hc one, captured_card forest roots,
    Nat.card_congr (free_after_closing s roots)]
  simp only [Nat.cast_sum]

end FullSelection

-- OpenRootWeights
namespace OpenRootWeights

open ComponentWeights DisjointRoots PartialForest Polynomial TransferStates
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

noncomputable def otherComponents (N : ℤ) {f : α → α} {s : Finset α}
    (forest : Forest f s) (r : Free s) : ℤ[X] :=
  components (Finset.univ.erase r) N (fun v => (rootSize forest v : ℤ))

noncomputable def otherTwo (N : ℤ) {f : α → α} {s : Finset α}
    (forest : Forest f s) (x y : Free s) : ℤ[X] :=
  components ((Finset.univ.erase x).erase y) N (fun v => (rootSize forest v : ℤ))

noncomputable def row (N : ℤ) (f : α → α) (r : α) (s : Finset α) : State :=
  if hr : r ∉ s then
    if forest : Forest f s then
      let weight := otherComponents N forest ⟨r,hr⟩
      (weight, C (rootSize forest ⟨r,hr⟩ : ℤ)*weight)
    else 0
  else 0

noncomputable def tally (N : ℤ) (f : α → α) (r : α) : State :=
  ∑ s : Finset α, scale (C ((-1 : ℤ)^s.card)) (row N f r s)

theorem close_row (N : ℤ) (f : α → α) (r : α) (s : Finset α) (hr : r ∉ s) :
    C N*(row N f r s).1+X*(row N f r s).2 = DisjointCounts.rowQ N f s := by
  by_cases forest : Forest f s
  · let v : Free s := ⟨r,hr⟩
    let size (w : Free s) := (rootSize forest w : ℤ)
    let weight (w : Free s) := C N+C (size w)*X
    simp only [row, dif_pos hr, dif_pos forest, DisjointCounts.rowQ]
    change C N*(∏ w ∈ Finset.univ.erase v, weight w) +
      X*(C (size v)*(∏ w ∈ Finset.univ.erase v, weight w)) = ∏ w, weight w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    dsimp only [weight]
    ring
  · simp [row,hr,forest,DisjointCounts.rowQ]

theorem otherComponents_disjSum {β : Type*} [Fintype β] (N : ℤ)
    {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    (left : Forest f s) (right : Forest g t) (joined : Forest (Sum.map f g) (s.disjSum t))
    (r : Free s) : otherComponents N joined (freeEquiv s t (.inl r)) =
      otherComponents N left r * rootsAt N right := by
  let label := freeEquiv s t
  let weight (r' : Free (s.disjSum t)) := C N+C (rootSize joined r' : ℤ)*X
  unfold otherComponents rootsAt components
  dsimp only
  calc
    _ = ∏ v ∈ (Finset.univ.erase r).disjSum Finset.univ, weight (label v) := by
      apply Finset.prod_equiv label.symm
      · intro r'
        obtain ⟨v,rfl⟩ := label.surjective r'
        cases v <;> simp [label, (freeEquiv s t).injective.ne_iff]
      · intro v _
        rw [label.apply_symm_apply]
    _ = _ := by
      rw [Finset.prod_disjSum]
      simp only [weight,label,size_inl left right,size_inr left right]

theorem otherComponents_disjSum_both {β : Type*} [Fintype β] (N : ℤ)
    {f : α → α} {g : β → β} {s : Finset α} {t : Finset β}
    (left : Forest f s) (right : Forest g t) (joined : Forest (Sum.map f g) (s.disjSum t))
    (r : Free s) (c : Free t) :
    otherTwo N joined (freeEquiv s t (.inr c)) (freeEquiv s t (.inl r)) =
      otherComponents N left r * otherComponents N right c := by
  let label := freeEquiv s t
  let weight (r' : Free (s.disjSum t)) := C N+C (rootSize joined r' : ℤ)*X
  unfold otherTwo otherComponents components
  dsimp only
  calc
    _ = ∏ v ∈ (Finset.univ.erase r).disjSum (Finset.univ.erase c), weight (label v) := by
      apply Finset.prod_equiv label.symm
      · intro r'
        obtain ⟨v,rfl⟩ := label.surjective r'
        cases v <;> simp [label, (freeEquiv s t).injective.ne_iff]
      · intro v _
        rw [label.apply_symm_apply]
    _ = _ := by
      rw [Finset.prod_disjSum]
      simp only [weight,label,size_inl left right,size_inr left right]

end OpenRootWeights

-- RootMerge
namespace RootMerge

open ComponentWeights DisjointRoots Function OpenRootWeights PartialForest Polynomial
open scoped BigOperators Classical

variable {α : Type*}

noncomputable def addRoot (x : α) (s : Finset α) : Finset α := insert x s

theorem mem_addRoot {v x : α} {s : Finset α} : v ∈ addRoot x s ↔ v = x ∨ v ∈ s :=
  Finset.mem_insert

theorem card_addRoot_of_notMem {x : α} {s : Finset α} (hx : x ∉ s) :
    (addRoot x s).card = s.card+1 := Finset.card_insert_of_notMem hx

noncomputable def redirect (f : α → α) (x y : α) (w : α) : α :=
  if w = x then y else f w

theorem kept {f : α → α} {s : Finset α} {x : α} (hx : x ∉ s) (y : α) :
    ∀ w ∈ s, redirect f x y w = f w := by
  intro w hw
  have diff : w ≠ x := fun h => hx (h ▸ hw)
  exact if_neg diff

private theorem root_value {f : α → α} {s : Finset α} (forest : Forest f s) {v : α}
    {k : ℕ} (stop : StopsAt f s v k) : (root forest v).val = f^[k] v :=
  congrArg (fun j => f^[j] v) (stop_unique (forest v).choose_spec stop)

private theorem stops_congr {f g : α → α} {s : Finset α} {v : α} {k : ℕ}
    (same : ∀ w ∈ s, g w = f w) (stop : StopsAt f s v k) : StopsAt g s v k := by
  constructor
  · intro j hj
    rw [iterate_completion same (fun i hi => stop.1 i (hi.trans hj))]
    exact stop.1 j hj
  · rw [iterate_completion same stop.1]
    exact stop.2

theorem forest_congr {f g : α → α} {s : Finset α} (same : ∀ w ∈ s, g w = f w)
    (forest : Forest f s) : Forest g s :=
  fun v => ⟨(forest v).choose,stops_congr same (forest v).choose_spec⟩

theorem root_congr {f g : α → α} {s : Finset α} (same : ∀ w ∈ s, g w = f w)
    (before : Forest f s) (after : Forest g s) (v : α) : root after v = root before v := by
  apply Subtype.ext
  obtain ⟨k,stop⟩ := before v
  rw [root_value before stop,root_value after (stops_congr same stop),iterate_completion same stop.1]

theorem size_congr {f g : α → α} {s : Finset α} (same : ∀ w ∈ s, g w = f w)
    (before : Forest f s) (after : Forest g s) (r : Free s) :
    rootSize after r = rootSize before r := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro v
  rw [root_congr same before after]

theorem components_congr [Fintype α] {f g : α → α} {s : Finset α} (same : ∀ w ∈ s, g w = f w)
    (before : Forest f s) (after : Forest g s) (N : ℤ) (r : Free s) :
    otherComponents N after r = otherComponents N before r := by
  unfold otherComponents
  simp only [size_congr same before after]

private theorem prefix_mem {f : α → α} {s : Finset α} {v x y : α} {k : ℕ}
    (stop : StopsAt f s v k) (hx : x ∉ s) :
    ∀ i < k, (redirect f x y)^[i] v ∈ addRoot x s := by
  intro i hi
  rw [iterate_completion (kept hx y) (fun j hj => stop.1 j (hj.trans hi))]
  exact Finset.mem_insert_of_mem (stop.1 i hi)

private theorem bypass {f : α → α} {s : Finset α} {v x y : α} {k : ℕ}
    (stop : StopsAt f s v k) (hx : x ∉ s) (other : f^[k] v ≠ x) :
    StopsAt (redirect f x y) (addRoot x s) v k := by
  refine ⟨prefix_mem stop hx,?_⟩
  rw [iterate_completion (kept hx y) stop.1]
  exact fun mem => (Finset.mem_insert.mp mem).elim other stop.2

private theorem followed {f : α → α} {s : Finset α} {v x y : α} {k : ℕ}
    (stop : StopsAt f s v k) (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x)
    (merge : f^[k] v = x) :
    StopsAt (redirect f x y) (addRoot x s) v (k+1) ∧ (redirect f x y)^[k+1] v = y := by
  have first := iterate_completion (kept hx y) stop.1
  have reached : (redirect f x y)^[k] v = x := first.trans merge
  have finish : (redirect f x y)^[k+1] v = y := by
    rw [iterate_succ_apply', reached, redirect, if_pos rfl]
  refine ⟨⟨?_,?_⟩,finish⟩
  · intro i hi
    by_cases eq : i = k
    · rw [eq,reached]
      exact Finset.mem_insert_self _ _
    · exact prefix_mem stop hx i (by omega)
  · rw [finish]
    exact fun mem => (Finset.mem_insert.mp mem).elim different hy

theorem redirect_forest {f : α → α} {s : Finset α} (forest : Forest f s) {x y : α}
    (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x) : Forest (redirect f x y) (addRoot x s) := by
  intro v
  obtain ⟨k,stop⟩ := forest v
  by_cases eq : f^[k] v = x
  · exact ⟨k+1,(followed stop hx hy different eq).1⟩
  · exact ⟨k,bypass stop hx eq⟩

theorem redirect_root {f : α → α} {s : Finset α} (forest : Forest f s) {x y : α}
    (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x)
    (v : α) : (root (redirect_forest forest hx hy different) v).val =
      if (root forest v).val = x then y else (root forest v).val := by
  let after := redirect_forest forest hx hy different
  obtain ⟨k,stop⟩ := forest v
  rw [root_value forest stop]
  by_cases eq : f^[k] v = x
  · rw [if_pos eq,root_value after (followed stop hx hy different eq).1,
      (followed stop hx hy different eq).2]
  · rw [if_neg eq,root_value after (bypass stop hx eq),iterate_completion (kept hx y) stop.1]

def oldFree {s : Finset α} {x : α} (v : Free (addRoot x s)) : Free s :=
  ⟨v.val, fun h => v.property (Finset.mem_insert_of_mem h)⟩

theorem size_unchanged {f : α → α} {s : Finset α} (forest : Forest f s) {x y : α}
    (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x)
    (v : Free (addRoot x s)) (away : v.val ≠ y) :
    rootSize (redirect_forest forest hx hy different) v = rootSize forest (oldFree v) := by
  have ne : v.val ≠ x := fun eq => v.property (Finset.mem_insert.mpr (Or.inl eq))
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro w
  rw [Subtype.ext_iff, Subtype.ext_iff, redirect_root forest hx hy different]
  change ((if (root forest w).val = x then y else (root forest w).val) = v.val) ↔ _ = v.val
  by_cases eq : (root forest w).val = x
  · simp [eq, Ne.symm away, Ne.symm ne]
  · simp [eq]

theorem size_joined [Finite α] {f : α → α} {s : Finset α} (forest : Forest f s) {x y : α}
    (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x) :
    rootSize (redirect_forest forest hx hy different)
        ⟨y, fun mem => (Finset.mem_insert.mp mem).elim different hy⟩ =
      rootSize forest ⟨x,hx⟩ + rootSize forest ⟨y,hy⟩ := by
  let P (w : α) := root forest w = ⟨x,hx⟩
  let Q (w : α) := root forest w = ⟨y,hy⟩
  have disjoint : Disjoint P Q := fun _ hP hQ w hw =>
    different (congrArg Subtype.val ((hQ w hw).symm.trans (hP w hw)))
  have rearrange := subtypeOrEquiv P Q disjoint
  rw [rootSize, rootSize, rootSize, ← Nat.card_sum, ← Nat.card_congr rearrange]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro w
  rw [Subtype.ext_iff, redirect_root forest hx hy different]
  change ((if (root forest w).val = x then y else (root forest w).val) = y) ↔
    root forest w = ⟨x,hx⟩ ∨ root forest w = ⟨y,hy⟩
  simp only [Subtype.ext_iff]
  by_cases eq : (root forest w).val = x <;> simp [eq]

theorem otherComponents_joined [Fintype α] (N : ℤ) {f : α → α} {s : Finset α}
    (forest : Forest f s) {x y : α} (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x) :
    otherComponents N (redirect_forest forest hx hy different)
        ⟨y, fun mem => (Finset.mem_insert.mp mem).elim different hy⟩ =
      otherTwo N forest ⟨x,hx⟩ ⟨y,hy⟩ := by
  let target : Free (addRoot x s) := ⟨y,fun mem => (Finset.mem_insert.mp mem).elim different hy⟩
  have away {r : Free (addRoot x s)} (hr : r ∈ Finset.univ.erase target) : r.val ≠ y :=
    fun eq => (Finset.mem_erase.mp hr).1 (Subtype.ext eq)
  unfold otherComponents otherTwo components
  dsimp only
  apply Finset.prod_bij (fun r _ => oldFree r)
  · intro a ha
    change a ∈ Finset.univ.erase target at ha
    have neX : (oldFree a : Free s) ≠ ⟨x,hx⟩ := fun eq =>
      a.property (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val eq)))
    have neY : (oldFree a : Free s) ≠ ⟨y,hy⟩ := fun eq => away ha (congrArg Subtype.val eq)
    simp [neX,neY]
  · intro a _ b _ eq
    exact Subtype.ext (congrArg (fun v : Free s => v.val) eq)
  · intro r hr
    obtain ⟨neY,hr⟩ := Finset.mem_erase.mp hr
    have neX := (Finset.mem_erase.mp hr).1
    let r' : Free (addRoot x s) := ⟨r.val, fun mem =>
      (Finset.mem_insert.mp mem).elim (fun eq => neX (Subtype.ext eq)) r.property⟩
    refine ⟨r', Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩, rfl⟩
    exact fun eq => neY (Subtype.ext (congrArg (fun v : Free (addRoot x s) => v.val) eq))
  · intro a ha
    change a ∈ Finset.univ.erase target at ha
    rw [size_unchanged forest hx hy different a (away ha)]

theorem closed_row_joined [Fintype α] (N : ℤ) {f : α → α} {s : Finset α}
    (forest : Forest f s) {x y : α} (hx : x ∉ s) (hy : y ∉ s) (different : y ≠ x) :
    DisjointCounts.rowQ N (redirect f x y) (addRoot x s) =
      (C N + C ((rootSize forest ⟨x,hx⟩ : ℤ) + (rootSize forest ⟨y,hy⟩ : ℤ)) * X) *
        otherTwo N forest ⟨x,hx⟩ ⟨y,hy⟩ := by
  have openAfter : y ∉ addRoot x s := fun mem => (mem_addRoot.mp mem).elim different hy
  have after := redirect_forest forest hx hy different
  rw [← close_row N (redirect f x y) y (addRoot x s) openAfter]
  simp only [row,dif_pos openAfter,dif_pos after]
  rw [otherComponents_joined N forest hx hy different,size_joined forest hx hy different]
  simp only [Nat.cast_add,map_add]
  ring

theorem closed_row_separate [Fintype α] (N : ℤ) {f : α → α} {s : Finset α}
    (forest : Forest f s) (x y : Free s) (different : y ≠ x) :
    DisjointCounts.rowQ N f s =
      (C N + C (rootSize forest x : ℤ)*X) * (C N + C (rootSize forest y : ℤ)*X) *
        otherTwo N forest x y := by
  let weight (v : Free s) := C N+C (rootSize forest v : ℤ)*X
  simp only [DisjointCounts.rowQ,dif_pos forest,rootsAt,otherTwo,components]
  change (∏ v, weight v) = weight x*weight y*(∏ v ∈ (Finset.univ.erase x).erase y, weight v)
  have selected : y ∈ (Finset.univ : Finset (Free s)).erase x := by simp [different]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← Finset.mul_prod_erase _ _ selected]
  ring

end RootMerge

-- PathEdges
namespace PathEdges

open DisjointRoots PartialForest RootMerge
open scoped BigOperators Classical

variable {α : Type*}

noncomputable def activate (selected : α → Bool) :
    α → List α → ((α → α) × Finset α) → ((α → α) × Finset α)
  | _, [], state => state
  | x, y::rest, (f,s) =>
    if selected x then activate selected y rest (redirect f x y, addRoot x s)
    else activate selected y rest (f,s)

noncomputable def follow (selected : α → Bool) : α → List α → α → α
  | _, [], v => v
  | x, y::rest, v => follow selected y rest (if selected x ∧ v = x then y else v)

def IsPath (h : α → α) : α → List α → Prop
  | _, [] => True
  | x, y::rest => h x = y ∧ IsPath h y rest

noncomputable def selectedMask (selected : α → Bool) : α → List α → Finset α
  | _, [] => ∅
  | x, y::rest => if selected x then addRoot x (selectedMask selected y rest)
    else selectedMask selected y rest

private theorem remainingFree {x : α} {tail : List α} {s : Finset α}
    (different : x ∉ tail) (free : ∀ w ∈ tail, w ∉ s) :
    ∀ w ∈ tail, w ∉ addRoot x s := by
  intro w hw added
  exact (mem_addRoot.mp added).elim (fun eq => different (eq ▸ hw)) (free w hw)

theorem forest_chain (selected : α → Bool) (x : α) (tail : List α)
    {f : α → α} {s : Finset α} (forest : Forest f s) (distinct : (x::tail).Nodup)
    (free : ∀ w ∈ x::tail, w ∉ s) :
    Forest (activate selected x tail (f,s)).1 (activate selected x tail (f,s)).2 := by
  induction tail generalizing x f s with
  | nil => exact forest
  | cons y rest ih =>
    have different := (List.nodup_cons.mp distinct).1
    have nodup := (List.nodup_cons.mp distinct).2
    have freeTail (v) (hv : v ∈ y::rest) : v ∉ s := free v (List.mem_cons_of_mem _ hv)
    have corner : y ≠ x := fun eq => different (eq ▸ List.mem_cons_self)
    by_cases flag : selected x = true
    · simp only [activate,if_pos flag]
      exact ih y (redirect_forest forest (free x List.mem_cons_self) (freeTail y List.mem_cons_self) corner)
        nodup (remainingFree different freeTail)
    · simp only [activate,if_neg flag]
      exact ih y forest nodup freeTail

theorem root_chain (selected : α → Bool) (x : α) (tail : List α)
    {f g : α → α} {s t : Finset α} (forest : Forest f s) (finished : Forest g t)
    (distinct : (x::tail).Nodup) (free : ∀ w ∈ x::tail, w ∉ s)
    (result : activate selected x tail (f,s) = (g,t)) (v : α) :
    (root finished v).val = follow selected x tail (root forest v).val := by
  induction tail generalizing x f s with
  | nil =>
    change (f,s) = (g,t) at result
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj result
    rfl
  | cons y rest ih =>
    have different := (List.nodup_cons.mp distinct).1
    have nodup := (List.nodup_cons.mp distinct).2
    have freeTail (w) (hw : w ∈ y::rest) : w ∉ s := free w (List.mem_cons_of_mem _ hw)
    have corner : y ≠ x := fun eq => different (eq ▸ List.mem_cons_self)
    by_cases flag : selected x = true
    · simp only [activate,if_pos flag] at result
      have step := redirect_forest forest (free x List.mem_cons_self) (freeTail y List.mem_cons_self) corner
      rw [ih y step nodup (remainingFree different freeTail) result]
      rw [redirect_root forest (free x List.mem_cons_self) (freeTail y List.mem_cons_self) corner]
      simp [follow,flag]
    · simp only [activate,if_neg flag] at result
      rw [ih y forest nodup freeTail result]
      simp [follow,flag]

theorem activation_mask (selected : α → Bool) (x : α) (tail : List α) (f : α → α) (s : Finset α) :
    (activate selected x tail (f,s)).2 = s ∪ selectedMask selected x tail := by
  induction tail generalizing x f s with
  | nil => simp [activate,selectedMask]
  | cons y rest ih =>
    by_cases flag : selected x = true
    · simp only [activate,selectedMask,if_pos flag,ih]
      ext v
      simp only [Finset.mem_union,mem_addRoot]
      tauto
    · simp only [activate,selectedMask,if_neg flag,ih]

theorem activation_kept (selected : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v) :
    ∀ v ∈ (activate selected x tail (f,s)).2, (activate selected x tail (f,s)).1 v = h v := by
  induction tail generalizing x f s with
  | nil => exact kept
  | cons y rest ih =>
    change h x = y ∧ IsPath h y rest at path
    by_cases flag : selected x = true
    · simp only [activate,if_pos flag]
      apply ih y path.2
      intro v mem
      by_cases eq : v=x
      · subst v
        simp [redirect,path.1]
      · exact (if_neg eq).trans (kept v ((mem_addRoot.mp mem).resolve_left eq))
    · simp only [activate,if_neg flag]
      exact ih y path.2 kept

theorem mem_selectedMask (selected : α → Bool) (x : α) (tail : List α) (v : α) :
    v ∈ selectedMask selected x tail ↔ v ∈ (x::tail).dropLast ∧ selected v = true := by
  induction tail generalizing x with
  | nil => simp [selectedMask]
  | cons y rest ih =>
    by_cases equal : v=x
    · subst v
      cases flag : selected x <;> simp [selectedMask,mem_addRoot,flag,ih]
    · cases flag : selected x <;> simp [selectedMask,mem_addRoot,flag,ih,equal]

theorem matches_of_get (h : α → α) (x : α) (tail : List α)
    (steps : ∀ i j : Fin (x::tail).length, j.val=i.val+1 → h ((x::tail).get i) = (x::tail).get j) :
    IsPath h x tail := by
  induction tail generalizing x with
  | nil => trivial
  | cons y rest ih =>
    change h x = y ∧ IsPath h y rest
    refine ⟨?_,ih y ?_⟩
    · simpa using steps ⟨0,by simp⟩ ⟨1,by simp⟩ rfl
    · intro i j adj
      exact steps i.succ j.succ (by simpa using adj)

theorem path_map {β : Type*} (e : α → β) {f : α → α} {g : β → β}
    (commutes : ∀ v, g (e v) = e (f v)) (x : α) (tail : List α) (path : IsPath f x tail) :
    IsPath g (e x) (tail.map e) := by
  induction tail generalizing x with
  | nil => trivial
  | cons y rest ih =>
    change f x = y ∧ IsPath f y rest at path
    exact ⟨(commutes x).trans (congrArg e path.1), ih y path.2⟩

private theorem map_addRoot {β : Type*} (e : α ↪ β) (x : α) (s : Finset α) :
    (addRoot x s).map e = addRoot (e x) (s.map e) := by
  ext v
  simp only [Finset.mem_map, mem_addRoot]
  constructor
  · rintro ⟨w,eq | member,rfl⟩
    · exact Or.inl (congrArg e eq)
    · exact Or.inr ⟨w,member,rfl⟩
  · rintro (rfl | ⟨w,member,rfl⟩)
    · exact ⟨x,Or.inl rfl,rfl⟩
    · exact ⟨w,Or.inr member,rfl⟩

theorem selectedMask_map {β : Type*} (e : α ↪ β) (selected : β → Bool) (x : α) (tail : List α) :
    selectedMask selected (e x) (tail.map e) = (selectedMask (fun v => selected (e v)) x tail).map e := by
  induction tail generalizing x with
  | nil => simp [selectedMask]
  | cons y rest ih =>
    by_cases flag : selected (e x) = true
    · simp only [List.map_cons,selectedMask,if_pos flag,ih,map_addRoot]
    · simp only [List.map_cons,selectedMask,if_neg flag,ih]

theorem root_target (selected : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (forest : Forest f s)
    (actual : Forest h (activate selected x tail (f,s)).2)
    (distinct : (x::tail).Nodup) (free : ∀ w ∈ x::tail, w ∉ s)
    (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v) (v : α) :
    (root actual v).val = follow selected x tail (root forest v).val := by
  have computed := forest_chain selected x tail forest distinct free
  have same := activation_kept selected x tail path kept
  rw [root_congr (fun w hw => (same w hw).symm) computed actual]
  exact root_chain selected x tail forest computed distinct free rfl v

theorem target_fibers [Fintype α] (selected : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (forest : Forest f s)
    (actual : Forest h (activate selected x tail (f,s)).2)
    (distinct : (x::tail).Nodup) (free : ∀ w ∈ x::tail, w ∉ s)
    (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v)
    (r : Free (activate selected x tail (f,s)).2) :
    rootSize actual r = ∑ b : {b : Free s // follow selected x tail b.val = r.val}, rootSize forest b.val := by
  calc
    _ = Nat.card {v : α // follow selected x tail (root forest v).val = r.val} := by
      apply Nat.card_congr (Equiv.subtypeEquivRight _)
      intro v
      rw [Subtype.ext_iff, root_target selected x tail forest actual distinct free path kept]
    _ = _ := FullSelection.card_preimage (root forest) (fun b => follow selected x tail b.val = r.val)

theorem follow_outside (selected : α → Bool) (x : α) (tail : List α) {v : α}
    (outside : v ∉ x::tail) : follow selected x tail v = v := by
  induction tail generalizing x with
  | nil => rfl
  | cons y rest ih =>
    have head : v ≠ x := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    have later : v ∉ y::rest := fun mem => outside (List.mem_cons_of_mem x mem)
    simp only [follow,head,and_false,if_false]
    exact ih y later

theorem follow_append_at_cut (selected : α → Bool) (x y : α) (left right : List α) (v : α)
    (cut : selected ((x::left).getLast (by simp)) = false) :
    follow selected x (left ++ y::right) v =
      follow selected y right (follow selected x left v) := by
  induction left generalizing x v with
  | nil =>
    change selected x = false at cut
    simp [follow,cut]
  | cons a tail ih =>
    change selected ((a::tail).getLast (by simp)) = false at cut
    simp only [List.cons_append,follow]
    exact ih a _ cut

theorem follow_selected_block (selected : α → Bool) (x : α) (tail : List α)
    (distinct : (x::tail).Nodup) (all : ∀ a ∈ (x::tail).dropLast, selected a=true)
    {v : α} (mem : v ∈ x::tail) :
    follow selected x tail v = (x::tail).getLast (by simp) := by
  induction tail generalizing x v with
  | nil => simpa [follow] using mem
  | cons y rest ih =>
    have flag := all x (by simp)
    have tailSelected (a) (allowed : a ∈ (y::rest).dropLast) : selected a = true := by
      apply all a
      simpa only [List.dropLast_cons_cons] using List.mem_cons_of_mem x allowed
    have shifted : (if v=x then y else v) ∈ y::rest := by
      by_cases same : v=x
      · simp [same]
      · simpa [same] using (List.mem_cons.mp mem).resolve_left same
    change follow selected y rest (if selected x ∧ v=x then y else v) =
      (y::rest).getLast (by simp)
    simpa only [flag, true_and] using ih y (List.nodup_cons.mp distinct).2 tailSelected shifted

end PathEdges

-- CycleTransfer
namespace CycleTransfer

open Polynomial TailPolynomials TransferStates

abbrev WeightMatrix := Matrix (Fin 2) (Fin 2) ℤ[X]

noncomputable def vertex (q : ℤ) (x : State) : WeightMatrix :=
  !![C q*x.1+X*x.2, -X*x.2; x.1, -x.1]

noncomputable def base (q : ℤ) : WeightMatrix := vertex q unitRoot

noncomputable def mark : WeightMatrix := !![1,-1;0,0]

noncomputable def traceParameter (q : ℤ) : ℤ[X] := C (q-1)+X

theorem base_square (q : ℤ) : base q * base q =
    traceParameter q • base q + C q • (1 : WeightMatrix) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [base,vertex,unitRoot,traceParameter,Matrix.mul_apply,Fin.sum_univ_two,
      smul_eq_mul,map_sub] <;> ring

theorem power_recur (q : ℤ) (k : ℕ) : (base q)^(k+2) =
    traceParameter q • (base q)^(k+1)+C q • (base q)^k := by
  calc
    _ = (base q)^k*(base q*base q) := by rw [pow_add,pow_two]
    _ = _ := by
      rw [base_square,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,pow_succ]

theorem trace_recur (q : ℤ) (start : WeightMatrix) (k : ℕ) :
    Matrix.trace (start*(base q)^(k+2)) =
      traceParameter q*Matrix.trace (start*(base q)^(k+1))+
        C q*Matrix.trace (start*(base q)^k) := by
  rw [power_recur,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul]
  rfl

theorem base_trace (q : ℤ) : Matrix.trace (base q) = traceParameter q := by
  simp [base,vertex,unitRoot,Matrix.trace,Fin.sum_univ_two,traceParameter,map_sub]
  ring

theorem mark_trace : Matrix.trace mark = 1 := by
  simp [mark,Matrix.trace,Fin.sum_univ_two]

theorem mark_mul_trace (q : ℤ) : Matrix.trace (mark*base q) = traceParameter q := by
  simp [mark,base,vertex,unitRoot,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
    traceParameter,map_sub]
  ring

theorem mark_power_trace (q : ℤ) (k : ℕ) :
    Matrix.trace (mark*(base q)^k) = paths q (k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [paths] using mark_trace
  | one => simpa [paths,traceParameter] using mark_mul_trace q
  | more k h₀ h₁ => rw [trace_recur,h₀,h₁]; rfl

theorem base_trace_recur (q : ℤ) (k : ℕ) :
    Matrix.trace ((base q)^(k+2)) =
      traceParameter q*Matrix.trace ((base q)^(k+1))+C q*Matrix.trace ((base q)^k) := by
  simpa only [one_mul] using trace_recur q (1 : WeightMatrix) k

theorem base_power_trace (q : ℤ) (k : ℕ) :
    Matrix.trace ((base q)^(k+1)) = paths q (k+2)+C q*paths q k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [base_trace,paths,traceParameter]
  | one =>
    have h := base_trace_recur q 0
    simp only [Nat.zero_add,pow_zero,pow_one,base_trace,Matrix.trace_one,Fintype.card_fin] at h
    rw [h]
    simp [paths,traceParameter]
    ring
  | more k h₀ h₁ =>
    rw [base_trace_recur q (k+1),h₀,h₁]
    have p₂ : paths q (k+2) = traceParameter q*paths q (k+1)+C q*paths q k := rfl
    have p₄ : paths q (k+4) = traceParameter q*paths q (k+3)+C q*paths q (k+2) := rfl
    rw [p₄,p₂]
    ring

theorem vertex_linear (q : ℤ) (x : State) :
    vertex q x = x.1 • base q + ((x.2-x.1)*X) • mark := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [vertex,base,unitRoot,mark,smul_eq_mul] <;> ring

theorem close_trace (q : ℤ) (l : ℕ) (x : State) :
    Matrix.trace (vertex q x*(base q)^(l+1))-x.1*C (2*epsilon l) = closeCycle q l x := by
  rw [vertex_linear,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul, ← pow_succ', base_power_trace, mark_power_trace]
  simp only [smul_eq_mul,closeCycle,bareCycle]
  ring

end CycleTransfer

-- CycleCuts
namespace CycleCuts

open CycleTransfer Polynomial TransferStates

noncomputable def closed (q : ℤ) (x : State) : ℤ[X] := C (q+1)*x.1+X*x.2

noncomputable def selected (x : State) : WeightMatrix := !![-x.1,-X*x.2;0,-x.1]

noncomputable def cut (q : ℤ) (x : State) : WeightMatrix := !![closed q x,0;x.1,0]

noncomputable def join (x y : State) : State := (x.1*y.1,x.2*y.1+x.1*y.2)

theorem vertex_split (q : ℤ) (x : State) : vertex q x = selected x + cut q x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vertex,selected,cut,closed,map_add] <;> ring

theorem selected_cut (q : ℤ) (x y : State) :
    selected x * cut q y = (-1 : ℤ[X]) • cut q (join x y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [selected,cut,closed,join,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem selected_selected (x y : State) :
    selected x * selected y = (-1 : ℤ[X]) • selected (join x y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [selected,join,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem cut_cut (q : ℤ) (x y : State) : cut q x * cut q y = closed q y • cut q x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cut,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem cut_trace (q : ℤ) (x : State) : Matrix.trace (cut q x) = closed q x := by
  simp [cut,Matrix.trace,Fin.sum_univ_two]

theorem selected_trace (x : State) : Matrix.trace (selected x) = -(2*x.1) := by
  simp [selected,Matrix.trace,Fin.sum_univ_two]
  ring

theorem run_cut (q : ℤ) (xs : List State) (last : State) :
    (xs.map selected).prod * cut q last =
      ((-1 : ℤ[X])^xs.length) • cut q (xs.foldr join last) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.foldr_cons,mul_assoc]
    rw [ih,Matrix.mul_smul,selected_cut,smul_smul,pow_succ]

theorem run_selected (xs : List State) (last : State) :
    (xs.map selected).prod * selected last =
      ((-1 : ℤ[X])^xs.length) • selected (xs.foldr join last) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.foldr_cons,mul_assoc]
    rw [ih,Matrix.mul_smul,selected_selected,smul_smul,pow_succ]

theorem run_cut_trace (q : ℤ) (xs : List State) (last : State) :
    Matrix.trace ((xs.map selected).prod * cut q last) =
      (-1 : ℤ[X])^xs.length * closed q (xs.foldr join last) := by
  rw [run_cut,Matrix.trace_smul,cut_trace]
  rfl

theorem run_selected_trace (xs : List State) (last : State) :
    Matrix.trace ((xs.map selected).prod * selected last) =
      (-1 : ℤ[X])^(xs.length+1) * (2*(xs.foldr join last).1) := by
  rw [run_selected,Matrix.trace_smul,selected_trace,pow_succ]
  simp only [smul_eq_mul]
  ring

theorem cut_product (q : ℤ) (first : State) (rest : List State) :
    cut q first * (rest.map (cut q)).prod = (rest.map (closed q)).prod • cut q first := by
  induction rest with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← mul_assoc,cut_cut,Matrix.smul_mul,ih,smul_smul]

theorem cut_product_trace (q : ℤ) (first : State) (rest : List State) :
    Matrix.trace (cut q first*(rest.map (cut q)).prod) =
      closed q first*(rest.map (closed q)).prod := by
  rw [cut_product,Matrix.trace_smul,cut_trace,smul_eq_mul,mul_comm]

abbrev Block := List State × State

noncomputable def blockMatrix (q : ℤ) (b : Block) : WeightMatrix :=
  (b.1.map selected).prod * cut q b.2

noncomputable def blockState (b : Block) : State := b.1.foldr join b.2

noncomputable def blockSign (b : Block) : ℤ[X] := (-1 : ℤ[X])^b.1.length

theorem blocks_product (q : ℤ) (blocks : List Block) :
    (blocks.map (blockMatrix q)).prod =
      (blocks.map blockSign).prod • ((blocks.map blockState).map (cut q)).prod := by
  induction blocks with
  | nil => simp
  | cons b tail ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [show blockMatrix q b = blockSign b • cut q (blockState b) from run_cut q b.1 b.2,
      ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem blocks_trace (q : ℤ) (first : Block) (rest : List Block) :
    Matrix.trace (((first :: rest).map (blockMatrix q)).prod) =
      ((first :: rest).map blockSign).prod * (((first :: rest).map blockState).map (closed q)).prod := by
  rw [blocks_product,Matrix.trace_smul]
  simp only [List.map_cons,List.prod_cons,cut_product_trace]
  rfl

end CycleCuts

-- RingMask
namespace RingMask

open CycleCuts CycleTransfer Polynomial TransferStates

abbrev Tagged (α : Type*) := α × Bool
abbrev BlockOf (α : Type*) := List α × α

def expandBlock {α : Type*} (b : BlockOf α) : List (Tagged α) :=
  (b.1.map (fun x => (x,true))) ++ [(b.2,false)]

def expand {α : Type*} (blocks : List (BlockOf α)) : List (Tagged α) := blocks.flatMap expandBlock

def group {α : Type*} : List (Tagged α) → Option (List (BlockOf α))
  | [] => some []
  | (x,false)::tail => (group tail).map (fun rest => ([],x)::rest)
  | (x,true)::tail =>
    match group tail with
    | some ((leading,last)::rest) => some ((x::leading,last)::rest)
    | _ => none

theorem group_expands {α : Type*} {word : List (Tagged α)} {blocks : List (BlockOf α)}
    (grouped : group word = some blocks) :
    expand blocks = word := by
  induction word generalizing blocks with
  | nil => simp only [group, Option.some.injEq] at grouped; subst blocks; rfl
  | cons head tail ih =>
    obtain ⟨x,selected⟩ := head
    cases selected with
    | false =>
      cases state : group tail with
      | none => simp [group,state] at grouped
      | some rest =>
        simp only [group,state,Option.map_some,Option.some.injEq] at grouped
        subst blocks
        change (x,false) :: expand rest = (x,false) :: tail
        rw [ih state]
    | true =>
      cases state : group tail with
      | none => simp [group,state] at grouped
      | some rest =>
        cases rest with
        | nil => simp [group,state] at grouped
        | cons b rest =>
          rcases b with ⟨leading,last⟩
          simp only [group,state,Option.some.injEq] at grouped
          subst blocks
          change (x,true) :: expand ((leading,last)::rest) = (x,true) :: tail
          rw [ih state]

theorem group_ends_with_cut {α : Type*} (leading : List (Tagged α)) (last : α) :
    ∃ (first : BlockOf α) (rest : List (BlockOf α)), group (leading ++ [(last,false)]) = some (first::rest) := by
  induction leading with
  | nil => exact ⟨([],last),[],rfl⟩
  | cons x leading ih =>
    obtain ⟨⟨init,final⟩,rest,found⟩ := ih
    rcases x with ⟨v,flag⟩
    cases flag with
    | false => exact ⟨([],v),(init,final)::rest,by simp [group,found]⟩
    | true => exact ⟨(v::init,final),rest,by simp [group,found]⟩

noncomputable def weight (q : ℤ) (letter : Tagged State) : WeightMatrix :=
  if letter.2 then selected letter.1 else cut q letter.1

theorem expand_matrices (q : ℤ) (blocks : List Block) :
    ((expand blocks).map (weight q)).prod = (blocks.map (blockMatrix q)).prod := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    have single : ((expandBlock b).map (weight q)).prod = blockMatrix q b := by
      simp [expandBlock,blockMatrix,weight,List.map_map,Function.comp_def]
    change ((expandBlock b ++ expand rest).map (weight q)).prod = _
    rw [List.map_append,List.prod_append,single,ih,List.map_cons,List.prod_cons]

theorem cut_trace (q : ℤ) (leading : List (Tagged State)) (last : State) :
    ∃ (first : Block) (rest : List Block), group (leading ++ [(last,false)]) = some (first::rest) ∧
      Matrix.trace (((leading ++ [(last,false)]).map (weight q)).prod) =
        ((first::rest).map blockSign).prod * (((first::rest).map blockState).map (closed q)).prod := by
  obtain ⟨first,rest,decomposition⟩ := group_ends_with_cut leading last
  refine ⟨first,rest,decomposition,?_⟩
  rw [← group_expands decomposition, expand_matrices, blocks_trace]

theorem block_flags {α : Type*} (select : α → Bool) {nodes : List α} {blocks : List (BlockOf α)}
    (reconstruct : expand blocks = nodes.map (fun v => (v,select v))) {b : BlockOf α} (inList : b ∈ blocks) :
    (∀ v ∈ b.1, select v = true) ∧ select b.2 = false := by
  have indicator (v : α) (flag : Bool) (member : (v,flag) ∈ expandBlock b) : select v = flag := by
    have full : (v,flag) ∈ expand blocks := List.mem_flatMap.mpr ⟨b,inList,member⟩
    rw [reconstruct] at full
    obtain ⟨a,_,eq⟩ := List.mem_map.mp full
    obtain ⟨rfl,equality⟩ := Prod.mk.inj eq
    exact equality
  refine ⟨?_,indicator b.2 false (by simp [expandBlock])⟩
  intro v mem
  exact indicator v true (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,mem,rfl⟩)))

end RingMask

-- RingBlocks
namespace RingBlocks

open PathEdges RingMask

variable {α : Type*}

def blockVertices (b : BlockOf α) : List α := b.1 ++ [b.2]

def vertices (blocks : List (BlockOf α)) : List α := blocks.flatMap blockVertices

theorem nodes_of_expand (blocks : List (BlockOf α)) :
    (expand blocks).map Prod.fst = vertices blocks := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    change ((expandBlock b ++ expand rest).map Prod.fst) = blockVertices b ++ vertices rest
    rw [List.map_append, ih]
    simp [expandBlock, blockVertices, List.map_map, Function.comp_def]

theorem exists_blocks (selected : α → Bool) (first : α) (rest : List α)
    (cut : selected ((first::rest).getLast (by simp)) = false) :
    ∃ (b : BlockOf α) (bs : List (BlockOf α)),
      expand (b::bs) = (first::rest).map (fun v => (v,selected v)) := by
  let init := (first::rest).dropLast
  let last := (first::rest).getLast (by simp)
  obtain ⟨b,bs,h⟩ := group_ends_with_cut (init.map (fun v => (v,selected v))) last
  refine ⟨b,bs,(group_expands h).trans ?_⟩
  have same := congrArg (List.map (fun v => (v,selected v)))
    (List.dropLast_concat_getLast (l := first::rest) (by simp))
  simpa only [init,last,List.map_append,List.map_cons,List.map_nil,cut] using same

theorem mem_cut_iff (selected : α → Bool) {nodes : List α} {blocks : List (BlockOf α)}
    (reconstruct : expand blocks = nodes.map (fun v => (v,selected v))) (v : α) :
    v ∈ blocks.map Prod.snd ↔ v ∈ nodes ∧ selected v = false := by
  have tag : v ∈ nodes ∧ selected v = false ↔ (v,false) ∈ expand blocks := by
    rw [reconstruct]
    constructor
    · rintro ⟨mem,flag⟩
      exact List.mem_map.mpr ⟨v,mem,by simp [flag]⟩
    · intro mem
      obtain ⟨w,hw,same⟩ := List.mem_map.mp mem
      obtain ⟨rfl,flag⟩ := Prod.mk.inj same
      exact ⟨hw,flag⟩
  rw [tag]
  constructor
  · intro mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact List.mem_flatMap.mpr ⟨b,hb,by simp [expandBlock]⟩
  · intro mem
    obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp mem
    have eq : b.2 = v := by simpa [expandBlock, eq_comm] using inside
    exact List.mem_map.mpr ⟨b,hb,eq⟩

noncomputable def followList (selected : α → Bool) : List α → α → α
  | [] => id
  | head :: tail => follow selected head tail

theorem followList_outside (selected : α → Bool) (nodes : List α) {v : α}
    (absent : v ∉ nodes) : followList selected nodes v = v := by
  cases nodes with
  | nil => rfl
  | cons head tail => exact follow_outside selected head tail absent

theorem followList_on_block (selected : α → Bool) (b : BlockOf α)
    (distinct : (blockVertices b).Nodup) (all : ∀ a ∈ b.1, selected a = true)
    {v : α} (mem : v ∈ blockVertices b) : followList selected (blockVertices b) v = b.2 := by
  cases h : blockVertices b with
  | nil => simp [h] at mem
  | cons head tail =>
    rw [h] at distinct mem
    have last : (head::tail).getLast (by simp) = b.2 := by
      simp [← h, blockVertices]
    have init : (head::tail).dropLast = b.1 := by rw [← h]; simp [blockVertices]
    simpa only [followList, last] using
      follow_selected_block selected head tail distinct (fun a ha => all a (init ▸ ha)) mem

theorem followList_append (selected : α → Bool) (b : BlockOf α) (rest : List α)
    (cut : selected b.2 = false) (v : α) :
    followList selected (blockVertices b ++ rest) v =
      followList selected rest (followList selected (blockVertices b) v) := by
  cases rest with
  | nil => simp [followList]
  | cons head tail =>
    cases eq : blockVertices b with
    | nil => simp [blockVertices] at eq
    | cons first left =>
      have last : (first::left).getLast (by simp) = b.2 := by
        simp [← eq, blockVertices]
      simpa only [eq, List.cons_append, followList] using
        follow_append_at_cut selected first head left tail v (last.symm ▸ cut)

theorem followList_through_blocks (selected : α → Bool) (blocks : List (BlockOf α))
    (distinct : (vertices blocks).Nodup)
    (flags : ∀ b ∈ blocks, (∀ v ∈ b.1, selected v = true) ∧ selected b.2 = false)
    {b : BlockOf α} (inBlocks : b ∈ blocks) {v : α} (inBlock : v ∈ blockVertices b) :
    followList selected (vertices blocks) v = b.2 := by
  induction blocks with
  | nil => simp at inBlocks
  | cons first rest ih =>
    change (blockVertices first ++ vertices rest).Nodup at distinct
    obtain ⟨headNodup, tailNodup, apart⟩ := List.nodup_append.mp distinct
    have properties := flags first List.mem_cons_self
    change followList selected (blockVertices first ++ vertices rest) v = b.2
    rw [followList_append selected first (vertices rest) properties.2]
    rcases List.mem_cons.mp inBlocks with eq | member
    · subst b
      have last : first.2 ∈ blockVertices first := by simp [blockVertices]
      rw [followList_on_block selected first headNodup properties.1 inBlock]
      exact followList_outside selected _ (fun mem => apart _ last _ mem rfl)
    · have tailMem : v ∈ vertices rest := List.mem_flatMap.mpr ⟨b, member, inBlock⟩
      rw [followList_outside selected _ (fun mem => apart _ mem _ tailMem rfl)]
      exact ih tailNodup (fun c hc => flags c (List.mem_cons_of_mem first hc)) member

theorem cut_sublist (blocks : List (BlockOf α)) :
    List.Sublist (blocks.map Prod.snd) (vertices blocks) := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    change List.Sublist (first.2 :: (rest.map Prod.snd)) (blockVertices first ++ vertices rest)
    exact (List.sublist_append_right first.1 [first.2]).append ih

theorem block_sublist {blocks : List (BlockOf α)} {b : BlockOf α} (belongs : b ∈ blocks) :
    List.Sublist (blockVertices b) (vertices blocks) := by
  induction blocks with
  | nil => simp at belongs
  | cons first rest ih =>
    change List.Sublist (blockVertices b) (blockVertices first ++ vertices rest)
    rcases List.mem_cons.mp belongs with eq | next
    · subst b
      exact List.sublist_append_left _ _
    · exact (ih next).trans (List.sublist_append_right _ _)

theorem followList_fiber (selected : α → Bool) (blocks : List (BlockOf α))
    (distinct : (vertices blocks).Nodup)
    (flags : ∀ b ∈ blocks, (∀ v ∈ b.1, selected v = true) ∧ selected b.2 = false)
    {b : BlockOf α} (inBlocks : b ∈ blocks) {v : α} :
    followList selected (vertices blocks) v = b.2 ↔ v ∈ blockVertices b := by
  refine ⟨fun eq => ?_, followList_through_blocks selected blocks distinct flags inBlocks⟩
  have last : b.2 ∈ blockVertices b := by simp [blockVertices]
  by_cases mem : v ∈ vertices blocks
  · obtain ⟨c, belongs, inC⟩ := List.mem_flatMap.mp mem
    have same : c.2 = b.2 :=
      (followList_through_blocks selected blocks distinct flags belongs inC).symm.trans eq
    have injective := distinct.sublist (cut_sublist blocks)
    have cb : c = b := List.inj_on_of_nodup_map injective belongs inBlocks same
    simpa only [cb] using inC
  · rw [followList_outside selected _ mem] at eq
    simpa only [eq] using last

theorem followList_fiber_outside (selected : α → Bool) (blocks : List (BlockOf α))
    (distinct : (vertices blocks).Nodup)
    (flags : ∀ b ∈ blocks, (∀ v ∈ b.1, selected v = true) ∧ selected b.2 = false)
    {r v : α} (outside : r ∉ vertices blocks) :
    followList selected (vertices blocks) v = r ↔ v = r := by
  constructor
  · intro eq
    by_cases mem : v ∈ vertices blocks
    · obtain ⟨b, belongs, inBlock⟩ := List.mem_flatMap.mp mem
      have same := (followList_through_blocks selected blocks distinct flags belongs inBlock).symm.trans eq
      apply False.elim
      apply outside
      rw [← same]
      exact List.mem_flatMap.mpr ⟨b, belongs, by simp [blockVertices]⟩
    · simpa only [followList_outside selected _ mem] using eq
  · rintro rfl
    exact followList_outside selected _ outside

end RingBlocks

-- RingBlockWeights
namespace RingBlockWeights

open CycleCuts Polynomial RingBlocks RingMask TransferStates
open scoped BigOperators Classical

variable {α : Type*}

noncomputable def stateOf (size : ℕ) : State := (1,C size)

theorem join_sizes (first second : ℕ) :
    join (stateOf first) (stateOf second) = stateOf (first + second) := by
  simp [join,stateOf]

noncomputable def sizedBlock (size : α → ℕ) (b : BlockOf α) : Block :=
  (b.1.map (fun v => stateOf (size v)),stateOf (size b.2))

theorem state_by_size (size : α → ℕ) (b : BlockOf α) :
    blockState (sizedBlock size b) = stateOf ((b.1.map size).sum + size b.2) := by
  rcases b with ⟨nodes,last⟩
  induction nodes with
  | nil => simp [sizedBlock,blockState]
  | cons v nodes ih =>
    change join (stateOf (size v)) (blockState (sizedBlock size (nodes,last))) =
      stateOf (size v + (nodes.map size).sum + size last)
    rw [ih,join_sizes,Nat.add_assoc]

theorem closed_by_size (q : ℤ) (size : α → ℕ) (b : BlockOf α)
    (nodup : (blockVertices b).Nodup) :
    closed q (blockState (sizedBlock size b)) =
      C (q+1) + C ((∑ v ∈ (blockVertices b).toFinset, size v : ℕ) : ℤ)*X := by
  rw [state_by_size, List.sum_toFinset _ nodup]
  simp [blockVertices,closed,stateOf,List.sum_append,mul_comm]

theorem expand_sized (size : α → ℕ) (blocks : List (BlockOf α)) :
    expand (blocks.map (sizedBlock size)) =
      (expand blocks).map (fun p => (stateOf (size p.1),p.2)) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change expandBlock (sizedBlock size b) ++ expand (bs.map (sizedBlock size)) =
      (expandBlock b ++ expand bs).map _
    rw [List.map_append,ih]
    simp [expandBlock,sizedBlock,List.map_map,Function.comp_def]

private theorem sign_by_count (size : α → ℕ) (blocks : List (BlockOf α)) :
    ((blocks.map (sizedBlock size)).map blockSign).prod =
      (-1 : ℤ[X])^((expand blocks).countP Prod.snd) := by
  induction blocks with
  | nil => simp [RingMask.expand]
  | cons b bs ih =>
    change blockSign (sizedBlock size b) * ((bs.map (sizedBlock size)).map blockSign).prod =
      (-1 : ℤ[X])^((expandBlock b ++ expand bs).countP Prod.snd)
    rw [ih, List.countP_append, pow_add]
    simp [expandBlock,blockSign,sizedBlock,Function.comp_def]

theorem sign_of_mask (size : α → ℕ) (nodes : List α) (blocks : List (BlockOf α)) (active : Finset α)
    (distinct : nodes.Nodup) (inside : active ⊆ nodes.toFinset)
    (rebuild : expand blocks = nodes.map (fun v => (v,decide (v ∈ active)))) :
    ((blocks.map (sizedBlock size)).map blockSign).prod = C ((-1 : ℤ)^active.card) := by
  rw [sign_by_count, rebuild, List.countP_map]
  have selected : nodes.toFinset.filter (fun v => v ∈ active) = active := by
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact @inside v
  have card := distinct.card_eq_countP (P := fun v => v ∈ active)
  rw [selected] at card
  change (-1 : ℤ[X])^(nodes.countP (fun v => decide (v ∈ active))) = _
  rw [← card, map_pow]
  simp

theorem tagged_trace (q : ℤ) (size : α → ℕ) (isSelected : α → Bool) (nodes : List α)
    (first : BlockOf α) (rest : List (BlockOf α))
    (rebuild : expand (first::rest) = nodes.map (fun v => (v,isSelected v))) :
    Matrix.trace ((nodes.map (fun v => weight q (stateOf (size v),isSelected v))).prod) =
      (((first::rest).map (sizedBlock size)).map blockSign).prod *
        ((((first::rest).map (sizedBlock size)).map blockState).map (closed q)).prod := by
  have word : expand ((first::rest).map (sizedBlock size)) =
      nodes.map (fun v => (stateOf (size v),isSelected v)) := by
    rw [expand_sized,rebuild,List.map_map]
    rfl
  calc
    _ = Matrix.trace (((expand ((first::rest).map (sizedBlock size))).map (weight q)).prod) := by
      rw [word,List.map_map]
      rfl
    _ = Matrix.trace ((((first::rest).map (sizedBlock size)).map (blockMatrix q)).prod) := by
      rw [expand_matrices]
    _ = _ := blocks_trace q (sizedBlock size first) (rest.map (sizedBlock size))

end RingBlockWeights

-- SingleCycle
namespace SingleCycle

open ComponentWeights DisjointCounts DisjointRoots DisjointTraps EndomapOrbit Function
open PartialForest PartialTrap Polynomial
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

def VisitsAll (f : α → α) : Prop := ∀ u v, ∃ k : ℕ, f^[k] u = v

theorem forest_proper {f : α → α} (cycle : VisitsAll f) {s : Finset α} (proper : s ≠ Finset.univ) :
    Forest f s := by
  obtain ⟨outside,absent⟩ : ∃ v, v ∉ s := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  apply no_trap_iff_forest.mp
  intro v trap
  obtain ⟨k,hit⟩ := cycle v outside
  exact absent (hit ▸ trap k)

theorem full_rowQ (N : ℤ) (f : α → α) (w : α) : rowQ N f Finset.univ = 0 := by
  have no : ¬Forest f Finset.univ := by
    intro forest
    obtain ⟨k,stop⟩ := forest w
    exact stop.2 (Finset.mem_univ _)
  simp [rowQ,no]

theorem full_rowR (N : ℤ) (f : α → α) (w : α) (cycle : VisitsAll f) :
    rowR N f Finset.univ = Fintype.card α := by
  have every (v : α) : Trapped f Finset.univ v := fun _ => Finset.mem_univ _
  have one : HasOneOrbit f Finset.univ := by
    refine ⟨w,every w,?_⟩
    intro v _
    obtain ⟨k,hit⟩ := cycle v w
    exact ⟨k,0,hit⟩
  have count := Nat.card_congr (Equiv.subtypeUnivEquiv every)
  letI : IsEmpty (Free (Finset.univ : Finset α)) := ⟨fun v => v.property (Finset.mem_univ _)⟩
  rw [rowR,if_pos one,count]
  simp [Nat.card_eq_fintype_card]

theorem tallyR (N : ℤ) (f : α → α) (w : α) (cycle : VisitsAll f) :
    (tally N f).trapped = (-1 : ℤ)^Fintype.card α * Fintype.card α := by
  change (∑ s : Finset α, (-1 : ℤ)^s.card * rowR N f s) = _
  rw [Finset.sum_eq_single (Finset.univ : Finset α)]
  · rw [Finset.card_univ,full_rowR N f w cycle]
  · intro s _ proper
    have forest := forest_proper cycle proper
    have no : ¬ HasOneOrbit f s := fun h => oneOrbit_not_forest h forest
    simp [rowR,no]
  · simp

private theorem free_count (s : Finset α) : Fintype.card (Free s) = Fintype.card α - s.card := by
  have e : Free s ≃ ↥(sᶜ : Finset α) := Equiv.subtypeEquivRight (fun v => by simp)
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl]

private theorem rowQ_constant (N : ℤ) {f : α → α} {s : Finset α} (forest : Forest f s) :
    (rowQ N f s).coeff 0 = N^(Fintype.card α-s.card) := by
  simp only [rowQ,dif_pos forest,rootsAt,coeff_eq_elementary,elementary_zero,Finset.card_univ,
    Nat.sub_zero,mul_one,free_count]

theorem tallyQ_constant (N : ℤ) (f : α → α) (w : α) (cycle : VisitsAll f) :
    (tally N f).polynomial.coeff 0 = (N-1)^Fintype.card α-(-1 : ℤ)^Fintype.card α := by
  let a (s : Finset α) : ℤ := (-1 : ℤ)^s.card*N^(Fintype.card α-s.card)
  let b (s : Finset α) : ℤ := (-1 : ℤ)^s.card*(rowQ N f s).coeff 0
  have all : (∑ s, a s) = (N-1)^Fintype.card α := by
    simpa [a,Finset.prod_const,Finset.card_compl,sub_eq_add_neg,add_comm] using
      (Fintype.prod_add (fun _ : α => (-1 : ℤ)) (fun _ => N)).symm
  have diff : (∑ s, a s)-(∑ s, b s) = (-1 : ℤ)^Fintype.card α := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Finset.univ : Finset α)]
    · simp [a,b,full_rowQ N f w]
    · intro s _ proper
      have forest := forest_proper cycle proper
      simp [a,b,rowQ_constant N forest]
    · simp
  have coeff : (tally N f).polynomial.coeff 0 = ∑ s, b s := by
    change ((∑ s : Finset α, C ((-1 : ℤ)^s.card)*rowQ N f s) : ℤ[X]).coeff 0 = _
    simp only [finsetSum_coeff,coeff_C_mul,b]
  rw [coeff]
  rw [all] at diff
  omega

end SingleCycle

-- CycleCoordinates
namespace CycleCoordinates

open Function SingleCycle

variable {α : Type*} [Fintype α] (f : α → α)

theorem period_pos (injective : Injective f) (w : α) : 0 < minimalPeriod f w :=
  minimalPeriod_pos_of_mem_periodicPts (injective.mem_periodicPts w)

noncomputable def index (injective : Injective f) (visits : VisitsAll f) (w : α) :
    Fin (minimalPeriod f w) ≃ α := by
  let walk (i : Fin (minimalPeriod f w)) := f^[i.val] w
  refine Equiv.ofBijective walk ⟨?_,?_⟩
  · intro i j same
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt same)
  · intro v
    obtain ⟨k,hit⟩ := visits w v
    refine ⟨⟨k % minimalPeriod f w, Nat.mod_lt _ (period_pos f injective w)⟩,?_⟩
    change f^[k % minimalPeriod f w] w = v
    rw [iterate_mod_minimalPeriod_eq,hit]

theorem period_card (injective : Injective f) (visits : VisitsAll f) (w : α) :
    minimalPeriod f w = Fintype.card α := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (index f injective visits w)

theorem successor (injective : Injective f) (visits : VisitsAll f) (w : α)
    (j : Fin (minimalPeriod f w)) :
    f (index f injective visits w j) = index f injective visits w
      ⟨(j.val+1) % minimalPeriod f w, Nat.mod_lt _ (period_pos f injective w)⟩ := by
  change f (f^[j.val] w) = f^[(j.val+1) % minimalPeriod f w] w
  rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']

theorem successor_no_wrap (injective : Injective f) (visits : VisitsAll f) (w : α)
    (j : Fin (minimalPeriod f w)) (next : j.val+1 < minimalPeriod f w) :
    f (index f injective visits w j) = index f injective visits w ⟨j.val+1,next⟩ := by
  rw [successor f injective visits w j]
  exact congrArg (index f injective visits w) (Fin.ext (Nat.mod_eq_of_lt next))

noncomputable def lastIndex (injective : Injective f) (w : α) : Fin (minimalPeriod f w) :=
  ⟨minimalPeriod f w-1,by have pos := period_pos f injective w; omega⟩

theorem last_after_cut (injective : Injective f) (visits : VisitsAll f) (x : α) :
    index f injective visits (f x) (lastIndex f injective (f x)) = x := by
  let m := minimalPeriod f (f x)
  have pos : 0 < m := period_pos f injective (f x)
  change f^[m-1] (f x) = x
  apply injective
  rw [← iterate_succ_apply' f (m-1) (f x), show (m-1).succ=m by omega]
  exact iterate_minimalPeriod

theorem last_unselected (injective : Injective f) (visits : VisitsAll f) {x : α} {s : Finset α}
    (cut : x ∉ s) : lastIndex f injective (f x) ∉ (s.map (index f injective visits (f x)).symm.toEmbedding) := by
  intro last
  obtain ⟨v,selected,eq⟩ := Finset.mem_map.mp last
  let order := index f injective visits (f x)
  have equality : v = x := by
    calc
      v = order (order.symm v) := (order.apply_symm_apply _).symm
      _ = order (lastIndex f injective (f x)) := congrArg order eq
      _ = x := last_after_cut f injective visits x
  exact cut (equality ▸ selected)

end CycleCoordinates

-- RingOrder
namespace RingOrder

open Function PathEdges SingleCycle
open scoped Classical

variable {α : Type*} [Fintype α]

theorem linear_order (f : α → α) (injective : Injective f) (visits : VisitsAll f) (cut : α) :
    ∃ (nodes : List α) (nonempty : nodes ≠ []), nodes.Nodup ∧ (∀ v, v ∈ nodes) ∧
      nodes.head nonempty = f cut ∧ nodes.getLast nonempty = cut ∧
      ∀ i j : Fin nodes.length, j.val=i.val+1 → f (nodes.get i) = nodes.get j := by
  let order := CycleCoordinates.index f injective visits (f cut)
  have nonempty : List.ofFn order ≠ [] := by
    intro empty
    exact (Nat.ne_of_gt (CycleCoordinates.period_pos f injective (f cut))) (List.ofFn_eq_nil_iff.mp empty)
  refine ⟨List.ofFn order,nonempty,List.nodup_ofFn_ofInjective order.injective,?_,?_,?_,?_⟩
  · intro v
    exact List.mem_ofFn.mpr (order.surjective v)
  · rw [List.head_ofFn nonempty]
    rfl
  · rw [List.getLast_ofFn nonempty]
    exact CycleCoordinates.last_after_cut f injective visits cut
  · intro i j adjacent
    have ilt : i.val < minimalPeriod f (f cut) := by simpa only [List.length_ofFn] using i.isLt
    have jlt : j.val < minimalPeriod f (f cut) := by simpa only [List.length_ofFn] using j.isLt
    have next : i.val+1 < minimalPeriod f (f cut) := adjacent ▸ jlt
    simp only [List.get_ofFn]
    exact (CycleCoordinates.successor_no_wrap f injective visits (f cut) ⟨i.val,ilt⟩ next).trans
      (congrArg order (Fin.ext adjacent.symm))

theorem selected_path (f : α → α) (injective : Injective f) (visits : VisitsAll f)
    (mask : Finset α) {cut : α} (absent : cut ∉ mask) :
    ∃ (first : α) (rest : List α), (first::rest).Nodup ∧ IsPath f first rest ∧
      (∀ v, v ∈ first::rest) ∧ (first::rest).getLast (by simp) = cut ∧
      selectedMask (fun v => decide (v ∈ mask)) first rest = mask := by
  obtain ⟨nodes,nonempty,nodup,every,_,last,steps⟩ := linear_order f injective visits cut
  cases nodes with
  | nil => exact (nonempty rfl).elim
  | cons first rest =>
    refine ⟨first,rest,nodup,matches_of_get f first rest steps,every,last,?_⟩
    ext v
    rw [mem_selectedMask,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun included => ⟨?_,included⟩⟩
    have different : v ≠ cut := fun eq => absent (eq ▸ included)
    have inside := every v
    rw [← List.dropLast_append_getLast nonempty, last,List.mem_append,List.mem_singleton] at inside
    exact inside.resolve_right different

end RingOrder

-- RootRing
namespace RootRing

open Function PartialForest PathEdges RootMerge SingleCycle
open scoped Classical

variable {α : Type*} [Fintype α]

def restrict (g : α → α) (core : Finset α) (closed : ∀ v ∈ core, g v ∈ core) : ↥core → ↥core :=
  fun v => ⟨g v.val,closed v.val v.property⟩

theorem selected_roots_path (g : α → α) (core active : Finset α) (closed : ∀ v ∈ core, g v ∈ core)
    (injective : Injective (restrict g core closed)) (visits : VisitsAll (restrict g core closed))
    (inside : active ⊆ core) {cut : α} (onCore : cut ∈ core) (absent : cut ∉ active) :
    ∃ (first : α) (rest : List α), (first::rest).Nodup ∧ IsPath g first rest ∧
      (∀ v, v ∈ first::rest ↔ v ∈ core) ∧ (first::rest).getLast (by simp) = cut ∧
      selectedMask (fun v => decide (v ∈ active)) first rest = active := by
  letI : DecidableEq ↥core := fun a b => Classical.propDecidable (a = b)
  let inner := (Finset.univ : Finset ↥core).filter (fun v => v.val ∈ active)
  have cutAbsent : (⟨cut,onCore⟩ : ↥core) ∉ inner := by simpa [inner] using absent
  obtain ⟨first,rest,nodup,follows,every,last,selection⟩ :=
    RingOrder.selected_path (restrict g core closed) injective visits inner cutAbsent
  let e : ↥core ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have sameChoice : (fun v : ↥core => decide (e v ∈ active)) = (fun v : ↥core => decide (v ∈ inner)) := by
    funext v
    simp [inner,e]
  have projects : inner.map e = active := by
    ext v
    constructor
    · intro mem
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp mem
      exact (Finset.mem_filter.mp hw).2
    · intro mem
      exact Finset.mem_map.mpr ⟨⟨v,inside mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,rfl⟩
  have lift := selectedMask_map e (fun v => decide (v ∈ active)) first rest
  have innerSelection : selectedMask (fun v : ↥core => decide (e v ∈ active)) first rest = inner :=
    (congrArg (fun choose => selectedMask choose first rest) sameChoice).trans selection
  have outerSelection := (lift.trans (congrArg (Finset.map e) innerSelection)).trans projects
  refine ⟨e first,rest.map e,nodup.map e.injective,path_map e (fun _ => rfl) first rest follows,
    ?_,?_,outerSelection⟩
  · intro v
    change v ∈ (first::rest).map e ↔ v ∈ core
    constructor
    · intro member
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
      exact w.property
    · intro member
      exact List.mem_map.mpr ⟨⟨v,member⟩,every _,rfl⟩
  · change ((first::rest).map e).getLast (by simp) = cut
    rw [List.getLast_map, last]
    rfl

theorem forest_on_cut {f g : α → α} {s core active : Finset α} (forest : Forest f s)
    (kept : ∀ v ∈ s, g v = f v) (openRoots : ∀ v ∈ core, v ∉ s)
    (closed : ∀ v ∈ core, g v ∈ core)
    (injective : Injective (restrict g core closed)) (visits : VisitsAll (restrict g core closed))
    (inside : active ⊆ core) {cut : α} (onCore : cut ∈ core) (absent : cut ∉ active) :
    Forest g (s ∪ active) := by
  obtain ⟨first,rest,nodup,path,isRoot,_,selected⟩ :=
    selected_roots_path g core active closed injective visits inside onCore absent
  let pick (v : α) := decide (v ∈ active)
  let result := activate pick first rest (f,s)
  have mask : result.2 = s ∪ active := by
    change (activate pick first rest (f,s)).2 = _
    rw [activation_mask,selected]
  have computed : Forest result.1 result.2 := forest_chain pick first rest forest nodup
    (fun v mem => openRoots v ((isRoot v).mp mem))
  have agrees : ∀ v ∈ result.2, g v = result.1 v := fun v mem =>
    (activation_kept pick first rest path (fun w hw => (kept w hw).symm) v mem).symm
  simpa only [mask] using forest_congr agrees computed

end RootRing

-- RingRow
namespace RingRow

open CycleCuts DisjointRoots PartialForest PathEdges Polynomial RingBlocks RingMask TransferStates
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

noncomputable def openSize {f : α → α} {s : Finset α} (forest : Forest f s) (v : α) : ℕ :=
  if hv : v ∉ s then rootSize forest ⟨v,hv⟩ else 0

theorem size_at_cut (selected : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (after : Forest h (activate selected x tail (f,s)).2)
    (nodup : (x::tail).Nodup) (free : ∀ v ∈ x::tail, v ∉ s)
    (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v)
    (blocks : List (BlockOf α)) (rebuild : expand blocks = (x::tail).map (fun v => (v, selected v)))
    {b : BlockOf α} (belongs : b ∈ blocks)
    (r : Free (activate selected x tail (f,s)).2) (cut : r.val = b.2) :
    rootSize after r = ∑ v ∈ (blockVertices b).toFinset, openSize before v := by
  classical
  have nodes : vertices blocks = x::tail := by
    rw [← nodes_of_expand, rebuild, List.map_map]
    exact List.map_id _
  have flags (b) (mem : b ∈ blocks) := block_flags selected rebuild mem
  have newNodup : (vertices blocks).Nodup := by rwa [nodes]
  have fiber (v : α) : (follow selected x tail v = r.val) ↔ v ∈ blockVertices b := by
    rw [cut]
    simpa only [nodes, followList] using followList_fiber selected blocks newNodup flags belongs (v := v)
  have base (v : α) (mem : v ∈ blockVertices b) : v ∉ s := by
    apply free
    rw [← nodes]
    exact List.mem_flatMap.mpr ⟨b,belongs,mem⟩
  rw [target_fibers selected x tail before after nodup free path kept r]
  let label : {u : Free s // follow selected x tail u.val = r.val} ≃ {v : α // v ∈ blockVertices b} :=
    ⟨fun u => ⟨u.val.val, (fiber _).mp u.property⟩,
      fun v => ⟨⟨v.val, base v.val v.property⟩, (fiber _).mpr v.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑ v : {v : α // v ∈ blockVertices b}, openSize before v.val := by
      apply Fintype.sum_equiv label
      intro u
      change rootSize before u.val = openSize before u.val.val
      simp [openSize, u.val.property]
    _ = _ := (Finset.sum_subtype _ (fun v => List.mem_toFinset) (openSize before)).symm

theorem size_outside (selected : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (after : Forest h (activate selected x tail (f,s)).2)
    (nodup : (x::tail).Nodup) (free : ∀ v ∈ x::tail, v ∉ s)
    (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v)
    (blocks : List (BlockOf α)) (rebuild : expand blocks = (x::tail).map (fun v => (v, selected v)))
    (r : Free (activate selected x tail (f,s)).2) (outside : r.val ∉ x::tail) :
    rootSize after r = openSize before r.val := by
  classical
  have nodes : vertices blocks = x::tail := by
    rw [← nodes_of_expand, rebuild, List.map_map]
    exact List.map_id _
  have flags (b) (mem : b ∈ blocks) := block_flags selected rebuild mem
  have newNodup : (vertices blocks).Nodup := by rwa [nodes]
  have old : r.val ∉ s := fun mem => r.property
    ((congrArg (fun t : Finset α => r.val ∈ t) (activation_mask selected x tail f s)).mpr
      (Finset.mem_union_left _ mem))
  have fiber (v : α) : (follow selected x tail v = r.val) ↔ v = r.val := by
    have out : r.val ∉ vertices blocks := by rwa [nodes]
    simpa only [nodes, followList] using followList_fiber_outside selected blocks newNodup flags out (v := v)
  rw [target_fibers selected x tail before after nodup free path kept r]
  let label : {u : Free s // follow selected x tail u.val = r.val} ≃ PUnit.{1} :=
    ⟨fun _ => PUnit.unit, fun _ => ⟨⟨r.val,old⟩,(fiber _).mpr rfl⟩,
      fun u => Subtype.ext (Subtype.ext ((fiber _).mp u.property).symm),
      fun _ => rfl⟩
  calc
    _ = ∑ _ : PUnit.{1}, openSize before r.val := by
      apply Fintype.sum_equiv label
      intro u
      have same := (fiber _).mp u.property
      calc
        rootSize before u.val = openSize before u.val.val := by simp [openSize, u.val.property]
        _ = openSize before r.val := congrArg (openSize before) same
    _ = _ := by simp

end RingRow

-- RingForestWeights
namespace RingForestWeights

open ComponentWeights CycleCuts DisjointRoots PartialForest PathEdges Polynomial
open RingBlocks RingBlockWeights RingMask RingRow
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

noncomputable def factor (N : ℤ) (size : ℕ) : ℤ[X] := C N + C (size : ℤ) * X

noncomputable def outsideFactor (N : ℤ) {f : α → α} {s : Finset α}
    (before : Forest f s) (nodes : List α) : ℤ[X] :=
  ∏ r ∈ Finset.univ.filter (fun r : Free s => r.val ∉ nodes), factor N (rootSize before r)

theorem roots_by_blocks (N : ℤ) (pick : α → Bool) (x : α) (tail : List α)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (after : Forest h (activate pick x tail (f,s)).2)
    (distinct : (x::tail).Nodup) (free : ∀ v ∈ x::tail, v ∉ s)
    (path : IsPath h x tail) (kept : ∀ v ∈ s, f v = h v)
    (lastOmitted : pick ((x::tail).getLast (by simp)) = false)
    (blocks : List (BlockOf α)) (rebuild : expand blocks = (x::tail).map (fun v => (v,pick v))) :
    rootsAt N after = outsideFactor N before (x::tail) *
      (blocks.map (fun b => factor N (∑ v ∈ (blockVertices b).toFinset, openSize before v))).prod := by
  classical
  let nodes := x::tail
  let mask := (activate pick x tail (f,s)).2
  have maskEq : mask = s ∪ selectedMask pick x tail := activation_mask pick x tail f s
  have allNodes : vertices blocks = nodes := by
    rw [← nodes_of_expand,rebuild,List.map_map]
    exact List.map_id _
  have cutNodup : (blocks.map Prod.snd).Nodup :=
    List.Sublist.nodup (cut_sublist blocks) (allNodes.symm ▸ distinct)
  have nodesNodup := cutNodup.of_map Prod.snd
  have newFree (v : α) (old : v ∉ s) (noSelection : v ∉ selectedMask pick x tail) :
      v ∉ mask := by
    rw [maskEq,Finset.mem_union]
    exact fun hs => hs.elim old noSelection
  have oldFree (v : α) (new : v ∉ mask) : v ∉ s :=
    fun mem => new (maskEq ▸ Finset.mem_union_left _ mem)
  have noPick (v : α) (new : v ∉ mask) (on : v ∈ nodes) : pick v = false := by
    by_contra flag
    have yes : pick v = true := by simpa only [Bool.not_eq_false] using flag
    have diff : v ≠ nodes.getLast (by simp [nodes]) := by
      intro eq
      exact Bool.false_ne_true (lastOmitted.symm.trans (congrArg pick eq.symm |>.trans yes))
    have init : v ∈ nodes.dropLast := by
      have part := on
      rw [← List.dropLast_concat_getLast (l := nodes) (by simp [nodes]),List.mem_append,List.mem_singleton] at part
      exact part.resolve_right diff
    exact new (maskEq ▸ Finset.mem_union_right _ ((mem_selectedMask pick x tail v).mpr ⟨init,yes⟩))
  let off₀ := (Finset.univ : Finset (Free s)).filter (fun r => r.val ∉ nodes)
  let off₁ := (Finset.univ : Finset (Free mask)).filter (fun r => r.val ∉ nodes)
  let on₁ := (Finset.univ : Finset (Free mask)).filter (fun r => r.val ∈ nodes)
  let outside (r : Free s) (hr : r ∈ off₀) : Free mask :=
    ⟨r.val, newFree r.val r.property (fun mem =>
      (Finset.mem_filter.mp hr).2 (List.mem_of_mem_dropLast ((mem_selectedMask pick x tail r.val).mp mem).1))⟩
  have offEq : (∏ r ∈ off₀, factor N (rootSize before r)) =
      ∏ r ∈ off₁, factor N (rootSize after r) := by
    refine Finset.prod_bij outside ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
    · intro r _ t _ eq
      exact Subtype.ext (congrArg (fun v : Free mask => v.val) eq)
    · intro r hr
      let old : Free s := ⟨r.val,oldFree r.val r.property⟩
      exact ⟨old,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩,rfl⟩
    · intro r hr
      have sizeEq := size_outside pick x tail before after distinct free path kept blocks rebuild
        (outside r hr) (Finset.mem_filter.mp hr).2
      change rootSize after (outside r hr) = openSize before r.val at sizeEq
      rw [sizeEq]
      simp [openSize,r.property]
  let cutRoot (b : BlockOf α) (mem : b ∈ blocks.toFinset) : Free mask := by
    have cut := block_flags pick rebuild (List.mem_toFinset.mp mem)
    have on : b.2 ∈ nodes := by
      rw [← allNodes]
      exact List.mem_flatMap.mpr ⟨b,List.mem_toFinset.mp mem,by simp [blockVertices]⟩
    exact ⟨b.2,newFree _ (free _ on) (fun hs =>
      Bool.false_ne_true (cut.2.symm.trans ((mem_selectedMask pick x tail b.2).mp hs).2))⟩
  have onEq : (∏ b ∈ blocks.toFinset, factor N (∑ v ∈ (blockVertices b).toFinset, openSize before v)) =
      ∏ r ∈ on₁, factor N (rootSize after r) := by
    refine Finset.prod_bij cutRoot ?_ ?_ ?_ ?_
    · intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change b.2 ∈ nodes
      rw [← allNodes]
      exact List.mem_flatMap.mpr ⟨b,List.mem_toFinset.mp hb,by simp [blockVertices]⟩
    · intro b hb c hc eq
      exact List.inj_on_of_nodup_map cutNodup (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc)
        (congrArg Subtype.val eq)
    · intro r hr
      have on := (Finset.mem_filter.mp hr).2
      have tagged := (mem_cut_iff pick rebuild r.val).mpr ⟨on,noPick r.val r.property on⟩
      obtain ⟨b,belongs,eq⟩ := List.mem_map.mp tagged
      exact ⟨b,List.mem_toFinset.mpr belongs,Subtype.ext eq⟩
    · intro b hb
      rw [size_at_cut pick x tail before after distinct free path kept blocks rebuild
        (List.mem_toFinset.mp hb) (cutRoot b hb) rfl]
  unfold rootsAt components outsideFactor
  rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ (fun r : Free mask => r.val ∈ nodes)]
  change (∏ r ∈ off₁, factor N (rootSize after r)) * (∏ r ∈ on₁, factor N (rootSize after r)) = _
  rw [← offEq, ← onEq, List.prod_toFinset _ nodesNodup]

end RingForestWeights

-- RingMaskSum
namespace RingMaskSum

open CycleCuts CycleTransfer Polynomial RingMask
open scoped BigOperators Classical

variable {α : Type*}

noncomputable def matrixProduct (q : ℤ) (state : α → TransferStates.State)
    (nodes : List α) (active : Finset α) : WeightMatrix :=
  (nodes.map (fun v => weight q (state v,decide (v ∈ active)))).prod

set_option maxHeartbeats 1000000 in
theorem expand_masks (q : ℤ) (state : α → TransferStates.State)
    (nodes : List α) (distinct : nodes.Nodup) :
    (nodes.map (fun v => vertex q (state v))).prod =
      ∑ active ∈ nodes.toFinset.powerset, matrixProduct q state nodes active := by
  classical
  induction nodes with
  | nil => simp [matrixProduct]
  | cons x tail ih =>
    obtain ⟨notTail,tailDistinct⟩ := List.nodup_cons.mp distinct
    have absent : x ∉ tail.toFinset := fun mem => notTail (List.mem_toFinset.mp mem)
    have omitted :
        (∑ mask ∈ tail.toFinset.powerset, cut q (state x) * matrixProduct q state tail mask) =
          ∑ mask ∈ tail.toFinset.powerset, matrixProduct q state (x::tail) mask := by
      apply Finset.sum_congr rfl
      intro mask mem
      have no : x ∉ mask := fun hx => absent (Finset.mem_powerset.mp mem hx)
      simp [matrixProduct,weight,no]
    have included :
        (∑ mask ∈ tail.toFinset.powerset, selected (state x) * matrixProduct q state tail mask) =
          ∑ mask ∈ tail.toFinset.powerset, matrixProduct q state (x::tail) (insert x mask) := by
      apply Finset.sum_congr rfl
      intro mask _
      have aligns : matrixProduct q state tail (insert x mask) = matrixProduct q state tail mask := by
        unfold matrixProduct
        congr 1
        apply List.map_congr_left
        intro v hv
        have diff : v ≠ x := fun eq => notTail (eq ▸ hv)
        simp [Finset.mem_insert,diff]
      change selected (state x) * matrixProduct q state tail mask =
        weight q (state x,decide (x ∈ insert x mask)) * matrixProduct q state tail (insert x mask)
      simp [weight,aligns]
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons]
    rw [Finset.sum_powerset_insert absent,vertex_split,ih tailDistinct,add_mul,
      Finset.mul_sum,Finset.mul_sum,included,omitted,add_comm]

theorem trace_expand_masks (q : ℤ) (state : α → TransferStates.State)
    (nodes : List α) (distinct : nodes.Nodup) :
    Matrix.trace ((nodes.map (fun v => vertex q (state v))).prod) =
      ∑ active ∈ nodes.toFinset.powerset, Matrix.trace (matrixProduct q state nodes active) := by
  rw [expand_masks q state nodes distinct, Matrix.trace_sum]

theorem trace_full (q : ℤ) (size : α → ℕ) (nodes : List α) :
    Matrix.trace (matrixProduct q (fun v => RingBlockWeights.stateOf (size v)) nodes nodes.toFinset) =
      (-1 : ℤ[X])^nodes.length * 2 := by
  classical
  let states := nodes.map (fun v => RingBlockWeights.stateOf (size v))
  have products : matrixProduct q (fun v => RingBlockWeights.stateOf (size v)) nodes nodes.toFinset =
      (states.map selected).prod := by
    unfold matrixProduct
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro v hv
    simp [weight,List.mem_toFinset.mpr hv]
  let zeroState := RingBlockWeights.stateOf 0
  have identity : selected zeroState = (-1 : ℤ[X]) • (1 : WeightMatrix) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [zeroState,selected,RingBlockWeights.stateOf,Matrix.one_apply]
  have first (xs : List α) : ((xs.map (fun v => RingBlockWeights.stateOf (size v))).foldr join zeroState).1 = 1 := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      change 1 * ((xs.map (fun v => RingBlockWeights.stateOf (size v))).foldr join zeroState).1 = 1
      rw [ih,mul_one]
  have measured := run_selected_trace states zeroState
  rw [identity,Matrix.mul_smul,mul_one,Matrix.trace_smul,smul_eq_mul,first nodes,
    show states.length = nodes.length by simp [states],pow_succ,mul_one] at measured
  rw [products]
  linear_combination -measured

end RingMaskSum

-- RingRotate
namespace RingRotate

open CycleTransfer PathEdges RingMaskSum
open scoped Classical

variable {α : Type*}

theorem path_iff_chain (f : α → α) (x : α) (tail : List α) :
    IsPath f x tail ↔ (x::tail).IsChain (fun v w => f v = w) := by
  induction tail generalizing x with
  | nil => simp [IsPath]
  | cons v tail ih => simp only [IsPath, List.isChain_cons_cons, ih]

theorem rotate_to_cut (f : α → α) (nodes : List α)
    (cycle : Cycle.Chain (fun v w => f v = w) (nodes : Cycle α)) {cut : α} (mem : cut ∈ nodes) :
    ∃ (x : α) (tail : List α), List.IsRotated nodes (x::tail) ∧ IsPath f x tail ∧
      (x::tail).getLast (by simp) = cut := by
  obtain ⟨left,right,split⟩ := List.append_of_mem mem
  let rotated := right ++ (left ++ [cut])
  have arranged : nodes = (left ++ [cut]) ++ right := by simp [split,List.append_assoc]
  have rotation : List.IsRotated nodes rotated := by
    exact ⟨(left ++ [cut]).length, arranged.symm ▸ List.rotate_append_length_eq _ _⟩
  have nonempty : rotated ≠ [] := by simp [rotated]
  have ends : rotated.getLast nonempty = cut := by
    change (right ++ (left ++ [cut])).getLast _ = cut
    rw [List.getLast_append_right (by simp : left ++ [cut] ≠ []), List.getLast_concat]
  have cyclic : Cycle.Chain (fun v w => f v = w) (rotated : Cycle α) :=
    (Cycle.coe_eq_coe.mpr rotation) ▸ cycle
  cases same : rotated with
  | nil => exact (nonempty same).elim
  | cons x tail =>
    rw [same] at rotation cyclic
    refine ⟨x,tail,rotation,(path_iff_chain f x tail).mpr ?_,?_⟩
    · have closed : ((x::tail)++[x]).IsChain (fun v w => f v = w) :=
        (Cycle.chain_coe_cons _ _ _).mp cyclic
      exact closed.left_of_append
    · simpa only [same] using ends

theorem trace_rotation (label : α → WeightMatrix) {nodes rotated : List α}
    (rotation : List.IsRotated nodes rotated) :
    Matrix.trace (nodes.map label).prod = Matrix.trace (rotated.map label).prod := by
  obtain ⟨k,rfl⟩ := rotation
  rw [List.rotate_eq_drop_append_take_mod,List.map_append,List.prod_append,Matrix.trace_mul_comm,
    ← List.prod_append, ← List.map_append,List.take_append_drop]

theorem trace_mask_rotation (q : ℤ) (state : α → TransferStates.State) (active : Finset α)
    {nodes rotated : List α} (rotation : List.IsRotated nodes rotated) :
    Matrix.trace (matrixProduct q state nodes active) =
      Matrix.trace (matrixProduct q state rotated active) :=
  trace_rotation _ rotation

end RingRotate

-- RingProperMask
namespace RingProperMask

open CycleCuts DisjointCounts PartialForest PathEdges Polynomial RingBlocks RingBlockWeights
open RingForestWeights RingMaskSum RingRotate RingRow
open scoped BigOperators Classical

variable {α : Type*}

private theorem cut_layout (h : α → α) (nodes : List α)
    (cycle : Cycle.Chain (fun v w => h v = w) (nodes : Cycle α))
    (active : Finset α) (inside : active ⊆ nodes.toFinset) (proper : active ≠ nodes.toFinset) :
    ∃ (x : α) (tail : List α), List.IsRotated nodes (x::tail) ∧ IsPath h x tail ∧
      (x::tail).getLast (by simp) ∉ active ∧
      selectedMask (fun v => decide (v ∈ active)) x tail = active := by
  classical
  have omitted : ¬nodes.toFinset ⊆ active := fun covers => proper (Finset.Subset.antisymm inside covers)
  obtain ⟨cut, onCycle, missing⟩ := Finset.not_subset.mp omitted
  obtain ⟨x,tail,rotation,path,last⟩ := rotate_to_cut h nodes cycle (List.mem_toFinset.mp onCycle)
  have onOrdered : active ⊆ (x::tail).toFinset := fun v mem =>
    List.mem_toFinset.mpr (rotation.mem_iff.mp (List.mem_toFinset.mp (inside mem)))
  refine ⟨x,tail,rotation,path,by simpa only [last] using missing,?_⟩
  ext v
  rw [mem_selectedMask]
  refine ⟨fun hv => of_decide_eq_true hv.2, fun hv => ⟨?_,decide_eq_true hv⟩⟩
  have present := List.mem_toFinset.mp (onOrdered hv)
  rw [← List.dropLast_concat_getLast (l := x::tail) (by simp),List.mem_append,List.mem_singleton] at present
  exact present.resolve_right (fun eq => missing ((eq.trans last) ▸ hv))

theorem forest_of_proper_mask (nodes : List α) (distinct : nodes.Nodup)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (free : ∀ v ∈ nodes, v ∉ s) (kept : ∀ v ∈ s, f v = h v)
    (cycle : Cycle.Chain (fun v w => h v = w) (nodes : Cycle α))
    (active : Finset α) (inside : active ⊆ nodes.toFinset) (proper : active ≠ nodes.toFinset) :
    Forest h (s ∪ active) := by
  obtain ⟨x,tail,rotation,path,_,selected⟩ := cut_layout h nodes cycle active inside proper
  let pick (v : α) := decide (v ∈ active)
  have actual : Forest h (activate pick x tail (f,s)).2 :=
    RootMerge.forest_congr (fun w hw => (activation_kept pick x tail path kept w hw).symm)
      (forest_chain pick x tail before (rotation.nodup_iff.mp distinct)
        (fun v mem => free v (rotation.mem_iff.mpr mem)))
  have maskEq := (activation_mask pick x tail f s).trans (congrArg (s ∪ ·) selected)
  exact maskEq ▸ actual

variable [Fintype α]

set_option maxHeartbeats 1700000 in
theorem rowQ_by_trace (q : ℤ) (nodes : List α) (distinct : nodes.Nodup)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (free : ∀ v ∈ nodes, v ∉ s) (kept : ∀ v ∈ s, f v = h v)
    (cycle : Cycle.Chain (fun v w => h v = w) (nodes : Cycle α))
    (active : Finset α) (inside : active ⊆ nodes.toFinset) (proper : active ≠ nodes.toFinset) :
    (C ((-1 : ℤ)^active.card)) * rowQ (q+1) h (s ∪ active) =
      outsideFactor (q+1) before nodes * Matrix.trace (matrixProduct q (fun v => stateOf (openSize before v)) nodes active) := by
  classical
  obtain ⟨x,tail,rotation,path,missing,selected⟩ := cut_layout h nodes cycle active inside proper
  have orderedDistinct := rotation.nodup_iff.mp distinct
  have ringSame (v) : v ∈ x::tail ↔ v ∈ nodes := rotation.mem_iff.symm
  have orderedFree (v) (mem : v ∈ x::tail) : v ∉ s := free v ((ringSame v).mp mem)
  let pick (v : α) := decide (v ∈ active)
  have lastMissing : pick ((x::tail).getLast (by simp)) = false := by simp [pick,missing]
  have onOrdered : active ⊆ (x::tail).toFinset := fun v mem =>
    List.mem_toFinset.mpr ((ringSame v).mpr (List.mem_toFinset.mp (inside mem)))
  let mask := (activate pick x tail (f,s)).2
  have actual : Forest h mask :=
    RootMerge.forest_congr (fun w hw => (activation_kept pick x tail path kept w hw).symm)
      (forest_chain pick x tail before orderedDistinct orderedFree)
  have maskEq : mask = s ∪ active :=
    (activation_mask pick x tail f s).trans (congrArg (s ∪ ·) selected)
  have rowEq : rowQ (q+1) h (s ∪ active) = DisjointRoots.rootsAt (q+1) actual := by
    exact (congrArg (rowQ (q+1) h) maskEq).symm.trans (by simp [rowQ,actual])
  obtain ⟨b,bs,rebuild⟩ := exists_blocks pick x tail lastMissing
  let blocks := b::bs
  let size := openSize before
  have roots := roots_by_blocks (q+1) pick x tail before actual orderedDistinct orderedFree path kept
    lastMissing blocks rebuild
  have offEq : outsideFactor (q+1) before (x::tail) = outsideFactor (q+1) before nodes := by
    unfold outsideFactor
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (ringSame r.val)
  have allNodes : vertices blocks = x::tail := by
    rw [← nodes_of_expand,rebuild,List.map_map]
    exact List.map_id _
  have blockProd : (((blocks.map (sizedBlock size)).map blockState).map (closed q)).prod =
      (blocks.map (fun b => factor (q+1) (∑ v ∈ (blockVertices b).toFinset, size v))).prod := by
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.prod
    apply List.map_congr_left
    intro part hp
    have nodeNodup : (vertices blocks).Nodup := allNodes.symm ▸ orderedDistinct
    refine closed_by_size q size part (nodeNodup.sublist ?_)
    exact block_sublist hp
  rw [rowEq,roots,offEq,trace_mask_rotation _ _ _ rotation]
  change _ = outsideFactor (q+1) before nodes *
    Matrix.trace (((x::tail).map (fun v => RingMask.weight q (stateOf (size v),pick v))).prod)
  rw [tagged_trace q size pick (x::tail) b bs rebuild,
    sign_of_mask size (x::tail) blocks active orderedDistinct onOrdered rebuild,blockProd]
  exact mul_left_comm _ _ _

theorem sum_proper_by_trace (q : ℤ) (nodes : List α) (distinct : nodes.Nodup)
    {f h : α → α} {s : Finset α} (before : Forest f s)
    (free : ∀ v ∈ nodes, v ∉ s) (kept : ∀ v ∈ s, f v = h v)
    (cycle : Cycle.Chain (fun v w => h v = w) (nodes : Cycle α)) :
    (∑ active ∈ nodes.toFinset.powerset.erase nodes.toFinset,
      C ((-1 : ℤ)^active.card) * rowQ (q+1) h (s ∪ active)) =
      outsideFactor (q+1) before nodes *
        (Matrix.trace ((nodes.map (fun v => CycleTransfer.vertex q (stateOf (openSize before v)))).prod) -
          Matrix.trace (matrixProduct q (fun v => stateOf (openSize before v)) nodes nodes.toFinset)) := by
  classical
  let term (active : Finset α) :=
    Matrix.trace (matrixProduct q (fun v => stateOf (openSize before v)) nodes active)
  have erased :
      (∑ active ∈ nodes.toFinset.powerset.erase nodes.toFinset, term active) =
        Matrix.trace ((nodes.map (fun v => CycleTransfer.vertex q (stateOf (openSize before v)))).prod) -
          term nodes.toFinset := by
    rw [trace_expand_masks q _ nodes distinct]
    exact eq_sub_of_add_eq (Finset.sum_erase_add nodes.toFinset.powerset term (Finset.mem_powerset.mpr le_rfl))
  rw [← erased,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro active mem
  obtain ⟨proper,within⟩ := Finset.mem_erase.mp mem
  exact rowQ_by_trace q nodes distinct before free kept cycle active (Finset.mem_powerset.mp within) proper

theorem full_mask_row_zero (N : ℤ) (h : α → α) (s : Finset α) (nodes : List α)
    (nonempty : nodes ≠ []) (closed : ∀ v ∈ nodes, h v ∈ nodes) :
    rowQ N h (s ∪ nodes.toFinset) = 0 := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil nodes nonempty
  have forever (k : ℕ) : h^[k] v ∈ nodes := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  have trap : PartialTrap.Trapped h (s ∪ nodes.toFinset) v :=
    fun k => Finset.mem_union_right _ (List.mem_toFinset.mpr (forever k))
  have noForest : ¬Forest h (s ∪ nodes.toFinset) := by
    intro isForest
    obtain ⟨k,stop⟩ := isForest v
    exact stop.2 (trap k)
  simp [rowQ,noForest]

theorem sum_ring_by_trace (q : ℤ) (nodes : List α) (distinct : nodes.Nodup)
    (nonempty : nodes ≠ []) {f h : α → α} {s : Finset α} (before : Forest f s)
    (free : ∀ v ∈ nodes, v ∉ s) (kept : ∀ v ∈ s, f v = h v)
    (cycle : Cycle.Chain (fun v w => h v = w) (nodes : Cycle α))
    (closed : ∀ v ∈ nodes, h v ∈ nodes) :
    (∑ active ∈ nodes.toFinset.powerset,
      C ((-1 : ℤ)^active.card) * rowQ (q+1) h (s ∪ active)) =
      outsideFactor (q+1) before nodes *
        (Matrix.trace ((nodes.map (fun v => CycleTransfer.vertex q (stateOf (openSize before v)))).prod) -
          Matrix.trace (matrixProduct q (fun v => stateOf (openSize before v)) nodes nodes.toFinset)) := by
  have top : nodes.toFinset ∈ nodes.toFinset.powerset := Finset.mem_powerset.mpr le_rfl
  let term (active : Finset α) := C ((-1 : ℤ)^active.card) * rowQ (q+1) h (s ∪ active)
  have atFull : term nodes.toFinset = 0 := by
    simp [term, full_mask_row_zero (q+1) h s nodes nonempty closed]
  have expandSum := Finset.sum_erase_add nodes.toFinset.powerset term top
  rw [atFull,add_zero] at expandSum
  have result := sum_proper_by_trace q nodes distinct before free kept cycle
  exact expandSum.symm.trans result

end RingProperMask

-- StarMaskRoots
namespace StarMaskRoots

open DisjointCounts DisjointRoots DisjointTraps EndomapOrbit PartialForest PartialTrap Polynomial
open RingForestWeights
open scoped BigOperators Classical

variable {α : Type*} {h : α → α} {s : Finset α} {hub : α}

theorem mask_forest (outside : hub ∉ s) (toHub : ∀ v ∈ s, h v = hub) : Forest h s := by
  intro v
  by_cases mem : v ∈ s
  · refine ⟨1,?_,?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      exact mem
    · simpa only [Function.iterate_one, toHub v mem] using outside
  · exact ⟨0,fun j hj => (Nat.not_lt_zero j hj).elim,mem⟩

theorem root_label (outside : hub ∉ s) (toHub : ∀ v ∈ s, h v = hub) (v : α) :
    (root (mask_forest outside toHub) v).val = if v ∈ s then hub else v := by
  by_cases mem : v ∈ s
  · have stop : StopsAt h s v 1 := by
      refine ⟨fun j hj => ?_,?_⟩
      · have : j = 0 := by omega
        subst j
        exact mem
      · simpa only [Function.iterate_one, toHub v mem] using outside
    have same := stop_unique ((mask_forest outside toHub v).choose_spec) stop
    change h^[(mask_forest outside toHub v).choose] v = _
    rw [same, Function.iterate_one, toHub v mem, if_pos mem]
  · have stop : StopsAt h s v 0 := ⟨fun j hj => (Nat.not_lt_zero j hj).elim,mem⟩
    have same := stop_unique ((mask_forest outside toHub v).choose_spec) stop
    change h^[(mask_forest outside toHub v).choose] v = _
    rw [same, if_neg mem]
    rfl

theorem root_size (outside : hub ∉ s) (toHub : ∀ v ∈ s, h v = hub) (r : Free s) :
    rootSize (mask_forest outside toHub) r = if r.val = hub then s.card + 1 else 1 := by
  by_cases center : r.val = hub
  · have exactly (v : α) : root (mask_forest outside toHub) v = r ↔ v ∈ insert hub s := by
      rw [Subtype.ext_iff,root_label outside toHub,center,Finset.mem_insert]
      by_cases mem : v ∈ s <;> simp [mem]
    have same := Nat.card_congr (Equiv.subtypeEquivRight exactly)
    change rootSize (mask_forest outside toHub) r = Nat.card ↥(insert hub s) at same
    rw [same, if_pos center, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem outside]
  · have exactly (v : α) : root (mask_forest outside toHub) v = r ↔ v = r.val := by
      rw [Subtype.ext_iff,root_label outside toHub]
      by_cases mem : v ∈ s
      · have different : v ≠ r.val := fun eq => r.property (eq ▸ mem)
        simp [mem, Ne.symm center, different]
      · simp [mem]
    have same := Nat.card_congr (Equiv.subtypeEquivRight exactly)
    change rootSize (mask_forest outside toHub) r = Nat.card {v : α // v = r.val} at same
    rw [same, if_neg center]
    let label : {v : α // v = r.val} ≃ PUnit.{1} :=
      ⟨fun _ => PUnit.unit,fun _ => ⟨r.val,rfl⟩,fun v => Subtype.ext v.property.symm,fun _ => rfl⟩
    rw [Nat.card_congr label]
    simp

theorem size_at_open (outside : hub ∉ s) (toHub : ∀ v ∈ s, h v = hub) (v : α) (hv : v ∉ s) :
    RingRow.openSize (mask_forest outside toHub) v = if v = hub then s.card + 1 else 1 := by
  rw [RingRow.openSize,dif_pos hv,root_size outside toHub]

variable [Fintype α]

theorem factor_outside_ring (N : ℤ) (nodes : List α) (leaves : Finset α)
    (onRing : hub ∈ nodes) (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ nodes) (sub : s ⊆ leaves)
    (toHub : ∀ v ∈ s, h v = hub) :
    outsideFactor N (mask_forest (fun hs => (leaf_iff hub).mp (sub hs) onRing) toHub) nodes =
      (C N + X)^(leaves.card - s.card) := by
  classical
  let outside : hub ∉ s := fun hs => (leaf_iff hub).mp (sub hs) onRing
  let F := (Finset.univ : Finset (Free s)).filter (fun v => v.val ∉ nodes)
  let labels : ↥F ≃ ↥(leaves \ s) :=
    ⟨fun v => ⟨v.val.val,Finset.mem_sdiff.mpr
      ⟨(leaf_iff v.val.val).mpr (Finset.mem_filter.mp v.property).2, v.val.property⟩⟩,
      fun v => ⟨⟨v.val,(Finset.mem_sdiff.mp v.property).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(leaf_iff v.val).mp (Finset.mem_sdiff.mp v.property).1⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have card : F.card = leaves.card - s.card := by
    rw [← Finset.card_sdiff_of_subset sub, ← Fintype.card_coe F, ← Fintype.card_coe (leaves \ s)]
    exact Fintype.card_congr labels
  have weight (r : Free s) (hr : r ∈ F) :
      factor N (rootSize (mask_forest outside toHub) r) = C N + X := by
    have diff : r.val ≠ hub := fun eq => (Finset.mem_filter.mp hr).2 (eq.symm ▸ onRing)
    simp [factor,root_size outside toHub r,diff]
  change (∏ r ∈ F, factor N (rootSize (mask_forest outside toHub) r)) = _
  rw [Finset.prod_congr rfl weight,Finset.prod_const,card]

theorem full_trap_row (N : ℤ) (nodes : List α) (leaves : Finset α)
    (onRing : hub ∈ nodes) (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ nodes) (sub : s ⊆ leaves)
    (toHub : ∀ v ∈ s, h v = hub) (closed : ∀ v ∈ nodes, h v ∈ nodes)
    (reach : ∀ v ∈ nodes, ∃ j : ℕ, h^[j] v = hub) :
    rowR N h (s ∪ nodes.toFinset) =
      ((s.card + nodes.toFinset.card : ℕ) : ℤ) * N^(leaves.card - s.card) := by
  classical
  let U := s ∪ nodes.toFinset
  have disjoint : Disjoint s nodes.toFinset :=
    Finset.disjoint_left.mpr (fun v hs hn => (leaf_iff v).mp (sub hs) (List.mem_toFinset.mp hn))
  have stable (v) (hv : v ∈ U) : h v ∈ U := by
    rcases Finset.mem_union.mp hv with hs | hn
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (toHub v hs ▸ onRing))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (closed v (List.mem_toFinset.mp hn)))
  have trapped (v : α) : Trapped h U v ↔ v ∈ U := by
    refine ⟨fun p => p 0,fun mem j => ?_⟩
    induction j with
    | zero => exact mem
    | succ j ih => rw [Function.iterate_succ_apply']; exact stable _ ih
  have one : HasOneOrbit h U := by
    refine ⟨hub,(trapped hub).mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr onRing)),?_⟩
    intro v hv
    rcases Finset.mem_union.mp ((trapped v).mp hv) with hs | hn
    · exact ⟨1,0,by simpa only [Function.iterate_one,Function.iterate_zero_apply] using toHub v hs⟩
    · obtain ⟨j,hj⟩ := reach v (List.mem_toFinset.mp hn)
      exact ⟨j,0,hj⟩
  have trapCard : Nat.card {v : α // Trapped h U v} = s.card + nodes.toFinset.card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight trapped)]
    change Nat.card ↥U = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_union_of_disjoint disjoint]
  have freeLabel : Free U ≃ ↥(leaves \ s) :=
    ⟨fun v => ⟨v.val,Finset.mem_sdiff.mpr ⟨(leaf_iff v.val).mpr (fun mem =>
      v.property (Finset.mem_union_right _ (List.mem_toFinset.mpr mem))),
      fun mem => v.property (Finset.mem_union_left _ mem)⟩⟩,
      fun v => ⟨v.val,fun mem => (Finset.mem_union.mp mem).elim (Finset.mem_sdiff.mp v.property).2
        (fun hn => (leaf_iff v.val).mp (Finset.mem_sdiff.mp v.property).1 (List.mem_toFinset.mp hn))⟩,
      fun _ => rfl,fun _ => rfl⟩
  have freeCard : Nat.card (Free U) = leaves.card - s.card := by
    rw [Nat.card_congr freeLabel,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_sdiff_of_subset sub]
  change rowR N h U = _
  rw [rowR,if_pos one,trapCard,freeCard]

end StarMaskRoots

-- StarMaskSum
namespace StarMaskSum

open Polynomial RingBlockWeights TransferStates
open scoped BigOperators Classical

variable {α : Type*}

noncomputable def maskState (q : ℤ) (leaves active : Finset α) : State :=
  scale (C ((-1 : ℤ)^active.card) * (C (q+1)+X)^(leaves.card-active.card))
    (stateOf (active.card+1))

private theorem attach_sum (q : ℤ) {ι : Type*} (S : Finset ι) (f : ι → State) :
    (∑ z ∈ S, attach q (f z) unitRoot) = attach q (∑ z ∈ S, f z) unitRoot := by
  apply Prod.ext <;>
    simp [attach,unitRoot,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_sub_distrib]

private theorem new_leaf (q : ℤ) (leaves active : Finset α) {x : α}
    (outside : x ∉ leaves) (sub : active ⊆ leaves) :
    maskState q (insert x leaves) active + maskState q (insert x leaves) (insert x active) =
      attach q (maskState q leaves active) unitRoot := by
  have missing : x ∉ active := fun h => outside (sub h)
  have le := Finset.card_le_card sub
  have unselected : (leaves.card+1)-active.card = (leaves.card-active.card)+1 := by omega
  have selected : (leaves.card+1)-(active.card+1) = leaves.card-active.card := by omega
  apply Prod.ext <;>
    simp only [maskState,Finset.card_insert_of_notMem outside,Finset.card_insert_of_notMem missing,
      unselected,selected,scale,stateOf,attach,unitRoot,pow_succ,
      Prod.fst_add,Prod.snd_add,mul_one,Nat.cast_add,Nat.cast_one,map_add,map_mul,map_neg,map_one] <;> ring

theorem summed_state (q : ℤ) (leaves : Finset α) :
    (∑ active ∈ leaves.powerset, maskState q leaves active) = TransferStates.star q leaves.card := by
  classical
  induction leaves using Finset.induction_on with
  | empty => simp [maskState,scale,stateOf,TransferStates.star,unitRoot]
  | insert x L absent ih =>
    rw [Finset.sum_powerset_insert absent,← Finset.sum_add_distrib,
      Finset.card_insert_of_notMem absent,TransferStates.star,← ih,← attach_sum]
    apply Finset.sum_congr rfl
    intro active mem
    exact new_leaf q L active absent (Finset.mem_powerset.mp mem)

end StarMaskSum

-- StarRingQ
namespace StarRingQ

open CycleTransfer DisjointCounts PartitionMasks Polynomial RingBlockWeights RingForestWeights
open RingMaskSum RingProperMask RingRow StarMaskRoots StarMaskSum TailPolynomials TransferStates
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

theorem epsilon_eq_pow (l : ℕ) : epsilon l = (-1 : ℤ)^l := by
  rw [epsilon, neg_one_pow_eq_pow_mod_two]
  have possible : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases possible with h | h <;> simp [h]

theorem fixed_leaves (q : ℤ) (hub : α) (tail : List α) (l : ℕ) (length : tail.length = l+1)
    (distinct : (hub::tail).Nodup) {h : α → α}
    (cycle : Cycle.Chain (fun v w => h v = w) ((hub::tail) : Cycle α))
    (closed : ∀ v ∈ hub::tail, h v ∈ hub::tail) (leaves active : Finset α)
    (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ hub::tail) (subset : active ⊆ leaves)
    (leavesPoint : ∀ v ∈ active, h v = hub) :
    (∑ mask ∈ (hub::tail).toFinset.powerset, C ((-1 : ℤ)^mask.card) * rowQ (q+1) h (active ∪ mask)) =
      (C (q+1)+X)^(leaves.card-active.card) * closeCycle q l (stateOf (active.card+1)) := by
  have knownFree (v : α) (mem : v ∈ hub::tail) : v ∉ active :=
    fun hs => (leaf_iff v).mp (subset hs) mem
  let before := mask_forest (knownFree hub List.mem_cons_self) leavesPoint
  let size := openSize before
  rw [sum_ring_by_trace q (hub::tail) distinct (by simp) before knownFree (fun _ _ => rfl) cycle closed]
  have outside := factor_outside_ring (q+1) (hub::tail) leaves (hub := hub) List.mem_cons_self
    leaf_iff subset leavesPoint
  rw [outside, trace_full]
  have rootSize (v) (mem : v ∈ hub::tail) :
      size v = if v = hub then active.card+1 else 1 :=
    size_at_open (knownFree hub List.mem_cons_self) leavesPoint v (knownFree v mem)
  have normal (v : α) (mem : v ∈ tail) :
      vertex q (stateOf (size v)) = base q := by
    have distinctHead := (List.nodup_cons.mp distinct).1
    have ne : v ≠ hub := fun eq => distinctHead (eq ▸ mem)
    rw [rootSize v (List.mem_cons_of_mem hub mem), if_neg ne]
    simp [base,stateOf,unitRoot]
  have tailMatrix : (tail.map (fun v => vertex q (stateOf (size v)))).prod = (base q)^(l+1) := by
    have same : tail.map (fun v => vertex q (stateOf (size v))) = tail.map (fun _ => base q) :=
      List.map_congr_left normal
    rw [same,List.map_const',List.prod_replicate,length]
  have sign : (-1 : ℤ[X])^(hub::tail).length * 2 = C (2*epsilon l) := by
    simp only [List.length_cons,length,epsilon_eq_pow, map_mul,map_pow, map_neg,map_one]
    rw [show l+1+1 = l+2 by omega,pow_add]
    norm_num [mul_comm]
  change _ * (Matrix.trace (vertex q (stateOf (size hub)) *
      (tail.map (fun v => vertex q (stateOf (size v)))).prod) - _) = _
  rw [rootSize hub List.mem_cons_self,if_pos rfl,tailMatrix,sign]
  have close := close_trace q l (stateOf (active.card+1))
  simpa only [stateOf,one_mul] using congrArg (fun z => (C (q+1)+X)^(leaves.card-active.card)*z) close

private theorem close_sum (q : ℤ) (l : ℕ) {ι : Type*} (S : Finset ι) (f : ι → State) :
    (∑ x ∈ S, closeCycle q l (f x)) = closeCycle q l (∑ x ∈ S, f x) := by
  simp only [closeCycle,Prod.fst_sum,Prod.snd_sum,Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul]

theorem tallyQ (q : ℤ) (hub : α) (tail : List α) (l : ℕ) (length : tail.length = l+1)
    (distinct : (hub::tail).Nodup) {h : α → α}
    (cycle : Cycle.Chain (fun v w => h v = w) ((hub::tail) : Cycle α))
    (closed : ∀ v ∈ hub::tail, h v ∈ hub::tail) (leaves : Finset α)
    (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ hub::tail)
    (leavesPoint : ∀ v ∈ leaves, h v = hub) :
    (tally (q+1) h).polynomial = closeCycle q l (TransferStates.star q leaves.card) := by
  classical
  let nodes := (hub::tail).toFinset
  have apart : Disjoint leaves nodes := Finset.disjoint_left.mpr
    (fun v hl hn => (leaf_iff v).mp hl (List.mem_toFinset.mp hn))
  have cover : leaves ∪ nodes = Finset.univ := by
    ext v
    simp only [nodes,Finset.mem_union,Finset.mem_univ,leaf_iff,List.mem_toFinset,iff_true]
    exact (em (v ∈ hub::tail)).elim Or.inr Or.inl
  change (∑ s : Finset α, C ((-1 : ℤ)^s.card)*rowQ (q+1) h s) = _
  rw [sum_by_parts leaves nodes apart cover]
  calc
    _ = ∑ active ∈ leaves.powerset, closeCycle q l (maskState q leaves active) := by
      apply Finset.sum_congr rfl
      intro active hm
      have subset := Finset.mem_powerset.mp hm
      have toHub (v) (hv : v ∈ active) := leavesPoint v (subset hv)
      have row := fixed_leaves q hub tail l length distinct cycle closed leaves active leaf_iff subset toHub
      have restructure :
          (∑ mask ∈ nodes.powerset, C ((-1 : ℤ)^(active ∪ mask).card)*rowQ (q+1) h (active ∪ mask)) =
            C ((-1 : ℤ)^active.card) *
              (∑ mask ∈ nodes.powerset, C ((-1 : ℤ)^mask.card)*rowQ (q+1) h (active ∪ mask)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro mask mem
        have disjoint := apart.mono subset (Finset.mem_powerset.mp mem)
        rw [Finset.card_union_of_disjoint disjoint,pow_add,map_mul,mul_assoc]
      rw [restructure, row, maskState, close_scale, mul_assoc]
    _ = _ := by rw [close_sum,summed_state]

end StarRingQ

-- SurgeryConstants
namespace SurgeryConstants

open Polynomial StarRingQ TailPolynomials TailScoreBridge TransferStates

noncomputable def baseline (q : ℤ) (c : Contribution) : ℤ :=
  q*c.polynomial.coeff 0+c.trapped

def leafMass (q : ℤ) (p : ℕ) : ℤ := (p : ℤ)*q^(p-1)

theorem leafMass_shift (q : ℤ) (p : ℕ) :
    leafMass q (p+1) = (p+1 : ℕ)*q^p := by
  simp [leafMass]

theorem leafMass_mul (q : ℤ) (p : ℕ) : q*leafMass q p = (p : ℤ)*q^p := by
  cases p with
  | zero => simp [leafMass]
  | succ p =>
    rw [leafMass, show p.succ-1 = p by omega, pow_succ]
    ring

theorem star_first_constant (q : ℤ) (p : ℕ) :
    (TransferStates.star q p).1.coeff 0 = q^p := by
  simp [star_fst,coeff_zero_eq_eval_zero]

theorem star_second_constant (q : ℤ) (p : ℕ) :
    (TransferStates.star q p).2.coeff 0 = q^p-leafMass q p := by
  cases p with
  | zero => simp [TransferStates.star,unitRoot,leafMass]
  | succ p =>
    simp [star_snd,coeff_zero_eq_eval_zero,leafMass,Nat.succ_eq_add_one]

theorem hub_constant (q : ℤ) (hq : 1 ≤ q) (l p : ℕ) :
    (close q l (TransferStates.star q p)).polynomial.coeff 0 =
      q^p*(q^(l+2)-epsilon l) := by
  have value : (close q l (TransferStates.star q p)).polynomial.coeff 0 =
      (TransferStates.star q p).1.coeff 0*(bareCycle q l).coeff 0 := by
    simp [close,closeCycle,coeff_zero_eq_eval_zero]
  rw [value,star_first_constant,bare_constant q hq]

theorem hub_trapped (q : ℤ) (l p : ℕ) :
    (close q l (TransferStates.star q p)).trapped =
      epsilon l*(((l+2 : ℕ) : ℤ)*q^p-leafMass q p) := by
  simp only [close,star_first_constant,star_second_constant,Nat.cast_add,Nat.cast_one]
  ring

theorem ring_shortening_delta (q : ℤ) (hq : 1 ≤ q) (l p : ℕ) :
    (close q l (TransferStates.star q (p+1))).polynomial.coeff 0 -
      (close q (l+1) (TransferStates.star q p)).polynomial.coeff 0 =
      epsilon (l+1)*(q+1)*q^p := by
  rw [hub_constant q hq,hub_constant q hq]
  have parity : epsilon (l+1) = -epsilon l := by
    rw [epsilon_eq_pow,epsilon_eq_pow,pow_succ]
    ring
  rw [parity,show l+1+2 = (l+2)+1 by omega,pow_succ q p,pow_succ q (l+2)]
  ring

theorem shortening_baseline (q : ℤ) (hq : 1 ≤ q) (l p r : ℕ)
    (size : q+1 = ((l+3+p+r : ℕ) : ℤ)) (outside : Contribution) :
    baseline q (combine (close q l (TransferStates.star q (p+1))) outside) -
      baseline q (combine (close q (l+1) (TransferStates.star q p)) outside) =
      epsilon (l+1)*(q+1)*
        ((q^p*((p+r : ℕ) : ℤ)+leafMass q p)*outside.polynomial.coeff 0+q^p*outside.trapped) := by
  have parity : epsilon l = -epsilon (l+1) := by
    rw [epsilon_eq_pow,epsilon_eq_pow,pow_succ]
    ring
  have zero_of_product (F G : ℤ[X]) : (F*G).coeff 0 = F.coeff 0 * G.coeff 0 := by
    simp [coeff_zero_eq_eval_zero]
  let A := close q l (TransferStates.star q (p+1))
  let B := close q (l+1) (TransferStates.star q p)
  let E := outside.polynomial.coeff 0
  let R := outside.trapped
  have separated :
      baseline q (combine A outside) - baseline q (combine B outside) =
        ((q*(A.polynomial.coeff 0-B.polynomial.coeff 0))+(A.trapped-B.trapped))*E +
          (A.polynomial.coeff 0-B.polynomial.coeff 0)*R := by
    simp only [baseline,combine,zero_of_product,E,R]
    ring
  rw [separated]
  change _ = epsilon (l+1)*(q+1)*((q^p*((p+r : ℕ) : ℤ)+leafMass q p)*E+q^p*R)
  have constant := ring_shortening_delta q hq l p
  change A.polynomial.coeff 0-B.polynomial.coeff 0 = _ at constant
  rw [constant]
  have aTrap := hub_trapped q l (p+1)
  have bTrap := hub_trapped q (l+1) p
  change A.trapped = _ at aTrap
  change B.trapped = _ at bTrap
  rw [aTrap,bTrap,parity,leafMass_shift,pow_succ q p]
  push_cast at size ⊢
  have derivative := leafMass_mul q p
  linear_combination (epsilon (l+1)*q^p*E*(q+1))*size - (epsilon (l+1)*E)*derivative

end SurgeryConstants

-- ShorteningIdentity
namespace ShorteningIdentity

open Polynomial ShorteningTail TailPolynomials TailScoreBridge TransferStates

private theorem opposite_sign (j : ℕ) : epsilon (j+1) = -epsilon j := by
  rw [StarRingQ.epsilon_eq_pow,StarRingQ.epsilon_eq_pow,pow_succ]
  ring

private theorem same_sign (j : ℕ) : epsilon (j+2) = epsilon j := by
  rw [show j+2 = j+1+1 by omega,opposite_sign,opposite_sign,neg_neg]

theorem bare_step (q : ℤ) (j : ℕ) :
    bareCycle q (j+2) = (C (q-1)+X)*bareCycle q (j+1) +
      C q*bareCycle q j - C (2*epsilon j)*X := by
  have p₁ : paths q (j+5) = (C (q-1)+X)*paths q (j+4)+C q*paths q (j+3) := rfl
  have p₂ : paths q (j+3) = (C (q-1)+X)*paths q (j+2)+C q*paths q (j+1) := rfl
  simp only [bareCycle]
  rw [show j+2+3 = j+5 by omega, show j+2+1 = j+3 by omega,
    show j+1+3 = j+4 by omega, show j+1+1 = j+2 by omega]
  rw [p₁,p₂]
  rw [same_sign,opposite_sign]
  simp only [map_mul,map_neg,map_sub,map_one,map_ofNat]
  ring

noncomputable def emptyRemainder (q : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (q-3)+X
  | j+2 => (C (q-1)+X)*emptyRemainder q (j+1)+C q*emptyRemainder q j+
      C (epsilon j * ((j : ℤ)+3))

noncomputable def emptyRaw (q : ℤ) (j : ℕ) : ℤ[X] :=
  bareCycle q (j+2)-(C q+X)*bareCycle q (j+1)+X*paths q (j+3)

theorem empty_raw_identity (q : ℤ) : ∀ j,
    emptyRaw q j =
      -C (epsilon j)*(C (q+1)+C ((j : ℤ)+4)*X)+X^2*emptyRemainder q j := by
  refine Nat.twoStepInduction ?_ ?_ (fun j base next => ?_)
  · simp [emptyRaw,emptyRemainder,bareCycle,paths,epsilon]
    ring
  · simp [emptyRaw,emptyRemainder,bareCycle,paths,epsilon]
    ring
  have rawStep :
      emptyRaw q (j+2) = (C (q-1)+X)*emptyRaw q (j+1)+C q*emptyRaw q j -
        C (2*epsilon j)*X*(1+(C q+X)) := by
    have p : paths q (j+2+3) = (C (q-1)+X)*paths q (j+1+3)+C q*paths q (j+3) := rfl
    have oldStep : bareCycle q (j+2+2) = (C (q-1)+X)*bareCycle q (j+1+2)+
        C q*bareCycle q (j+2)-C (2*epsilon (j+2))*X := bare_step q (j+2)
    have newStep : bareCycle q (j+2+1) = (C (q-1)+X)*bareCycle q (j+1+1)+
        C q*bareCycle q (j+1)-C (2*epsilon (j+1))*X := bare_step q (j+1)
    simp only [emptyRaw]
    rw [oldStep,newStep,p]
    rw [same_sign,opposite_sign]
    simp only [map_mul,map_neg,map_sub,map_one,map_ofNat]
    ring
  rw [rawStep,base,next,emptyRemainder,same_sign,opposite_sign]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_neg,map_sub,map_one,map_ofNat]
  ring

noncomputable def attachedRaw (q p : ℤ) (j : ℕ) : ℤ[X] :=
  (C q+X)*(bareCycle q (j+2)-(C q+X)*bareCycle q (j+1)) +
    X*(C (p+1)*(C q+X)*paths q (j+3)-C p*paths q (j+4))

theorem attached_raw_identity (q p : ℤ) : ∀ j,
    attachedRaw q p j =
      -C (epsilon j)*(C (q*(q+1))+C (q*((j : ℤ)+5)-p+1)*X)+X^2*attached q p j := by
  refine Nat.twoStepInduction ?_ ?_ (fun j base next => ?_)
  · simp [attachedRaw,attached,bareCycle,paths,epsilon]
    ring
  · simp [attachedRaw,attached,bareCycle,paths,epsilon]
    ring
  have rawStep :
      attachedRaw q p (j+2) = (C (q-1)+X)*attachedRaw q p (j+1)+C q*attachedRaw q p j -
        C (2*epsilon j)*X*(1+(C q+X))*(C q+X) := by
    have p₁ : paths q (j+2+3) = (C (q-1)+X)*paths q (j+1+3)+C q*paths q (j+3) := rfl
    have p₂ : paths q (j+2+4) = (C (q-1)+X)*paths q (j+1+4)+C q*paths q (j+4) := rfl
    have oldStep : bareCycle q (j+2+2) = (C (q-1)+X)*bareCycle q (j+1+2)+
        C q*bareCycle q (j+2)-C (2*epsilon (j+2))*X := bare_step q (j+2)
    have newStep : bareCycle q (j+2+1) = (C (q-1)+X)*bareCycle q (j+1+1)+
        C q*bareCycle q (j+1)-C (2*epsilon (j+1))*X := bare_step q (j+1)
    simp only [attachedRaw]
    rw [oldStep,newStep,p₂,p₁]
    rw [same_sign,opposite_sign]
    simp only [map_mul,map_neg,map_sub,map_one,map_ofNat]
    ring
  rw [rawStep,base,next,attached,same_sign,opposite_sign]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_neg,map_sub,map_one,map_ofNat]
  ring

theorem empty_delta (q : ℤ) (j : ℕ) :
    (close q (j+2) (TransferStates.star q 0)).polynomial -
      (close q (j+1) (TransferStates.star q 1)).polynomial = emptyRaw q j := by
  simp [close,closeCycle,emptyRaw,star_fst,star_snd,TransferStates.star,attach,unitRoot]
  ring

theorem attached_delta (q : ℤ) (p j : ℕ) :
    (close q (j+2) (TransferStates.star q (p+1))).polynomial -
      (close q (j+1) (TransferStates.star q (p+2))).polynomial =
      (C q+X)^p * attachedRaw q (p+1) j := by
  simp only [close,closeCycle,star_fst,star_snd,attachedRaw,Nat.cast_add,Nat.cast_one]
  rw [pow_succ (C q+X) (p+1),pow_succ (C q+X) p]
  simp only [map_add,map_one,map_ofNat]
  ring

end ShorteningIdentity

-- PathDerivatives
namespace PathDerivatives

open Polynomial ShorteningIdentity TailPolynomials
open scoped BigOperators

private theorem flip (j : ℕ) : epsilon (j+1) = -epsilon j := by
  unfold epsilon
  split_ifs <;> omega

private theorem signs (j : ℕ) : epsilon j = 1 ∨ epsilon j = -1 := by
  unfold epsilon
  split_ifs <;> simp

theorem path_derivative (q : ℤ) (j : ℕ) :
    derivative (paths q j) = ∑ a ∈ Finset.range j, paths q a*paths q (j-a) := by
  let convolution (m : ℕ) := ∑ a ∈ Finset.range m, paths q a*paths q (m-a)
  change derivative (paths q j) = convolution j
  induction j using Nat.twoStepInduction with
  | zero => simp [paths,convolution]
  | one => simp [paths,convolution]
  | more j ih next =>
    have extend (m : ℕ) :
        (∑ a ∈ Finset.range (m+1), paths q a*paths q (m-a)) = convolution m := by
      simp [convolution,Finset.sum_range_succ,paths]
    have split : convolution (j+2) = paths q (j+1)+
        (C (q-1)+X)*convolution (j+1)+C q*convolution j := by
      unfold convolution at ⊢
      rw [Finset.sum_range_succ]
      simp only [show j+2-(j+1)=1 by omega,paths, mul_one]
      change (∑ a ∈ Finset.range (j+1), paths q a*paths q (j+2-a)) + paths q (j+1) = _
      have recurrence : (∑ a ∈ Finset.range (j+1), paths q a*paths q (j+2-a)) =
          ∑ a ∈ Finset.range (j+1), ((C (q-1)+X)*(paths q a*paths q (j+1-a))+
            C q*(paths q a*paths q (j-a))) := by
        apply Finset.sum_congr rfl
        intro a ha
        have am : a < j+1 := Finset.mem_range.mp ha
        rw [show j+2-a=(j-a)+2 by omega, show j+1-a=(j-a)+1 by omega]
        rw [paths]
        ring
      rw [recurrence,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,extend j]
      dsimp only [convolution]
      ring
    rw [paths,derivative_add,derivative_mul,derivative_mul,ih,next,split]
    simp

theorem path_constant_lower (q : ℤ) (hq : 3 ≤ q) (j : ℕ) :
    (j : ℤ) ≤ (paths q j).coeff 0 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [paths]
  | one => simp [paths]
  | more j prior next =>
    simp only [paths,coeff_add,mul_coeff_zero,coeff_C_zero,coeff_X_zero,add_zero]
    have j0 : 0 ≤ (j : ℤ) := by positivity
    push_cast at next ⊢
    nlinarith [mul_le_mul_of_nonneg_left next (show 0 ≤ q-1 by omega),
      mul_le_mul_of_nonneg_left prior (show 0 ≤ q by omega),
      mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ (j : ℤ)+1 by positivity)]

theorem constant_derivative (q : ℤ) (hq : 1 ≤ q) (j : ℕ) :
    (q+1)^2*(paths q j).coeff 1 = ((q+1)*(j : ℤ)-(q-1))*(paths q j).coeff 0+
      2*(j : ℤ)*epsilon j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [paths]
  | one =>
    simp [paths,epsilon,coeff_one]
  | more j prior next =>
    let a := (paths q j).coeff 0
    let b := (paths q (j+1)).coeff 0
    have offset : b-q*a = epsilon j := by
      have aConst := paths_constant q j
      have bConst := paths_constant q (j+1)
      rw [pow_succ,flip] at bConst
      change (q+1)*a=q^j-epsilon j at aConst
      change (q+1)*b=q^j*q- -epsilon j at bConst
      apply mul_left_cancel₀ (show q+1 ≠ 0 by omega)
      calc
        (q+1)*(b-q*a) = (q+1)*b-q*((q+1)*a) := by ring
        _ = _ := by rw [aConst,bConst]; ring
    have factor := congrArg (fun x : ℤ => 2*(q+1)*x) offset
    simp only [paths,add_mul,coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,
      Nat.cast_add] at ⊢
    rw [show j+2=j+1+1 by omega,flip,flip,neg_neg]
    rw [flip,Nat.cast_add,Nat.cast_one] at next
    change b-q*a = epsilon j at offset
    dsimp only [a,b] at factor
    linear_combination (q-1)*next + q*prior + factor

theorem constant_slope (q : ℤ) (hq : 3 ≤ q) (j : ℕ) :
    ((j : ℤ)-1)*(paths q j).coeff 0 ≤ (q+1)*(paths q j).coeff 1 ∧
    (q+1)*(paths q j).coeff 1 ≤ (j : ℤ)*(paths q j).coeff 0 := by
  have j0 : 0 ≤ (j : ℤ) := by positivity
  have count := path_constant_lower q hq j
  have pos : 0 < q+1 := by omega
  have slack := mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ (paths q j).coeff 0 by omega)
  have exactSlope := constant_derivative q (by omega) j
  constructor <;> apply le_of_mul_le_mul_left _ pos
  · rcases signs j with sign | sign <;> rw [sign] at exactSlope <;> nlinarith
  · rcases signs j with sign | sign <;> rw [sign] at exactSlope <;> nlinarith

theorem bare_derivative (q : ℤ) (l : ℕ) :
    derivative (bareCycle q l) = C (((l : ℤ)+2))*paths q (l+2) := by
  induction l using Nat.twoStepInduction with
  | zero =>
    simp [bareCycle,paths,epsilon,derivative_mul]
    ring
  | one =>
    simp [bareCycle,paths,epsilon,derivative_mul]
    ring
  | more j prior next =>
    let c : ℤ[X] := C (q-1)+X
    have pathStep : paths q (j+4) = c*paths q (j+3)+C q*paths q (j+2) := rfl
    have middle : bareCycle q (j+1) - C (2*epsilon j) =
        c*paths q (j+3)+C (2*q)*paths q (j+2) := by
      unfold bareCycle
      rw [show j+1+3=j+4 by omega,show j+1+1=j+2 by omega,flip,pathStep]
      simp only [map_mul,map_neg,map_ofNat]
      ring
    rw [bare_step]
    simp only [derivative_sub,derivative_add,derivative_mul,derivative_C,derivative_X,
      zero_add,one_mul,zero_mul,mul_one,prior,next]
    rw [show j+2+2=j+4 by omega, show j+1+2=j+3 by omega,pathStep]
    change bareCycle q (j+1)+c*(C (((j+1 : ℕ) : ℤ)+2)*paths q (j+3))+
      C q*(C ((j : ℤ)+2)*paths q (j+2))-C (2*epsilon j) =
      C (((j+2 : ℕ) : ℤ)+2)*(c*paths q (j+3)+C q*paths q (j+2))
    simp only [Nat.cast_add,Nat.cast_one,map_add,map_mul,map_one,map_ofNat,Nat.cast_ofNat] at middle ⊢
    linear_combination middle

end PathDerivatives

-- PowerCoefficientBounds
namespace PowerCoefficientBounds

open Polynomial TailPolynomials

theorem step_identity (q : ℤ) (p j : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    q*((j+1 : ℕ) : ℤ)*A.coeff (j+1) + (j : ℤ)*A.coeff j = (p : ℤ)*A.coeff j := by
  let base : ℤ[X] := C q+X
  let A := base^p
  have derive : base * derivative A = C (p : ℤ)*A := by
    cases p with
    | zero => simp [A]
    | succ p =>
      change base * derivative (base^(p+1)) = C ((p+1 : ℕ) : ℤ) * base^(p+1)
      have baseDiff : derivative base = 1 := by simp [base]
      rw [derivative_pow_succ,baseDiff,mul_one,pow_succ]
      push_cast
      ring
  have measured := congrArg (fun P : ℤ[X] => P.coeff j) derive
  change q*((j+1 : ℕ) : ℤ)*A.coeff (j+1) + (j : ℤ)*A.coeff j = (p : ℤ)*A.coeff j
  cases j with
  | zero =>
    simp only [base,add_mul,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,
      coeff_derivative,Nat.zero_add,Nat.cast_one,mul_one] at measured
    simpa using measured
  | succ j =>
    simp only [base,add_mul,coeff_add,coeff_C_mul,coeff_X_mul,coeff_derivative] at measured
    push_cast at measured ⊢
    simpa only [mul_assoc,mul_left_comm,mul_comm] using measured

theorem weighted_step (q : ℤ) (hq : 0 ≤ q) (p j : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    q*((j+1 : ℕ) : ℤ)*A.coeff (j+1) ≤ (p : ℤ)*A.coeff j := by
  intro A
  have lost : 0 ≤ (j : ℤ)*A.coeff j :=
    mul_nonneg (by positivity) (coeffs_pow_nonneg (coeffs_linear_nonneg hq) p j)
  have measured := step_identity q p j
  linarith

theorem one_step (q : ℤ) (hq : 0 ≤ q) (p j : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    q*A.coeff (j+1) ≤ (p : ℤ)*A.coeff j := by
  intro A
  have lost : 0 ≤ q*(j : ℤ)*A.coeff (j+1) :=
    mul_nonneg (mul_nonneg hq (by positivity)) (coeffs_pow_nonneg (coeffs_linear_nonneg hq) p (j+1))
  have measured := weighted_step q hq p j
  change q*((j+1 : ℕ) : ℤ)*A.coeff (j+1) ≤ (p : ℤ)*A.coeff j at measured
  push_cast at measured
  nlinarith

theorem two_steps (q : ℤ) (hq : 0 ≤ q) (p j : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    2*q^2*A.coeff (j+2) ≤ (p : ℤ)^2*A.coeff j := by
  intro A
  have far : 0 ≤ A.coeff (j+2) := coeffs_pow_nonneg (coeffs_linear_nonneg hq) p (j+2)
  have slack : 0 ≤ (j : ℤ)*q^2*A.coeff (j+2) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg q)) far
  have later := mul_le_mul_of_nonneg_left (weighted_step q hq p (j+1)) hq
  have earlier := mul_le_mul_of_nonneg_left (one_step q hq p j) (show 0 ≤ (p : ℤ) by positivity)
  change q*(q*((j+1+1 : ℕ) : ℤ)*A.coeff (j+2)) ≤ q*((p : ℤ)*A.coeff (j+1)) at later
  change (p : ℤ)*(q*A.coeff (j+1)) ≤ (p : ℤ)*((p : ℤ)*A.coeff j) at earlier
  push_cast at later
  nlinarith

end PowerCoefficientBounds

-- TriangleAbsorption
namespace TriangleAbsorption

open Polynomial PathDerivatives PowerCoefficientBounds ShorteningIdentity SurgeryConstants
  TailPolynomials TailScoreBridge TransferStates

noncomputable def triangle (q : ℤ) (p : ℕ) : ℤ[X] := (close q 1 (TransferStates.star q p)).polynomial

def rootWeight (q : ℤ) : ℤ := q^2-q+1

theorem triangle_succ (q : ℤ) (p : ℕ) :
    triangle q (p+1) = (C q+X)^(p+1)*bareCycle q 1-C ((p+1 : ℕ) : ℤ)*X*(C q+X)^p*paths q 3 := by
  simp only [triangle,close,closeCycle,star_fst,star_snd,Nat.cast_add,Nat.cast_one]
  ring

theorem triangle_empty (q : ℤ) : triangle q 0 = bareCycle q 1 := by
  simp [triangle,close,closeCycle,TransferStates.star,unitRoot]

theorem triangle_derivative_form (q : ℤ) (p : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    triangle q p=A*bareCycle q 1-X*derivative A*paths q 3 := by
  intro A
  cases p with
  | zero => rw [triangle_empty]; simp [A]
  | succ p =>
    dsimp only [A]
    rw [triangle_succ,derivative_pow_succ]
    simp only [derivative_add,derivative_C,derivative_X,zero_add,mul_one,Nat.cast_add,Nat.cast_one]
    ring

theorem triangle_zero (q : ℤ) (hq : 1 ≤ q) (p : ℕ) :
    (triangle q p).coeff 0 = q^p*(q+1)*rootWeight q := by
  unfold triangle
  rw [hub_constant q hq]
  simp only [show epsilon 1 = -1 by decide,sub_neg_eq_add,rootWeight]
  ring

theorem triangle_first (q : ℤ) (hq : 1 ≤ q) (p : ℕ) :
    (triangle q p).coeff 1 = ((p : ℤ)+3)*q^p*rootWeight q := by
  have one : (bareCycle q 1).coeff 1=3*rootWeight q := by
    have h := congrArg (fun P : ℤ[X] => P.coeff 0) (bare_derivative q 1)
    simp only [coeff_C_mul,coeff_derivative,zero_add,Nat.cast_zero,Nat.cast_one,mul_one] at h
    rw [h]
    simp only [paths,mul_coeff_zero,coeff_add,coeff_C_zero,coeff_X_zero,add_zero,coeff_one_zero,
      coeff_zero,rootWeight]
    ring
  cases p with
  | zero => rw [triangle_empty]; simpa using one
  | succ p =>
    let A : ℤ[X] := (C q+X)^(p+1)
    let B : ℤ[X] := (C q+X)^p
    have a0 : A.coeff 0=q^(p+1) := by simp [A,coeff_zero_eq_eval_zero]
    have a1 : A.coeff 1=((p+1 : ℕ) : ℤ)*q^p := by
      apply mul_left_cancel₀ (show q ≠ 0 by omega)
      have d := step_identity q (p+1) 0
      change q*((0+1 : ℕ) : ℤ)*A.coeff (0+1)+(0 : ℤ)*A.coeff 0=((p+1 : ℕ) : ℤ)*A.coeff 0 at d
      simp only [zero_add,Nat.cast_one,mul_one,zero_mul,add_zero,a0,pow_succ] at d
      rw [d]
      ring
    have b0 : B.coeff 0=q^p := by simp [B,coeff_zero_eq_eval_zero]
    have w0 : (paths q 3).coeff 0=rootWeight q := by
      simp only [paths,mul_coeff_zero,coeff_add,coeff_C_zero,coeff_X_zero,add_zero,coeff_one_zero,
        coeff_zero,rootWeight]
      ring
    have q0 : (bareCycle q 1).coeff 0=(q+1)*rootWeight q := by
      rw [← triangle_empty q,triangle_zero q hq]
      simp
    rw [triangle_succ]
    change (A*bareCycle q 1-C ((p+1 : ℕ) : ℤ)*X*B*paths q 3).coeff 1 = _
    have split : C ((p+1 : ℕ) : ℤ)*X*B*paths q 3 = C ((p+1 : ℕ) : ℤ)*(X*(B*paths q 3)) := by ring
    rw [split,coeff_sub,mul_coeff_one,a0,a1,q0,one,coeff_C_mul,coeff_X_mul,mul_coeff_zero,b0,w0,pow_succ]
    push_cast
    ring

noncomputable def raw (q : ℤ) (p l : ℕ) : ℤ[X] :=
  triangle q p*bareCycle q l-triangle q (p+l+2)

theorem raw_expansion (q : ℤ) (p l : ℕ) :
    raw q p l = triangle q p*(bareCycle q l-(C q+X)^(l+2))+
      C ((l : ℤ)+2)*X*(C q+X)^(p+l+1)*paths q 3 := by
  let a : ℤ[X] := C q+X
  unfold raw
  rcases p with _ | p
  · rw [triangle_empty,show 0+l+2=l+1+1 by omega,triangle_succ]
    simp only [Nat.zero_add,Nat.cast_add,Nat.cast_one]
    rw [show l+1+1=l+2 by omega]
    simp only [map_add,map_one,map_ofNat]
    ring
  · rw [show p.succ+l+2=(p+l+2)+1 by omega,triangle_succ,triangle_succ]
    change (a^(p+1)*bareCycle q 1-C ((p+1 : ℕ) : ℤ)*X*a^p*paths q 3)*bareCycle q l-
      (a^(p+l+2+1)*bareCycle q 1-C ((p+l+2+1 : ℕ) : ℤ)*X*a^(p+l+2)*paths q 3) =
      (a^(p+1)*bareCycle q 1-C ((p+1 : ℕ) : ℤ)*X*a^p*paths q 3)*(bareCycle q l-a^(l+2))+
      C ((l : ℤ)+2)*X*a^(p.succ+l+1)*paths q 3
    rw [show p.succ+l+1=p+(l+2) by omega,show p+l+2+1=(p+1)+(l+2) by omega,
      show p+l+2=p+(l+2) by omega]
    simp only [pow_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_one,map_ofNat]
    ring

theorem raw_step (q : ℤ) (p l : ℕ) :
    let a : ℤ[X] := C q+X
    let c : ℤ[X] := C (q-1)+X
    raw q p (l+2) = c*raw q p (l+1)+C q*raw q p l+
      X^2*a^(p+l+1)*(C 2*a*(C (q-2)+X)+C ((p : ℤ)+(l : ℤ)+2)*paths q 3)-
      C (2*epsilon l)*X*triangle q p := by
  intro a c
  have cancel : (a+1)*paths q 3-bareCycle q 1 = C 2*X*(C (q-2)+X) := by
    simp only [a,paths,bareCycle,show epsilon 1 = -1 by decide,map_sub,map_one,map_ofNat,mul_one]
    norm_num
    ring
  have hub : a*triangle q p = a^(p+1)*bareCycle q 1-C (p : ℤ)*X*a^p*paths q 3 := by
    cases p with
    | zero => rw [triangle_empty]; simp
    | succ p =>
      rw [triangle_succ]
      change a*(a^(p+1)*bareCycle q 1-C ((p+1 : ℕ) : ℤ)*X*a^p*paths q 3) = _
      simp only [pow_succ]
      ring
  have cEq : c=a-1 := by simp only [a,c,map_sub,map_one]; ring
  rw [raw_expansion,raw_expansion,raw_expansion,bare_step]
  change triangle q p*(c*bareCycle q (l+1)+C q*bareCycle q l-C (2*epsilon l)*X-a^(l+2+2))+
    C (((l+2 : ℕ):ℤ)+2)*X*a^(p+(l+2)+1)*paths q 3 =
    c*(triangle q p*(bareCycle q (l+1)-a^(l+1+2))+C (((l+1 : ℕ):ℤ)+2)*X*a^(p+(l+1)+1)*paths q 3)+
    C q*(triangle q p*(bareCycle q l-a^(l+2))+C ((l : ℤ)+2)*X*a^(p+l+1)*paths q 3)+
    X^2*a^(p+l+1)*(C 2*a*(C (q-2)+X)+C ((p : ℤ)+(l : ℤ)+2)*paths q 3)-
    C (2*epsilon l)*X*triangle q p
  rw [show p+(l+2)+1=(p+l+1)+2 by omega,show p+(l+1)+1=(p+l+1)+1 by omega,
    show l+1+2=(l+2)+1 by omega,cEq]
  have closeForm : triangle q p*a^(l+2) =
      a^(p+l+1)*(a*bareCycle q 1-C (p : ℤ)*X*paths q 3) := by
    rw [show l+2=1+(l+1) by omega,pow_add,pow_one,← mul_assoc,mul_comm (triangle q p) a,hub]
    rw [show p+l+1=p+(l+1) by omega,pow_add,pow_succ]
    ring
  simp only [a,pow_add,pow_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_one,map_ofNat] at closeForm cancel ⊢
  linear_combination (X*((C q+X)^p*(C q+X)^l*(C q+X))*(C q+X))*cancel - X*closeForm

end TriangleAbsorption

-- RingList
namespace RingList

open Function PathEdges RingOrder RingRotate SingleCycle

variable {α : Type*} [Fintype α]

theorem exists_order_from (f : α → α) (inj : Injective f) (visits : VisitsAll f)
    (loopless : ∀ v, f v ≠ v) (hub : α) :
    ∃ tail : List α, tail ≠ [] ∧ (hub::tail).Nodup ∧ (∀ v, v ∈ hub::tail) ∧
      Cycle.Chain (fun v w => f v = w) ((hub::tail) : Cycle α) := by
  obtain ⟨pred,before⟩ := (Finite.injective_iff_surjective.mp inj) hub
  obtain ⟨nodes,nonempty,distinct,cover,headEq,lastEq,steps⟩ := linear_order f inj visits pred
  cases nodes with
  | nil => exact (nonempty rfl).elim
  | cons first tail =>
    change first = f pred at headEq
    have same := headEq.trans before
    clear headEq
    subst first
    have plain := (path_iff_chain f hub tail).mp (matches_of_get f hub tail steps)
    have close : f ((hub::tail).getLast (by simp)) = hub := (congrArg f lastEq).trans before
    have cyclic : Cycle.Chain (fun v w => f v = w) ((hub::tail) : Cycle α) := by
      apply (Cycle.chain_coe_cons _ _ _).mpr
      change ((hub::tail) ++ [hub]).IsChain (fun v w => f v = w)
      apply plain.append (by simp)
      intro v hv w hw
      have ends : v = (hub::tail).getLast (by simp) := by
        have same : some ((hub::tail).getLast (by simp)) = some v := by
          simpa only [List.getLast?_eq_some_getLast (by simp : hub::tail ≠ []),Option.mem_def] using hv
        exact (Option.some.inj same).symm
      have starts : w = hub := (show hub = w by simpa using hw).symm
      simpa only [ends,starts] using close
    have more : tail ≠ [] := by
      intro empty
      subst tail
      exact loopless hub (Cycle.chain_singleton _ _ |>.mp cyclic)
    exact ⟨tail,more,distinct,cover,cyclic⟩

end RingList

-- LeafAlgebra
namespace LeafAlgebra

open scoped Classical BigOperators

def score {α : Type*} [Fintype α] (constant first second cross : ℤ) (x : α → Bool) : ℤ :=
  constant + (∑ i, if x i then first else second) -
    ∑ i, ∑ j, if x i && !x j then cross else 0

theorem score_le_endpoint {α : Type*} [Fintype α] (constant first second cross : ℤ)
    (hc : 0 ≤ cross) (x : α → Bool) :
    score constant first second cross x ≤
      max (score constant first second cross (fun _ : α => true))
        (score constant first second cross (fun _ : α => false)) := by
  have hpen : (0 : ℤ) ≤ ∑ i : α, ∑ j : α, if x i && !x j then cross else 0 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hc
    · rfl
  rcases le_total first second with h | h
  · apply le_trans _ (le_max_right _ _)
    unfold score
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.false_and,
      Finset.sum_const_zero, sub_zero]
    have hsum : (∑ i : α, if x i then first else second) ≤ ∑ _ : α, second := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact h
      · rfl
    linarith
  · apply le_trans _ (le_max_left _ _)
    unfold score
    simp only [↓reduceIte, Bool.not_true, Bool.true_and, Bool.false_eq_true,
      Finset.sum_const_zero, sub_zero]
    have hsum : (∑ i : α, if x i then first else second) ≤ ∑ _ : α, first := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · rfl
      · exact h
    linarith

end LeafAlgebra

-- LeafTraces
namespace LeafTraces

open scoped BigOperators Classical

inductive Trace (α : Type*)
  | never
  | always
  | whenTrue (i : α)
  | whenFalse (i : α)
  | unlessSplit (i j : α)
  deriving DecidableEq

def flipTargets {γ : Type*} : Trace γ → Trace γ
  | .never => .never
  | .always => .always
  | .whenTrue i => .whenFalse i
  | .whenFalse i => .whenTrue i
  | .unlessSplit i j => .unlessSplit j i

theorem flipTargets_injective {γ : Type*} : Function.Injective (flipTargets (γ := γ)) := by
  have inverse (t : Trace γ) : flipTargets (flipTargets t) = t := by cases t <;> rfl
  exact Function.LeftInverse.injective inverse

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [Fintype β]

def outcome (x : α → Bool) : Trace α → ℤ
  | .never => 0
  | .always => 1
  | .whenTrue i => if x i then 1 else 0
  | .whenFalse i => if x i then 0 else 1
  | .unlessSplit i j => if x i && !x j then 0 else 1

def baseline : Trace α → ℤ
  | .always | .unlessSplit _ _ => 1
  | _ => 0

def penalty (x : α → Bool) : Trace α → ℤ
  | .unlessSplit i j => if x i && !x j then 1 else 0
  | _ => 0

theorem outcome_split (x : α → Bool) (t : Trace α) :
    outcome x t = baseline t + (∑ i, if x i then
      (if t = .whenTrue i then 1 else 0) else (if t = .whenFalse i then 1 else 0)) - penalty x t := by
  classical
  cases t with
  | never => simp [outcome, baseline, penalty, ite_self]
  | always => simp [outcome, baseline, penalty, ite_self]
  | whenTrue i =>
    simp only [outcome, baseline, penalty, Trace.whenTrue.injEq, reduceCtorEq, ↓reduceIte, zero_add, sub_zero]
    have row (j : α) : (if x j then (if i=j then (1 : ℤ) else 0) else 0) =
        if i=j then (if x i then 1 else 0) else 0 := by
      by_cases e : i=j
      · subst j; simp
      · simp [e]
    simp only [row, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | whenFalse i =>
    simp only [outcome, baseline, penalty, Trace.whenFalse.injEq, reduceCtorEq, ↓reduceIte, zero_add, sub_zero]
    have row (j : α) : (if x j then 0 else (if i=j then (1 : ℤ) else 0)) =
        if i=j then (if x i then 0 else 1) else 0 := by
      by_cases e : i=j
      · subst j; simp
      · simp [e]
    simp only [row, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | unlessSplit i j =>
    simp [outcome, baseline, penalty, ite_self]
    split_ifs <;> norm_num

noncomputable def weight (trace : β → Trace α) (t : Trace α) : ℤ :=
  ∑ r, if trace r=t then 1 else 0

noncomputable def total (trace : β → Trace α) (x : α → Bool) : ℤ := ∑ r, outcome x (trace r)

theorem total_split (trace : β → Trace α) (x : α → Bool) :
    total trace x = (∑ r, baseline (trace r)) +
      (∑ i, if x i then weight trace (.whenTrue i) else weight trace (.whenFalse i)) -
      ∑ r, penalty x (trace r) := by
  simp only [total, outcome_split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset α))]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : x i = true <;> simp [weight, e]

theorem total_le_constant (trace : β → Trace α)
    (balance : ∀ i, weight trace (.whenTrue i) = weight trace (.whenFalse i))
    (x : α → Bool) (b : Bool) : total trace x ≤ total trace (fun _ => b) := by
  have nonnegative : 0 ≤ ∑ r, penalty x (trace r) := by
    apply Finset.sum_nonneg
    intro r _
    cases trace r <;> simp [penalty] <;> split_ifs <;> omega
  have vanishes (r : β) : penalty (fun _ => b) (trace r) = 0 := by
    cases b <;> cases trace r <;> rfl
  rw [total_split, total_split]
  simp only [balance, ite_self, vanishes, Finset.sum_const_zero, sub_zero]
  exact sub_le_self _ nonnegative

theorem total_le_of_target_swap (trace : β → Trace α) (move : Equiv.Perm β)
    (covariant : ∀ r, trace (move r) = flipTargets (trace r))
    (x : α → Bool) (b : Bool) : total trace x ≤ total trace (fun _ => b) := by
  apply total_le_constant trace _ x b
  intro i
  have eq (t : Trace α) : weight trace t = weight trace (flipTargets t) := by
    apply Fintype.sum_equiv move
    intro r
    rw [covariant r]
    simp only [flipTargets_injective.eq_iff]
  exact eq (.whenTrue i)

theorem total_le_endpoint (trace : β → Trace α) (first second : ℤ)
    (hfirst : ∀ i, weight trace (.whenTrue i)=first)
    (hsecond : ∀ i, weight trace (.whenFalse i)=second) (x : α → Bool) :
    total trace x ≤ max (total trace (fun _ => true)) (total trace (fun _ => false)) := by
  let constant : ℤ := ∑ r, baseline (trace r)
  have hp : 0 ≤ ∑ r, penalty x (trace r) := by
    apply Finset.sum_nonneg
    intro r _
    cases trace r <;> simp [penalty] <;> split_ifs <;> omega
  have current : total trace x ≤ LeafAlgebra.score constant first second 0 x := by
    rw [total_split, LeafAlgebra.score]
    simp only [hfirst, hsecond, ite_self, Finset.sum_const_zero, sub_zero]
    exact sub_le_self _ hp
  have endpt (b : Bool) : LeafAlgebra.score constant first second 0 (fun _ : α => b) =
      total trace (fun _ => b) := by
    rw [total_split, LeafAlgebra.score]
    simp only [hfirst, hsecond, ite_self, Finset.sum_const_zero, sub_zero]
    have hz (r : β) : penalty (fun _ => b) (trace r) = 0 := by
      cases b <;> cases trace r <;> rfl
    simp only [hz, Finset.sum_const_zero, sub_zero, constant]
  exact current.trans (by simpa only [endpt] using
    LeafAlgebra.score_le_endpoint constant first second 0 (by omega) x)

end LeafTraces

-- TraceForPartial
namespace TraceForPartial

open AttachmentCertificate DisjointRoots DisjointTraps EndomapContraction EndomapOrbit
open LeafTraces PartialForest PartialTrap RootedContraction
open scoped Classical

variable {α : Type*}

noncomputable def fill (h : α → α) (s : Finset α) (a b : α) (x : Free s → Bool) (v : α) : α :=
  if hv : v∈s then h v else if x ⟨v,hv⟩ then a else b

theorem fixed (h : α → α) (s : Finset α) (a b : α) (x : Free s → Bool) :
    ∀ v∈s, fill h s a b x v=h v := by
  intro v hv
  simp [fill,hv]

theorem free (h : α → α) (s : Finset α) (a b : α) (x : Free s → Bool) (i : Free s) :
    fill h s a b x i=(if x i then a else b) := by
  simp [fill,i.property]

private def rootedTrace {β : Type*} : Option β → Option β → Trace β
  | none, none => .always
  | none, some i => .whenTrue i
  | some i, none => .whenFalse i
  | some _, some _ => .never

private theorem rootedTrace_correct {β : Type*} (x : β → Bool) (p q : Option β)
    (next : β → Option β) (choice : ∀ i, next i = if x i then p else q) :
    outcome x (rootedTrace p q) = if (weakGraph (ForestDet.step next)).Connected then 1 else 0 := by
  have image (i : β) : next i=p ∨ next i=q := by
    rw [choice]
    split_ifs <;> simp
  cases p <;> cases q <;> rw [connected_step_two_targets _ _ _ image] <;>
    simp [rootedTrace,outcome,choice]
  rename_i i
  cases x i <;> rfl

noncomputable def classify (h : α → α) (s : Finset α) (a b : α) : Trace (Free s) :=
  if hs : Forest h s then
    if root hs a=root hs b then .always else .unlessSplit (root hs a) (root hs b)
  else if HasOneOrbit h s then rootedTrace (slot h s a) (slot h s b)
  else .never

theorem classify_swap_targets (h : α → α) (s : Finset α) (a b : α) :
    classify h s b a = flipTargets (classify h s a b) := by
  by_cases forest : Forest h s
  · simp only [classify, dif_pos forest]
    by_cases same : root forest a = root forest b
    · simp [same, flipTargets]
    · simp [same, Ne.symm same, flipTargets]
  · simp only [classify, dif_neg forest]
    by_cases one : HasOneOrbit h s
    · simp only [if_pos one]
      cases slot h s a <;> cases slot h s b <;> rfl
    · simp [one, flipTargets]

private theorem connected_two_orbits_impossible {h f : α → α} {s : Finset α} {u v : α}
    (hu : Trapped h s u) (hv : Trapped h s v) (different : ¬Meet h u v)
    (kept : ∀ i∈s, f i=h i) : ¬(weakGraph f).Connected := by
  intro connected
  obtain ⟨i,j,eq⟩ := reachable_iff_meet.mp (connected u v)
  rw [iterate_completion kept (fun k _ => hu k),iterate_completion kept (fun k _ => hv k)] at eq
  exact different ⟨i,j,eq⟩

theorem classify_correct (h : α → α) (s : Finset α) (a b : α) (x : Free s → Bool) :
    outcome x (classify h s a b)=if (weakGraph (fill h s a b x)).Connected then 1 else 0 := by
  let f := fill h s a b x
  have kept := fixed h s a b x
  by_cases forest : Forest h s
  · let p := root forest a
    let q := root forest b
    have choice (i : Free s) : contracted forest f i=(if x i then p else q) := by
      rw [contracted,show f i=(if x i then a else b) from free h s a b x i]
      split_ifs <;> rfl
    have image (i : Free s) : contracted forest f i=p ∨ contracted forest f i=q := by
      rw [choice]
      split_ifs <;> simp
    have connected := (connected_completion_iff forest kept).trans
      (connected_two_targets (contracted forest f) p q image)
    change outcome x (if forest : Forest h s then
      (if root forest a=root forest b then .always else .unlessSplit (root forest a) (root forest b))
      else _) = if (weakGraph f).Connected then 1 else 0
    rw [dif_pos forest,connected]
    change outcome x (if p=q then .always else .unlessSplit p q)=_
    by_cases same : p=q
    · simp [same,outcome]
    · cases ha : x p <;> cases hb : x q <;> simp [same,Ne.symm same,choice,ha,hb,outcome]
  · by_cases one : HasOneOrbit h s
    · obtain ⟨w,hw,only⟩ := one
      let p := slot h s a
      let q := slot h s b
      let next (i : Free s) := slot h s (f i)
      have choice (i : Free s) : next i=if x i then p else q := by
        change slot h s (f i)=_
        rw [show f i=(if x i then a else b) from free h s a b x i]
        split_ifs <;> rfl
      have connected := (connected_completion_iff_rooted hw only kept).trans
        (connected_step_iff next).symm
      have yes : HasOneOrbit h s := ⟨w,hw,only⟩
      simp only [classify,dif_neg forest,if_pos yes]
      change outcome x (rootedTrace p q) = if (weakGraph f).Connected then 1 else 0
      rw [connected]
      exact rootedTrace_correct x p q next choice
    · have trapped : ∃ v, Trapped h s v := by
        by_contra! absent
        exact forest (no_trap_iff_forest.mp absent)
      obtain ⟨v,hv⟩ := trapped
      have other : ∃ w, Trapped h s w ∧ ¬Meet h w v := by
        by_contra! absent
        exact one ⟨v,hv,absent⟩
      obtain ⟨w,hw,separate⟩ := other
      have impossible := connected_two_orbits_impossible hw hv separate kept
      simp [classify,forest,one,outcome,impossible]

end TraceForPartial

-- TraceSymmetry
namespace TraceSymmetry

open LeafTraces
open scoped Classical

variable {α β : Type*}

def rename (e : α → β) : Trace α → Trace β
  | .never => .never
  | .always => .always
  | .whenTrue i => .whenTrue (e i)
  | .whenFalse i => .whenFalse (e i)
  | .unlessSplit i j => .unlessSplit (e i) (e j)

theorem rename_injective (e : α ≃ β) : Function.Injective (rename e) := by
  have inverse (t : Trace α) : rename e.symm (rename e t) = t := by
    cases t <;> simp [rename]
  exact Function.LeftInverse.injective inverse

theorem outcome_rename (e : α → β) (x : β → Bool) (t : Trace α) :
    outcome x (rename e t) = outcome (x ∘ e) t := by
  cases t <;> rfl

theorem rename_comp {γ : Type*} (f : α → β) (g : β → γ) (t : Trace α) :
    rename g (rename f t) = rename (g ∘ f) t := by
  cases t <;> rfl

theorem rename_flip (e : α → β) (t : Trace α) :
    rename e (flipTargets t) = flipTargets (rename e t) := by
  cases t <;> rfl

theorem rename_id (t : Trace α) : rename id t = t := by
  cases t <;> rfl

variable [Fintype β]

theorem weight_rename (trace : β → Trace α) (e : Equiv.Perm α) (move : Equiv.Perm β)
    (covariant : ∀ r, trace (move r) = rename e (trace r)) (t : Trace α) :
    weight trace t = weight trace (rename e t) := by
  classical
  apply Fintype.sum_equiv move
  intro r
  rw [covariant r]
  simp only [(rename_injective e).eq_iff]

theorem endpoint_of_swaps [Fintype α] (trace : β → Trace α)
    (swaps : ∀ i j, ∃ move : Equiv.Perm β,
      ∀ r, trace (move r) = rename (Equiv.swap i j) (trace r)) (x : α → Bool) :
    total trace x ≤ max (total trace (fun _ => true)) (total trace (fun _ => false)) := by
  classical
  by_cases nonempty : Nonempty α
  · obtain ⟨i⟩ := nonempty
    apply total_le_endpoint trace (weight trace (.whenTrue i)) (weight trace (.whenFalse i))
    · intro j
      obtain ⟨move, covariant⟩ := swaps j i
      simpa [rename] using weight_rename trace (Equiv.swap j i) move covariant (.whenTrue j)
    · intro j
      obtain ⟨move, covariant⟩ := swaps j i
      simpa [rename] using weight_rename trace (Equiv.swap j i) move covariant (.whenFalse j)
  · apply total_le_endpoint trace 0 0
    all_goals intro i; exact False.elim (nonempty ⟨i⟩)

end TraceSymmetry

-- PartialRelabel
namespace PartialRelabel

open DisjointRoots DisjointTraps EndomapOrbit PartialForest PartialTrap Function
open scoped Classical

variable {α β : Type*} (e : α ≃ β) (s : Finset α) (t : Finset β)

def conjugate (h : α → α) (v : β) : β := e (h (e.symm v))

theorem conjugate_iterate (h : α → α) (v : α) (k : ℕ) :
    (conjugate e h)^[k] (e v) = e (h^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply', ih, conjugate, Equiv.symm_apply_apply]

variable (stable : ∀ v, e v ∈ t ↔ v ∈ s)

def freeEquiv : Free s ≃ Free t :=
  e.subtypeEquiv (fun v => not_congr (stable v).symm)

include stable in
theorem stops_iff (h : α → α) (v : α) (k : ℕ) :
    StopsAt (conjugate e h) t (e v) k ↔ StopsAt h s v k := by
  simp only [StopsAt, conjugate_iterate, stable]

include stable in
theorem forest_iff (h : α → α) : Forest (conjugate e h) t ↔ Forest h s := by
  constructor
  · intro forest v
    obtain ⟨k, stop⟩ := forest (e v)
    exact ⟨k, (stops_iff e s t stable h v k).mp stop⟩
  · intro forest v
    obtain ⟨k, stop⟩ := forest (e.symm v)
    simpa using (show ∃ k, StopsAt (conjugate e h) t (e (e.symm v)) k from
      ⟨k, (stops_iff e s t stable h _ k).mpr stop⟩)

include stable in
theorem trapped_iff (h : α → α) (v : α) :
    Trapped (conjugate e h) t (e v) ↔ Trapped h s v := by
  simp only [Trapped, conjugate_iterate, stable]

theorem meet_iff (h : α → α) (u v : α) :
    Meet (conjugate e h) (e u) (e v) ↔ Meet h u v := by
  simp only [Meet, conjugate_iterate, e.injective.eq_iff]

include stable in
theorem oneOrbit_iff (h : α → α) : HasOneOrbit (conjugate e h) t ↔ HasOneOrbit h s := by
  constructor
  · rintro ⟨v, trapped, unique⟩
    obtain ⟨w, rfl⟩ := e.surjective v
    refine ⟨w, (trapped_iff e s t stable h w).mp trapped, fun u hu => ?_⟩
    exact (meet_iff e h u w).mp (unique (e u) ((trapped_iff e s t stable h u).mpr hu))
  · rintro ⟨w, trapped, unique⟩
    refine ⟨e w, (trapped_iff e s t stable h w).mpr trapped, ?_⟩
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    exact fun hu => (meet_iff e h u w).mpr (unique u ((trapped_iff e s t stable h u).mp hu))

theorem root_conj {h : α → α} (before : Forest h s) (after : Forest (conjugate e h) t)
    (v : α) : root after (e v) = freeEquiv e s t stable (root before v) := by
  let k := (before v).choose
  let j := (after (e v)).choose
  have stop := (stops_iff e s t stable h v k).mpr (before v).choose_spec
  have same : j = k := stop_unique (after (e v)).choose_spec stop
  apply Subtype.ext
  change (conjugate e h)^[j] (e v) = e (h^[k] v)
  rw [same, conjugate_iterate]

theorem slot_conj (h : α → α) (v : α) :
    slot (conjugate e h) t (e v) = (slot h s v).map (freeEquiv e s t stable) := by
  by_cases hs : ∃ k, StopsAt h s v k
  · have after : ∃ k, StopsAt (conjugate e h) t (e v) k := by
      obtain ⟨k, hk⟩ := hs
      exact ⟨k, (stops_iff e s t stable h v k).mpr hk⟩
    have same : after.choose = hs.choose :=
      stop_unique after.choose_spec ((stops_iff e s t stable h v hs.choose).mpr hs.choose_spec)
    simp only [slot, dif_pos hs, dif_pos after, Option.map_some]
    apply congrArg some
    apply Subtype.ext
    change (conjugate e h)^[after.choose] (e v) = e (h^[hs.choose] v)
    rw [same, conjugate_iterate]
  · have absent : ¬ ∃ k, StopsAt (conjugate e h) t (e v) k := by
      rintro ⟨k, hk⟩
      exact hs ⟨k, (stops_iff e s t stable h v k).mp hk⟩
    simp only [slot, dif_neg hs, dif_neg absent, Option.map_none]

theorem classify_conj (h : α → α) (a b : α) :
    TraceForPartial.classify (conjugate e h) t (e a) (e b) =
      TraceSymmetry.rename (freeEquiv e s t stable) (TraceForPartial.classify h s a b) := by
  by_cases forest : Forest h s
  · have after := (forest_iff e s t stable h).mpr forest
    simp only [TraceForPartial.classify, dif_pos forest, dif_pos after,
      root_conj e s t stable forest after, (freeEquiv e s t stable).injective.eq_iff]
    split_ifs <;> rfl
  · have after := (forest_iff e s t stable h).not.mpr forest
    simp only [TraceForPartial.classify, dif_neg forest, dif_neg after]
    by_cases one : HasOneOrbit h s
    · have oneAfter := (oneOrbit_iff e s t stable h).mpr one
      simp only [if_pos one, if_pos oneAfter, slot_conj e s t stable]
      cases slot h s a <;> cases slot h s b <;> rfl
    · have notAfter := (oneOrbit_iff e s t stable h).not.mpr one
      simp only [if_neg one, if_neg notAfter]
      rfl

end PartialRelabel

-- RelabelTally
namespace RelabelTally

open ComponentWeights DisjointCounts DisjointRoots DisjointTraps EndomapOrbit PartialForest PartialRelabel
open PartialTrap Polynomial TailScoreBridge
open scoped BigOperators Classical

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem membership (e : α ≃ β) (s : Finset α) (v : α) :
    e v ∈ s.map e.toEmbedding ↔ v ∈ s := by simp

theorem rootSize_map (e : α ≃ β) {h : α → α} {s : Finset α}
    (old : Forest h s) (new : Forest (conjugate e h) (s.map e.toEmbedding)) (r : Free s) :
    rootSize new (freeEquiv e s (s.map e.toEmbedding) (membership e s) r) = rootSize old r := by
  let lift := freeEquiv e s (s.map e.toEmbedding) (membership e s)
  let move := e.subtypeEquiv (p := fun v => root old v = r) (q := fun w => root new w = lift r) (fun v => by
    rw [root_conj e s (s.map e.toEmbedding) (membership e s) old new]
    exact lift.injective.eq_iff.symm)
  exact (Nat.card_congr move).symm

theorem rowQ_map (N : ℤ) (e : α ≃ β) (h : α → α) (s : Finset α) :
    rowQ N (conjugate e h) (s.map e.toEmbedding) = rowQ N h s := by
  have same := forest_iff e s (s.map e.toEmbedding) (membership e s) h
  by_cases old : Forest h s
  · have new := same.mpr old
    let lift := freeEquiv e s (s.map e.toEmbedding) (membership e s)
    simp only [rowQ,dif_pos old,dif_pos new,rootsAt,components]
    apply Fintype.prod_equiv lift.symm
    intro w
    obtain ⟨v,rfl⟩ := lift.surjective w
    rw [lift.symm_apply_apply,rootSize_map e old new]
  · simp [rowQ,old,same.not.mpr old]

theorem rowR_map (N : ℤ) (e : α ≃ β) (h : α → α) (s : Finset α) :
    rowR N (conjugate e h) (s.map e.toEmbedding) = rowR N h s := by
  have same := oneOrbit_iff e s (s.map e.toEmbedding) (membership e s) h
  by_cases one : HasOneOrbit h s
  · have new := same.mpr one
    let traps := e.subtypeEquiv (p := Trapped h s) (q := Trapped (conjugate e h) (s.map e.toEmbedding))
      fun v => (trapped_iff e s (s.map e.toEmbedding) (membership e s) h v).symm
    let lift := freeEquiv e s (s.map e.toEmbedding) (membership e s)
    simp only [rowR,if_pos new,if_pos one,← Nat.card_congr traps,← Nat.card_congr lift]
  · simp [rowR,one,same.not.mpr one]

theorem tally_conj (N : ℤ) (e : α ≃ β) (h : α → α) :
    tally N (conjugate e h) = tally N h := by
  unfold tally
  rw [Contribution.mk.injEq]
  constructor
  · symm
    apply Fintype.sum_equiv e.finsetCongr
    intro s
    change C ((-1 : ℤ)^s.card)*rowQ N h s =
      C ((-1 : ℤ)^(s.map e.toEmbedding).card)*rowQ N (conjugate e h) (s.map e.toEmbedding)
    rw [Finset.card_map,rowQ_map]
  · symm
    apply Fintype.sum_equiv e.finsetCongr
    intro s
    change (-1 : ℤ)^s.card*rowR N h s =
      (-1 : ℤ)^(s.map e.toEmbedding).card*rowR N (conjugate e h) (s.map e.toEmbedding)
    rw [Finset.card_map,rowR_map]

theorem tally_partition (N : ℤ) (h : α → α) (part : α → Prop)
    (preserves : ∀ v, part (h v) ↔ part v) :
    let left := fun v : {v // part v} => ⟨h v.val,(preserves v.val).mpr v.property⟩
    let right := fun v : {v // ¬part v} => ⟨h v.val,(preserves v.val).not.mpr v.property⟩
    tally N h = combine (tally N left) (tally N right) := by
  intro left right
  let e := Equiv.sumCompl part
  have same : conjugate e (Sum.map left right) = h := by
    funext v
    obtain ⟨x,rfl⟩ := e.surjective v
    cases x <;> simp [conjugate,e,left,right]
  rw [← same, tally_conj, tally_split]

theorem orbit_invariant (h : α → α) (center v : α) : Meet h (h v) center ↔ Meet h v center := by
  have step : Meet h v (h v) := ⟨1,0,rfl⟩
  exact ⟨meet_trans step, meet_trans (meet_symm step)⟩

end RelabelTally

-- CoreRing
namespace CoreRing

open EndomapOrbit Function RelabelTally SingleCycle
open scoped Classical

variable {α : Type*}

def successor (h : α → α) (v : Set.range h) : Set.range h :=
  ⟨h v.val, ⟨v.val,rfl⟩⟩

theorem iterate_value (h : α → α) (k : ℕ) (v : Set.range h) :
    ((successor h)^[k] v).val = h^[k] v.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg h ih

theorem forward_of_meet {h : α → α} {v w : α}
    (periodic : w ∈ periodicPts h) (meets : Meet h v w) :
    ∃ j : ℕ, h^[j] v = w := by
  obtain ⟨i,j,same⟩ := meets
  let p := minimalPeriod h w
  have positive : 0 < p := minimalPeriod_pos_of_mem_periodicPts periodic
  have low : j ≤ p*j := by
    simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ p by omega)
  have multiple : IsPeriodicPt h (p*j) w := (isPeriodicPt_minimalPeriod h w).mul_const j
  refine ⟨p*j-j+i, ?_⟩
  rw [iterate_add_apply,same,← iterate_add_apply,Nat.sub_add_cancel low]
  exact multiple

variable [Fintype α]

theorem periodic_on_range (h : α → α) (injective : Set.InjOn h (Set.range h))
    (w : Set.range h) : w.val ∈ periodicPts h := by
  have injectiveCore : Injective (successor h) :=
    fun x y same => Subtype.ext (injective x.property y.property (congrArg Subtype.val same))
  have periodic : w ∈ periodicPts (successor h) := injectiveCore.mem_periodicPts w
  have positive := minimalPeriod_pos_of_mem_periodicPts periodic
  have witness := isPeriodicPt_minimalPeriod (successor h) w
  refine ⟨minimalPeriod (successor h) w,positive,?_⟩
  exact (iterate_value h _ w).symm.trans (congrArg (fun v : Set.range h => v.val) witness.eq)

theorem cyclic_range (h : α → α) (loopless : ∀ v, h v ≠ v)
    (injective : Set.InjOn h (Set.range h)) (hub : Set.range h)
    (shared : ∀ v : Set.range h, Meet h v.val hub.val) :
    ∃ tail : List α, tail ≠ [] ∧ (hub.val::tail).Nodup ∧
      (∀ v, v ∈ hub.val::tail ↔ v ∈ Set.range h) ∧
      Cycle.Chain (fun v w => h v = w) ((hub.val::tail) : Cycle α) ∧
      (∀ v ∈ hub.val::tail, h v ∈ hub.val::tail) ∧
      (∀ v ∈ hub.val::tail, ∃ j : ℕ, h^[j] v = hub.val) := by
  letI := Fintype.ofFinite (Set.range h)
  have coreInj : Injective (successor h) :=
    fun a b equal => Subtype.ext (injective a.property b.property (congrArg Subtype.val equal))
  have visits : VisitsAll (successor h) := by
    intro a b
    obtain ⟨k,hk⟩ := forward_of_meet (periodic_on_range h injective b)
      (meet_trans (shared a) (meet_symm (shared b)))
    exact ⟨k,Subtype.ext ((iterate_value h k a).trans hk)⟩
  obtain ⟨tail,nonempty,distinct,cover,cycle⟩ := RingList.exists_order_from (successor h) coreInj
    visits (fun v same => loopless v.val (congrArg Subtype.val same)) hub
  have layout (v : α) : v ∈ hub.val :: tail.map Subtype.val ↔ v ∈ Set.range h := by
    change v ∈ (hub::tail).map Subtype.val ↔ _
    constructor
    · intro hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      exact a.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v,hv⟩,cover _,rfl⟩
  refine ⟨tail.map Subtype.val,by simpa using nonempty,
    distinct.map Subtype.val_injective,layout,?_,?_,?_⟩
  · apply (Cycle.chain_coe_cons _ _ _).mpr
    have original := (Cycle.chain_coe_cons _ _ _).mp cycle
    have moved := List.isChain_map_of_isChain (S := fun v w : α => h v = w) Subtype.val
      (fun (a b : Set.range h) (eq : successor h a = b) =>
        congrArg (fun v : Set.range h => v.val) eq) original
    simpa only [List.map_cons,List.map_append,List.map_nil] using moved
  · intro v _
    exact (layout _).mpr ⟨v,rfl⟩
  · intro v hv
    exact forward_of_meet (periodic_on_range h injective hub) (shared ⟨v,(layout v).mp hv⟩)

end CoreRing

-- StarRingR
namespace StarRingR

open DisjointCounts DisjointTraps PartitionMasks Polynomial RingBlockWeights RingProperMask
open StarMaskRoots StarMaskSum StarRingQ TailPolynomials TailScoreBridge TransferStates
open scoped BigOperators Classical

variable {α : Type*}

private def mass (l : ℕ) (x : State) : ℤ :=
  (l+1 : ℕ)*(x.1.coeff 0) + x.2.coeff 0

private theorem mass_sum (l : ℕ) {ι : Type*} (S : Finset ι) (f : ι → State) :
    (∑ i ∈ S, mass l (f i)) = mass l (∑ i ∈ S, f i) := by
  simp only [mass,Prod.fst_sum,Prod.snd_sum,finsetSum_coeff,Finset.mul_sum,Finset.sum_add_distrib]

private theorem mass_mask (q : ℤ) (l : ℕ) (leaves active : Finset α) :
    mass l (maskState q leaves active) =
      (-1 : ℤ)^active.card * ((active.card+(l+2) : ℕ) : ℤ) * (q+1)^(leaves.card-active.card) := by
  simp [mass,maskState,scale,stateOf,coeff_zero_eq_eval_zero]
  ring

variable [Fintype α]

theorem tallyR (q : ℤ) (hub : α) (tail : List α) (l : ℕ) (length : tail.length = l+1)
    (distinct : (hub::tail).Nodup) {h : α → α}
    (cycle : Cycle.Chain (fun v w => h v = w) ((hub::tail) : Cycle α))
    (closed : ∀ v ∈ hub::tail, h v ∈ hub::tail)
    (reach : ∀ v ∈ hub::tail, ∃ j : ℕ, h^[j] v = hub)
    (leaves : Finset α) (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ hub::tail)
    (leavesPoint : ∀ v ∈ leaves, h v = hub) :
    (tally (q+1) h).trapped = (close q l (TransferStates.star q leaves.card)).trapped := by
  classical
  let nodes := (hub::tail).toFinset
  have apart : Disjoint leaves nodes := Finset.disjoint_left.mpr
    (fun v hl hn => (leaf_iff v).mp hl (List.mem_toFinset.mp hn))
  have cover : leaves ∪ nodes = Finset.univ := by
    ext v
    simp only [nodes,Finset.mem_union,Finset.mem_univ,leaf_iff,List.mem_toFinset,iff_true]
    exact (em (v ∈ hub::tail)).elim Or.inr Or.inl
  have cardNodes : nodes.card = l+2 := by
    rw [show nodes = (hub::tail).toFinset from rfl,List.toFinset_card_of_nodup distinct,List.length_cons,length]
  change (∑ s : Finset α, (-1 : ℤ)^s.card * rowR (q+1) h s) =
    epsilon l * mass l (TransferStates.star q leaves.card)
  rw [sum_by_parts leaves nodes apart cover,← summed_state,← mass_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro active inLeaves
  have sub := Finset.mem_powerset.mp inLeaves
  have toHub (v) (hv : v ∈ active) := leavesPoint v (sub hv)
  have knownFree (v : α) (mem : v ∈ hub::tail) : v ∉ active :=
    fun hv => (leaf_iff v).mp (sub hv) mem
  let before := mask_forest (knownFree hub List.mem_cons_self) toHub
  calc
    _ = (-1 : ℤ)^(active ∪ nodes).card * rowR (q+1) h (active ∪ nodes) := by
      refine Finset.sum_eq_single nodes ?_ ?_
      · intro u mem diff
        have forest := forest_of_proper_mask (hub::tail) distinct before knownFree
          (fun _ _ => rfl) cycle u (Finset.mem_powerset.mp mem) diff
        have no : ¬HasOneOrbit h (active ∪ u) := fun one => oneOrbit_not_forest one forest
        simp [rowR,no]
      · exact fun h => (h (Finset.mem_powerset.mpr le_rfl)).elim
    _ = _ := by
      have disjoint := apart.mono_left sub
      rw [full_trap_row (q+1) (hub::tail) leaves List.mem_cons_self leaf_iff sub toHub closed reach,
        Finset.card_union_of_disjoint disjoint,cardNodes,mass_mask,epsilon_eq_pow,pow_add]
      rw [show (-1 : ℤ)^(l+2) = (-1 : ℤ)^l by rw [pow_add]; norm_num]
      ring

theorem tally_ring (q : ℤ) (hub : α) (tail : List α) (l : ℕ) (length : tail.length = l+1)
    (distinct : (hub::tail).Nodup) {h : α → α}
    (cycle : Cycle.Chain (fun v w => h v = w) ((hub::tail) : Cycle α))
    (closed : ∀ v ∈ hub::tail, h v ∈ hub::tail)
    (reach : ∀ v ∈ hub::tail, ∃ j : ℕ, h^[j] v = hub)
    (leaves : Finset α) (leaf_iff : ∀ v, v ∈ leaves ↔ v ∉ hub::tail)
    (leavesPoint : ∀ v ∈ leaves, h v = hub) :
    tally (q+1) h = close q l (TransferStates.star q leaves.card) := by
  have qEq := tallyQ q hub tail l length distinct cycle closed leaves leaf_iff leavesPoint
  have rEq := tallyR q hub tail l length distinct cycle closed reach leaves leaf_iff leavesPoint
  cases tallyEq : tally (q+1) h
  rw [tallyEq] at qEq rEq
  rw [Contribution.mk.injEq]
  exact ⟨qEq,rEq⟩

end StarRingR

-- OneRingComponent
namespace OneRingComponent

open CoreRing DisjointCounts EndomapOrbit StarRingR TailScoreBridge TransferStates
open scoped Classical

variable {α : Type*} [Fintype α]

noncomputable def leaves (h : α → α) : Finset α :=
  Finset.univ.filter (fun v => v ∉ Set.range h)

theorem mem_leaves (h : α → α) (v : α) : v ∈ leaves h ↔ v ∉ Set.range h := by
  simp [leaves]

theorem tally_component (q : ℤ) (h : α → α) (loopless : ∀ v, h v ≠ v)
    (injective : Set.InjOn h (Set.range h)) (hub : Set.range h)
    (shared : ∀ v : Set.range h, Meet h v.val hub.val)
    (toHub : ∀ v ∉ Set.range h, h v = hub.val) :
    ∃ l : ℕ, Fintype.card α = (leaves h).card+l+2 ∧
      tally (q+1) h = close q l (TransferStates.star q (leaves h).card) := by
  obtain ⟨tail,nonempty,distinct,cover,cycle,closed,reach⟩ := cyclic_range h loopless injective hub shared
  let l := tail.length-1
  have length : tail.length = l+1 := by
    have positive := List.length_pos_of_ne_nil nonempty
    dsimp only [l]
    omega
  have leaf_iff (v : α) : v ∈ leaves h ↔ v ∉ hub.val::tail :=
    (mem_leaves h v).trans (not_congr (cover v).symm)
  refine ⟨l,?_,tally_ring q hub.val tail l length distinct cycle closed reach (leaves h)
    leaf_iff (fun v hv => toHub v ((mem_leaves h v).mp hv))⟩
  have apart : Disjoint (leaves h) (hub.val::tail).toFinset :=
    Finset.disjoint_left.mpr (fun v hl hn => (leaf_iff v).mp hl (List.mem_toFinset.mp hn))
  have all : leaves h ∪ (hub.val::tail).toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_union,Finset.mem_univ,leaf_iff,List.mem_toFinset,iff_true]
    exact (em (v ∈ hub.val::tail)).elim Or.inr Or.inl
  rw [← Finset.card_univ,← all,Finset.card_union_of_disjoint apart,List.toFinset_card_of_nodup distinct,
    List.length_cons,length]
  omega

theorem tally_pure_component (q : ℤ) (h : α → α) (loopless : ∀ v, h v ≠ v)
    (injective : Function.Injective h) (hub : α) (shared : ∀ v, Meet h v hub) :
    ∃ l : ℕ, Fintype.card α = l+2 ∧
      tally (q+1) h = close q l unitRoot := by
  have surjective := Finite.injective_iff_surjective.mp injective
  have noLeaves : leaves h = ∅ := by
    ext v
    simp only [mem_leaves,Finset.notMem_empty,iff_false,not_not]
    exact surjective v
  obtain ⟨l,size,weight⟩ := tally_component q h loopless injective.injOn ⟨hub,surjective hub⟩
    (fun v => shared v.val) (fun v hv => (hv (surjective v)).elim)
  rw [noLeaves,Finset.card_empty,zero_add] at size
  rw [noLeaves,Finset.card_empty,TransferStates.star] at weight
  exact ⟨l,size,weight⟩

end OneRingComponent

-- RestrictedOrbit
namespace RestrictedOrbit

open EndomapOrbit Function RelabelTally

variable {α : Type*} (h : α → α) (P : α → Prop)

def restrict (closed : ∀ v, P v → P (h v)) : {v // P v} → {v // P v} :=
  fun v => ⟨h v.val, closed v.val v.property⟩

theorem iterate_restricted (closed : ∀ v, P v → P (h v))
    (k : ℕ) (v : {v // P v}) : ((restrict h P closed)^[k] v).val = h^[k] v.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg h ih

theorem meet_restricted (closed : ∀ v, P v → P (h v)) (v w : {v // P v}) :
    Meet (restrict h P closed) v w ↔ Meet h v.val w.val := by
  constructor
  · rintro ⟨a,b,eq⟩
    exact ⟨a,b,by simpa only [iterate_restricted] using congrArg Subtype.val eq⟩
  · rintro ⟨a,b,eq⟩
    exact ⟨a,b,Subtype.ext (by simpa only [iterate_restricted] using eq)⟩

theorem range_restricted (invariant : ∀ v, P (h v) ↔ P v) (v : {v // P v}) :
    v ∈ Set.range (restrict h P (fun x => (invariant x).mpr)) ↔ v.val ∈ Set.range h := by
  constructor
  · rintro ⟨w,eq⟩
    exact ⟨w.val,congrArg Subtype.val eq⟩
  · rintro ⟨w,eq⟩
    exact ⟨⟨w,(invariant w).mp ((congrArg P eq).mpr v.property)⟩,Subtype.ext eq⟩

theorem restrict_injective (closed : ∀ v, P v → P (h v)) (injective : Injective h) :
    Injective (restrict h P closed) :=
  fun _ _ eq => Subtype.ext (injective (congrArg Subtype.val eq))

theorem restrict_loopless (closed : ∀ v, P v → P (h v)) (loopless : ∀ v, h v ≠ v) :
    ∀ v, restrict h P closed v ≠ v :=
  fun v eq => loopless v.val (congrArg Subtype.val eq)

end RestrictedOrbit

-- PureRingFactors
namespace PureRingFactors

open ComponentWeights DisjointCounts DisjointRoots DisjointTraps EndomapOrbit Function
open OneRingComponent PartialForest Polynomial RelabelTally RestrictedOrbit TailScoreBridge TransferStates
open scoped BigOperators Classical

noncomputable def product (q : ℤ) : List ℕ → Contribution
  | [] => ⟨1,0⟩
  | l::rest => combine (close q l unitRoot) (product q rest)

theorem empty_tally {α : Type*} [Fintype α] [IsEmpty α] (N : ℤ) (h : α → α) :
    tally N h = ⟨1,0⟩ := by
  have masks : (Finset.univ : Finset (Finset α)) = {∅} := by
    ext s
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v _ => isEmptyElim v
    exact ⟨fun _ => Finset.mem_singleton.mpr empty, fun _ => Finset.mem_univ _⟩
  have forest : Forest h (∅ : Finset α) := fun v => isEmptyElim v
  have no : ¬HasOneOrbit h (∅ : Finset α) := fun ⟨v,_⟩ => isEmptyElim v
  unfold tally
  rw [masks]
  simp [rowQ,forest,rootsAt,components,rowR,no]

universe u

set_option maxHeartbeats 1200000 in
theorem tally_permutation (q : ℤ) :
    ∀ n : ℕ, ∀ {α : Type u} [Fintype α] (h : α → α),
      Fintype.card α = n → Injective h → (∀ v, h v ≠ v) →
      ∃ rings : List ℕ, n = (rings.map (fun l => l+2)).sum ∧ tally (q+1) h = product q rings := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α inst h card injective loopless
    by_cases empty : n = 0
    · haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp (card.trans empty)
      exact ⟨[],empty,empty_tally (q+1) h⟩
    have nonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let hub := Classical.choice nonempty
    let P (v : α) := Meet h v hub
    have stable (v : α) : P (h v) ↔ P v := orbit_invariant h hub v
    let hL := restrict h P (fun v => (stable v).mpr)
    let hR := restrict h (fun v => ¬P v) (fun v => (stable v).not.mpr)
    have total : Fintype.card {v // P v} + Fintype.card {v // ¬P v} = n := by
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl P), card]
    let leftHub : {v // P v} := ⟨hub,⟨0,0,rfl⟩⟩
    have shared (v : {v // P v}) : Meet hL v leftHub :=
      (meet_restricted h P _ v leftHub).mpr v.property
    obtain ⟨l,size,weight⟩ := tally_pure_component q hL
      (restrict_loopless h P _ loopless) (restrict_injective h P _ injective) leftHub shared
    have smaller : Fintype.card {v // ¬P v} < n := by omega
    obtain ⟨rest,rightSize,rightWeight⟩ := ih _ smaller hR rfl
      (restrict_injective h (fun v => ¬P v) _ injective)
      (restrict_loopless h (fun v => ¬P v) _ loopless)
    refine ⟨l::rest,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · have factorization : tally (q+1) h = combine (tally (q+1) hL) (tally (q+1) hR) :=
        tally_partition (q+1) h P stable
      rw [factorization,weight,rightWeight,product]

end PureRingFactors

-- ExternalRingBounds
namespace ExternalRingBounds

open Polynomial PureRingFactors TailPolynomials TailScoreBridge TransferStates

def vertices (rings : List ℕ) : ℕ := (rings.map (fun l => l+2)).sum

theorem product_polynomial (q : ℤ) (rings : List ℕ) :
    (product q rings).polynomial = cycleProduct q rings := by
  induction rings with
  | nil => rfl
  | cons l rest ih =>
    change (close q l unitRoot).polynomial*(product q rest).polynomial = _
    rw [ih]
    simp [cycleProduct,close,closeCycle,unitRoot]

private theorem merge_bound (L : ℤ) (hL : 0 ≤ L) (a b : Contribution) (m n : ℕ)
    (apos : 0 ≤ a.polynomial.coeff 0) (bpos : 0 ≤ b.polynomial.coeff 0)
    (ha : L*|a.trapped| ≤ (m : ℤ)*a.polynomial.coeff 0)
    (hb : L*|b.trapped| ≤ (n : ℤ)*b.polynomial.coeff 0) :
    L*|(combine a b).trapped| ≤ ((m+n : ℕ) : ℤ)*(combine a b).polynomial.coeff 0 := by
  let A := a.polynomial.coeff 0
  let B := b.polynomial.coeff 0
  have first : L * |a.trapped*B+A*b.trapped| ≤ L*(|a.trapped| * B + A * |b.trapped|) := by
    have triangle := abs_add_le (a.trapped*B) (A*b.trapped)
    have nonnegA : 0 ≤ A := apos
    have nonnegB : 0 ≤ B := bpos
    rw [abs_mul,abs_mul,abs_of_nonneg nonnegA,abs_of_nonneg nonnegB] at triangle
    exact mul_le_mul_of_nonneg_left triangle hL
  simp only [combine,mul_coeff_zero,Nat.cast_add]
  change L * |a.trapped*B+A*b.trapped| ≤ ((m : ℤ)+(n : ℤ))*(A*B)
  apply first.trans
  have termA := mul_le_mul_of_nonneg_right ha bpos
  have termB := mul_le_mul_of_nonneg_left hb apos
  change L * |a.trapped| * B ≤ (m : ℤ)*A*B at termA
  change A*(L * |b.trapped|) ≤ A*((n : ℤ)*B) at termB
  nlinarith [termA,termB]

theorem absolute_trapped (q : ℤ) (hq : 2 ≤ q) (rings : List ℕ) :
    (q^2-1)*|(product q rings).trapped| ≤
      (vertices rings : ℤ)*(product q rings).polynomial.coeff 0 := by
  induction rings with
  | nil => simp [product,vertices]
  | cons l rest ih =>
    have nonneg : 0 ≤ q^2-1 := by nlinarith
    have rightPositive : 0 ≤ (product q rest).polynomial.coeff 0 := by
      rw [product_polynomial]
      exact ((cycleProduct_positive q hq rest).1 0)
    have single : (q^2-1)*|(close q l unitRoot).trapped| ≤
        ((l+2 : ℕ) : ℤ)*(close q l unitRoot).polynomial.coeff 0 := by
      have qpow : q^2 ≤ q^(l+2) := by
        rw [pow_add]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ q by omega) (n := l)) (sq_nonneg q)
      have sign : epsilon l ≤ 1 := by
        unfold epsilon
        split_ifs <;> omega
      have bound : q^2-1 ≤ q^(l+2)-epsilon l := by omega
      have size : 0 ≤ ((l+2 : ℕ) : ℤ) := by positivity
      simp only [close,closeCycle,unitRoot,one_mul,sub_self,zero_mul,add_zero,
        coeff_one_zero,mul_one,abs_mul,epsilon_abs,one_mul,
        bare_constant q (by omega : 1 ≤ q)]
      have productBound := mul_le_mul_of_nonneg_left bound size
      push_cast at productBound ⊢
      rw [abs_of_nonneg (show 0 ≤ (l : ℤ)+1+1 by positivity)]
      nlinarith
    change (q^2-1)*|(combine (close q l unitRoot) (product q rest)).trapped| ≤ _
    have leftNonneg : 0 ≤ (close q l unitRoot).polynomial.coeff 0 := by
      simpa [close,closeCycle,unitRoot] using (bare_positive q hq l).1 0
    have merged := merge_bound (q^2-1) nonneg _ _ (l+2) (vertices rest)
      leftNonneg rightPositive single ih
    change _ ≤ ((l+2+vertices rest : ℕ) : ℤ) *
      (combine (close q l unitRoot) (product q rest)).polynomial.coeff 0
    exact merged

theorem trapped_lt_constant (q : ℤ) (hq : 2 ≤ q) (rings : List ℕ)
    (small : (vertices rings : ℤ) ≤ q) :
    |(product q rings).trapped| < (product q rings).polynomial.coeff 0 := by
  let E := (product q rings).polynomial.coeff 0
  have positive : 0 < E := by
    change 0 < (product q rings).polynomial.coeff 0
    rw [product_polynomial]
    exact lt_of_lt_of_le (by norm_num) (cycleProduct_positive q hq rings).2
  have capacity : (vertices rings : ℤ) < q^2-1 := by
    nlinarith [mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ q+1 by omega)]
  have lower := mul_lt_mul_of_pos_right capacity positive
  have upper := absolute_trapped q hq rings
  exact lt_of_mul_lt_mul_left (upper.trans_lt lower) (by nlinarith : 0 ≤ q^2-1)

end ExternalRingBounds

-- AbsorptionScore
namespace AbsorptionScore

open Polynomial ExternalRingBounds PureRingFactors SurgeryConstants TailPolynomials TailScoreBridge
  TransferStates TriangleAbsorption

private theorem mass_add (q : ℤ) (p l : ℕ) : leafMass q (p+l+2) =
    q^(l+2)*leafMass q p+((l : ℤ)+2)*q^(p+l+1) := by
  cases p with
  | zero =>
    rw [show 0+l+2=(l+1)+1 by omega,leafMass_shift]
    simp only [leafMass,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_mul,mul_zero,zero_add]
    ring
  | succ p =>
    rw [leafMass_shift,show p.succ+l+2=(p+l+2)+1 by omega,leafMass_shift,
      show p.succ+l+1=p+(l+2) by omega,show p+l+2=p+(l+2) by omega,pow_add]
    push_cast
    ring

theorem score_difference (n p l : ℕ) (hn : 3 ≤ n) (rest : List ℕ) :
    let q : ℤ := (n : ℤ)-1
    let O := product q rest
    let E := O.polynomial
    let A := close q 1 (TransferStates.star q p)
    let old := combine A (product q (l::rest))
    let new := combine (close q 1 (TransferStates.star q (p+l+2))) O
    score n new-score n old =
      epsilon l*(((q-((l : ℤ)+2))*A.polynomial.coeff 0+A.trapped)*E.coeff 0+
        A.polynomial.coeff 0*O.trapped)+((l : ℤ)+2)*q^(p+l+1)*E.coeff 0+
        (n : ℤ)*correction n (raw q p l*E) := by
  intro q O E A old new
  let H := close q 1 (TransferStates.star q (p+l+2))
  let V := close q l unitRoot
  have hq : 1 ≤ q := by dsimp [q]; omega
  have Eold : old.polynomial=A.polynomial*(V.polynomial*E) := rfl
  have Enew : new.polynomial=H.polynomial*E := rfl
  have Vpoly : V.polynomial=bareCycle q l := by simp [V,close,closeCycle,unitRoot]
  have Vconstant : V.polynomial.coeff 0=q^(l+2)-epsilon l := by rw [Vpoly,bare_constant q hq]
  have Vtrapped : V.trapped=((l : ℤ)+2)*epsilon l := by
    simp only [V,close,unitRoot,coeff_one_zero,Nat.cast_add,Nat.cast_one,mul_one]
    ring
  have Hconstant : H.polynomial.coeff 0=q^(l+2)*A.polynomial.coeff 0 := by
    change (close q 1 (TransferStates.star q (p+l+2))).polynomial.coeff 0=
      q^(l+2)*(close q 1 (TransferStates.star q p)).polynomial.coeff 0
    rw [hub_constant q hq,hub_constant q hq,show p+l+2=p+(l+2) by omega,pow_add]
    ring
  have Htrap : H.trapped=q^(l+2)*A.trapped+((l : ℤ)+2)*q^(p+l+1) := by
    change (close q 1 (TransferStates.star q (p+l+2))).trapped =
      q^(l+2)*(close q 1 (TransferStates.star q p)).trapped+((l : ℤ)+2)*q^(p+l+1)
    rw [hub_trapped,hub_trapped,mass_add]
    simp only [show epsilon 1= -1 by decide]
    rw [show p+l+2=p+(l+2) by omega,pow_add]
    ring
  have Ediff : old.polynomial-new.polynomial=raw q p l*E := by
    rw [Eold,Enew,Vpoly]
    change A.polynomial*(bareCycle q l*E)-H.polynomial*E=
      (A.polynomial*bareCycle q l-H.polynomial)*E
    ring
  have base : baseline q new-baseline q old =
      epsilon l*(((q-((l : ℤ)+2))*A.polynomial.coeff 0+A.trapped)*E.coeff 0+
        A.polynomial.coeff 0*O.trapped)+((l : ℤ)+2)*q^(p+l+1)*E.coeff 0 := by
    change baseline q (combine H O)-baseline q (combine A (combine V O)) = _
    simp only [baseline,combine,mul_coeff_zero,Hconstant,Htrap,Vconstant,Vtrapped]
    change _ = epsilon l*(((q-((l : ℤ)+2))*A.polynomial.coeff 0+A.trapped)*O.polynomial.coeff 0+
      A.polynomial.coeff 0*O.trapped)+((l : ℤ)+2)*q^(p+l+1)*O.polynomial.coeff 0
    ring
  have rearrange : score n new-score n old = baseline q new-baseline q old+
      (n : ℤ)*correction n (old.polynomial-new.polynomial) := by
    change baseline q new-(n : ℤ)*correction n new.polynomial-
      (baseline q old-(n : ℤ)*correction n old.polynomial) = _
    rw [correction_sub]
    ring
  rw [rearrange,base,Ediff]

end AbsorptionScore

-- AbsorptionRemainder
namespace AbsorptionRemainder

open Polynomial PathDerivatives TailPolynomials TriangleAbsorption

def weight (q : ℤ) (p : ℕ) : ℤ := q^p*rootWeight q

noncomputable def tail (q : ℤ) (p l : ℕ) : ℤ[X] := (raw q p l).divX.divX

theorem raw_low (q : ℤ) (hq : 1 ≤ q) (p l : ℕ) :
    (raw q p l).coeff 0 = -epsilon l*(q+1)*weight q p ∧
    (raw q p l).coeff 1 = -epsilon l*((p : ℤ)+(l : ℤ)+5)*weight q p := by
  let n := q+1
  let d := q^(l+2)-epsilon l
  have q0 : (bareCycle q l).coeff 0=d := bare_constant q hq l
  have q1 : n*(bareCycle q l).coeff 1=((l : ℤ)+2)*d := by
    have h := congrArg (fun P : ℤ[X] => P.coeff 0) (bare_derivative q l)
    simp only [coeff_C_mul,coeff_derivative,zero_add,Nat.cast_zero,mul_one] at h
    have s : epsilon (l+2)=epsilon l := by unfold epsilon; rw [show (l+2)%2=l%2 by omega]
    rw [h,mul_left_comm,paths_constant,s]
  have n0 : 0 < n := by dsimp [n]; omega
  constructor
  · simp only [raw,coeff_sub,mul_coeff_zero,triangle_zero q hq,q0,weight,d]
    rw [show p+l+2=p+(l+2) by omega,pow_add]
    ring
  · apply mul_left_cancel₀ n0.ne'
    simp only [raw,coeff_sub,mul_coeff_one,triangle_zero q hq,triangle_first q hq,q0,weight]
    rw [show p+l+2=p+(l+2) by omega]
    simp only [pow_add,Nat.cast_add,Nat.cast_ofNat]
    dsimp only [n,d] at q1 ⊢
    linear_combination ((q+1)*q^p*rootWeight q)*q1

private theorem apart (P : ℤ[X]) : P = C (P.coeff 0)+C (P.coeff 1)*X+X^2*P.divX.divX := by
  have a := X_mul_divX_add P
  have b := X_mul_divX_add P.divX
  rw [coeff_divX,zero_add] at b
  linear_combination -a - X*b

private theorem split_raw (q : ℤ) (hq : 1 ≤ q) (p l : ℕ) :
    raw q p l = -C (epsilon l)*(C ((q+1)*weight q p)+C (((p : ℤ)+(l : ℤ)+5)*weight q p)*X)+
      X^2*tail q p l := by
  have h := apart (raw q p l)
  rw [(raw_low q hq p l).1,(raw_low q hq p l).2] at h
  simp only [tail,map_mul,map_neg] at h ⊢
  linear_combination h

theorem tail_step (q : ℤ) (hq : 1 ≤ q) (p l : ℕ) :
    let a : ℤ[X] := C q+X
    let c : ℤ[X] := C (q-1)+X
    tail q p (l+2) = c*tail q p (l+1)+C q*tail q p l+
      a^(p+l+1)*(C 2*a*(C (q-2)+X)+C ((p : ℤ)+(l : ℤ)+2)*paths q 3)+
      C (epsilon l)*(C (((p : ℤ)+(l : ℤ)+6)*weight q p)-C 2*(triangle q p).divX) := by
  intro a c
  let w := weight q p
  have h := raw_step q p l
  dsimp only at h
  rw [split_raw q hq,split_raw q hq,split_raw q hq] at h
  have flip (m : ℕ) : epsilon (m+1)= -epsilon m := by unfold epsilon; split_ifs <;> omega
  have sign : epsilon (l+2)=epsilon l := by unfold epsilon; rw [show (l+2)%2=l%2 by omega]
  rw [sign,flip] at h
  have hF : triangle q p=X*(triangle q p).divX+C ((q+1)*w) := by
    have f := X_mul_divX_add (triangle q p)
    rw [triangle_zero q hq] at f
    rw [show (q+1)*w=q^p*(q+1)*rootWeight q by dsimp [w,weight]; ring]
    exact f.symm
  rw [hF] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : ℤ[X]) ≠ 0))
  dsimp only [a,c,w]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_sub,map_neg,map_one,map_ofNat] at h ⊢
  linear_combination h

end AbsorptionRemainder

-- CoefficientSlopes
namespace CoefficientSlopes

open Polynomial PathDerivatives TailPolynomials
open scoped BigOperators

def Bounds (scale lower upper : ℤ) (P : ℤ[X]) (k : ℕ) : Prop :=
  (lower-(k : ℤ))*P.coeff k ≤ scale*(derivative P).coeff k ∧
    scale*(derivative P).coeff k ≤ upper*P.coeff k

theorem Bounds.mul {scale loP hiP loQ hiQ : ℤ} {P Q : ℤ[X]} {k : ℕ}
    (pNonneg : ∀ i, 0 ≤ P.coeff i) (qNonneg : ∀ i, 0 ≤ Q.coeff i)
    (p : ∀ i ≤ k, Bounds scale loP hiP P i) (q : ∀ i ≤ k, Bounds scale loQ hiQ Q i) :
    Bounds scale (loP+loQ) (hiP+hiQ) (P*Q) k := by
  unfold Bounds
  rw [derivative_mul,coeff_add,coeff_mul,coeff_mul,coeff_mul,mul_add]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro ij inSum
  all_goals
    have hk := Finset.HasAntidiagonal.mem_antidiagonal.mp inSum
    have i : ij.1 ≤ k := by omega
    have j : ij.2 ≤ k := by omega
    have size : (ij.1 : ℤ)+(ij.2 : ℤ) = (k : ℤ) := by exact_mod_cast hk
  · have first := mul_le_mul_of_nonneg_right (p _ i).1 (qNonneg ij.2)
    have second := mul_le_mul_of_nonneg_left (q _ j).1 (pNonneg ij.1)
    have aligned := congrArg (fun a : ℤ => a*(P.coeff ij.1*Q.coeff ij.2)) size
    nlinarith
  · have first := mul_le_mul_of_nonneg_right (p _ i).2 (qNonneg ij.2)
    have second := mul_le_mul_of_nonneg_left (q _ j).2 (pNonneg ij.1)
    nlinarith

theorem bounds_sum {ι : Type*} {scale lo hi : ℤ} {k : ℕ} (s : Finset ι)
    (family : ι → ℤ[X]) (each : ∀ i ∈ s, Bounds scale lo hi (family i) k) :
    Bounds scale lo hi (∑ i ∈ s, family i) k := by
  unfold Bounds
  rw [map_sum,finsetSum_coeff,finsetSum_coeff]
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (each i hi).1,
    Finset.sum_le_sum fun i hi => (each i hi).2⟩

theorem paths_bounds (q : ℤ) (hq : 3 ≤ q) (k j : ℕ) :
    Bounds (q+1) ((j : ℤ)-1) (j : ℤ) (paths q j) k := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    cases k with
    | zero =>
      simpa only [Bounds,coeff_derivative,zero_add,Nat.cast_zero,Nat.cast_one,mul_one,sub_zero]
        using constant_slope q hq j
    | succ k =>
      have forProduct (a : ℕ) (ha : a ∈ Finset.range j) :
          Bounds (q+1) ((j : ℤ)-2) (j : ℤ) (paths q a * paths q (j-a)) k := by
        have aLe : a ≤ j := le_of_lt (Finset.mem_range.mp ha)
        have b := Bounds.mul (pNonneg := paths_nonneg q (by omega) a)
          (qNonneg := paths_nonneg q (by omega) (j-a))
          (k := k) (fun i hi => ih i (by omega) a) (fun i hi => ih i (by omega) (j-a))
        rw [Nat.cast_sub aLe] at b
        convert b using 1 <;> ring
      have conv := bounds_sum (Finset.range j) _ forProduct
      rw [← path_derivative] at conv
      unfold Bounds at conv ⊢
      simp only [coeff_derivative,Nat.cast_succ] at conv ⊢
      have pos : 0 < (k : ℤ)+1 := by positivity
      constructor <;> apply le_of_mul_le_mul_left _ pos
      · nlinarith only [conv.1]
      · nlinarith only [conv.2]

theorem bare_bounds (q : ℤ) (hq : 3 ≤ q) (l k : ℕ) :
    Bounds (q+1) ((l : ℤ)+2) ((l : ℤ)+2) (bareCycle q l) k := by
  let length : ℤ := (l : ℤ)+2
  have nonneg : 0 ≤ length := by dsimp [length]; positivity
  have derivativeCoeff (i : ℕ) : (derivative (bareCycle q l)).coeff i =
      length*(paths q (l+2)).coeff i := by rw [bare_derivative,coeff_C_mul]
  have zeroCoeff : (bareCycle q l).coeff 0 = (q+1)*(paths q (l+2)).coeff 0 := by
    rw [bare_constant q (by omega) l,paths_constant]
    congr 1
    unfold epsilon
    rw [show (l+2)%2=l%2 by omega]
  unfold Bounds
  change (length-(k : ℤ))*(bareCycle q l).coeff k ≤ _ ∧ _ ≤ length*_
  rw [derivativeCoeff]
  cases k with
  | zero =>
    simp only [zeroCoeff,Nat.cast_zero,sub_zero]
    constructor <;> nlinarith
  | succ k =>
    have h := paths_bounds q hq k (l+2)
    unfold Bounds at h
    have step := derivativeCoeff k
    rw [coeff_derivative] at step
    have factor : 0 < (k : ℤ)+1 := by positivity
    have hLower := mul_le_mul_of_nonneg_left h.1 nonneg
    have hUpper := mul_le_mul_of_nonneg_left h.2 nonneg
    simp only [coeff_derivative,Nat.cast_succ] at step hLower hUpper
    constructor <;> apply le_of_mul_le_mul_left _ factor
    · push_cast
      dsimp only [length] at step hLower ⊢
      linear_combination (norm := ring_nf) ((l : ℤ)+2-((k : ℤ)+1))*step + hLower <;> rfl
    · dsimp only [length] at step hUpper ⊢
      linear_combination (norm := ring_nf) -((l : ℤ)+2)*step + hUpper <;> rfl

end CoefficientSlopes

-- TriangleEnvelope
namespace TriangleEnvelope

open Polynomial CoefficientSlopes PathDerivatives PowerCoefficientBounds TailPolynomials TriangleAbsorption

def rate (q p : ℤ) : ℤ := 4*q+1-p

noncomputable def quartic (q p : ℤ) : ℤ[X] :=
  let d := rate q p
  monomial 0 ((q+1)*q*rootWeight q) + monomial 1 (d*rootWeight q) +
    monomial 2 (2*(d-(q+1))*(q-1)+3) + monomial 3 (d-4) + monomial 4 1

theorem factorization (q : ℤ) (b : ℕ) : triangle q (b+1) =
    (C q+X)^b*quartic q ((b : ℤ)+1) := by
  rw [triangle_succ,pow_succ]
  simp only [quartic,rate,rootWeight,bareCycle,paths,show epsilon 1= -1 by decide,
    ← C_mul_X_pow_eq_monomial,Nat.cast_add,Nat.cast_one,map_add,map_one,map_sub,map_mul,map_neg,map_ofNat,
    pow_zero,pow_one,one_mul,mul_one]
  norm_num
  ring

private theorem coeff_eq (q p : ℤ) (k : ℕ) : let d := rate q p
    (quartic q p).coeff k =
      (if k=0 then (q+1)*q*rootWeight q else 0) + (if k=1 then d*rootWeight q else 0) +
      (if k=2 then 2*(d-(q+1))*(q-1)+3 else 0) + (if k=3 then d-4 else 0) +
      (if k=4 then 1 else 0) := by
  simp only [quartic,coeff_add,coeff_monomial,eq_comm]

theorem quartic_nonneg (q p : ℤ) (hq : 6 ≤ q) (hp : p ≤ q-4) (k : ℕ) :
    0 ≤ (quartic q p).coeff k := by
  let d := rate q p
  have db : 3*q+5 ≤ d := by dsimp [d,rate]; omega
  have w0 : 0 ≤ rootWeight q := by unfold rootWeight; nlinarith
  rw [coeff_eq]
  change 0 ≤ (if k=0 then (q+1)*q*rootWeight q else 0)+(if k=1 then d*rootWeight q else 0)+
    (if k=2 then 2*(d-(q+1))*(q-1)+3 else 0)+(if k=3 then d-4 else 0)+(if k=4 then 1 else 0)
  have bounds : 0 ≤ (q+1)*q*rootWeight q ∧ 0 ≤ d*rootWeight q ∧
      0 ≤ 2*(d-(q+1))*(q-1)+3 ∧ 0 ≤ d-4 := by
    refine ⟨mul_nonneg (mul_nonneg (by omega) (by omega)) w0,mul_nonneg (by omega) w0,?_,by omega⟩
    nlinarith [mul_nonneg (show 0 ≤ d-(q+1) by omega) (show 0 ≤ q-1 by omega)]
  split_ifs <;> omega

private theorem quartic_numeric (q d : ℤ) (hq : 6 ≤ q) (hd : 3*q+5 ≤ d) :
    2*(q+1)*q*(2*(d-(q+1))*(q-1)+3) ≤ rootWeight q*d^2 ∧
    3*(q+1)*q*(d-4) ≤ d*(2*(d-(q+1))*(q-1)+3) ∧
    4*(q+1)*q ≤ d*(d-4) := by
  let u := d-3*q-5
  have u0 : 0 ≤ u := by dsimp [u]; omega
  have q0 : 0 ≤ q := by omega
  have w0 : 0 ≤ rootWeight q := by unfold rootWeight; nlinarith
  have d0 : 0 ≤ d := by omega
  have h1 : 0 ≤ (rootWeight q)*u^2+u*(2*q^3+4*q^2+10)+q^4+5*q^3+6*q^2+15*q+25 := by positivity
  have h2 : 3*(q+1)*q ≤ 2*(d-(q+1))*(q-1)+3 := by
    have slack := mul_le_mul_of_nonneg_right (show 2*q+4 ≤ d-(q+1) by omega)
      (show 0 ≤ q-1 by omega)
    nlinarith [mul_nonneg q0 (show 0 ≤ q-6 by omega)]
  have h3 : 0 ≤ 5*q^2+14*q+u^2+u*(6*q+6)+5 := by positivity
  refine ⟨?_,?_,?_⟩
  · dsimp only [u] at h1
    unfold rootWeight at h1 ⊢
    nlinarith only [h1]
  · have payment := mul_le_mul_of_nonneg_left h2 d0
    have slack := mul_nonneg (show 0 ≤ (q+1)*q by positivity) (show 0 ≤ (12:ℤ) by decide)
    nlinarith only [payment,slack]
  · dsimp only [u] at h3
    nlinarith only [h3]

theorem quartic_upper (q p : ℤ) (hq : 6 ≤ q) (hp : p ≤ q-4) (k : ℕ) :
    ((q+1)*q)*(derivative (quartic q p)).coeff k ≤ rate q p*(quartic q p).coeff k := by
  have db : 3*q+5 ≤ rate q p := by unfold rate; omega
  have h := quartic_numeric q (rate q p) hq db
  rw [coeff_derivative,coeff_eq,coeff_eq]
  rcases k with _ | _ | _ | _ | k
  · norm_num
    ring_nf
    apply le_refl
  · norm_num
    nlinarith only [h.1]
  · norm_num
    nlinarith only [h.2.1]
  · norm_num
    nlinarith only [h.2.2]
  · rcases k with _ | k
    · norm_num
      omega
    · have a : k.succ.succ.succ.succ.succ ≠ 4 := by omega
      have b : k.succ.succ.succ.succ.succ+1 ≠ 4 := by omega
      simp only [a,b,if_false,Nat.succ_ne_zero]
      simp_all

theorem nonnegative (q : ℤ) (p : ℕ) (hq : 6 ≤ q) (hp : (p : ℤ) ≤ q-4) (k : ℕ) :
    0 ≤ (triangle q p).coeff k := by
  cases p with
  | zero => rw [triangle_empty]; exact (bare_positive q (by omega) 1).1 k
  | succ b =>
    rw [factorization]
    apply coeffs_mul_nonneg (coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) b)
    intro i
    exact quartic_nonneg q _ hq (by push_cast at hp; omega) i

theorem upper (q : ℤ) (p : ℕ) (hq : 6 ≤ q) (hp : (p : ℤ) ≤ q-4) (k : ℕ) :
    (q+1)*(derivative (triangle q p)).coeff k ≤ ((p : ℤ)+3)*(triangle q p).coeff k := by
  cases p with
  | zero =>
    rw [triangle_empty]
    simpa using (bare_bounds q (by omega) 1 k).2
  | succ b =>
    let A : ℤ[X] := (C q+X)^b
    let d := rate q ((b : ℤ)+1)
    let D := quartic q ((b : ℤ)+1)
    let scale := (q+1)*q
    have aNonneg : ∀ i, 0 ≤ A.coeff i := coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) b
    have dNonneg : ∀ i, 0 ≤ D.coeff i := quartic_nonneg q _ hq (by push_cast at hp; omega)
    have aBound (i : ℕ) : Bounds scale 0 ((q+1)*(b : ℤ)) A i := by
      have step := weighted_step q (by omega) b i
      unfold Bounds
      rw [coeff_derivative]
      refine ⟨?_,?_⟩
      · have left : (0-(i : ℤ))*A.coeff i ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg (by omega) (aNonneg i)
        exact left.trans (mul_nonneg (by dsimp [scale]; positivity)
          (mul_nonneg (aNonneg (i+1)) (by positivity)))
      · dsimp only [scale]
        have step' := mul_le_mul_of_nonneg_left step (show 0 ≤ q+1 by omega)
        change (q+1)*(q*((i+1 : ℕ) : ℤ)*A.coeff (i+1)) ≤ (q+1)*((b : ℤ)*A.coeff i) at step'
        push_cast at step'
        nlinarith only [step']
    have dBound (i : ℕ) : Bounds scale 0 d D i := by
      unfold Bounds
      refine ⟨?_,quartic_upper q _ hq (by push_cast at hp; omega) i⟩
      have left : (0-(i : ℤ))*D.coeff i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) (dNonneg i)
      rw [coeff_derivative]
      exact left.trans (mul_nonneg (by dsimp [scale]; positivity)
        (mul_nonneg (dNonneg (i+1)) (by positivity)))
    have combine := (Bounds.mul (k := k) aNonneg dNonneg (fun i _ => aBound i) (fun i _ => dBound i)).2
    have rateEq : (q+1)*(b : ℤ)+d = q*((b : ℤ)+1+3) := by dsimp [d,rate]; ring
    rw [rateEq] at combine
    rw [factorization]
    change (q+1)*(derivative (A*D)).coeff k ≤ (((b+1 : ℕ):ℤ)+3)*(A*D).coeff k
    apply le_of_mul_le_mul_left _ (show 0 < q by omega)
    dsimp only [scale] at combine
    push_cast
    nlinarith only [combine]

end TriangleEnvelope

-- AbsorptionBase
namespace AbsorptionBase

open Polynomial AbsorptionRemainder PowerCoefficientBounds TailPolynomials
  TriangleAbsorption TriangleEnvelope

theorem constant_payment {P Q : ℤ[X]} (hnP : ∀ k, 0 ≤ P.coeff k) (hnQ : ∀ k, 0 ≤ Q.coeff k) (i : ℕ) :
    P.coeff i*Q.coeff 0 ≤ (P*Q).coeff i := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun a : ℕ × ℕ => P.coeff a.1*Q.coeff a.2)
    (fun a _ => mul_nonneg (hnP _) (hnQ _))
    (show (i,0) ∈ Finset.HasAntidiagonal.antidiagonal i by
      simp [Finset.HasAntidiagonal.mem_antidiagonal])

private theorem shift {P H : ℤ[X]} {a b : ℤ} (eq : P=C a+C b*X+X^2*H) : P.divX.divX=H := by
  ext i
  have hz : i+1+1 ≠ 0 := by omega
  have h1 : 1 ≠ i+1+1 := by omega
  simp only [coeff_divX,eq,coeff_add,coeff_C_of_ne_zero hz,coeff_C_mul,coeff_X,if_neg h1,
    mul_zero,zero_add,show i+1+1=i+2 by omega,coeff_X_pow_mul]

private noncomputable def oneTail (q : ℤ) : ℤ[X] :=
  monomial 0 (3*(q-1)*(2*q-1))+monomial 1 (2*(6*q-7))+monomial 2 6

private noncomputable def twoTail (q : ℤ) : ℤ[X] :=
  monomial 0 (10*q^3-24*q^2+13*q-3)+monomial 1 (30*q^2-54*q+25)+monomial 2 (30*(q-1))+
    monomial 3 10

private noncomputable def oneCore (q p : ℤ) : ℤ[X] :=
  monomial 0 ((q+1)*q*rootWeight q)+monomial 1 ((7*q+1-p)*rootWeight q)+
    monomial 2 (p*(3*q^3-6*q^2+4*q-1)+6*q^3-3*q^2-3*q+6)+
    monomial 3 (p*(9*q^2-15*q+8)+18*q^2-23*q+3)+
    monomial 4 (9*p*(q-1)+18*q-14)+monomial 5 (3*p+6)

private noncomputable def twoCoreHigh (q p : ℤ) : ℤ[X] :=
  monomial 0 (p*(4*q^4-8*q^3+12*q^2-6*q+2)+10*q^4-24*q^3+6*q^2+4*q-7)+
    monomial 1 (p*(16*q^3-30*q^2+30*q-13)+40*q^3-78*q^2+38*q-3)+
    monomial 2 (p*(24*q^2-36*q+20)+60*q^2-84*q+25)+
    monomial 3 (2*(8*p*q-7*p+20*q-15))+monomial 4 (4*p+10)

private theorem zero_one (q : ℤ) : tail q 0 1=oneTail q := by
  apply shift (a := (q+1)*rootWeight q) (b := 6*rootWeight q)
  simp only [raw_expansion,triangle_empty,oneTail,rootWeight,paths,bareCycle,
    show epsilon 1= -1 by decide,← C_mul_X_pow_eq_monomial]
  norm_num
  ring

private theorem zero_two (q : ℤ) : tail q 0 2=twoTail q := by
  apply shift (a := -(q+1)*rootWeight q) (b := -7*rootWeight q)
  simp only [raw_expansion,triangle_empty,twoTail,rootWeight,paths,bareCycle,
    show epsilon 1= -1 by decide,show epsilon 2=1 by decide,← C_mul_X_pow_eq_monomial]
  norm_num
  ring

private theorem factor_raw (q : ℤ) (b l : ℕ) : raw q (b+1) l =
    (C q+X)^b*(quartic q ((b : ℤ)+1)*(bareCycle q l-(C q+X)^(l+2))+
      C ((l : ℤ)+2)*X*(C q+X)^(l+2)*paths q 3) := by
  rw [raw_expansion,factorization]
  rw [show b+1+l+1=b+(l+2) by omega,pow_add]
  ring

private theorem expanded_one (q : ℤ) (b : ℕ) :
    raw q (b+1) 1=(C q+X)^b*oneCore q ((b : ℤ)+1) := by
  rw [factor_raw]
  simp only [quartic,rate,rootWeight,oneCore,bareCycle,paths,
    show epsilon 1= -1 by decide,← C_mul_X_pow_eq_monomial]
  norm_num
  ring_nf <;> simp

private theorem expanded_two (q : ℤ) (b : ℕ) :
    raw q (b+1) 2=(C q+X)^b*
      (-C ((q+1)*q*rootWeight q)-C ((8*q-(b : ℤ))*rootWeight q)*X+
        X^2*twoCoreHigh q ((b : ℤ)+1)) := by
  rw [factor_raw]
  simp only [quartic,rate,rootWeight,twoCoreHigh,bareCycle,paths,
    show epsilon 2=1 by decide,← C_mul_X_pow_eq_monomial]
  norm_num
  ring_nf <;> simp

private theorem oneCore_nonneg (q p : ℤ) (hq : 6 ≤ q) (hp : 1 ≤ p) (hP : p ≤ q-4) (k : ℕ) :
    0 ≤ (oneCore q p).coeff k := by
  obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
  obtain ⟨v,hv,pval⟩ : ∃ v : ℤ, 0 ≤ v ∧ p=v+1 := ⟨p-1,by omega,by ring⟩
  have first : 0 ≤ ((q+1)*q*rootWeight q) := by rw [qval]; unfold rootWeight; ring_nf; positivity
  have second : 0 ≤ ((7*q+1-p)*rootWeight q) := by
    have w0 : 0 ≤ rootWeight q := by rw [qval]; unfold rootWeight; ring_nf; positivity
    exact mul_nonneg (by omega) w0
  have c2 : 0 ≤ p*(3*q^3-6*q^2+4*q-1)+6*q^3-3*q^2-3*q+6 := by rw [qval,pval]; ring_nf; positivity
  have c3 : 0 ≤ p*(9*q^2-15*q+8)+18*q^2-23*q+3 := by rw [qval,pval]; ring_nf; positivity
  have c4 : 0 ≤ 9*p*(q-1)+18*q-14 := by rw [qval,pval]; ring_nf; positivity
  have c5 : 0 ≤ 3*p+6 := by omega
  simp only [oneCore,coeff_add,coeff_monomial]
  split_ifs <;> omega

private theorem high_twoCredit (q p : ℤ) (hq : 6 ≤ q) (hp : 1 ≤ p) :
    3*q^4 ≤ (twoCoreHigh q p).coeff 0 := by
  obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
  obtain ⟨v,hv,pval⟩ : ∃ v : ℤ, 0 ≤ v ∧ p=v+1 := ⟨p-1,by omega,by ring⟩
  simp only [twoCoreHigh,coeff_add,coeff_monomial,if_true,Nat.reduceEqDiff,if_false,add_zero]
  apply sub_nonneg.mp
  rw [qval,pval]
  ring_nf
  positivity

private theorem high_twoNonneg (q p : ℤ) (hq : 6 ≤ q) (hp : 1 ≤ p) (k : ℕ) :
    0 ≤ (twoCoreHigh q p).coeff k := by
  obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
  obtain ⟨v,hv,pval⟩ : ∃ v : ℤ, 0 ≤ v ∧ p=v+1 := ⟨p-1,by omega,by ring⟩
  rw [qval,pval]
  simp only [twoCoreHigh,coeff_add,coeff_monomial]
  split_ifs <;> (ring_nf; positivity)

private theorem oneCore_amount (q p : ℤ) (hq : 6 ≤ q) (hp : 1 ≤ p) :
    (p+3)*q*rootWeight q ≤ (oneCore q p).coeff 2 := by
  obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
  obtain ⟨v,hv,pval⟩ : ∃ v : ℤ, 0 ≤ v ∧ p=v+1 := ⟨p-1,by omega,by ring⟩
  simp only [oneCore,coeff_add,coeff_monomial,if_true,Nat.reduceEqDiff,if_false,add_zero,zero_add]
  apply sub_nonneg.mp
  rw [qval,pval]
  unfold rootWeight
  ring_nf
  positivity

theorem first_base (q : ℤ) (p : ℕ) (hq : 6 ≤ q) (hp : (p : ℤ) ≤ q-4) :
    (∀ k,0 ≤ (tail q p 1).coeff k) ∧ ((p : ℤ)+3)*weight q p ≤ (tail q p 1).coeff 0 := by
  cases p with
  | zero =>
    rw [zero_one]
    constructor
    · intro k
      obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
      rw [qval]
      simp only [oneTail,coeff_add,coeff_monomial]
      split_ifs <;> (ring_nf; positivity)
    · simp only [oneTail,coeff_add,coeff_monomial,if_true,Nat.reduceEqDiff,if_false,add_zero,
        Nat.cast_zero,zero_add,weight,pow_zero,one_mul,rootWeight]
      nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-2 by omega)]
  | succ b =>
    let A : ℤ[X] := (C q+X)^b
    let G := oneCore q ((b : ℤ)+1)
    have A0 : A.coeff 0=q^b := by simp [A,coeff_zero_eq_eval_zero]
    have Apos : ∀ k,0 ≤ A.coeff k := coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) b
    have b0 : 0 ≤ (b : ℤ) := by positivity
    have Gpos : ∀ k,0 ≤ G.coeff k := oneCore_nonneg q _ hq (by omega) (by push_cast at hp; omega)
    have identity (k : ℕ) : (tail q (b+1) 1).coeff k=(A*G).coeff (k+2) := by
      simp only [tail,coeff_divX,expanded_one,show k+1+1=k+2 by omega,A,G]
    refine ⟨fun k => (identity k).symm ▸ coeffs_mul_nonneg Apos Gpos (k+2),?_⟩
    rw [identity,mul_comm A G]
    have pay := constant_payment Gpos Apos 2
    rw [A0] at pay
    apply le_trans _ pay
    have floor := mul_le_mul_of_nonneg_right (oneCore_amount q ((b : ℤ)+1) hq (by omega))
      (pow_nonneg (show 0 ≤ q by omega) b)
    change _ ≤ G.coeff 2*q^b at floor
    simp only [weight,Nat.cast_succ,pow_succ]
    nlinarith only [floor]

theorem second_base (q : ℤ) (p : ℕ) (hq : 6 ≤ q) (hp : (p : ℤ) ≤ q-4) :
    (∀ k,0 ≤ (tail q p 2).coeff k) ∧ q^(p+3) ≤ (tail q p 2).coeff 0 := by
  cases p with
  | zero =>
    rw [zero_two]
    constructor
    · intro k
      obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
      rw [qval]
      simp only [twoTail,coeff_add,coeff_monomial]
      split_ifs <;> (ring_nf; positivity)
    · simp only [twoTail,coeff_add,coeff_monomial,if_true,Nat.reduceEqDiff,if_false,add_zero,zero_add]
      obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
      apply sub_nonneg.mp
      rw [qval]
      ring_nf
      positivity
  | succ b =>
    let a : ℤ[X] := C q+X
    let A := a^b
    let P := twoCoreHigh q ((b : ℤ)+1)
    let c := (q+1)*q*rootWeight q
    let l := (8*q-(b : ℤ))*rootWeight q
    have q0 : 0 ≤ q := by omega
    have b0 : 0 ≤ (b : ℤ) := by positivity
    have bq : (b : ℤ) ≤ q := by push_cast at hp; omega
    have wpos : 0 ≤ rootWeight q := by unfold rootWeight; nlinarith
    have Apos : ∀ k,0 ≤ A.coeff k := coeffs_pow_nonneg (coeffs_linear_nonneg q0) b
    have Ppos : ∀ k,0 ≤ P.coeff k := high_twoNonneg q _ hq (by omega)
    have cpos : 0 ≤ c := by dsimp [c]; positivity
    have lpos : 0 ≤ l := mul_nonneg (by omega) wpos
    have each (k : ℕ) : q^4*A.coeff k ≤ (tail q (b+1) 2).coeff k := by
      have measured : (tail q (b+1) 2).coeff k = (A*P).coeff k-c*A.coeff (k+2)-l*A.coeff (k+1) := by
        have poly : raw q (b+1) 2 = X^2*(A*P)-C c*A-C l*(X*A) := by
          rw [expanded_two]
          dsimp only [A,a,P,c,l]
          ring
        simp only [tail,coeff_divX,show k+1+1=k+2 by omega,poly,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul]
      rw [measured]
      have factor := constant_payment Apos Ppos k
      have coeffMin := mul_le_mul_of_nonneg_left (high_twoCredit q ((b : ℤ)+1) hq (by omega)) (Apos k)
      change A.coeff k*(3*q^4) ≤ A.coeff k*P.coeff 0 at coeffMin
      have upperLinear : l*A.coeff (k+1) ≤ 8*q*rootWeight q*A.coeff k := by
        have aStep := mul_le_mul_of_nonneg_left (one_step q q0 b k) (show 0 ≤ 8*rootWeight q by positivity)
        change (8*rootWeight q)*(q*A.coeff (k+1)) ≤ (8*rootWeight q)*((b : ℤ)*A.coeff k) at aStep
        have smaller := mul_le_mul_of_nonneg_right bq (mul_nonneg (show 0 ≤ 8*rootWeight q by positivity) (Apos k))
        have saved := mul_nonneg (mul_nonneg b0 wpos) (Apos (k+1))
        dsimp only [l]
        nlinarith only [aStep,smaller,saved]
      have upperConst : 2*(c*A.coeff (k+2)) ≤ c*A.coeff k := by
        have aStep := two_steps q q0 b k
        change 2*q^2*A.coeff (k+2) ≤ (b : ℤ)^2*A.coeff k at aStep
        have bsq : (b : ℤ)^2 ≤ q^2 := pow_le_pow_left₀ b0 bq _
        have aSub := mul_le_mul_of_nonneg_right bsq (Apos k)
        have cross := mul_le_mul_of_nonneg_left (aStep.trans aSub) cpos
        apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
        nlinarith only [cross]
      have total : c+16*q*rootWeight q ≤ 4*q^4 := by
        obtain ⟨u,hu,qval⟩ : ∃ u : ℤ, 0 ≤ u ∧ q=u+6 := ⟨q-6,by omega,by ring⟩
        dsimp only [c]
        apply sub_nonneg.mp
        rw [qval]
        unfold rootWeight
        ring_nf
        positivity
      have paid := mul_le_mul_of_nonneg_right total (Apos k)
      nlinarith only [factor,coeffMin,upperLinear,upperConst,paid]
    constructor
    · intro k
      exact (mul_nonneg (by positivity) (Apos k)).trans (each k)
    · have aZero : A.coeff 0=q^b := by simp [A,a,coeff_zero_eq_eval_zero]
      have h := each 0
      rw [aZero] at h
      rw [show b.succ+3=4+b by omega,pow_add]
      exact h

end AbsorptionBase

-- AbsorptionTailGrowth
namespace AbsorptionTailGrowth

open Polynomial AbsorptionBase AbsorptionRemainder PowerCoefficientBounds TailPolynomials
  TriangleAbsorption TriangleEnvelope

theorem path_three_constant (q : ℤ) : (paths q 3).coeff 0=rootWeight q := by
  simp only [paths,mul_coeff_zero,coeff_add,coeff_C_zero,coeff_X_zero,add_zero,coeff_one_zero,
    coeff_zero,rootWeight]
  ring

theorem triangle_bound (q : ℤ) (hq : 6 ≤ q) (p : ℕ) (hp : (p : ℤ) ≤ q-4) (k : ℕ) :
    ((triangle q p).divX).coeff k ≤ ((p : ℤ)+4)*((C q+X)^(p+2) : ℤ[X]).coeff k := by
  let a : ℤ[X] := C q+X
  have aPos : ∀ j, 0 ≤ a.coeff j := coeffs_linear_nonneg (by omega)
  have aDeriv : derivative a=1 := by simp [a]
  have bareDelta : a^3+1-bareCycle q 1=C 3*X*(C (q-1)+X) := by
    simp only [a,bareCycle,paths,show epsilon 1= -1 by decide]
    norm_num
    ring
  have leftover : a^(p+3)+a^p-triangle q p=
      a^p*(C 3*X*(C (q-1)+X))+X*derivative (a^p)*paths q 3 := by
    rw [triangle_derivative_form,← bareDelta,pow_add]
    ring
  have dPos (j : ℕ) : 0 ≤ (derivative (a^p)).coeff j := by
    rw [coeff_derivative]
    exact mul_nonneg (coeffs_pow_nonneg aPos p _) (by positivity)
  have mono : (triangle q p).coeff (k+1) ≤ (a^(p+3)).coeff (k+1)+(a^p).coeff (k+1) := by
    have positive : 0 ≤ (a^p*(C 3*X*(C (q-1)+X))+X*derivative (a^p)*paths q 3).coeff (k+1) := by
      rw [coeff_add]
      refine add_nonneg (coeffs_mul_nonneg (coeffs_pow_nonneg aPos p) ?_ _) ?_
      · apply coeffs_mul_nonneg
        · simpa using coeffs_mul_nonneg (coeffs_C_nonneg (by decide : (0:ℤ) ≤ 3))
            (coeffs_linear_nonneg (by decide : (0:ℤ) ≤ 0))
        · exact coeffs_linear_nonneg (by omega)
      · apply coeffs_mul_nonneg _ (paths_nonneg q (by omega) 3)
        simpa using coeffs_mul_nonneg (coeffs_linear_nonneg (by decide : (0:ℤ) ≤ 0)) dPos
    rwa [← leftover,coeff_sub,coeff_add,sub_nonneg] at positive
  have derivativeBound (b : ℕ) : (a^(b+1)).coeff (k+1) ≤ ((b : ℤ)+1)*(a^b).coeff k := by
    have row := congrArg (fun P : ℤ[X] => P.coeff k) (derivative_pow_succ a b)
    rw [aDeriv,mul_one] at row
    simp only [coeff_derivative,coeff_C_mul] at row
    have margin := mul_nonneg (coeffs_pow_nonneg aPos (b+1) (k+1)) (show 0 ≤ (k : ℤ) by positivity)
    nlinarith only [row,margin]
  rw [coeff_divX]
  have first := derivativeBound (p+2)
  have second : (a^p).coeff (k+1) ≤ (a^(p+2)).coeff k := by
    cases p with
    | zero =>
      simpa only [pow_zero,coeff_one,show k+1 ≠ 0 by omega,if_false,Nat.zero_add] using
        coeffs_pow_nonneg aPos 2 k
    | succ b =>
      have p0 : 0 ≤ (b : ℤ)+1 := by positivity
      have plus : (b : ℤ)+1 ≤ q^3 := by
        have bp := hp
        push_cast at bp
        have power : q ≤ q^3 := le_self_pow₀ (by omega) (by decide)
        omega
      have a0 : (a^3).coeff 0=q^3 := by simp [a,coeff_zero_eq_eval_zero]
      rw [show b.succ+2=b+3 by omega,pow_add a b 3]
      have credit := constant_payment (coeffs_pow_nonneg aPos b) (coeffs_pow_nonneg aPos 3) k
      rw [a0] at credit
      have scale := mul_le_mul_of_nonneg_right plus (coeffs_pow_nonneg aPos b k)
      exact (derivativeBound b).trans ((by simpa only [mul_comm] using scale :
        ((b : ℤ)+1)*(a^b).coeff k ≤ (a^b).coeff k*q^3).trans credit)
  push_cast at first
  nlinarith only [mono,first,second]

set_option maxHeartbeats 700000 in
private theorem extra_nonnegative (q : ℤ) (hq : 6 ≤ q) (p l : ℕ)
    (hp : (p : ℤ) ≤ q-4) (hl : 1 ≤ l) :
    let a : ℤ[X] := C q+X
    let extra := a^(p+l+1)*(C 2*a*(C (q-2)+X)+C ((p : ℤ)+(l : ℤ)+2)*paths q 3)+
      C (epsilon l)*(C (((p : ℤ)+(l : ℤ)+6)*weight q p)-C 2*(triangle q p).divX)
    ∀ k, 0 ≤ extra.coeff k := by
  intro a extra k
  let B : ℤ[X] := paths q 3
  let scale : ℤ := (p : ℤ)+(l : ℤ)+2
  let A := a^(p+l+1)
  let main := A*(C 2*a*(C (q-2)+X))
  let credit := C scale*(A*B)
  have q0 : 0 ≤ q := by omega
  have p0 : 0 ≤ (p : ℤ) := by positivity
  have l0 : 0 ≤ (l : ℤ) := by positivity
  have gPos : 0 ≤ scale := by dsimp [scale]; positivity
  have aPos : ∀ k, 0 ≤ a.coeff k := coeffs_linear_nonneg q0
  have Apos : ∀ k, 0 ≤ A.coeff k := coeffs_pow_nonneg aPos _
  have Bpos : ∀ k, 0 ≤ B.coeff k := paths_nonneg q (by omega) 3
  have mainPos : 0 ≤ main.coeff k := coeffs_mul_nonneg Apos
    (coeffs_mul_nonneg (coeffs_mul_nonneg (coeffs_C_nonneg (by decide : (0:ℤ) ≤ 2)) aPos)
      (coeffs_linear_nonneg (by omega))) k
  have creditPos (i : ℕ) : 0 ≤ credit.coeff i := by
    simp only [credit,coeff_C_mul]
    exact mul_nonneg gPos (coeffs_mul_nonneg Apos Bpos i)
  have rootPos : 0 ≤ rootWeight q := by rw [← path_three_constant q]; exact Bpos 0
  have posWeight : 0 ≤ weight q p := mul_nonneg (pow_nonneg q0 _) rootPos
  have signs : epsilon l=1 ∨ epsilon l= -1 := by unfold epsilon; split_ifs <;> simp
  have partition : extra=main+credit+C (epsilon l)*(C ((scale+4)*weight q p)-C 2*(triangle q p).divX) := by
    dsimp only [extra,main,credit,scale,A,B]
    ring
  simp only [partition,coeff_add,coeff_C_mul,coeff_sub]
  rcases signs with even | odd
  · have h2 : 2 ≤ l := by
      by_contra! h
      have e : l=1 := by omega
      simp [e,epsilon] at even
    let G := a^(l-1)*B
    let C := a^(p+2)
    have split : A*B=C*G := by
      dsimp only [A,C,G]
      rw [show p+l+1=(p+2)+(l-1) by omega,pow_add]
      ring
    have Cpos : ∀ i, 0 ≤ C.coeff i := coeffs_pow_nonneg aPos _
    have Gpos : ∀ i, 0 ≤ G.coeff i := coeffs_mul_nonneg (coeffs_pow_nonneg aPos _) Bpos
    have G0 : 2 ≤ G.coeff 0 := by
      have w : 2 ≤ rootWeight q := by unfold rootWeight; nlinarith
      have power : 1 ≤ q^(l-1) := one_le_pow₀ (by omega)
      have a0 : (a^(l-1)).coeff 0=q^(l-1) := by simp [a,coeff_zero_eq_eval_zero]
      dsimp only [G,B]
      rw [mul_coeff_zero,a0,path_three_constant q]
      nlinarith only [mul_le_mul_of_nonneg_right power (show 0 ≤ rootWeight q by omega),w]
    have gain := constant_payment Cpos Gpos k
    have weighted : 2*C.coeff k ≤ (A*B).coeff k := by
      rw [split]
      nlinarith only [gain,mul_le_mul_of_nonneg_left G0 (Cpos k)]
    have entry := mul_le_mul_of_nonneg_left weighted gPos
    have enough := mul_le_mul_of_nonneg_right (show (p : ℤ)+4 ≤ scale by dsimp [scale]; omega) (Cpos k)
    have bound := triangle_bound q hq p hp k
    change ((triangle q p).divX).coeff k ≤ ((p : ℤ)+4)*C.coeff k at bound
    have constant : 0 ≤ (Polynomial.C ((scale+4)*weight q p)).coeff k :=
      coeffs_C_nonneg (mul_nonneg (by omega) posWeight) k
    rw [even,one_mul]
    simp only [credit,coeff_C_mul]
    nlinarith only [mainPos,entry,enough,bound,constant]
  · have divNonneg : 0 ≤ ((triangle q p).divX).coeff k := by
      rw [coeff_divX]
      exact nonnegative q p hq hp _
    rw [odd]
    cases k with
    | zero =>
      have power : q^(p+l+1)=q^p*q^(l+1) := by rw [← pow_add,← Nat.add_assoc]
      have a0 : A.coeff 0=q^p*q^(l+1) := by
        simpa [A,a,coeff_zero_eq_eval_zero] using power
      have size : scale+4 ≤ scale*q^(l+1) := by
        have h : q ≤ q^(l+1) := le_self_pow₀ (by omega) (by omega)
        have s : 3 ≤ scale := by dsimp [scale]; omega
        have weighted := mul_le_mul_of_nonneg_left h gPos
        nlinarith only [weighted,mul_nonneg (show 0 ≤ scale-3 by omega) (show 0 ≤ q-1 by omega),hq,s]
      have pay := mul_le_mul_of_nonneg_right size posWeight
      simp only [credit,mul_coeff_zero,a0,coeff_C_zero,B,path_three_constant q]
      dsimp only [weight] at pay ⊢
      nlinarith only [mainPos,divNonneg,pay]
    | succ k =>
      simp only [coeff_C_of_ne_zero (Nat.succ_ne_zero k)]
      nlinarith only [mainPos,creditPos (k+1),divNonneg]

theorem tail_properties (q : ℤ) (hq : 6 ≤ q) (p : ℕ) (hp : (p : ℤ) ≤ q-4) :
    ∀ l : ℕ, (∀ i, 0 ≤ (tail q p (l+1)).coeff i) ∧
      (∀ i, 0 ≤ (tail q p (l+2)).coeff i) ∧
      (q-1)*(tail q p (l+2)).coeff 0 ≤ (tail q p (l+3)).coeff 0 := by
  have step (l : ℕ) (prev : ∀ i, 0 ≤ (tail q p (l+1)).coeff i)
      (cur : ∀ i, 0 ≤ (tail q p (l+2)).coeff i) :
      (∀ i, 0 ≤ (tail q p (l+3)).coeff i) ∧
      (q-1)*(tail q p (l+2)).coeff 0 ≤ (tail q p (l+3)).coeff 0 := by
    let a : ℤ[X] := C q+X
    let extra := a^(p+(l+1)+1)*(C 2*a*(C (q-2)+X)+C ((p : ℤ)+((l+1 : ℕ) : ℤ)+2)*paths q 3)+
      C (epsilon (l+1))*(C (((p : ℤ)+((l+1 : ℕ) : ℤ)+6)*weight q p)-C 2*(triangle q p).divX)
    have e : ∀ i, 0 ≤ extra.coeff i := extra_nonnegative q hq p (l+1) hp (by omega)
    have recurrence : tail q p (l+3) = (C (q-1)+X)*tail q p (l+2)+C q*tail q p (l+1)+extra := by
      simpa only [extra,a,add_assoc,show l+1+2=l+3 by omega,show l+1+1=l+2 by omega] using
        tail_step q (by omega) p (l+1)
    rw [recurrence]
    constructor
    · intro i
      rw [coeff_add,coeff_add,coeff_C_mul]
      exact add_nonneg (add_nonneg (coeffs_mul_nonneg (coeffs_linear_nonneg (by omega)) cur i)
        (mul_nonneg (by omega) (prev i))) (e i)
    · simp only [coeff_add,mul_coeff_zero,coeff_C_zero,coeff_X_zero,add_zero]
      nlinarith only [mul_nonneg (show 0 ≤ q by omega) (prev 0),e 0]
  intro l
  induction l with
  | zero =>
    have first := (first_base q p hq hp).1
    have second := (second_base q p hq hp).1
    exact ⟨first,second,(step 0 first second).2⟩
  | succ l ih =>
    have after := step l ih.1 ih.2.1
    have more := step (l+1) ih.2.1 after.1
    exact ⟨ih.2.1,after.1,more.2⟩

end AbsorptionTailGrowth

-- CorrectionEnvelope
namespace CorrectionEnvelope

open Polynomial
open scoped BigOperators

theorem constant_linear_upper (terms : ℕ) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) (E : ℤ[X])
    (Epos : 0 ≤ E.coeff 0)
    (envelope : ∀ j : ℕ, (j.factorial : ℚ)*(E.coeff j : ℚ) ≤ (E.coeff 0 : ℚ)*t^j) :
    (∑ j ∈ Finset.range terms, (j.factorial : ℚ)*
      ((E.coeff (j+2) : ℚ)+(1-t)*(E.coeff (j+1) : ℚ))) ≤ (E.coeff 0 : ℚ)*t := by
  let e : ℚ := E.coeff 0
  let endpoint (j : ℕ) : ℚ := t^(j+1)/(j+1 : ℕ)
  have en : 0 ≤ e := by
    change (0 : ℚ) ≤ (E.coeff 0 : ℚ)
    exact_mod_cast Epos
  have fixed (j : ℕ) :
      (j.factorial : ℚ)*((E.coeff (j+2) : ℚ)+(1-t)*(E.coeff (j+1) : ℚ)) ≤
        e*(endpoint j-endpoint (j+1)) := by
    have onePos : 0 < ((j+1 : ℕ) : ℚ) := by positivity
    have twoPos : 0 < ((j+2 : ℕ) : ℚ) := by positivity
    have first : (j.factorial : ℚ)*(E.coeff (j+1) : ℚ) ≤ e*t^(j+1)/(j+1 : ℕ) := by
      apply (le_div_iff₀ onePos).mpr
      simpa only [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using envelope (j+1)
    have second : (j.factorial : ℚ)*(E.coeff (j+2) : ℚ) ≤
        e*t^(j+2)/(((j+1 : ℕ) : ℚ)*(j+2 : ℕ)) := by
      apply (le_div_iff₀ (mul_pos onePos twoPos)).mpr
      simpa only [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm,
        show j+1+1 = j+2 by omega] using envelope (j+2)
    have scale := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr ht')
    have telescoping :
        e*t^(j+2)/(((j+1 : ℕ) : ℚ)*(j+2 : ℕ))+(1-t)*(e*t^(j+1)/(j+1 : ℕ)) =
          e*(endpoint j-endpoint (j+1)) := by
      dsimp only [endpoint]
      rw [show j+1+1 = j+2 by omega, pow_succ t (j+1)]
      push_cast
      field_simp <;> ring
    rw [← telescoping]
    calc
      _ = ((j.factorial : ℚ)*(E.coeff (j+2) : ℚ))+
          (1-t)*((j.factorial : ℚ)*(E.coeff (j+1) : ℚ)) := by ring
      _ ≤ _ := add_le_add second scale
  have finite (m : ℕ) :
      (∑ j ∈ Finset.range m, (endpoint j-endpoint (j+1))) = t-endpoint m := by
    induction m with
    | zero => simp [endpoint]
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range terms, e*(endpoint j-endpoint (j+1)) :=
      Finset.sum_le_sum (fun j _ => fixed j)
    _ = e*(t-endpoint terms) := by rw [← Finset.mul_sum,finite]
    _ ≤ e*t := by
      have last : 0 ≤ endpoint terms := by unfold endpoint; positivity
      exact mul_le_mul_of_nonneg_left (sub_le_self _ last) en

end CorrectionEnvelope

-- ExteriorEnvelopes
namespace ExteriorEnvelopes

open Polynomial CoefficientSlopes ExternalRingBounds PureRingFactors TailPolynomials TailScoreBridge

theorem product_slopes (q : ℤ) (hq : 3 ≤ q) (rings : List ℕ) (k : ℕ) :
    Bounds (q+1) (vertices rings : ℤ) (vertices rings : ℤ)
      (product q rings).polynomial k := by
  rw [product_polynomial]
  induction rings generalizing k with
  | nil =>
    simp only [cycleProduct,vertices,List.map_nil,List.prod_nil,List.sum_nil,Nat.cast_zero,
      Bounds,derivative_one,coeff_zero,mul_zero,zero_sub,coeff_one]
    by_cases hk : k=0 <;> simp [hk]
  | cons l rest ih =>
    change Bounds (q+1) ((l+2+vertices rest : ℕ) : ℤ) ((l+2+vertices rest : ℕ) : ℤ)
      (bareCycle q l*cycleProduct q rest) k
    push_cast
    exact Bounds.mul (bare_positive q (by omega) l).1 (cycleProduct_positive q (by omega) rest).1
      (fun i _ => bare_bounds q hq l i) (fun i _ => ih i)

theorem factorial_upper (q : ℤ) (hq : 3 ≤ q) (rings : List ℕ) (k : ℕ) :
    (k.factorial : ℚ)*((product q rings).polynomial.coeff k : ℚ) ≤
      ((product q rings).polynomial.coeff 0 : ℚ)*((vertices rings : ℚ)/((q : ℚ)+1))^k := by
  let E := (product q rings).polynomial
  let r : ℤ := (vertices rings : ℤ)
  let n : ℤ := q+1
  have rNonneg : 0 ≤ r := by dsimp [r]; positivity
  have nNonneg : 0 ≤ n := by dsimp [n]; omega
  have scaled : n^k*(k.factorial : ℤ)*E.coeff k ≤ E.coeff 0*r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have slope := (product_slopes q hq rings k).2
      rw [coeff_derivative] at slope
      change n*(E.coeff (k+1)*((k+1 : ℕ) : ℤ)) ≤ r*E.coeff k at slope
      have factor : 0 ≤ n^k*(k.factorial : ℤ) := by positivity
      have first := mul_le_mul_of_nonneg_left slope factor
      have second := mul_le_mul_of_nonneg_left ih rNonneg
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      linarith only [show n^k*(k.factorial : ℤ)*(n*(E.coeff (k+1)*((k+1 : ℕ) : ℤ))) ≤
        n^k*(k.factorial : ℤ)*(r*E.coeff k) from first,
        show r*(n^k*(k.factorial : ℤ)*E.coeff k) ≤ r*(E.coeff 0*r^k) from second]
  have size : (0 : ℚ) < (q : ℚ)+1 := by exact_mod_cast (show (0 : ℤ) < q+1 by omega)
  rw [div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos size _)).mpr
  dsimp only [E,r,n] at scaled
  have transfer : (((q : ℚ)+1)^k*(k.factorial : ℚ)*((product q rings).polynomial.coeff k : ℚ)) ≤
      ((product q rings).polynomial.coeff 0 : ℚ)*(vertices rings : ℚ)^k := by
    exact_mod_cast scaled
  linarith only [transfer]

theorem low_terms_upper (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings ≤ n) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    let t : ℚ := (vertices rings : ℚ)/(n : ℚ)
    (∑ j ∈ Finset.range n, (j.factorial : ℚ)*
      ((E.coeff (j+2) : ℚ)+(1-t)*(E.coeff (j+1) : ℚ))) ≤ (E.coeff 0 : ℚ)*t := by
  intro E t
  have nPos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have tPos : 0 ≤ t := by dsimp [t]; positivity
  have tLe : t ≤ 1 := by
    apply (div_le_iff₀ nPos).mpr
    simpa using (show (vertices rings : ℚ) ≤ (n : ℚ) by exact_mod_cast hr)
  have qGe : 3 ≤ (n : ℤ)-1 := by omega
  have en : 0 ≤ E.coeff 0 := by
    dsimp only [E]
    rw [product_polynomial]
    exact (cycleProduct_positive _ (by omega) rings).1 0
  apply CorrectionEnvelope.constant_linear_upper n t tPos tLe E en
  intro j
  have bound := factorial_upper ((n : ℤ)-1) qGe rings j
  have qcast : (((n : ℤ)-1 : ℤ) : ℚ)+1 = (n : ℚ) := by push_cast; ring
  rw [qcast] at bound
  exact bound

theorem low_terms_integer (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings ≤ n) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    correction n ((C (n : ℤ)+C ((n : ℤ)-(vertices rings : ℤ))*X)*E) ≤
      (vertices rings : ℤ)*E.coeff 0 := by
  intro E
  let r := vertices rings
  have npos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have rational := mul_le_mul_of_nonneg_left (low_terms_upper n hn rings hr) npos.le
  change (n : ℚ) * (∑ j ∈ Finset.range n, (j.factorial : ℚ)*
    ((E.coeff (j+2) : ℚ)+(1-(r : ℚ)/(n : ℚ))*(E.coeff (j+1) : ℚ))) ≤
      (n : ℚ)*((E.coeff 0 : ℚ)*((r : ℚ)/(n : ℚ))) at rational
  rw [Finset.mul_sum] at rational
  have rhs : (n : ℚ)*((E.coeff 0 : ℚ)*((r : ℚ)/(n : ℚ))) = (r : ℚ)*(E.coeff 0 : ℚ) := by
    field_simp
  rw [rhs] at rational
  have termwise : ∀ j : ℕ, (n : ℚ)*((j.factorial : ℚ)*
      ((E.coeff (j+2) : ℚ)+(1-(r : ℚ)/(n : ℚ))*(E.coeff (j+1) : ℚ))) =
      (((j.factorial : ℤ)*(((n : ℤ)*E.coeff (j+2)+((n : ℤ)-(r : ℤ))*E.coeff (j+1)))) : ℤ) := by
    intro j
    push_cast
    field_simp
  simp_rw [termwise] at rational
  have integer : (∑ j ∈ Finset.range n, (j.factorial : ℤ)*
      ((n : ℤ)*E.coeff (j+2)+((n : ℤ)-(r : ℤ))*E.coeff (j+1))) ≤ (r : ℤ)*E.coeff 0 := by
    exact_mod_cast rational
  simp only [correction,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
  exact integer

theorem quadratic_upper (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings ≤ n) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    ((n : ℤ)-(vertices rings : ℤ))*correction n (X^2*E) ≤ (n : ℤ)*E.coeff 0 := by
  intro E
  let r := vertices rings
  let t : ℚ := (r : ℚ)/(n : ℚ)
  have nPos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have nNe : (n : ℚ) ≠ 0 := nPos.ne'
  have tPos : 0 ≤ t := by dsimp [t]; positivity
  have tLe : t ≤ 1 := by
    apply (div_le_iff₀ nPos).mpr
    simpa using (show (r : ℚ) ≤ (n : ℚ) by exact_mod_cast hr)
  have epos : 0 ≤ (E.coeff 0 : ℚ) := by
    change (0 : ℚ) ≤ (((product ((n : ℤ)-1) rings).polynomial.coeff 0 : ℤ) : ℚ)
    have en : 0 ≤ (product ((n : ℤ)-1) rings).polynomial.coeff 0 := by
      rw [product_polynomial]
      exact (cycleProduct_positive _ (by omega) rings).1 0
    exact_mod_cast en
  have bound (k : ℕ) : (k.factorial : ℚ)*(E.coeff k : ℚ) ≤ (E.coeff 0 : ℚ)*t^k := by
    have b := factorial_upper ((n : ℤ)-1) (by omega) rings k
    have castn : (((n : ℤ)-1 : ℤ) : ℚ)+1 = (n : ℚ) := by push_cast; ring
    rw [castn] at b
    exact b
  have geo (terms : ℕ) : (1-t)*(∑ k ∈ Finset.range terms, t^k)=1-t^terms := by
    induction terms with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
  have sumBound := Finset.sum_le_sum (s := Finset.range n) (fun i _ => bound i)
  rw [← Finset.mul_sum] at sumBound
  have scale := mul_le_mul_of_nonneg_left sumBound (sub_nonneg.mpr tLe)
  have paid : (1-t)*(∑ k ∈ Finset.range n, (k.factorial : ℚ)*(E.coeff k : ℚ)) ≤ (E.coeff 0 : ℚ) := by
    apply scale.trans
    rw [mul_left_comm,geo]
    have up : 1-t^n ≤ 1 := sub_le_self _ (pow_nonneg tPos _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left up epos
  have weighted := mul_le_mul_of_nonneg_left paid nPos.le
  have factor : (n : ℚ)*(1-t) = (n : ℚ)-(r : ℚ) := by dsimp only [t]; field_simp
  rw [← mul_assoc,factor] at weighted
  have integer : ((n : ℤ)-(r : ℤ))*(∑ i ∈ Finset.range n, (i.factorial : ℤ)*E.coeff i) ≤
      (n : ℤ)*E.coeff 0 := by exact_mod_cast weighted
  simpa only [correction,coeff_X_pow_mul] using integer

end ExteriorEnvelopes

-- ExteriorDeficit
namespace ExteriorDeficit

open Polynomial CoefficientSlopes ExteriorEnvelopes ExternalRingBounds PathDerivatives PureRingFactors
  TailPolynomials TailScoreBridge TransferStates

noncomputable def deficit (q size : ℤ) (E : ℤ[X]) : ℤ[X] :=
  C size*E-C (q+1)*derivative E

theorem nonnegative (q : ℤ) (hq : 3 ≤ q) (rings : List ℕ) (k : ℕ) :
    0 ≤ (deficit q (vertices rings : ℤ) (product q rings).polynomial).coeff k := by
  simpa only [deficit,coeff_sub,coeff_C_mul,sub_nonneg] using (product_slopes q hq rings k).2

private theorem bare_coeff_zero (q : ℤ) (hq : 3 ≤ q) (l : ℕ) :
    (deficit q ((l : ℤ)+2) (bareCycle q l)).coeff 0 = 0 := by
  have root : (bareCycle q l).coeff 0 = (q+1)*(paths q (l+2)).coeff 0 := by
    rw [bare_constant q (by omega) l,paths_constant]
    congr 1
    unfold epsilon
    rw [show (l+2)%2=l%2 by omega]
  rw [deficit,coeff_sub,coeff_C_mul,coeff_C_mul,bare_derivative,coeff_C_mul,root]
  ring

private theorem bare_signed (q : ℤ) (hq : 3 ≤ q) (l : ℕ) :
    0 ≤ epsilon l*((l : ℤ)+2)+(deficit q ((l : ℤ)+2) (bareCycle q l)).coeff 1 := by
  let m : ℤ := (l : ℤ)+2
  let P := paths q (l+2)
  let Q := bareCycle q l
  have sign : epsilon (l+2) = epsilon l := by
    unfold epsilon
    rw [show (l+2)%2=l%2 by omega]
  have first : Q.coeff 1 = m*P.coeff 0 := by
    have d := congrArg (fun T : ℤ[X] => T.coeff 0) (bare_derivative q l)
    simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_mul] using d
  have d := constant_derivative q (by omega) (l+2)
  rw [sign,Nat.cast_add,Nat.cast_ofNat] at d
  change (q+1)^2*P.coeff 1 = ((q+1)*m-(q-1))*P.coeff 0+2*m*epsilon l at d
  have id : (q+1)*(deficit q m Q).coeff 1 = m*((q-1)*P.coeff 0-2*m*epsilon l) := by
    simp only [deficit,coeff_sub,coeff_C_mul]
    change (q+1)*(m*Q.coeff 1-(q+1)*(derivative Q).coeff 1) = _
    have qDiff : derivative Q=C m*P := bare_derivative q l
    rw [qDiff,coeff_C_mul,first]
    linear_combination -m*d
  have m2 : 2 ≤ m := by
    have l0 : 0 ≤ (l : ℤ) := by positivity
    dsimp [m]
    omega
  have pLower : m ≤ P.coeff 0 := by
    simpa only [m,P,Nat.cast_add,Nat.cast_ofNat] using path_constant_lower q hq (l+2)
  have qPos : 0 < q+1 := by omega
  have signs : epsilon l = 1 ∨ epsilon l = -1 := by unfold epsilon; split_ifs <;> simp
  rcases signs with h | h
  · have bound := (bare_bounds q hq l 1).2
    have nonneg : 0 ≤ (deficit q m Q).coeff 1 := by
      simpa only [deficit,coeff_sub,coeff_C_mul,sub_nonneg] using bound
    change 0 ≤ epsilon l*m+(deficit q m Q).coeff 1
    rw [h]
    nlinarith only [m2,nonneg]
  · change 0 ≤ epsilon l*m+(deficit q m Q).coeff 1
    apply le_of_mul_le_mul_left _ qPos
    rw [mul_zero,mul_add,id,h]
    have enough := mul_le_mul_of_nonneg_left pLower (show 0 ≤ q-1 by omega)
    have strengthened := mul_le_mul_of_nonneg_left enough (show 0 ≤ m by omega)
    have remainder := mul_nonneg (show 0 ≤ q+1 by omega)
      (mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-1 by omega))
    nlinarith only [strengthened,remainder]

theorem signed (q : ℤ) (hq : 3 ≤ q) (rings : List ℕ) :
    let outside := product q rings
    let J := deficit q (vertices rings : ℤ) outside.polynomial
    J.coeff 0 = 0 ∧ 0 ≤ outside.trapped+J.coeff 1 := by
  induction rings with
  | nil => simp [product,vertices,deficit]
  | cons l rest ih =>
    let E := (product q rest).polynomial
    let R := (product q rest).trapped
    let A := bareCycle q l
    let m : ℤ := (l : ℤ)+2
    let r : ℤ := vertices rest
    let J₁ := deficit q m A
    let J₂ := deficit q r E
    have split : deficit q (m+r) (A*E) = J₁*E+A*J₂ := by
      simp only [J₁,J₂,deficit,map_add,derivative_mul]
      ring
    have factor : (close q l unitRoot).polynomial=A := by simp [close,closeCycle,unitRoot,A]
    have trap : (close q l unitRoot).trapped=epsilon l*m := by
      simp only [close,unitRoot,coeff_one_zero,mul_one,m,Nat.cast_add,Nat.cast_one]
      ring
    have z1 : J₁.coeff 0 = 0 := bare_coeff_zero q hq l
    have z2 : J₂.coeff 0 = 0 := ih.1
    have sign1 : 0 ≤ epsilon l*m+J₁.coeff 1 := bare_signed q hq l
    have sign2 : 0 ≤ R+J₂.coeff 1 := ih.2
    have pos1 : 0 ≤ A.coeff 0 := (bare_positive q (by omega) l).1 0
    have pos2 : 0 ≤ E.coeff 0 := by
      dsimp only [E]
      rw [product_polynomial]
      exact (cycleProduct_positive q (by omega) rest).1 0
    have total : (vertices (l::rest) : ℤ) = m+r := by simp [vertices,m,r,Nat.cast_add]
    have trapped : (product q (l::rest)).trapped=epsilon l*m*E.coeff 0+A.coeff 0*R := by
      change (close q l unitRoot).trapped*E.coeff 0+
        (close q l unitRoot).polynomial.coeff 0*R= _
      rw [trap,factor]
    change (deficit q (vertices (l::rest) : ℤ) ((close q l unitRoot).polynomial*E)).coeff 0 = 0 ∧
      0 ≤ (product q (l::rest)).trapped +
        (deficit q (vertices (l::rest) : ℤ) ((close q l unitRoot).polynomial*E)).coeff 1
    rw [trapped,total,factor,split]
    constructor
    · simp only [coeff_add,mul_coeff_zero,z1,z2,zero_mul,mul_zero,add_zero]
    · rw [coeff_add,mul_coeff_one,mul_coeff_one,z1,z2]
      nlinarith only [mul_nonneg sign1 pos2,mul_nonneg pos1 sign2]

end ExteriorDeficit

-- NearStarScore
namespace NearStarScore

open Polynomial PowerCoefficientBounds SurgeryConstants TailPolynomials TailScoreBridge TransferStates
open scoped BigOperators

theorem correction_derivative (terms : ℕ) (P : ℤ[X]) :
    correction terms ((1+X)*P-X*derivative P) =
      P.coeff 1-(terms.factorial : ℤ)*P.coeff (terms+1) := by
  let edge (j : ℕ) : ℤ := (j.factorial : ℤ)*P.coeff (j+1)
  have row (j : ℕ) : (j.factorial : ℤ)*(((1+X)*P-X*derivative P).coeff (j+2)) =
      edge j-edge (j+1) := by
    rw [coeff_sub,add_mul,coeff_add,one_mul,coeff_X_mul,coeff_X_mul,coeff_derivative]
    simp only [edge,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have telescopes (k : ℕ) :
      (∑ j ∈ Finset.range k, (edge j-edge (j+1))) = edge 0-edge k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  rw [correction]
  simp_rw [row]
  rw [telescopes]
  simp [edge]

theorem correction_constant (terms : ℕ) (a : ℤ) (P : ℤ[X]) :
    correction terms (C a*P) = a*correction terms P := by
  simp only [correction,coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem triangle_delta (q : ℤ) (p : ℕ) (parameters : q = (p : ℤ)+2) :
    (close q 1 (TransferStates.star q p)).polynomial -
      (close q 0 (TransferStates.star q (p+1))).polynomial =
      C (q+1)*((1+X)*(C q+X)^p-X*derivative ((C q+X)^p)) := by
  subst q
  cases p with
  | zero =>
    norm_num [close,closeCycle,TransferStates.star,unitRoot,attach,bareCycle,paths,epsilon]
    ring
  | succ p =>
    simp only [close,closeCycle,star_fst,star_snd,
      derivative_pow_succ,derivative_add,derivative_C,derivative_X,zero_add,mul_one]
    let a : ℤ[X] := C (((p+1 : ℕ) : ℤ)+2)+X
    change
      (a^(p+1)*bareCycle _ 1+(a^(p+1)-C ((p+1 : ℕ) : ℤ)*a^p-a^(p+1))*X*paths _ 3)-
      (a^(p+2)*bareCycle _ 0+(a^(p+2)-C ((p+2 : ℕ) : ℤ)*a^(p+1)-a^(p+2))*X*paths _ 2) =
        C _*((1+X)*a^(p+1)-X*(C ((p+1 : ℕ) : ℤ)*a^p))
    rw [pow_succ a (p+1),pow_succ a p]
    simp [a,bareCycle,paths,epsilon,Nat.cast_add,map_sub,map_add]
    ring

theorem triangle_score (p : ℕ) :
    let n := p+3
    let q : ℤ := (n : ℤ)-1
    score n (close q 1 (TransferStates.star q p)) =
      score n (close q 0 (TransferStates.star q (p+1))) := by
  let n := p+3
  let q : ℤ := (n : ℤ)-1
  let A := close q 1 (TransferStates.star q p)
  let B := close q 0 (TransferStates.star q (p+1))
  change score n A = score n B
  have qparam : q = (p : ℤ)+2 := by
    dsimp [q,n]
    ring
  have nparam : (n : ℤ) = q+1 := by dsimp [q]; ring
  have qpos : 1 ≤ q := by
    have : 0 ≤ (p : ℤ) := by positivity
    omega
  let P : ℤ[X] := (C q+X)^p
  have coeffHigh : P.coeff (n+1) = 0 := by
    have beyond : p < n+1 := by dsimp [n]; omega
    dsimp only [P]
    rw [add_comm,coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt beyond]
    simp
  have firstCoeff : P.coeff 1 = leafMass q p := by
    apply mul_left_cancel₀ (show q ≠ 0 by omega)
    have exactStep := step_identity q p 0
    change q*((0+1 : ℕ) : ℤ)*P.coeff (0+1) + (0 : ℤ)*P.coeff 0 = (p : ℤ)*P.coeff 0 at exactStep
    simp only [zero_add,Nat.cast_one,mul_one,zero_mul,add_zero] at exactStep
    rw [exactStep,leafMass_mul]
    simp [P,coeff_zero_eq_eval_zero]
  have delta := triangle_delta q p qparam
  change A.polynomial - B.polynomial = C (q+1)*((1+X)*P-X*derivative P) at delta
  have correctionDiff :
      correction n A.polynomial - correction n B.polynomial = (q+1)*leafMass q p := by
    rw [← correction_sub,delta,correction_constant,correction_derivative,coeffHigh,firstCoeff]
    ring
  let unit : Contribution := ⟨1,0⟩
  have base := shortening_baseline q qpos 0 p 0 (by
    rw [qparam]
    push_cast
    ring) unit
  have baseSimplified : baseline q B-baseline q A = -(q+1)^2*leafMass q p := by
    change baseline q (combine B unit)-baseline q (combine A unit) = _ at base
    have shrinkUnit (c : Contribution) : combine c unit = c := by
      cases c
      simp [combine,unit]
    rw [shrinkUnit,shrinkUnit] at base
    simp only [unit,coeff_one_zero,mul_one,mul_zero,add_zero,
      epsilon,show (1:ℕ)%2 ≠ 0 by decide,if_false] at base
    rw [mul_comm (q^p) (p : ℤ), ← leafMass_mul] at base
    calc
      _ = _ := base
      _ = _ := by ring
  change baseline q A - (n : ℤ)*correction n A.polynomial =
    baseline q B - (n : ℤ)*correction n B.polynomial
  rw [nparam]
  linear_combination -baseSimplified - (q+1)*correctionDiff

end NearStarScore

-- ShorteningCorrection
namespace ShorteningCorrection

open Polynomial ExteriorEnvelopes ExternalRingBounds PureRingFactors TailPolynomials TailScoreBridge

theorem quadratic_payment (n : ℕ) (hn : 0 < n) {D E : ℤ[X]}
    (hd : ∀ k, 0 ≤ D.coeff k) (he : ∀ k, 0 ≤ E.coeff k) :
    D.coeff 2*E.coeff 0 ≤ correction n (D*E) := by
  have coeffBound : D.coeff 2*E.coeff 0 ≤ (D*E).coeff 2 := by
    rw [coeff_mul]
    exact Finset.single_le_sum (f := fun a : ℕ × ℕ => D.coeff a.1 * E.coeff a.2)
      (fun a _ => mul_nonneg (hd _) (he _))
      (show (2,0) ∈ Finset.HasAntidiagonal.antidiagonal (2 : ℕ) by decide)
  apply coeffBound.trans
  unfold correction
  simpa only [Nat.factorial_zero,Nat.cast_one,one_mul,zero_add] using
    (Finset.single_le_sum (f := fun k : ℕ => (k.factorial : ℤ)*(D*E).coeff (k+2))
      (fun k _ => mul_nonneg (by positivity) (coeffs_mul_nonneg hd he _))
      (Finset.mem_range.mpr hn))

theorem even_payment (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings ≤ n)
    (D : ℤ[X]) (b : ℤ) (hb : 0 ≤ b)
    (h0 : D.coeff 0 = -b*(n : ℤ))
    (h1 : D.coeff 1 = -b*((n : ℤ)-(vertices rings : ℤ)))
    (high : ∀ k, 0 ≤ D.coeff (k+2)) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    D.coeff 2*E.coeff 0-b*(vertices rings : ℤ)*E.coeff 0 ≤ correction n (D*E) := by
  intro E
  let L : ℤ[X] := C (n : ℤ)+C ((n : ℤ)-(vertices rings : ℤ))*X
  let H := D+C b*L
  have epos : ∀ k, 0 ≤ E.coeff k := by
    dsimp only [E]
    rw [product_polynomial]
    exact (cycleProduct_positive _ (by omega) rings).1
  have high_eq (k : ℕ) : H.coeff (k+2) = D.coeff (k+2) := by
    simp [H,L]
  have Hpos : ∀ k, 0 ≤ H.coeff k := by
    intro k
    rcases k with _ | k
    · simp only [H,L,coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_zero,mul_zero,add_zero,h0]
      linarith
    rcases k with _ | k
    · simp only [H,L,coeff_add,coeff_C_mul,coeff_C,one_ne_zero,if_false,coeff_X_one,mul_one,zero_add,h1]
      linarith
    · exact (high_eq k).symm ▸ high k
  have gain := quadratic_payment n (by omega) Hpos epos
  rw [show (2:ℕ)=0+2 from rfl,high_eq] at gain
  change D.coeff 2*E.coeff 0 ≤ correction n (H*E) at gain
  have loss := mul_le_mul_of_nonneg_left (low_terms_integer n hn rings hr) hb
  change b*correction n (L*E) ≤ b*((vertices rings : ℤ)*E.coeff 0) at loss
  have equation : correction n (H*E) = correction n (D*E)+b*correction n (L*E) := by
    have split : D*E = H*E-C b*(L*E) := by dsimp [H]; ring
    have diff := congrArg (correction n) split
    rw [correction_sub,NearStarScore.correction_constant] at diff
    linarith
  rw [equation] at gain
  linarith only [gain,loss]

end ShorteningCorrection

-- ExteriorLower
namespace ExteriorLower

open Polynomial CoefficientSlopes ExteriorDeficit ExteriorEnvelopes ExternalRingBounds PureRingFactors
  TailPolynomials TailScoreBridge

private theorem paths_vanish (q : ℤ) (j k : ℕ) (large : j ≤ k) :
    (paths q j).coeff k = 0 := by
  induction j using Nat.twoStepInduction generalizing k with
  | zero => simp [paths]
  | one => simp [paths,coeff_one,show k ≠ 0 by omega]
  | more j a b =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [paths,add_mul,coeff_add,coeff_C_mul,coeff_X_mul]
      rw [a (k+1) (by omega),b (k+1) (by omega),b k (by omega)]
      ring

private theorem bare_vanish (q : ℤ) (l k : ℕ) (large : l+2 < k) :
    (bareCycle q l).coeff k = 0 := by
  simp only [bareCycle,coeff_sub,coeff_add,coeff_C_mul,coeff_C_of_ne_zero (show k ≠ 0 by omega)]
  rw [paths_vanish q (l+3) k (by omega),paths_vanish q (l+1) k (by omega)]
  ring

theorem coefficients_vanish (q : ℤ) (rings : List ℕ) (k : ℕ) (large : vertices rings < k) :
    (product q rings).polynomial.coeff k = 0 := by
  rw [product_polynomial]
  induction rings generalizing k with
  | nil =>
    have k0 : k ≠ 0 := by simp [vertices] at large; omega
    simp [cycleProduct,coeff_one,k0]
  | cons l rest ih =>
    change l+2+vertices rest < k at large
    change (bareCycle q l*cycleProduct q rest).coeff k=0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij mem
    have sum := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    by_cases above : l+2 < ij.1
    · rw [bare_vanish q l ij.1 above,zero_mul]
    · rw [ih ij.2 (by omega),mul_zero]

theorem low_terms_lower (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings < n) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    ((vertices rings : ℤ)+1)*E.coeff 0 ≤
      correction n ((C (n : ℤ)+C ((n : ℤ)-(vertices rings : ℤ))*X+X^2)*E) := by
  intro E
  let r : ℤ := vertices rings
  let edge (i : ℕ) : ℤ := (i.factorial : ℤ)*((n : ℤ)*E.coeff (i+1)+E.coeff i)
  have qge : 3 ≤ (n : ℤ)-1 := by omega
  have first : (n : ℤ)*E.coeff 1 = r*E.coeff 0 := by
    have h := (signed ((n : ℤ)-1) qge rings).1
    simp only [deficit,coeff_sub,coeff_C_mul,coeff_derivative,zero_add,Nat.cast_zero,mul_one,
      sub_add_cancel] at h
    linarith only [h]
  have slope (i : ℕ) : (r-((i+1 : ℕ) : ℤ))*E.coeff (i+1) ≤
      (n : ℤ)*(E.coeff (i+2)*((i+2 : ℕ) : ℤ)) := by
    have b := (product_slopes ((n : ℤ)-1) qge rings (i+1)).1
    simp only [coeff_derivative,sub_add_cancel,show i+1+1=i+2 by omega] at b
    have cast : ((i+1 : ℕ) : ℤ)+1=((i+2 : ℕ) : ℤ) := by push_cast; ring
    rw [cast] at b
    exact b
  have row (i : ℕ) : edge i-edge (i+1) ≤ (i.factorial : ℤ)*
      ((n : ℤ)*E.coeff (i+2)+((n : ℤ)-r)*E.coeff (i+1)+E.coeff i) := by
    have h := mul_le_mul_of_nonneg_left (slope i) (show 0 ≤ (i.factorial : ℤ) by positivity)
    dsimp only [edge]
    simp only [Nat.factorial_succ,Nat.cast_mul,show i+1+1=i+2 by omega]
    push_cast at h ⊢
    nlinarith only [h]
  have total (k : ℕ) : (∑ i ∈ Finset.range k, (edge i-edge (i+1))) = edge 0-edge k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hi : edge n=0 := by
    have z0 : E.coeff n=0 := coefficients_vanish _ rings n hr
    have z1 : E.coeff (n+1)=0 := coefficients_vanish _ rings (n+1) (by omega)
    simp [edge,z0,z1]
  have lo : edge 0=(r+1)*E.coeff 0 := by
    simp only [edge,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,first]
    ring
  have finite := Finset.sum_le_sum (s := Finset.range n) (fun i _ => row i)
  rw [total,hi,lo,sub_zero] at finite
  simp only [correction,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul]
  simpa only [add_mul] using finite

theorem odd_payment (n : ℕ) (hn : 4 ≤ n) (rings : List ℕ) (hr : vertices rings < n)
    (D : ℤ[X]) (w : ℤ) (w0 : 0 ≤ w)
    (constant : D.coeff 0 = w*(n : ℤ))
    (linear : D.coeff 1 = w*((n : ℤ)-(vertices rings : ℤ)))
    (quadratic : w ≤ D.coeff 2) (high : ∀ k, 0 ≤ D.coeff (k+2)) :
    let E := (product ((n : ℤ)-1) rings).polynomial
    (w*(vertices rings : ℤ)+D.coeff 2)*E.coeff 0 ≤ correction n (D*E) := by
  intro E
  let L : ℤ[X] := C (n : ℤ)+C ((n : ℤ)-(vertices rings : ℤ))*X+X^2
  let H := D-C w*L
  have posE : ∀ i, 0 ≤ E.coeff i := by
    dsimp only [E]
    rw [product_polynomial]
    exact (cycleProduct_positive _ (by omega) rings).1
  have high_eq (i : ℕ) : H.coeff (i+3)=D.coeff (i+3) := by simp [H,L,coeff_X_pow]
  have two : H.coeff 2=D.coeff 2-w := by simp [H,L,coeff_X_pow]
  have posH (i : ℕ) : 0 ≤ H.coeff i := by
    rcases i with _ | _ | _ | i
    · simp [H,L,constant,coeff_X_pow]
    · simp [H,L,linear,coeff_X_pow]
    · rw [two]; exact sub_nonneg.mpr quadratic
    · rw [high_eq]; exact high (i+1)
  have interval := mul_le_mul_of_nonneg_left (low_terms_lower n hn rings hr) w0
  change w*(((vertices rings : ℤ)+1)*E.coeff 0) ≤ w*correction n (L*E) at interval
  have residual := ShorteningCorrection.quadratic_payment n (by omega) posH posE
  rw [two] at residual
  have h : correction n (H*E)=correction n (D*E)-w*correction n (L*E) := by
    have split : H*E=D*E-C w*(L*E) := by dsimp [H]; ring
    rw [split,correction_sub,NearStarScore.correction_constant]
  rw [h] at residual
  linarith only [interval,residual]

end ExteriorLower

-- AbsorbLong
namespace AbsorbLong

open Polynomial AbsorptionBase AbsorptionRemainder AbsorptionScore AbsorptionTailGrowth
  ExteriorLower ExternalRingBounds PureRingFactors ShorteningCorrection SurgeryConstants
  TailPolynomials TailScoreBridge TransferStates TriangleAbsorption

private theorem stable_floor (q : ℤ) (hq : 6 ≤ q) (p : ℕ) (hp : (p : ℤ) ≤ q-4) (j : ℕ) :
    q^(p+3) ≤ (tail q p (j+2)).coeff 0 := by
  induction j with
  | zero => exact (second_base q p hq hp).2
  | succ j ih =>
    have h := tail_properties q hq p hp j
    have gain := mul_nonneg (show 0 ≤ q-2 by omega) (h.2.1 0)
    nlinarith only [ih,h.2.2,gain]

set_option maxHeartbeats 1000000 in
theorem improves (n p l : ℕ) (hn : 7 ≤ n) (hl : 1 ≤ l) (rest : List ℕ)
    (size : n=p+3+(l+2)+vertices rest) :
    let q : ℤ := (n : ℤ)-1
    score n (combine (close q 1 (TransferStates.star q p)) (product q (l::rest))) ≤
      score n (combine (close q 1 (TransferStates.star q (p+l+2))) (product q rest)) := by
  intro q
  let O := product q rest
  let E := O.polynomial
  let R := O.trapped
  let W := weight q p
  let A := close q 1 (TransferStates.star q p)
  let D := raw q p l
  let r : ℤ := vertices rest
  let k : ℤ := (l : ℤ)+2
  have q6 : 6 ≤ q := by dsimp [q]; omega
  have n0 : 0 ≤ (n : ℤ) := by positivity
  have pp : 0 ≤ (p : ℤ) := by positivity
  have rk : 0 ≤ r := by positivity
  have lp : 1 ≤ (l : ℤ) := by exact_mod_cast hl
  have k0 : 0 ≤ k := by dsimp [k]; positivity
  have nEq : (n : ℤ)=q+1 := by dsimp [q]; ring
  have full : (n : ℤ)=(p : ℤ)+3+k+r := by dsimp only [k,r]; exact_mod_cast size
  have qPower : 0 ≤ q^p := pow_nonneg (by omega) p
  have hp : (p : ℤ) ≤ q-4 := by omega
  have rSmall : vertices rest < n := by omega
  have wOne : 1 ≤ rootWeight q := by unfold rootWeight; nlinarith
  have wPower : q^p ≤ W := by
    dsimp only [W,weight]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left wOne qPower
  have w0 : 0 ≤ W := qPower.trans wPower
  have f0 : A.polynomial.coeff 0=(n : ℤ)*W := by
    change (triangle q p).coeff 0 = _
    rw [triangle_zero q (by omega),nEq]
    dsimp only [W,weight]
    ring
  have trap : A.trapped=-(3*q^p-leafMass q p) := by
    dsimp only [A]
    rw [hub_trapped]
    norm_num [epsilon]
  have leafLo : 0 ≤ leafMass q p := by unfold leafMass; positivity
  have leafHi : leafMass q p ≤ q^p := by
    apply le_of_mul_le_mul_left _ (show 0 < q by omega)
    rw [leafMass_mul]
    exact mul_le_mul_of_nonneg_right (by omega) qPower
  have trapLo : -(3*q^p) ≤ A.trapped := by rw [trap]; linarith only [leafLo]
  have trapHi : A.trapped ≤ 0 := by rw [trap]; nlinarith only [leafHi,qPower]
  have outBound : -E.coeff 0 ≤ R ∧ R ≤ E.coeff 0 := by
    have h := abs_lt.mp (trapped_lt_constant q (by omega) rest (by dsimp [r] at *; omega))
    exact ⟨h.1.le,h.2.le⟩
  have epos : ∀ i,0 ≤ E.coeff i := by
    dsimp only [E,O]
    rw [product_polynomial]
    exact (cycleProduct_positive q (by omega) rest).1
  have tailPos : ∀ i, 0 ≤ (tail q p l).coeff i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    exact (tail_properties q q6 p hp j).1
  have high (i : ℕ) : 0 ≤ D.coeff (i+2) := by
    simpa only [D,tail,coeff_divX,show i+1+1=i+2 by omega] using tailPos i
  have tailConst : (tail q p l).coeff 0 = D.coeff 2 := by
    simp only [tail,D,coeff_divX,zero_add]
  have low := raw_low q (by omega) p l
  have normalized : q-k=(p : ℤ)+r+2 := by omega
  have keep : 0 ≤ k*q^(p+l+1)*E.coeff 0 :=
    mul_nonneg (mul_nonneg k0 (pow_nonneg (by omega) _)) (epos 0)
  apply sub_nonneg.mp
  rw [score_difference n p l (by omega) rest]
  change 0 ≤ epsilon l*(((q-k)*A.polynomial.coeff 0+A.trapped)*E.coeff 0+
      A.polynomial.coeff 0*R)+k*q^(p+l+1)*E.coeff 0+(n : ℤ)*correction n (D*E)
  have signs : epsilon l=1 ∨ epsilon l= -1 := by unfold epsilon; split_ifs <;> simp
  rcases signs with even | odd
  · rw [even,one_mul,f0,normalized]
    have d0 : D.coeff 0= -W*(n : ℤ) := by
      change (raw q p l).coeff 0= -W*(n : ℤ)
      rw [low.1,even,← nEq]
      dsimp only [W]
      ring
    have d1 : D.coeff 1= -W*((n : ℤ)-r) := by
      change (raw q p l).coeff 1= -W*((n : ℤ)-r)
      rw [low.2,even,full]
      dsimp only [k,W]
      ring
    have pay := even_payment n (by omega) rest rSmall.le D W w0 d0 d1 high
    have payScaled := mul_le_mul_of_nonneg_left pay n0
    change (n : ℤ)*(D.coeff 2*E.coeff 0-W*r*E.coeff 0) ≤ (n : ℤ)*correction n (D*E) at payScaled
    have addition := mul_nonneg n0 (mul_nonneg (high 0) (epos 0))
    have ext := mul_le_mul_of_nonneg_left outBound.1 (mul_nonneg n0 w0)
    have htrap := mul_le_mul_of_nonneg_right trapLo (epos 0)
    have nLarge : (3 : ℤ) ≤ (n : ℤ)*((p : ℤ)+1) := by
      nlinarith [mul_nonneg n0 pp]
    have credit : 3*q^p ≤ (n : ℤ)*W*((p : ℤ)+1) := by
      have middle := mul_le_mul_of_nonneg_right nLarge qPower
      have more := mul_le_mul_of_nonneg_left wPower (mul_nonneg n0 (by omega : 0 ≤ (p : ℤ)+1))
      nlinarith only [middle,more]
    have paid := mul_le_mul_of_nonneg_right credit (epos 0)
    nlinarith only [payScaled,addition,ext,htrap,paid,keep]
  · rw [odd,f0,normalized]
    have d0 : D.coeff 0=W*(n : ℤ) := by
      change (raw q p l).coeff 0=W*(n : ℤ)
      rw [low.1,odd,← nEq]
      dsimp only [W]
      ring
    have d1 : D.coeff 1=W*((n : ℤ)-r) := by
      change (raw q p l).coeff 1=W*((n : ℤ)-r)
      rw [low.2,odd,full]
      dsimp only [k,W]
      ring
    have whole (i : ℕ) : 0 ≤ D.coeff i := by
      rcases i with _ | _ | i
      · rw [d0]; positivity
      · rw [d1]; exact mul_nonneg w0 (by omega)
      · exact high i
    have ext := mul_le_mul_of_nonneg_left outBound.2 (mul_nonneg n0 w0)
    have htrap := mul_nonneg (neg_nonneg.mpr trapHi) (epos 0)
    have credit : W*((p : ℤ)+r+3)*E.coeff 0 ≤ correction n (D*E) := by
      by_cases first : l=1
      · have min := (first_base q p q6 hp).2
        rw [← first] at min
        rw [tailConst] at min
        change ((p : ℤ)+3)*W ≤ D.coeff 2 at min
        have wLe : W ≤ D.coeff 2 := by nlinarith only [min,mul_nonneg (show 0 ≤ (p:ℤ)+2 by omega) w0]
        have bound := odd_payment n (by omega) rest rSmall D W w0 d0 d1 wLe high
        change (W*r+D.coeff 2)*E.coeff 0 ≤ correction n (D*E) at bound
        nlinarith only [bound,mul_le_mul_of_nonneg_right min (epos 0)]
      · obtain ⟨j,idx⟩ : ∃ j, l=j+2 := ⟨l-2,by omega⟩
        have min := stable_floor q q6 p hp j
        rw [← idx] at min
        rw [tailConst] at min
        change q^(p+3) ≤ D.coeff 2 at min
        have Bcap : rootWeight q ≤ q^2 := by unfold rootWeight; omega
        have cap : q*W ≤ q^(p+3) := by
          dsimp only [W,weight]
          rw [pow_add]
          nlinarith only [mul_le_mul_of_nonneg_left Bcap (mul_nonneg (show 0 ≤ q by omega) qPower)]
        have closeEnough : W*((p : ℤ)+r+3) ≤ q*W := by
          have h := mul_le_mul_of_nonneg_right (show (p : ℤ)+r+3 ≤ q by omega) w0
          simpa only [mul_comm] using h
        exact (mul_le_mul_of_nonneg_right ((closeEnough.trans cap).trans min) (epos 0)).trans
          (quadratic_payment n (by omega) whole epos)
    have scaled := mul_le_mul_of_nonneg_left credit n0
    nlinarith only [ext,htrap,scaled,keep]

end AbsorbLong

-- CorrectionExponential
namespace CorrectionExponential

open Polynomial TailPolynomials
open scoped BigOperators

theorem envelope_of_slope (scale rate : ℤ) (hs : 0 < scale) (hr : 0 ≤ rate)
    (P : ℤ[X]) (slope : ∀ k, scale*(derivative P).coeff k ≤ rate*P.coeff k) (k : ℕ) :
    (k.factorial : ℝ)*(P.coeff k : ℝ) ≤ (P.coeff 0 : ℝ)*((rate : ℝ)/(scale : ℝ))^k := by
  have scaled : scale^k*(k.factorial : ℤ)*P.coeff k ≤ P.coeff 0*rate^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := slope k
      rw [coeff_derivative] at step
      have factor : 0 ≤ scale^k*(k.factorial : ℤ) := by positivity
      have a := mul_le_mul_of_nonneg_left step factor
      have b := mul_le_mul_of_nonneg_left ih hr
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      push_cast
      linarith only [a,b]
  have size : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos size _)).mpr
  have real : (scale : ℝ)^k*(k.factorial : ℝ)*(P.coeff k : ℝ) ≤
      (P.coeff 0 : ℝ)*(rate : ℝ)^k := by exact_mod_cast scaled
  linarith only [real]

theorem correction_mono (terms : ℕ) {P Q : ℤ[X]} (h : ∀ k, P.coeff (k+2) ≤ Q.coeff (k+2)) :
    correction terms P ≤ correction terms Q := by
  unfold correction
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem correction_add (terms : ℕ) (P Q : ℤ[X]) :
    correction terms (P+Q) = correction terms P+correction terms Q := by
  simp only [correction,coeff_add,mul_add,Finset.sum_add_distrib]

noncomputable def firstSeries (t : ℝ) : ℝ := -Real.log (1-t)

noncomputable def secondSeries (t : ℝ) : ℝ := t-(1-t)*firstSeries t

theorem first_hasSum (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun j : ℕ => t^(j+1)/(j+1 : ℕ)) (firstSeries t) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |t|<1 by rwa [abs_of_nonneg ht])
  simpa only [firstSeries,Nat.cast_add,Nat.cast_one] using h

theorem second_hasSum (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun j : ℕ => t^(j+2)/((j+1 : ℕ)*(j+2 : ℕ))) (secondSeries t) := by
  have first := first_hasSum t ht h1
  have tail : HasSum (fun j : ℕ => t^(j+1+1)/(j+1+1 : ℕ)) (firstSeries t-t) := by
    apply (hasSum_nat_add_iff (f := fun j : ℕ => t^(j+1)/(j+1 : ℕ)) 1).mpr
    simpa only [Finset.sum_range_one,Nat.zero_add,Nat.cast_one,pow_one,div_one,sub_add_cancel] using first
  have result := (first.mul_left t).sub tail
  have value : t*firstSeries t-(firstSeries t-t) = secondSeries t := by unfold secondSeries; ring
  rw [value] at result
  have kernels : (fun j : ℕ => t*(t^(j+1)/(j+1 : ℕ))-t^(j+1+1)/(j+1+1 : ℕ)) =
      (fun j : ℕ => t^(j+2)/((j+1 : ℕ)*(j+2 : ℕ))) := by
    funext j
    simp only [show j+2=j+1+1 by omega,pow_succ t (j+1)]
    push_cast
    field_simp <;> ring
  exact kernels ▸ result

theorem log_bound : (6/7 : ℝ) ≤ Real.log (5/2) := by
  have h := Real.sum_range_le_log_div (x := (3/7 : ℝ)) (by norm_num) (by norm_num) 1
  norm_num at h ⊢
  linarith

theorem quadratic_correction_upper (terms : ℕ) (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) (P : ℤ[X])
    (p0 : 0 ≤ P.coeff 0)
    (env : ∀ j : ℕ, (j.factorial : ℝ)*(P.coeff j : ℝ) ≤ (P.coeff 0 : ℝ)*t^j) :
    (correction terms P : ℝ) ≤ (P.coeff 0 : ℝ)*secondSeries t := by
  have scaled := (second_hasSum t ht h1).mul_left (P.coeff 0 : ℝ)
  have p0r : 0 ≤ (P.coeff 0 : ℝ) := by exact_mod_cast p0
  have partialBound := scaled.summable.sum_le_tsum (Finset.range terms)
    (fun i _ => mul_nonneg p0r (by positivity))
  rw [scaled.tsum_eq] at partialBound
  apply le_trans _ partialBound
  simp only [correction,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_le_sum
  intro j _
  have den : (0 : ℝ) < ((j+1 : ℕ) : ℝ)*(j+2 : ℕ) := by positivity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ den).mpr
  simpa only [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm,
    show j+1+1=j+2 by omega] using env (j+2)

theorem linear_correction_upper (terms : ℕ) (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) (P : ℤ[X])
    (p0 : 0 ≤ P.coeff 0)
    (env : ∀ j : ℕ, (j.factorial : ℝ)*(P.coeff j : ℝ) ≤ (P.coeff 0 : ℝ)*t^j) :
    (correction terms (X*P) : ℝ) ≤ (P.coeff 0 : ℝ)*firstSeries t := by
  have scaled := (first_hasSum t ht h1).mul_left (P.coeff 0 : ℝ)
  have p0r : 0 ≤ (P.coeff 0 : ℝ) := by exact_mod_cast p0
  have partialBound := scaled.summable.sum_le_tsum (Finset.range terms)
    (fun i _ => mul_nonneg p0r (by positivity))
  rw [scaled.tsum_eq] at partialBound
  apply le_trans _ partialBound
  simp only [correction,coeff_X_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_le_sum
  intro j _
  have den : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ den).mpr
  simpa only [Nat.factorial_succ,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using env (j+1)

theorem shifted_quadratic_correction_upper (terms : ℕ) (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1)
    (P : ℤ[X]) (p0 : 0 ≤ P.coeff 0)
    (env : ∀ j : ℕ, (j.factorial : ℝ)*(P.coeff j : ℝ) ≤ (P.coeff 0 : ℝ)*t^j) :
    (correction terms (X^2*P) : ℝ) ≤ (P.coeff 0 : ℝ)/(1-t) := by
  have series := (hasSum_geometric_of_lt_one ht h1).mul_left (P.coeff 0 : ℝ)
  have p0r : 0 ≤ (P.coeff 0 : ℝ) := by exact_mod_cast p0
  have partialBound := series.summable.sum_le_tsum (Finset.range terms)
    (fun i _ => mul_nonneg p0r (by positivity))
  rw [series.tsum_eq] at partialBound
  rw [div_eq_mul_inv]
  apply le_trans _ partialBound
  simp only [correction,coeff_X_pow_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact Finset.sum_le_sum fun i _ => env i

end CorrectionExponential

-- AbsorbPairCorrection
namespace AbsorbPairCorrection

open Polynomial AbsorptionRemainder CorrectionExponential NearStarScore
  TailPolynomials TriangleAbsorption

set_option maxHeartbeats 700000 in
theorem residual_nonnegative (q : ℤ) (hq : 6 ≤ q) (p : ℕ) (i : ℕ) :
    let A : ℤ[X] := (C q+X)^p
    0 ≤ (raw q p 0+triangle q p+C (2*weight q p)*X+C 4*X^2*A).coeff i := by
  intro A
  let a : ℤ[X] := C q+X
  let F := triangle q p
  let P := paths q 3
  let w := rootWeight q
  let B : ℤ[X] := C (q^p)-A+X*derivative A
  have pathsEq : P-C w=C (2*(q-1))*X+X^2 := by
    simp only [P,w,paths,rootWeight]
    norm_num
    ring
  have qTwo : bareCycle q 0-a^2= -1-C 2*X := by
    simp only [a,bareCycle,paths,show epsilon 0=1 by decide]
    norm_num
    ring
  have qThree : bareCycle q 1-a*P=C w+C 2*X-X^2 := by
    simp only [a,P,w,bareCycle,paths,show epsilon 1= -1 by decide,rootWeight]
    norm_num
    ring
  have Fdef : F=A*bareCycle q 1-X*derivative A*P := triangle_derivative_form q p
  have rawEq : raw q p 0=F*(-1-C 2*X)+C 2*X*(A*a)*P := by
    rw [raw_expansion,show (0:ℕ)+2=2 by decide,show p+0+1=p+1 by omega]
    change F*(bareCycle q 0-a^2)+C ((0:ℤ)+2)*X*a^(p+1)*P = _
    rw [qTwo,pow_succ]
    rfl
  have residual : raw q p 0+F+C (2*weight q p)*X+C 4*X^2*A=
      C 2*C w*X*B+C 2*X^3*A+C 2*X^2*(derivative A*(P-C w)) := by
    rw [rawEq,Fdef]
    dsimp only [B,w,weight]
    simp only [map_mul,map_ofNat]
    simp only [w,map_ofNat] at qThree
    linear_combination -(2*X*A)*qThree
  rw [residual,coeff_add,coeff_add]
  have aPos : ∀ j, 0 ≤ A.coeff j := coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) p
  have bPos (j : ℕ) : 0 ≤ B.coeff j := by
    cases j with
    | zero => simp [B,A,coeff_zero_eq_eval_zero]
    | succ j =>
      simp only [B,coeff_add,coeff_sub,coeff_C_of_ne_zero (Nat.succ_ne_zero _),zero_sub,
        coeff_X_mul,coeff_derivative]
      have r := mul_nonneg (aPos (j+1)) (show 0 ≤ (j : ℤ) by positivity)
      nlinarith only [r]
  have xPos : ∀ j, 0 ≤ (X : ℤ[X]).coeff j := by
    simpa using coeffs_linear_nonneg (by decide : (0:ℤ) ≤ 0)
  have cPos : ∀ j, 0 ≤ (P-C w).coeff j := by
    intro j
    rw [pathsEq,coeff_add]
    exact add_nonneg (coeffs_mul_nonneg (coeffs_C_nonneg (by omega)) xPos j)
      (coeffs_pow_nonneg xPos 2 j)
  have dPos (j : ℕ) : 0 ≤ (derivative A).coeff j := by
    rw [coeff_derivative]
    exact mul_nonneg (aPos (j+1)) (by positivity)
  have wPos : 0 ≤ w := by dsimp [w,rootWeight]; nlinarith
  have two := coeffs_C_nonneg (by decide : (0:ℤ) ≤ 2)
  exact add_nonneg (add_nonneg
    (coeffs_mul_nonneg (coeffs_mul_nonneg (coeffs_mul_nonneg two (coeffs_C_nonneg wPos)) xPos) bPos i)
    (coeffs_mul_nonneg (coeffs_mul_nonneg two (coeffs_pow_nonneg xPos 3)) aPos i))
    (coeffs_mul_nonneg (coeffs_mul_nonneg two (coeffs_pow_nonneg xPos 2)) (coeffs_mul_nonneg dPos cPos) i)

theorem loss_bound (n : ℕ) (q : ℤ) (hq : 6 ≤ q) (p : ℕ) (E : ℤ[X])
    (epos : ∀ i, 0 ≤ E.coeff i) :
    -correction n (triangle q p*E)-2*weight q p*correction n (X*E)-
      4*correction n (X^2*(((C q+X)^p)*E)) ≤ correction n (raw q p 0*E) := by
  let A : ℤ[X] := (C q+X)^p
  let S := raw q p 0+triangle q p+C (2*weight q p)*X+C 4*X^2*A
  have high (i : ℕ) : 0 ≤ (S*E).coeff (i+2) :=
    coeffs_mul_nonneg (residual_nonnegative q hq p) epos _
  have bound := correction_mono n (P := 0) (Q := S*E) (by simpa using high)
  have split : S*E=raw q p 0*E+triangle q p*E+C (2*weight q p)*(X*E)+C 4*(X^2*(A*E)) := by
    dsimp only [S]
    ring
  rw [split,correction_add,correction_add,correction_add,correction_constant,correction_constant,
    show correction n 0=0 by simp [correction]] at bound
  linarith only [bound]

end AbsorbPairCorrection

-- AbsorbPair
namespace AbsorbPair

open Polynomial AbsorbPairCorrection AbsorptionRemainder AbsorptionScore CoefficientSlopes
  CorrectionExponential ExteriorEnvelopes ExternalRingBounds PowerCoefficientBounds PureRingFactors
  SurgeryConstants TailPolynomials TailScoreBridge TransferStates TriangleAbsorption TriangleEnvelope

private theorem bounds_of_upper {P : ℤ[X]} (scale upper : ℤ) (hS : 0 ≤ scale)
    (p : ∀ k, 0 ≤ P.coeff k) (h : ∀ k, scale*(derivative P).coeff k ≤ upper*P.coeff k)
    (k : ℕ) : Bounds scale 0 upper P k := by
  refine ⟨?_,h k⟩
  have lhs : (0-(k : ℤ))*P.coeff k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (p k)
  rw [coeff_derivative]
  exact lhs.trans (mul_nonneg hS (mul_nonneg (p (k+1)) (by positivity)))

private theorem series_combination (m : ℝ) (hm : 0 < m) :
    m*secondSeries (1-2/m)+2*firstSeries (1-5/m) ≤ m-2-12/7 := by
  have α : 1-(1-2/m)=2/m := by ring
  have β : 1-(1-5/m)=5/m := by ring
  have two : (2:ℝ)/m ≠ 0 := by positivity
  have five : (5:ℝ)/m ≠ 0 := by positivity
  have log := Real.log_div five two
  have ratio : ((5:ℝ)/m)/(2/m)=5/2 := by field_simp
  rw [ratio] at log
  simp only [secondSeries,firstSeries,α,β]
  have pivot : m*(2/m)=2 := by field_simp
  have edge : m*(1-2/m)=m-2 := by linarith only [pivot]
  have shifted := congrArg (fun t : ℝ => t*Real.log (2/m)) pivot
  nlinarith only [edge,shifted,log,log_bound]

set_option maxHeartbeats 1200000 in
theorem improves (n p : ℕ) (hn : 7 ≤ n) (rest : List ℕ) (size : n=p+5+vertices rest) :
    let q : ℤ := (n : ℤ)-1
    score n (combine (close q 1 (TransferStates.star q p)) (product q (0::rest))) ≤
      score n (combine (close q 1 (TransferStates.star q (p+2))) (product q rest)) := by
  intro q
  let O := product q rest
  let E := O.polynomial
  let R := O.trapped
  let r := vertices rest
  let F := triangle q p
  let A : ℤ[X] := (C q+X)^p
  let W := weight q p
  let m : ℝ := n
  let a : ℝ := (q^p : ℤ)
  let b : ℝ := (rootWeight q : ℤ)
  let e : ℝ := (E.coeff 0 : ℤ)
  let α : ℝ := 1-2/m
  let β : ℝ := 1-5/m
  let γ : ℝ := 1-4/m
  have mPos : 0 < m := by dsimp [m]; positivity
  have mMin : 7 ≤ m := by dsimp [m]; exact_mod_cast hn
  have qs : 6 ≤ q := by dsimp [q]; omega
  have pz : 0 ≤ (p : ℤ) := by positivity
  have rq : (n : ℤ)=(p : ℤ)+5+(r : ℤ) := by dsimp only [r]; exact_mod_cast size
  have nq : (n : ℤ)=q+1 := by dsimp [q]; ring
  have np : 0 < (n : ℤ) := by omega
  have hp : (p : ℤ) ≤ q-4 := by
    have r0 : 0 ≤ (r : ℤ) := by positivity
    omega
  have posA : ∀ i, 0 ≤ A.coeff i := coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) p
  have posF : ∀ i, 0 ≤ F.coeff i := nonnegative q p qs hp
  have posE : ∀ i, 0 ≤ E.coeff i := by
    dsimp only [E,O]
    rw [product_polynomial]
    exact (cycleProduct_positive q (by omega) rest).1
  have a0 : A.coeff 0=q^p := by simp [A,coeff_zero_eq_eval_zero]
  have f0 : F.coeff 0=(n : ℤ)*W := by
    dsimp only [F]
    rw [triangle_zero q (by omega),nq]
    dsimp only [W,weight]
    ring
  have sr (i : ℕ) : (n : ℤ)*(derivative E).coeff i ≤ (r : ℤ)*E.coeff i := by
    rw [nq]
    exact (product_slopes q (by omega) rest i).2
  have sf (i : ℕ) : (n : ℤ)*(derivative F).coeff i ≤ ((p : ℤ)+3)*F.coeff i := by
    rw [nq]
    exact TriangleEnvelope.upper q p qs hp i
  have fe (i : ℕ) : (n : ℤ)*(derivative (F*E)).coeff i ≤ ((n : ℤ)-2)*(F*E).coeff i := by
    have bound := (Bounds.mul (k := i) posF posE
      (fun j _ => bounds_of_upper _ _ np.le posF sf j)
      (fun j _ => bounds_of_upper _ _ np.le posE sr j)).2
    convert bound using 2 <;> omega
  have aSlope (i : ℕ) : q*(derivative A).coeff i ≤ (p : ℤ)*A.coeff i := by
    rw [coeff_derivative]
    have h := weighted_step q (by omega) p i
    change q*((i+1 : ℕ) : ℤ)*A.coeff (i+1) ≤ (p : ℤ)*A.coeff i at h
    push_cast at h
    nlinarith only [h]
  let scale : ℤ := (n : ℤ)*q
  let rate : ℤ := (n : ℤ)*(p : ℤ)+q*(r : ℤ)
  have scalePos : 0 < scale := mul_pos np (by omega)
  have ratePos : 0 ≤ rate := by dsimp [rate]; positivity
  have ae (i : ℕ) : scale*(derivative (A*E)).coeff i ≤ rate*(A*E).coeff i := by
    have sa (j : ℕ) : scale*(derivative A).coeff j ≤ ((n : ℤ)*(p : ℤ))*A.coeff j := by
      have h := mul_le_mul_of_nonneg_left (aSlope j) np.le
      dsimp only [scale]
      nlinarith only [h]
    have se (j : ℕ) : scale*(derivative E).coeff j ≤ (q*(r : ℤ))*E.coeff j := by
      have h := mul_le_mul_of_nonneg_left (sr j) (show 0 ≤ q by omega)
      dsimp only [scale]
      nlinarith only [h]
    exact (Bounds.mul (k := i) posA posE
      (fun j _ => bounds_of_upper scale _ scalePos.le posA sa j)
      (fun j _ => bounds_of_upper scale _ scalePos.le posE se j)).2
  have alpha_eq : ((((n : ℤ)-2 : ℤ) : ℝ)/(n : ℝ))=α := by dsimp [α,m]; push_cast; field_simp
  have beta_rate : (r : ℝ)/(n : ℝ) ≤ β := by
    dsimp only [β,m]
    have hr : (r : ℝ) ≤ (n : ℝ)-5 := by exact_mod_cast (show (r : ℤ) ≤ (n : ℤ)-5 by omega)
    apply (div_le_iff₀ mPos).mpr
    have eq : (1-5/(n : ℝ))*(n : ℝ)=(n : ℝ)-5 := by field_simp
    rwa [eq]
  have gamma_rate : (rate : ℝ)/(scale : ℝ) ≤ γ := by
    have qr : (0:ℝ) < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have cap : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (p : ℤ) ≤ q by omega)
    have dim : (n : ℝ)=(p : ℝ)+5+(r : ℝ) := by exact_mod_cast rq
    have next : (n : ℝ)=(q : ℝ)+1 := by exact_mod_cast nq
    dsimp only [rate,scale,γ,m]
    push_cast
    apply (div_le_iff₀ (mul_pos mPos qr)).mpr
    have e : (1-4/(n : ℝ))*((n : ℝ)*(q : ℝ))=((n : ℝ)-4)*(q : ℝ) := by field_simp
    rw [e]
    have u := congrArg (fun x : ℝ => x*(p : ℝ)) next
    have v := congrArg (fun x : ℝ => x*(q : ℝ)) dim
    nlinarith only [cap,u,v]
  have rates : (0 ≤ α ∧ α < 1) ∧ (0 ≤ β ∧ β < 1) ∧ (0 ≤ γ ∧ γ < 1) := by
    have calc_rate (x : ℝ) (h0 : 0 < x) (h7 : x ≤ 7) : 0 ≤ 1-x/m ∧ 1-x/m < 1 := by
      constructor
      · exact sub_nonneg.mpr (by simpa using (div_le_iff₀ mPos).mpr (by linarith))
      · have h := div_pos h0 mPos
        linarith
    exact ⟨calc_rate 2 (by norm_num) (by norm_num),calc_rate 5 (by norm_num) (by norm_num),
      calc_rate 4 (by norm_num) (by norm_num)⟩
  have expandF (i : ℕ) : (i.factorial : ℝ)*((F*E).coeff i : ℝ) ≤ ((F*E).coeff 0 : ℝ)*α^i := by
    have h := envelope_of_slope (n : ℤ) ((n : ℤ)-2) np (by omega) (F*E) fe i
    simpa only [alpha_eq,Int.cast_natCast] using h
  have expandE (i : ℕ) : (i.factorial : ℝ)*(E.coeff i : ℝ) ≤ (E.coeff 0 : ℝ)*β^i := by
    have h := envelope_of_slope (n : ℤ) (r : ℤ) np (by positivity) E sr i
    have e0 : 0 ≤ (E.coeff 0 : ℝ) := by exact_mod_cast posE 0
    have edge := pow_le_pow_left₀ (show 0 ≤ (r : ℝ)/(n : ℝ) by positivity) beta_rate i
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left edge e0)
  have expandA (i : ℕ) : (i.factorial : ℝ)*((A*E).coeff i : ℝ) ≤ ((A*E).coeff 0 : ℝ)*γ^i := by
    have h := envelope_of_slope scale rate scalePos ratePos (A*E) ae i
    have e0 : 0 ≤ ((A*E).coeff 0 : ℝ) := by exact_mod_cast coeffs_mul_nonneg posA posE 0
    have rr : (0:ℝ) ≤ (rate:ℝ)/(scale:ℝ) := by
      exact div_nonneg (by exact_mod_cast ratePos) (by exact_mod_cast scalePos.le)
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rr gamma_rate i) e0)
  have u := quadratic_correction_upper n α rates.1.1 rates.1.2 (F*E) (coeffs_mul_nonneg posF posE 0) expandF
  have v := linear_correction_upper n β rates.2.1.1 rates.2.1.2 E (posE 0) expandE
  have w := shifted_quadratic_correction_upper n γ rates.2.2.1 rates.2.2.2 (A*E)
    (coeffs_mul_nonneg posA posE 0) expandA
  rw [mul_coeff_zero,f0] at u
  rw [mul_coeff_zero,a0] at w
  have wCap : ((correction n (X^2*(A*E)) : ℤ) : ℝ) ≤ a*e*(m/4) := by
    change _ ≤ ((q^p*E.coeff 0 : ℤ) : ℝ)/(1-γ) at w
    have lower : 1-γ=4/m := by dsimp [γ]; ring
    rw [lower] at w
    push_cast at w
    have identity : a*e/(4/m)=a*e*(m/4) := by field_simp
    rw [← identity]
    simpa only [a,e,Int.cast_pow] using w
  have signW : 0 ≤ W := by
    have wb : 0 ≤ rootWeight q := by unfold rootWeight; nlinarith
    exact mul_nonneg (pow_nonneg (by omega) _) wb
  have wReal : (W : ℝ)=a*b := by simp [W,weight,a,b]
  have wRealPos : 0 ≤ (W : ℝ) := by exact_mod_cast signW
  have ePos : 0 ≤ e := by dsimp only [e]; exact_mod_cast posE 0
  have integerLoss := loss_bound n q qs p E posE
  have realLoss : -(correction n (F*E) : ℝ)-2*(W : ℝ)*(correction n (X*E) : ℝ)-
      4*(correction n (X^2*(A*E)) : ℝ) ≤ (correction n (raw q p 0*E) : ℝ) := by exact_mod_cast integerLoss
  have vPaid := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*(W : ℝ) by positivity)
  have combination := mul_le_mul_of_nonneg_left (series_combination m mPos) (mul_nonneg wRealPos ePos)
  have corrBound : -((W : ℝ)*e*(m-2-12/7)+a*e*m) ≤ (correction n (raw q p 0*E) : ℝ) := by
    push_cast at u
    change (correction n (F*E) : ℝ) ≤ (m*(W : ℝ)*e)*secondSeries α at u
    change 2*(W : ℝ)*(correction n (X*E) : ℝ) ≤ 2*(W : ℝ)*(e*firstSeries β) at vPaid
    nlinarith only [u,vPaid,wCap,combination,realLoss]
  have trapBound : -(e/3) ≤ (R : ℝ) := by
    have h := absolute_trapped q (by omega) rest
    change (q^2-1)*|R| ≤ (r : ℤ)*E.coeff 0 at h
    have scale : 3*(r : ℤ) ≤ q^2-1 := by
      have small : (r : ℤ) ≤ q := by omega
      nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-4 by omega)]
    have integer : 3*(-R) ≤ E.coeff 0 := by
      apply le_of_mul_le_mul_left _ (show 0 < q^2-1 by nlinarith)
      have g := mul_le_mul_of_nonneg_left (neg_abs_le R) (show 0 ≤ 3*(q^2-1) by nlinarith)
      have hh := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 3 by decide)
      have gg := mul_le_mul_of_nonneg_right scale (posE 0)
      nlinarith only [g,hh,gg]
    have cast : (3:ℝ)*(-(R:ℝ)) ≤ e := by dsimp only [e]; exact_mod_cast integer
    linarith only [cast]
  have bLarge : m ≤ (8/21)*b := by
    have diff : 21*(n : ℤ) ≤ 8*rootWeight q := by
      rw [nq]
      unfold rootWeight
      nlinarith [mul_nonneg (show 0 ≤ q-6 by omega) (show 0 ≤ 8*q+19 by omega)]
    have cast : 21*m ≤ 8*b := by dsimp only [m,b]; exact_mod_cast diff
    linarith only [cast]
  have hTrap : (close q 1 (TransferStates.star q p)).trapped+2*q^(p+1) ≥ 0 := by
    rw [hub_trapped,pow_succ]
    norm_num [epsilon]
    have l : 0 ≤ leafMass q p := by unfold leafMass; positivity
    nlinarith only [l,mul_nonneg (pow_nonneg (show 0 ≤ q by omega) p) (show 0 ≤ 2*q-3 by omega)]
  apply sub_nonneg.mp
  rw [score_difference n p 0 (by omega) rest]
  simp only [show epsilon 0=1 by decide,one_mul,Nat.cast_zero,zero_add,add_zero]
  change 0 ≤ (((q-2)*F.coeff 0+(close q 1 (TransferStates.star q p)).trapped)*E.coeff 0+
    F.coeff 0*R)+2*q^(p+1)*E.coeff 0+(n : ℤ)*correction n (raw q p 0*E)
  rw [f0]
  apply (Int.cast_nonneg_iff (R := ℝ)).mp
  push_cast
  have trapScaled := mul_le_mul_of_nonneg_left trapBound (mul_nonneg mPos.le wRealPos)
  have remaining := mul_nonneg (show 0 ≤ ((close q 1 (TransferStates.star q p)).trapped : ℝ)+2*(q:ℝ)^(p+1) by exact_mod_cast hTrap) ePos
  have fScaled := mul_le_mul_of_nonneg_left corrBound mPos.le
  have bScaled := mul_le_mul_of_nonneg_right bLarge (mul_nonneg mPos.le (mul_nonneg (show 0 ≤ a by dsimp [a]; positivity) ePos))
  have ncast : (q : ℝ)=m-1 := by simp [m,q]
  change 0 ≤ (((q : ℝ)-2)*(m*(W : ℝ))+((close q 1 (TransferStates.star q p)).trapped : ℝ))*e+
    (m*(W : ℝ))*(R:ℝ)+2*(q:ℝ)^(p+1)*e+m*(correction n (raw q p 0*E) : ℝ)
  rw [ncast,wReal] at ⊢
  rw [ncast] at remaining
  rw [wReal] at fScaled trapScaled
  nlinarith only [trapScaled,remaining,fScaled,bScaled]

end AbsorbPair

-- CoreCount
namespace CoreCount

open AttachmentCertificate CoreDecomp CoreForests
open OMA.S_oeis_a359628
open scoped Classical BigOperators

private theorem fibre_isEmpty {m : ℕ} {p : Equiv.Perm (Fin m)} (hp : ¬p.IsCycle) :
    IsEmpty {f : Core (Fin m) // cyclePart f.val = p} := by
  refine ⟨fun f => hp ?_⟩
  rw [← f.property]
  exact isCycle_cyclePart f.val.property.1 f.val.property.2

private theorem fibre_count_mul {m : ℕ} (hm : m ≠ 0) (p : Equiv.Perm (Fin m)) :
    Nat.card {f : Core (Fin m) // cyclePart f.val = p} * m =
      if p.IsCycle then p.support.card * m ^ (m - p.support.card) else 0 := by
  split_ifs with hp
  · let e : {f : Core (Fin m) // cyclePart f.val = p} ≃
      {f : Fin m → Fin m // ((∀ x, f x ≠ x) ∧ (weakGraph f).Connected) ∧ cyclePart f = p} :=
      { toFun := fun f => ⟨f.val.val, f.val.property, f.property⟩
        invFun := fun f => ⟨⟨f.val, f.property.1⟩, f.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e.trans (cycleFibreEquiv p hp))]
    simpa only [Fintype.card_fin] using attachment_card_mul p (by simpa using hm)
  · let _ := fibre_isEmpty hp
    simp

private theorem cycle_sum_split (m : ℕ) (p : Equiv.Perm (Fin m)) :
    (if p.IsCycle then p.support.card * m ^ (m - p.support.card) else 0) =
      ∑ k ∈ Finset.Icc 2 m, if p.cycleType = {k} then k * m ^ (m - k) else 0 := by
  by_cases hp : p.IsCycle
  · rw [if_pos hp, hp.cycleType]
    simp only [Multiset.singleton_inj]
    have hcard : p.support.card ≤ m := by simpa using Finset.card_le_univ p.support
    simp [hp.two_le_card_support, hcard]
  · rw [if_neg hp]
    have hnone (k : ℕ) : p.cycleType ≠ {k} := by
      intro he
      apply hp
      apply Equiv.Perm.card_cycleType_eq_one.mp
      simp [he]
    simp [hnone]

private theorem cycle_sum_at {m k : ℕ} (hk : k ∈ Finset.Icc 2 m) :
    (∑ p : Equiv.Perm (Fin m), if p.cycleType = {k} then k * m ^ (m - k) else 0) =
      m.descFactorial k * m ^ (m - k) := by
  have hk2 := (Finset.mem_Icc.mp hk).1
  have hkm := (Finset.mem_Icc.mp hk).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Equiv.Perm.card_of_cycleType_singleton hk2 (by simpa using hkm)]
  simp only [Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  calc
    (k - 1).factorial * m.choose k * (k * m ^ (m - k)) =
        (k * (k - 1).factorial) * m.choose k * m ^ (m - k) := by ring
    _ = _ := by rw [Nat.mul_factorial_pred (by omega)]

private theorem core_card_mul {m : ℕ} (hm : m ≠ 0) :
    Nat.card (Core (Fin m)) * m = ∑ k ∈ Finset.Icc 2 m, m.descFactorial k * m ^ (m - k) := by
  let project : Core (Fin m) → Equiv.Perm (Fin m) := fun f => cyclePart f.val
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv project).symm]
  have hsum : Nat.card (Σ p, {f // project f = p}) = ∑ p, Nat.card {f // project f = p} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hsum, Finset.sum_mul]
  change (∑ p : Equiv.Perm (Fin m), Nat.card {f : Core (Fin m) // cyclePart f.val = p} * m) = _
  simp only [fibre_count_mul hm, cycle_sum_split]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => cycle_sum_at hk

private theorem dvd_term {m k : ℕ} (hm : m ≠ 0) (hk : k ∈ Finset.Icc 2 m) :
    m ∣ m.descFactorial k * m ^ (m - k) := by
  have hkn : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkn
  rw [Nat.succ_descFactorial_succ, mul_assoc]
  exact dvd_mul_right _ _

theorem core_eq_A000435 {m : ℕ} (hm : 0 < m) :
    Nat.card (Core (Fin m)) = A000435 m := by
  have hh : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold A000435
  rw [hh, Finset.sum_insert (by simp), Nat.descFactorial_one, Nat.mul_div_cancel_left _ hm,
    Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [core_card_mul (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ hk => (Nat.div_mul_cancel (dvd_term (by omega) hk)).symm

theorem lower_bound {n : ℕ} (hn : 2 < n) :
    A000435 (n - 1) * (n - 2) ≤ T n (n - 2) := by
  have h := A359628Reduction.core_lower_bound (m := n - 1) (by omega)
  rw [core_eq_A000435 (by omega), show n - 1 + 1 = n by omega,
    show n - 1 - 1 = n - 2 by omega] at h
  exact h

end CoreCount

-- BoundSmall
namespace A359628ElementaryBound

open OMA.S_oeis_a359628
open scoped Classical

private def allowedRowsEquiv {n : ℕ} (out : Fin n → Finset (Fin n)) :
    {f : Fin n → Fin n // ∀ v, f v ∈ out v} ≃ (∀ v, {w : Fin n // w ∈ out v}) where
  toFun f v := ⟨f.val v, f.property v⟩
  invFun f := ⟨fun v => (f v).val, fun v => (f v).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem count_le_all_choices {n k : ℕ} (out : Fin n → Finset (Fin n))
    (h : ∀ v, (out v).card = k) : countConn out ≤ k^n := by
  let allChoices := Finset.univ.filter (fun f : Fin n → Fin n => ∀ v, f v ∈ out v)
  have hsub : (Finset.univ.filter (fun f : Fin n → Fin n =>
      (∀ v, f v ∈ out v) ∧ (funGraph f).Connected)) ⊆ allChoices := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
  have hcard : Nat.card {f : Fin n → Fin n // ∀ v, f v ∈ out v} = allChoices.card :=
    Nat.subtype_card _ (by simp [allChoices])
  calc
    countConn out ≤ allChoices.card := Finset.card_le_card hsub
    _ = Nat.card (∀ v, {w : Fin n // w ∈ out v}) := by
      rw [← hcard, Nat.card_congr (allowedRowsEquiv out)]
    _ = k ^ n := by
      rw [Nat.card_pi]
      change (∏ v, Nat.card (out v)) = k ^ n
      simp [h]

theorem T_le_choices (n k : ℕ) : T n k ≤ k ^ n := by
  unfold T
  apply Finset.sup_le
  intro out ho
  exact count_le_all_choices out (fun v => ((Finset.mem_filter.mp ho).2 v).2)

theorem main_three_four {n : ℕ} (hn : 2 < n) (hsmall : n ≤ 4) :
    T n (n - 2) = A000435 (n - 1) * (n - 2) := by
  apply le_antisymm _ (CoreCount.lower_bound hn)
  refine (T_le_choices n (n - 2)).trans ?_
  interval_cases n <;> decide

end A359628ElementaryBound

-- LeafFreeze
namespace LeafFreeze

open AttachmentCertificate DisjointRoots LeafTraces TraceForPartial
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

def Frozen (ordinary : α → α → Prop) (L : Finset α) :=
  { p : Finset α × (α → α) // ∀ v,
      if v ∈ p.1 then ordinary v (p.2 v) else v ∈ L ∧ p.2 v = v }

noncomputable instance (ordinary : α → α → Prop) (L : Finset α) : Fintype (Frozen ordinary L) := by
  unfold Frozen
  infer_instance

variable (ordinary : α → α → Prop) (L : Finset α) (a b : α)

def Allowed (x : {v // v ∈ L} → Bool) (f : α → α) : Prop :=
  ∀ v, ordinary v (f v) ∨ ∃ hv : v ∈ L, f v = (if x ⟨v,hv⟩ then a else b)

def embedFree (p : Frozen ordinary L) (v : Free p.val.1) : {v // v ∈ L} :=
  ⟨v, ((if_neg v.property : (if (v : α) ∈ p.val.1 then _ else _) = _).mp (p.property v)).1⟩

noncomputable def materialize (x : {v // v ∈ L} → Bool) (p : Frozen ordinary L) : α → α :=
  fill p.val.2 p.val.1 a b (x ∘ embedFree ordinary L p)

omit [Fintype α] in
theorem materialize_allowed (x : {v // v ∈ L} → Bool) (p : Frozen ordinary L) :
    Allowed ordinary L a b x (materialize ordinary L a b x p) := by
  intro v
  by_cases hm : v ∈ p.val.1
  · rw [materialize, fixed _ _ _ _ _ _ hm]
    exact Or.inl (by simpa only [if_pos hm] using p.property v)
  · let u : Free p.val.1 := ⟨v,hm⟩
    exact Or.inr ⟨(embedFree ordinary L p u).property, free _ _ _ _ _ u⟩

noncomputable def freeze (x : {v // v ∈ L} → Bool) (f : α → α)
    (allowed : Allowed ordinary L a b x f) : Frozen ordinary L := by
  let mask := Finset.univ.filter (fun v => ordinary v (f v))
  refine ⟨⟨mask, fun v => if v ∈ mask then f v else v⟩, ?_⟩
  intro v
  by_cases hm : v ∈ mask
  · simpa only [hm, ↓reduceIte] using (Finset.mem_filter.mp hm).2
  · simp only [hm, ↓reduceIte, and_true]
    have notOrdinary : ¬ ordinary v (f v) := fun ho => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)
    exact ((allowed v).resolve_left notOrdinary).choose

theorem materialize_freeze (x : {v // v ∈ L} → Bool) (f : α → α)
    (allowed : Allowed ordinary L a b x f) :
    materialize ordinary L a b x (freeze ordinary L a b x f allowed) = f := by
  funext v
  let p := freeze ordinary L a b x f allowed
  have mask : v ∈ p.val.1 ↔ ordinary v (f v) := by simp [p, freeze]
  by_cases ho : ordinary v (f v)
  · have hm := mask.mpr ho
    change materialize ordinary L a b x p v = _
    rw [materialize, fixed _ _ _ _ _ _ hm]
    exact if_pos hm
  · have hm := mask.not.mpr ho
    obtain ⟨hv, htarget⟩ := (allowed v).resolve_left ho
    change materialize ordinary L a b x p v = _
    rw [materialize, free _ _ _ _ _ ⟨v,hm⟩]
    exact htarget.symm

theorem freeze_materialize (disjoint : ∀ v ∈ L, ¬ ordinary v a ∧ ¬ ordinary v b)
    (x : {v // v ∈ L} → Bool) (p : Frozen ordinary L) :
    freeze ordinary L a b x (materialize ordinary L a b x p)
      (materialize_allowed ordinary L a b x p) = p := by
  let f := materialize ordinary L a b x p
  let q := freeze ordinary L a b x f (materialize_allowed ordinary L a b x p)
  have mask : q.val.1 = p.val.1 := by
    ext v
    change v ∈ Finset.univ.filter (fun v => ordinary v (f v)) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : v ∈ p.val.1
    · simp only [hm, iff_true]
      change ordinary v (materialize ordinary L a b x p v)
      rw [materialize, fixed _ _ _ _ _ _ hm]
      simpa only [if_pos hm] using p.property v
    · simp only [hm, iff_false]
      let u : Free p.val.1 := ⟨v,hm⟩
      have notAllowed := disjoint v (embedFree ordinary L p u).property
      change ¬ ordinary v (materialize ordinary L a b x p v)
      rw [materialize, free _ _ _ _ _ u]
      split_ifs <;> tauto
  apply Subtype.ext
  refine Prod.ext mask ?_
  funext v
  change (if v ∈ q.val.1 then f v else v) = p.val.2 v
  rw [mask]
  by_cases hm : v ∈ p.val.1
  · rw [if_pos hm]
    exact fixed _ _ _ _ _ _ hm
  · rw [if_neg hm]
    have row : v ∈ L ∧ p.val.2 v = v := by simpa only [if_neg hm] using p.property v
    exact row.2.symm

noncomputable def splitEquiv (disjoint : ∀ v ∈ L, ¬ ordinary v a ∧ ¬ ordinary v b)
    (x : {v // v ∈ L} → Bool) : Frozen ordinary L ≃ {f // Allowed ordinary L a b x f} where
  toFun p := ⟨materialize ordinary L a b x p, materialize_allowed ordinary L a b x p⟩
  invFun f := freeze ordinary L a b x f.val f.property
  left_inv := freeze_materialize ordinary L a b disjoint x
  right_inv f := Subtype.ext (materialize_freeze ordinary L a b x f.val f.property)

noncomputable def trace (p : Frozen ordinary L) : Trace {v // v ∈ L} :=
  TraceSymmetry.rename (embedFree ordinary L p) (classify p.val.2 p.val.1 a b)

theorem outcome_trace (x : {v // v ∈ L} → Bool) (p : Frozen ordinary L) :
    outcome x (trace ordinary L a b p) =
      if (weakGraph (materialize ordinary L a b x p)).Connected then 1 else 0 := by
  rw [trace, TraceSymmetry.outcome_rename]
  exact classify_correct _ _ _ _ _

theorem total_eq_card (disjoint : ∀ v ∈ L, ¬ ordinary v a ∧ ¬ ordinary v b)
    (x : {v // v ∈ L} → Bool) :
    total (trace ordinary L a b) x =
      (Fintype.card {f : {f // Allowed ordinary L a b x f} // (weakGraph f.val).Connected} : ℤ) := by
  classical
  let good (f : {f // Allowed ordinary L a b x f}) := (weakGraph f.val).Connected
  calc
    total (trace ordinary L a b) x =
        ∑ p : Frozen ordinary L, if (weakGraph (materialize ordinary L a b x p)).Connected then 1 else 0 := by
      simp only [total, outcome_trace]
    _ = ∑ f, if good f then 1 else 0 := by
      exact Fintype.sum_equiv (splitEquiv ordinary L a b disjoint x) _ _ fun _ => rfl
    _ = (Fintype.card {f // good f} : ℤ) := by rw [Finset.sum_boole, Fintype.card_subtype good]

end LeafFreeze

-- FrozenSymmetry
namespace FrozenSymmetry

open DisjointRoots LeafFreeze LeafTraces PartialRelabel
open scoped Classical

variable {α : Type*} (ordinary : α → α → Prop) (L : Finset α)
variable (e : Equiv.Perm α)
variable (stable : ∀ v, e v ∈ L ↔ v ∈ L)
variable (invariant : ∀ v w, ordinary (e v) (e w) ↔ ordinary v w)

def vertices : Equiv.Perm (↥L) := e.subtypeEquiv (fun v => (stable v).symm)

def relabel (p : Frozen ordinary L) : Frozen ordinary L := by
  refine ⟨⟨p.val.1.map e.toEmbedding, conjugate e p.val.2⟩, ?_⟩
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  simpa only [Finset.mem_map_equiv, conjugate, Equiv.symm_apply_apply, invariant,
    stable, e.injective.eq_iff] using p.property w

theorem relabel_symm (p : Frozen ordinary L)
    (backStable : ∀ v, e.symm v ∈ L ↔ v ∈ L)
    (backInvariant : ∀ v w, ordinary (e.symm v) (e.symm w) ↔ ordinary v w) :
    relabel ordinary L e.symm backStable backInvariant (relabel ordinary L e stable invariant p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change (p.val.1.map e.toEmbedding).map e.symm.toEmbedding = p.val.1
    ext v
    simp [Finset.mem_map_equiv]
  · funext v
    change conjugate e.symm (conjugate e p.val.2) v = p.val.2 v
    simp [conjugate]

def frozenPerm : Equiv.Perm (Frozen ordinary L) := by
  have backStable (v) : e.symm v ∈ L ↔ v ∈ L := by
    simpa only [Equiv.apply_symm_apply] using (stable (e.symm v)).symm
  have backInvariant (v w) : ordinary (e.symm v) (e.symm w) ↔ ordinary v w := by
    simpa only [Equiv.apply_symm_apply] using (invariant (e.symm v) (e.symm w)).symm
  exact ⟨relabel ordinary L e stable invariant, relabel ordinary L e.symm backStable backInvariant,
    fun p => relabel_symm ordinary L e stable invariant p backStable backInvariant,
    fun p => relabel_symm ordinary L e.symm backStable backInvariant p stable invariant⟩

theorem trace_relabel_targets (a b : α) (p : Frozen ordinary L) :
    trace ordinary L (e a) (e b) (frozenPerm ordinary L e stable invariant p) =
      TraceSymmetry.rename (vertices L e stable) (trace ordinary L a b p) := by
  let q := frozenPerm ordinary L e stable invariant p
  have mask (v : α) : e v ∈ q.val.1 ↔ v ∈ p.val.1 := by
    change e v ∈ p.val.1.map e.toEmbedding ↔ _
    simp
  have moved := classify_conj e p.val.1 q.val.1 mask p.val.2 a b
  change TraceSymmetry.rename (embedFree ordinary L q)
      (TraceForPartial.classify (conjugate e p.val.2) q.val.1 (e a) (e b)) = _
  rw [moved, trace, TraceSymmetry.rename_comp, TraceSymmetry.rename_comp]
  rfl

theorem trace_covariant (a b : α) (ha : e a = a) (hb : e b = b) (p : Frozen ordinary L) :
    trace ordinary L a b (frozenPerm ordinary L e stable invariant p) =
      TraceSymmetry.rename (vertices L e stable) (trace ordinary L a b p) := by
  simpa only [ha, hb] using trace_relabel_targets ordinary L e stable invariant a b p

theorem trace_flip_targets (a b : α) (p : Frozen ordinary L) :
    trace ordinary L b a p = flipTargets (trace ordinary L a b p) := by
  simp only [trace, TraceForPartial.classify_swap_targets _ _ a b, TraceSymmetry.rename_flip]

theorem swap_preserves (i j : ↥L) (v : α) :
    Equiv.swap (i : α) (j : α) v ∈ L ↔ v ∈ L := by
  by_cases hi : v = (i : α)
  · subst v
    simp [i.property, j.property]
  · by_cases hj : v = (j : α)
    · subst v
      simp [i.property, j.property]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem swap_restrict [DecidableEq ↥L] (i j : ↥L) :
    vertices L (Equiv.swap (i : α) (j : α)) (swap_preserves L i j) = Equiv.swap i j := by
  ext v
  change Equiv.swap (i : α) (j : α) (v : α) = ↑(Equiv.swap i j v)
  by_cases hi : v = i
  · subst v
    simp
  · by_cases hj : v = j
    · subst v
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj,
        Equiv.swap_apply_of_ne_of_ne (fun eq => hi (Subtype.ext eq)) (fun eq => hj (Subtype.ext eq))]

variable [Fintype α]

theorem endpoint_target_swap (e : Equiv.Perm α)
    (stable : ∀ v, e v ∈ L ↔ v ∈ L)
    (invariant : ∀ v w, ordinary (e v) (e w) ↔ ordinary v w) (a b : α)
    (disjoint : ∀ v ∈ L, ¬ ordinary v a ∧ ¬ ordinary v b)
    (ha : e a = b) (hb : e b = a) (fixed : ∀ v ∈ L, e v = v)
    (x : ↥L → Bool) (choice : Bool) :
    (Nat.card {f : {f // Allowed ordinary L a b x f} //
      (AttachmentCertificate.weakGraph f.val).Connected}) ≤
      Nat.card {f : {f // Allowed ordinary L a b (fun _ => choice) f} //
        (AttachmentCertificate.weakGraph f.val).Connected} := by
  letI : DecidableEq ↥L := fun u v => Classical.propDecidable (u = v)
  have same : (⇑(vertices L e stable) : ↥L → ↥L) = id := by
    funext v
    exact Subtype.ext (fixed v v.property)
  have covariant (p : Frozen ordinary L) :
      trace ordinary L a b (frozenPerm ordinary L e stable invariant p) =
        flipTargets (trace ordinary L a b p) := by
    simpa only [hb, ha, same, TraceSymmetry.rename_id, trace_flip_targets ordinary L a b p]
      using trace_relabel_targets ordinary L e stable invariant b a p
  have uniform := LeafTraces.total_le_of_target_swap (trace ordinary L a b)
    (frozenPerm ordinary L e stable invariant) covariant x choice
  simp only [total_eq_card ordinary L a b disjoint] at uniform
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast uniform

theorem endpoint (a b : α) (ha : a ∉ L) (hb : b ∉ L)
    (disjoint : ∀ v ∈ L, ¬ ordinary v a ∧ ¬ ordinary v b)
    (exchange : ∀ i j : ↥L, ∀ v w,
      ordinary (Equiv.swap (i : α) (j : α) v) (Equiv.swap (i : α) (j : α) w) ↔ ordinary v w)
    (x : ↥L → Bool) :
    (Nat.card {f : {f // Allowed ordinary L a b x f} //
      (AttachmentCertificate.weakGraph f.val).Connected}) ≤
      max (Nat.card {f : {f // Allowed ordinary L a b (fun _ => true) f} //
        (AttachmentCertificate.weakGraph f.val).Connected})
        (Nat.card {f : {f // Allowed ordinary L a b (fun _ => false) f} //
        (AttachmentCertificate.weakGraph f.val).Connected}) := by
  letI : DecidableEq ↥L := fun u v => Classical.propDecidable (u = v)
  have uniform := TraceSymmetry.endpoint_of_swaps (trace ordinary L a b) (fun i j => by
    let p := Equiv.swap (i : α) (j : α)
    have stable := swap_preserves L i j
    have fixed (v : α) (hv : v ∉ L) : p v = v :=
      Equiv.swap_apply_of_ne_of_ne (fun eq => hv (eq.symm ▸ i.property))
        (fun eq => hv (eq.symm ▸ j.property))
    refine ⟨frozenPerm ordinary L p stable (exchange i j), fun r => ?_⟩
    have moved := trace_covariant ordinary L p stable (exchange i j) a b (fixed a ha) (fixed b hb) r
    rw [swap_restrict L i j] at moved
    exact moved) x
  simp only [total_eq_card ordinary L a b disjoint] at uniform
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast uniform

end FrozenSymmetry

-- LeafConcentrate
namespace LeafConcentrate

open A359628Reduction AttachmentCertificate LeafFreeze OMA.S_oeis_a359628
open scoped Classical

variable {α : Type*} (h : α → α) (L : Finset α) (a b : α)

def ordinary (v w : α) : Prop :=
  w ≠ v ∧ if v ∈ L then w ≠ a ∧ w ≠ b else w ≠ h v

noncomputable def retarget (x : ↥L → Bool) (v : α) : α :=
  if hv : v ∈ L then (if x ⟨v,hv⟩ then b else a) else h v

private theorem outside_fixed (L : Finset α) (i j : ↥L) {v : α} (hv : v ∉ L) :
    Equiv.swap (i : α) (j : α) v = v :=
  Equiv.swap_apply_of_ne_of_ne (fun eq => hv (eq.symm ▸ i.property))
    (fun eq => hv (eq.symm ▸ j.property))

private theorem ordinary_swap (ha : a ∉ L) (hb : b ∉ L) (zero : ∀ v, h v ∉ L)
    (i j : ↥L) (v w : α) :
    ordinary h L a b (Equiv.swap (i : α) (j : α) v) (Equiv.swap (i : α) (j : α) w) ↔
      ordinary h L a b v w := by
  let e := Equiv.swap (i : α) (j : α)
  have fix (u : α) (hu : u ∉ L) : e u = u := outside_fixed L i j hu
  have neq (u : α) (hu : u ∉ L) : e w ≠ u ↔ w ≠ u := by
    simpa only [fix u hu] using (not_congr (e.injective.eq_iff : e w = e u ↔ w = u))
  change ordinary h L a b (e v) (e w) ↔ _
  have stable : e v ∈ L ↔ v ∈ L := FrozenSymmetry.swap_preserves L i j v
  by_cases hv : v ∈ L
  · simp only [ordinary, if_pos hv, if_pos (stable.mpr hv), e.injective.ne_iff, neq a ha, neq b hb]
  · simp only [ordinary, if_neg hv, if_neg (stable.not.mpr hv), e.injective.ne_iff]
    rw [fix v hv, neq (h v) (zero v)]

private theorem allowed_iff (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b)
    (x : ↥L → Bool) (f : α → α) : Allowed (ordinary h L a b) L a b x f ↔
    ∀ v, f v ≠ v ∧ f v ≠ retarget h L a b x v := by
  unfold Allowed
  apply forall_congr'
  intro v
  by_cases hv : v ∈ L
  · have av : a ≠ v := fun eq => ha (eq.symm ▸ hv)
    have bv : b ≠ v := fun eq => hb (eq.symm ▸ hv)
    let u : ↥L := ⟨v,hv⟩
    have choose : (∃ hm : v ∈ L, f v = (if x ⟨v,hm⟩ then a else b)) ↔
        f v = (if x u then a else b) := ⟨fun h => h.choose_spec, fun h => ⟨hv,h⟩⟩
    rw [choose, ordinary, if_pos hv, retarget, dif_pos hv]
    change ((f v ≠ v ∧ f v ≠ a ∧ f v ≠ b) ∨ f v = (if x u then a else b)) ↔
      f v ≠ v ∧ f v ≠ (if x u then b else a)
    cases x u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  · simp [ordinary, retarget, hv]

private theorem count_allowed {n : ℕ} (h : Fin n → Fin n) (L : Finset (Fin n))
    (a b : Fin n) (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b) (x : ↥L → Bool) :
    Nat.card {f : {f // Allowed (ordinary h L a b) L a b x f} // (weakGraph f.val).Connected} =
      countConn (fromForbidden (retarget h L a b x)) := by
  rw [Nat.card_eq_fintype_card, countConn, ← Fintype.card_subtype]
  let P (f : Fin n → Fin n) := Allowed (ordinary h L a b) L a b x f
  let Q (f : Fin n → Fin n) := (weakGraph f).Connected
  calc
    Fintype.card {f : {f // P f} // Q f.val} = Fintype.card {f // P f ∧ Q f} :=
      Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
    _ = _ := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight _)
      intro f
      change (Allowed (ordinary h L a b) L a b x f ∧ (weakGraph f).Connected) ↔ _
      rw [allowed_iff h L a b ha hb hab]
      have allowed : (∀ v, f v ∈ fromForbidden (retarget h L a b x) v) ↔
          ∀ v, f v ≠ v ∧ f v ≠ retarget h L a b x v := by
        simp [fromForbidden, and_comm]
      rw [allowed] <;> rfl

theorem endpoint {n : ℕ} (h : Fin n → Fin n) (L : Finset (Fin n)) (a b : Fin n)
    (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b) (zero : ∀ v, h v ∉ L) (x : ↥L → Bool) :
    countConn (fromForbidden (retarget h L a b x)) ≤
      max (countConn (fromForbidden (retarget h L a b (fun _ => true))))
        (countConn (fromForbidden (retarget h L a b (fun _ => false)))) := by
  have disjoint (v) (hv : v ∈ L) : ¬ ordinary h L a b v a ∧ ¬ ordinary h L a b v b := by
    simp [ordinary, hv]
  simp only [← count_allowed h L a b ha hb hab]
  exact FrozenSymmetry.endpoint (ordinary h L a b) L a b ha hb disjoint
    (ordinary_swap h L a b ha hb zero) x

theorem merge_equal_successors {n : ℕ} (h : Fin n → Fin n)
    (loopless : ∀ v, h v ≠ v) {a b : Fin n} (different : a ≠ b) (same : h a = h b) :
    countConn (fromForbidden h) ≤
      countConn (fromForbidden (fun v => if h v = b then a else h v)) := by
  let L := Finset.univ.filter fun v => h v = a ∨ h v = b
  have member (v) : v ∈ L ↔ h v = a ∨ h v = b := by simp [L]
  have ha : a ∉ L := by
    rw [member]
    exact fun eq => eq.elim (loopless a) (fun hv => loopless b (same.symm.trans hv))
  have hb : b ∉ L := by
    rw [member]
    exact fun eq => eq.elim (fun hv => loopless a (same.trans hv)) (loopless b)
  let e := Equiv.swap a b
  have ea : e a = b := Equiv.swap_apply_left a b
  have eb : e b = a := Equiv.swap_apply_right a b
  have fixed (v) (hv : v ∈ L) : e v = v :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => ha (eq ▸ hv)) (fun eq => hb (eq ▸ hv))
  have stable (v) : e v ∈ L ↔ v ∈ L := by
    by_cases av : v = a
    · subst v
      simp [ea, ha, hb]
    by_cases bv : v = b
    · subst v
      simp [eb, ha, hb]
    rw [show e v = v from Equiv.swap_apply_of_ne_of_ne av bv]
  have commutes (v) (hv : v ∉ L) : h (e v) = e (h v) := by
    have absentA : h v ≠ a := fun eq => hv ((member v).mpr (Or.inl eq))
    have absentB : h v ≠ b := fun eq => hv ((member v).mpr (Or.inr eq))
    rw [show e (h v) = h v from Equiv.swap_apply_of_ne_of_ne absentA absentB]
    by_cases av : v = a
    · subst v
      simpa only [ea] using same.symm
    by_cases bv : v = b
    · subst v
      simpa only [eb] using same
    rw [show e v = v from Equiv.swap_apply_of_ne_of_ne av bv]
  have invariant (v w) : ordinary h L a b (e v) (e w) ↔ ordinary h L a b v w := by
    by_cases hv : v ∈ L
    · have notA : e w ≠ a ↔ w ≠ b := by
        simpa only [eb] using (e.injective.ne_iff : e w ≠ e b ↔ w ≠ b)
      have notB : e w ≠ b ↔ w ≠ a := by
        simpa only [ea] using (e.injective.ne_iff : e w ≠ e a ↔ w ≠ a)
      simp only [ordinary, if_pos hv, if_pos ((stable v).mpr hv), e.injective.ne_iff, notA, notB]
      rw [show (w ≠ b ∧ w ≠ a) ↔ (w ≠ a ∧ w ≠ b) from and_comm]
    · simp only [ordinary, if_neg hv, if_neg ((stable v).not.mpr hv), commutes v hv,
        e.injective.ne_iff]
  have disjoint (v) (hv : v ∈ L) : ¬ ordinary h L a b v a ∧ ¬ ordinary h L a b v b := by
    simp [ordinary, hv]
  let x (v : ↥L) := decide (h v = b)
  have original : retarget h L a b x = h := by
    funext v
    by_cases hv : v ∈ L
    · obtain hvA | hvB := (member v).mp hv
      · simp [retarget, hv, x, hvA, different]
      · simp [retarget, hv, x, hvB]
    · simp [retarget, hv]
  have merged : retarget h L a b (fun _ => false) = fun v => if h v = b then a else h v := by
    funext v
    by_cases hv : v ∈ L
    · obtain hvA | hvB := (member v).mp hv
      · simp [retarget, hv, hvA, different]
      · simp [retarget, hv, hvB]
    · have absent : h v ≠ b := fun eq => hv ((member v).mpr (Or.inr eq))
      simp [retarget, hv, absent]
  simpa only [count_allowed h L a b ha hb different, original, merged] using
    FrozenSymmetry.endpoint_target_swap (ordinary h L a b) L e stable invariant a b disjoint
      ea eb fixed x false

end LeafConcentrate

-- LeafExtremum
namespace LeafExtremum

open A359628Reduction LeafConcentrate OMA.S_oeis_a359628 OrderDual
open scoped Classical

private theorem choose_priorities {α : Type*} (S : Finset α) (hs : S.Nonempty)
    (count leaves targets : α → ℕ) :
    ∃ x ∈ S, (∀ y ∈ S, count y ≤ count x) ∧
      (∀ y ∈ S, count y = count x → leaves y ≤ leaves x) ∧
      (∀ y ∈ S, count y = count x → leaves y = leaves x → targets x ≤ targets y) := by
  let first := S.sup count
  let S₁ := S.filter (fun x => count x = first)
  have h₁ : S₁.Nonempty := by
    obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_sup S hs count
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,heq.symm⟩⟩
  let second := S₁.sup leaves
  let S₂ := S₁.filter (fun x => leaves x = second)
  have h₂ : S₂.Nonempty := by
    obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_sup S₁ h₁ leaves
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,heq.symm⟩⟩
  obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_sup' (α := ℕᵒᵈ) h₂ (fun x => toDual (targets x))
  obtain ⟨hx₁,hsecond⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxS,hfirst⟩ := Finset.mem_filter.mp hx₁
  refine ⟨x,hxS,?_,?_,?_⟩
  · intro y hy
    rw [hfirst]
    exact Finset.le_sup hy
  · intro y hy hc
    rw [hsecond]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨hy,hc.trans hfirst⟩)
  · intro y hy hc hz
    have hy₂ : y ∈ S₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hy,hc.trans hfirst⟩,hz.trans hsecond⟩
    have best : toDual (targets y) ≤ S₂.sup' h₂ (fun z => toDual (targets z)) :=
      Finset.le_sup' _ hy₂
    rw [heq] at best
    exact best

variable {n : ℕ}

noncomputable def zeros (h : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ w, h w ≠ v)

noncomputable def targets (h : Fin n → Fin n) : Finset (Fin n) := (zeros h).image h

private theorem mem_zeros {h : Fin n → Fin n} {v : Fin n} :
    v ∈ zeros h ↔ ∀ w, h w ≠ v := by simp [zeros]

private theorem target_not_zero {h : Fin n → Fin n} {v : Fin n} : h v ∉ zeros h :=
  fun hz => mem_zeros.mp hz v rfl

private theorem retarget_valid {h : Fin n → Fin n} (valid : ∀ v, h v ≠ v)
    {L : Finset (Fin n)} {a b : Fin n} (ha : a ∉ L) (hb : b ∉ L) (x : ↥L → Bool) :
    ∀ v, retarget h L a b x v ≠ v := by
  intro v
  by_cases hv : v ∈ L
  · rw [retarget, dif_pos hv]
    split_ifs
    · exact fun eq => hb (eq.symm ▸ hv)
    · exact fun eq => ha (eq.symm ▸ hv)
  · simpa [retarget, hv] using valid v

private theorem retarget_zeros {h : Fin n → Fin n} (L : Finset (Fin n)) {a b : Fin n}
    (ha : a ∉ zeros h) (hb : b ∉ zeros h) (x : ↥L → Bool) :
    zeros h ⊆ zeros (retarget h L a b x) := by
  intro v raw
  apply mem_zeros.mpr
  intro w
  by_cases hw : w ∈ L
  · rw [retarget, dif_pos hw]
    split_ifs
    · exact fun eq => hb (eq.symm ▸ raw)
    · exact fun eq => ha (eq.symm ▸ raw)
  · simpa [retarget, hw] using mem_zeros.mp raw w

private noncomputable def leafSet (h : Fin n → Fin n) (a b : Fin n) : Finset (Fin n) :=
  (zeros h).filter (fun v => h v = a ∨ h v = b)

private theorem strict_targets {h : Fin n → Fin n} {a b : Fin n}
    (ha : a ∈ targets h) (hb : b ∈ targets h) (hab : a ≠ b) (d : Bool)
    (sameZeros : zeros (retarget h (leafSet h a b) a b (fun _ => d)) = zeros h) :
    (targets (retarget h (leafSet h a b) a b (fun _ => d))).card < (targets h).card := by
  let L := leafSet h a b
  let f := retarget h L a b (fun _ => d)
  let omitTarget := if d then a else b
  have subset : targets f ⊆ (targets h).erase omitTarget := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    rw [sameZeros] at hw
    by_cases hL : w ∈ L
    · change (retarget h L a b (fun _ => d) w) ∈ _
      rw [retarget, dif_pos hL]
      cases d
      · exact Finset.mem_erase.mpr ⟨hab,ha⟩
      · exact Finset.mem_erase.mpr ⟨hab.symm,hb⟩
    · change (retarget h L a b (fun _ => d) w) ∈ _
      rw [retarget, dif_neg hL]
      have neither : ¬(h w = a ∨ h w = b) := fun eq => hL (Finset.mem_filter.mpr ⟨hw,eq⟩)
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
      cases d
      · exact fun eq => neither (Or.inr eq)
      · exact fun eq => neither (Or.inl eq)
  have present : omitTarget ∈ targets h := by cases d <;> assumption
  exact (Finset.card_le_card subset).trans_lt (Finset.card_erase_lt_of_mem present)

theorem concentrated_maximum_with_core (hn : 2 < n) :
    ∃ h : Fin n → Fin n, (∀ v, h v ≠ v) ∧
      countConn (fromForbidden h) = T n (n-2) ∧ (targets h).card ≤ 1 ∧
        Function.Injective (fun v : {v // v ∉ zeros h} => h v.val) := by
  let S := (Finset.univ : Finset (Fin n → Fin n)).filter (fun h => ∀ v, h v ≠ v)
  let score (h : Fin n → Fin n) := countConn (fromForbidden h)
  have nonempty : S.Nonempty := by
    let z : Fin n := ⟨0,by omega⟩
    let o : Fin n := ⟨1,by omega⟩
    have diff : o ≠ z := by
      intro eq
      simpa [o,z] using congrArg Fin.val eq
    refine ⟨fun v => if v = z then o else z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro v
    change (if v = z then o else z) ≠ v
    split_ifs with eq
    · simpa [eq] using diff
    · exact Ne.symm eq
  obtain ⟨h,hh,score_h,zeros_h,targets_h⟩ :=
    choose_priorities S nonempty score (fun h => (zeros h).card) (fun h => (targets h).card)
  have valid : ∀ v, h v ≠ v := (Finset.mem_filter.mp hh).2
  refine ⟨h,valid,?_,?_,?_⟩
  · rw [T_eq_sup_forbidden hn]
    change score h = S.sup score
    exact le_antisymm (Finset.le_sup hh) (Finset.sup_le score_h)
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have haZero : a ∉ zeros h := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
      exact target_not_zero
    have hbZero : b ∉ zeros h := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
      exact target_not_zero
    let L := leafSet h a b
    have subset : L ⊆ zeros h := Finset.filter_subset _ _
    have haL : a ∉ L := fun h => haZero (subset h)
    have hbL : b ∉ L := fun h => hbZero (subset h)
    let x (v : ↥L) := decide (h v = b)
    have recover : retarget h L a b x = h := by
      funext v
      by_cases hv : v ∈ L
      · obtain eq | eq := (Finset.mem_filter.mp hv).2
        · simp [retarget, hv, x, eq, hab]
        · simp [retarget, hv, x, eq]
      · simp [retarget, hv]
    have improvement := LeafConcentrate.endpoint h L a b haL hbL hab
      (fun v hv => target_not_zero (subset hv)) x
    rw [recover] at improvement
    obtain ⟨d,hle⟩ : ∃ d : Bool, score h ≤ score (retarget h L a b (fun _ => d)) := by
      rcases le_max_iff.mp improvement with leTrue | leFalse
      · exact ⟨true,leTrue⟩
      · exact ⟨false,leFalse⟩
    let f := retarget h L a b (fun _ => d)
    have fmem : f ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,retarget_valid valid haL hbL (fun _ => d)⟩
    have sameScore : score f = score h := le_antisymm (score_h f fmem) hle
    have allZeros : zeros h ⊆ zeros f := retarget_zeros L haZero hbZero (fun _ => d)
    have noNewZeros := zeros_h f fmem sameScore
    have sameCard : (zeros f).card = (zeros h).card :=
      le_antisymm noNewZeros (Finset.card_le_card allZeros)
    have sameZeros : zeros f = zeros h := (Finset.eq_of_subset_of_card_le allZeros noNewZeros).symm
    exact (not_lt_of_ge (targets_h f fmem sameScore sameCard)) (strict_targets ha hb hab d sameZeros)
  · intro a b same
    by_contra different
    have hab : a.val ≠ b.val := fun eq => different (Subtype.ext eq)
    let g (v : Fin n) := if h v = b.val then a.val else h v
    have valid_g (v : Fin n) : g v ≠ v := by
      intro eq
      by_cases hv : h v = b.val
      · have eqA : a.val = v := by simpa only [g, if_pos hv] using eq
        have hbA : h a.val = b.val := eqA ▸ hv
        exact valid b.val (same.symm.trans hbA)
      · exact valid v (by simpa only [g, if_neg hv] using eq)
    have gm : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid_g⟩
    have scoreEq : score g = score h :=
      le_antisymm (score_h g gm) (LeafConcentrate.merge_equal_successors h valid hab same)
    have grows : insert b.val (zeros h) ⊆ zeros g := by
      intro v hv
      apply mem_zeros.mpr
      intro u
      rcases Finset.mem_insert.mp hv with rfl | hz
      · by_cases hu : h u = b.val
        · simpa only [g, if_pos hu] using hab
        · simpa only [g, if_neg hu] using hu
      · by_cases hu : h u = b.val
        · simpa only [g, if_pos hu] using fun eq : a.val = v => a.property (eq.symm ▸ hz)
        · simpa only [g, if_neg hu] using mem_zeros.mp hz u
    have impossible := (Finset.card_le_card grows).trans (zeros_h g gm scoreEq)
    rw [Finset.card_insert_of_notMem b.property] at impossible
    omega

theorem concentrated_maximum (hn : 2 < n) :
    ∃ h : Fin n → Fin n, (∀ v, h v ≠ v) ∧
      countConn (fromForbidden h) = T n (n-2) ∧ (targets h).card ≤ 1 := by
  obtain ⟨h, valid, score, concentrated, _⟩ := concentrated_maximum_with_core hn
  exact ⟨h, valid, score, concentrated⟩

end LeafExtremum

-- ConcentratedCore
namespace ConcentratedCore

open A359628Reduction LeafExtremum Function OMA.S_oeis_a359628
open scoped Classical

variable {n : ℕ} (h : Fin n → Fin n)

abbrev Core := {v : Fin n // v ∉ zeros h}

noncomputable def next (v : Core h) : Core h :=
  ⟨h v.val, fun hm => (Finset.mem_filter.mp hm).2 v.val rfl⟩

theorem core_preimage (v : Core h) : ∃ w, h w = v.val := by
  by_contra! absent
  exact v.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, absent⟩)

theorem center (concentrated : (targets h).card ≤ 1) (nonempty : (zeros h).Nonempty) :
    ∃ v : Core h, ∀ w ∈ zeros h, h w = v.val := by
  obtain ⟨w,hw⟩ := nonempty
  refine ⟨⟨h w, fun hm => (Finset.mem_filter.mp hm).2 w rfl⟩, fun u hu => ?_⟩
  apply Finset.card_le_one.mp concentrated _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  exact Finset.mem_image.mpr ⟨w,hw,rfl⟩

theorem surj_away (v : Core h) (hub : ∀ w ∈ zeros h, h w = v.val) (u : Core h) (ne : u ≠ v) :
    ∃ w : Core h, next h w = u := by
  obtain ⟨w,hw⟩ := core_preimage h u
  have core : w ∉ zeros h := fun hz => ne (Subtype.ext (hw.symm.trans (hub w hz)))
  exact ⟨⟨w,core⟩,Subtype.ext hw⟩

theorem core_permutation_at_maximum (hn : 2 < n) :
    ∃ f : Fin n → Fin n, (∀ w, f w ≠ w) ∧ countConn (fromForbidden f) = T n (n-2) ∧
      (targets f).card ≤ 1 ∧ Bijective (next f) := by
  obtain ⟨f, valid, score, concentrated, injective⟩ := concentrated_maximum_with_core hn
  have inj : Injective (next f) := fun _ _ eq => injective (congrArg Subtype.val eq)
  exact ⟨f, valid, score, concentrated, inj, Finite.injective_iff_surjective.mp inj⟩

theorem repair {α : Type*} [Finite α] (f : α → α) (v : α) (missing : ∀ x, f x ≠ v)
    (away : ∀ y, y ≠ v → ∃ x, f x = y) :
    ∃ (p : Equiv.Perm α) (x : α), p x = v ∧ ∀ y, y ≠ x → p y = f y := by
  have noninj : ¬ Injective f := by
    intro inj
    obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) v
    exact missing x hx
  obtain ⟨x,z,same,diff⟩ := not_injective_iff.mp noninj
  let g := fun y => if y = x then v else f y
  have surj : Surjective g := by
    intro y
    by_cases hv : y = v
    · exact ⟨x, by simp [g,hv]⟩
    obtain ⟨w,hw⟩ := away y hv
    by_cases hx : w = x
    · refine ⟨z,?_⟩
      change (if z = x then v else f z) = y
      rw [if_neg (Ne.symm diff), ← same, ← hx, hw]
    · exact ⟨w, by simp [g,hx,hw]⟩
  refine ⟨Equiv.ofBijective g surj.bijective_of_finite,x,?_⟩
  change (if x=x then v else f x) = v ∧ ∀ y, y ≠ x → (if y=x then v else f y) = f y
  exact ⟨if_pos rfl, fun _ hy => if_neg hy⟩

theorem core_cases (concentrated : (targets h).card ≤ 1) :
    Bijective (next h) ∨ ∃ (v : Core h), (∀ w ∈ zeros h, h w = v.val) ∧
      (∀ w, next h w ≠ v) ∧ ∃ (p : Equiv.Perm (Core h)) (x : Core h),
        p x = v ∧ ∀ y, y ≠ x → p y = next h y := by
  by_cases surj : Surjective (next h)
  · exact Or.inl surj.bijective_of_finite
  right
  have nonempty : (zeros h).Nonempty := by
    by_contra empty
    apply surj
    intro v
    obtain ⟨x,hx⟩ := core_preimage h v
    exact ⟨⟨x,fun hx' => empty ⟨x,hx'⟩⟩,Subtype.ext hx⟩
  obtain ⟨v,hub⟩ := center h concentrated nonempty
  have miss (w : Core h) : next h w ≠ v := by
    intro same
    apply surj
    intro y
    by_cases hv : y = v
    · exact ⟨w,same.trans hv.symm⟩
    · exact surj_away h v hub y hv
  exact ⟨v,hub,miss,repair (next h) v miss (surj_away h v hub)⟩

theorem follows_permutation_until_redirect {α : Type*} [Finite α] (f : α → α)
    (p : Equiv.Perm α) (v x : α) (last : p x = v) (same : ∀ y, y ≠ x → p y = f y) :
    let m := minimalPeriod (p : α → α) v
    0 < m ∧ (p : α → α)^[m-1] v = x ∧
      (∀ k < m, f^[k] v = (p : α → α)^[k] v) ∧ f^[m] v = f x := by
  let g : α → α := p
  let m := minimalPeriod g v
  have pos : 0 < m := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts v)
  have period : IsPeriodicPt g m v := isPeriodicPt_minimalPeriod _ _
  have atEnd : g^[m-1] v = x := by
    apply p.injective
    change g (g^[m-1] v) = p x
    rw [← iterate_succ_apply' g (m-1) v, show (m-1).succ = m by omega, last]
    exact period
  have earlier (k) (hk : k+1 < m) : g^[k] v ≠ x := by
    intro eq
    have returns : IsPeriodicPt g (k+1) v := by
      change g^[k+1] v = v
      rw [iterate_succ_apply', eq]
      exact last
    exact (not_le_of_gt hk) (returns.minimalPeriod_le (Nat.succ_pos _))
  have follow (k) (hk : k < m) : f^[k] v = g^[k] v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      exact (same _ (earlier k hk)).symm
  refine ⟨pos,atEnd,follow,?_⟩
  change f^[m] v = f x
  rw [show m=(m-1)+1 by omega, iterate_succ_apply', follow _ (by omega), atEnd]

theorem unaffected_orbit {α : Type*} (f : α → α) (p : Equiv.Perm α) (x y : α)
    (same : ∀ z, z ≠ x → p z = f z) (outside : ∀ k, (p : α → α)^[k] y ≠ x) (k : ℕ) :
    f^[k] y = (p : α → α)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact (same _ (outside k)).symm

noncomputable def moveLeaves (v : Fin n) (w : Fin n) : Fin n :=
  if w ∈ zeros h then h v else h w

theorem moveLeaves_zeros (v : Core h) (valid : ∀ w, h w ≠ w)
    (hub : ∀ w ∈ zeros h, h w = v.val) (missing : ∀ w : Core h, next h w ≠ v) :
    zeros (moveLeaves h v.val) = insert v.val (zeros h) := by
  ext x
  constructor
  · intro hx
    by_cases present : x ∈ zeros h
    · exact Finset.mem_insert_of_mem present
    by_cases eq : x = v.val
    · exact Finset.mem_insert.mpr (Or.inl eq)
    obtain ⟨w,hw⟩ := surj_away h v hub ⟨x,present⟩ (fun e => eq (congrArg Subtype.val e))
    apply False.elim
    apply (Finset.mem_filter.mp hx).2 w.val
    simpa only [moveLeaves, if_neg w.property, next] using congrArg Subtype.val hw
  · intro hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun w => ?_⟩
    cases Finset.mem_insert.mp hx with
    | inl eq =>
      subst x
      by_cases hw : w ∈ zeros h
      · simpa [moveLeaves,hw] using valid v.val
      · intro eq
        have onCore : next h ⟨w,hw⟩ = v := Subtype.ext (by simpa [next,moveLeaves,hw] using eq)
        exact missing ⟨w,hw⟩ onCore
    | inr before =>
      have absent := (Finset.mem_filter.mp before).2
      by_cases hw : w ∈ zeros h
      · simpa [moveLeaves,hw] using absent v.val
      · simpa [moveLeaves,hw] using absent w

theorem moveLeaves_keeps_concentrated (v : Core h) (valid : ∀ w, h w ≠ w)
    (hub : ∀ w ∈ zeros h, h w = v.val) (missing : ∀ w : Core h, next h w ≠ v) :
    (∀ w, moveLeaves h v.val w ≠ w) ∧
      (∀ w ∈ zeros (moveLeaves h v.val), moveLeaves h v.val w = h v.val) := by
  constructor
  · intro w
    by_cases hw : w ∈ zeros h
    · rw [moveLeaves, if_pos hw]
      exact (Finset.mem_filter.mp hw).2 v.val
    · simpa [moveLeaves,hw] using valid w
  · intro w hw
    rw [moveLeaves_zeros h v valid hub missing] at hw
    rcases Finset.mem_insert.mp hw with eq | before
    · subst w
      simp [moveLeaves, v.property]
    · simp [moveLeaves, before]

theorem core_permutation_of_score_move (hn : 2 < n)
    (scoreMove : ∀ (f : Fin n → Fin n) (v : Core f), (∀ w, f w ≠ w) →
      (∀ w ∈ zeros f, f w = v.val) → (∀ w : Core f, next f w ≠ v) →
      countConn (fromForbidden f) ≤ countConn (fromForbidden (moveLeaves f v.val))) :
    ∃ f : Fin n → Fin n, (∀ w, f w ≠ w) ∧ countConn (fromForbidden f) = T n (n-2) ∧
      (targets f).card ≤ 1 ∧ Bijective (next f) := by
  let S := (Finset.univ : Finset (Fin n → Fin n)).filter (fun f =>
    (∀ w, f w ≠ w) ∧ countConn (fromForbidden f) = T n (n-2) ∧ (targets f).card ≤ 1)
  have nonempty : S.Nonempty := by
    obtain ⟨f,valid,score,concentrated⟩ := concentrated_maximum hn
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid,score,concentrated⟩⟩
  obtain ⟨f,hf,largest⟩ := Finset.exists_mem_eq_sup S nonempty (fun f => (zeros f).card)
  obtain ⟨valid,score,concentrated⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨f,valid,score,concentrated,?_⟩
  rcases core_cases f concentrated with bijective | ⟨v,hub,missing,_⟩
  · exact bijective
  · exfalso
    let g := moveLeaves f v.val
    obtain ⟨newValid,allTargets⟩ := moveLeaves_keeps_concentrated f v valid hub missing
    have scoreUp := scoreMove f v valid hub missing
    have scoreBound : countConn (fromForbidden g) ≤ T n (n-2) := by
      rw [T_eq_sup_forbidden hn]
      have member : g ∈ (Finset.univ : Finset (Fin n → Fin n)).filter (fun h => ∀ w, h w ≠ w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,newValid⟩
      exact Finset.le_sup (f := fun k : Fin n → Fin n => countConn (fromForbidden k)) member
    have scoreEq : countConn (fromForbidden g) = T n (n-2) :=
      le_antisymm scoreBound (score ▸ scoreUp)
    have newConcentrated : (targets g).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact (allTargets x hx).trans (allTargets y hy).symm
    have newMem : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,newValid,scoreEq,newConcentrated⟩
    have bound := (Finset.le_sup (f := fun f => (zeros f).card) newMem).trans_eq largest
    change (zeros (moveLeaves f v.val)).card ≤ (zeros f).card at bound
    rw [moveLeaves_zeros f v valid hub missing, Finset.card_insert_of_notMem v.property] at bound
    omega

end ConcentratedCore

-- ConcentratedFormula
namespace ConcentratedFormula

open A359628Reduction DisjointCounts EndomapOrbit Function LeafExtremum OMA.S_oeis_a359628
open OneRingComponent PureRingFactors RelabelTally RestrictedOrbit TailScoreBridge TransferStates
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem tally_concentrated {α : Type*} [Fintype α] (q : ℤ) (h : α → α)
    (loopless : ∀ v, h v ≠ v) (injective : Set.InjOn h (Set.range h))
    (hub : Set.range h) (toHub : ∀ v ∉ Set.range h, h v = hub.val) :
    ∃ (p l : ℕ) (rings : List ℕ), Fintype.card α = p+l+2+(rings.map (fun l => l+2)).sum ∧
      tally (q+1) h = combine (close q l (TransferStates.star q p)) (product q rings) := by
  classical
  let P (v : α) := Meet h v hub.val
  have stable (v : α) : P (h v) ↔ P v := orbit_invariant h hub.val v
  have back (v : α) : (¬P (h v)) ↔ ¬P v := (stable v).not
  let hL := restrict h P (fun v => (stable v).mpr)
  let hR := restrict h (fun v => ¬P v) (fun v => (back v).mpr)
  let anchor : {v // P v} := ⟨hub.val,⟨0,0,rfl⟩⟩
  let hubL : Set.range hL := ⟨anchor,(range_restricted h P stable anchor).mpr hub.property⟩
  have injectiveL : Set.InjOn hL (Set.range hL) := by
    intro a ha b hb same
    exact Subtype.ext (injective ((range_restricted h P stable a).mp ha)
      ((range_restricted h P stable b).mp hb) (congrArg (fun v : {v // P v} => v.val) same))
  have sharedL (v : Set.range hL) : Meet hL v.val hubL.val :=
    (meet_restricted h P _ v.val anchor).mpr v.val.property
  have toHubL (v : {v // P v}) (missing : v ∉ Set.range hL) : hL v = hubL.val :=
    Subtype.ext (toHub v.val (fun inRange => missing ((range_restricted h P stable v).mpr inRange)))
  obtain ⟨l, leftSize,leftWeight⟩ := tally_component q hL
    (restrict_loopless h P _ loopless) injectiveL hubL sharedL toHubL
  have rangeR (v : {v // ¬P v}) : v.val ∈ Set.range h := by
    by_contra missing
    exact v.property ⟨1,0,toHub v.val missing⟩
  have injectiveR : Injective hR := fun a b same => Subtype.ext
    (injective (rangeR a) (rangeR b) (congrArg (fun v : {v // ¬P v} => v.val) same))
  obtain ⟨rings,rightSize,rightWeight⟩ := tally_permutation q _ hR rfl injectiveR
    (restrict_loopless h (fun v => ¬P v) _ loopless)
  have total : Fintype.card {v // P v} + Fintype.card {v // ¬P v} = Fintype.card α := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl P)]
  refine ⟨(leaves hL).card,l,rings,?_,?_⟩
  · rw [← total,leftSize,rightSize]
  · have split : tally (q+1) h = combine (tally (q+1) hL) (tally (q+1) hR) :=
      tally_partition (q+1) h P stable
    rw [split,leftWeight,rightWeight]

theorem normalize_maximum {n : ℕ} (hn : 2 < n) :
    ∃ (p l : ℕ) (rings : List ℕ), n = p+l+2+(rings.map (fun l => l+2)).sum ∧
      (n : ℤ)*(T n (n-2) : ℤ) = score n (combine
        (close ((n : ℤ)-1) l (TransferStates.star ((n : ℤ)-1) p)) (product ((n : ℤ)-1) rings)) := by
  obtain ⟨h,loopless,isMax,concentrated,coreInj⟩ := concentrated_maximum_with_core hn
  have inRange (v : Fin n) : v ∈ Set.range h ↔ v ∉ zeros h := by
    constructor
    · rintro ⟨w,rfl⟩ mem
      exact (Finset.mem_filter.mp mem).2 w rfl
    · intro hv
      exact ConcentratedCore.core_preimage h ⟨v,hv⟩
  have injective : Set.InjOn h (Set.range h) := by
    intro a ha b hb same
    let left : ConcentratedCore.Core h := ⟨a,(inRange a).mp ha⟩
    let right : ConcentratedCore.Core h := ⟨b,(inRange b).mp hb⟩
    exact congrArg (fun v : ConcentratedCore.Core h => v.val)
      (coreInj (show h left.val = h right.val from same))
  obtain ⟨hub,allLeaves⟩ : ∃ hub : Set.range h, ∀ v ∉ Set.range h, h v = hub.val := by
    by_cases any : (zeros h).Nonempty
    · obtain ⟨hub,one⟩ := ConcentratedCore.center h concentrated any
      refine ⟨⟨hub.val,(inRange hub.val).mpr hub.property⟩, ?_⟩
      exact fun v leaf => one v (by simpa only [inRange,not_not] using leaf)
    · let v : Fin n := ⟨0,by omega⟩
      refine ⟨⟨h v,⟨v,rfl⟩⟩, fun w leaf => ?_⟩
      exact (any ⟨w,by simpa only [inRange,not_not] using leaf⟩).elim
  obtain ⟨p,l,rings,size,raw⟩ := tally_concentrated ((n : ℤ)-1) h loopless injective hub allLeaves
  have parameter : ((n : ℤ)-1)+1 = n := by ring
  rw [parameter,tally_original] at raw
  have count := score_eq_actual (by omega) h loopless
  rw [raw,isMax] at count
  exact ⟨p,l,rings,by simpa only [Fintype.card_fin] using size,count.symm⟩

end ConcentratedFormula

-- DigonPair
namespace DigonPair

open Polynomial ExteriorEnvelopes ExternalRingBounds NearStarScore PureRingFactors SurgeryConstants
  TailPolynomials TailScoreBridge TransferStates

theorem pair_improves (n : ℕ) (hn : 5 ≤ n) (rings : List ℕ) (size : n=4+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    let u := close q 0 unitRoot
    let outside := product q rings
    score n (combine (combine u u) outside) ≤
      score n (combine (close q 1 (TransferStates.star q 1)) outside) := by
  intro q u outside
  let old := combine (combine u u) outside
  let new := combine (close q 1 (TransferStates.star q 1)) outside
  let E := outside.polynomial
  let R := outside.trapped
  let r : ℤ := vertices rings
  let b := 2*q-1
  let L : ℤ[X] := C (n : ℤ)+C ((n : ℤ)-r)*X
  have nEq : (n : ℤ) = q+1 := by dsimp [q]; ring
  have rEq : (n : ℤ) = 4+r := by dsimp only [r]; exact_mod_cast size
  have qGe : 4 ≤ q := by dsimp [q]; omega
  have b0 : 0 ≤ b := by dsimp [b]; omega
  have e0 : 0 ≤ E.coeff 0 := by
    dsimp only [E,outside]
    rw [product_polynomial]
    exact (cycleProduct_positive q (by omega) rings).1 0
  have exactDifference : (combine u u).polynomial-(close q 1 (TransferStates.star q 1)).polynomial =
      -C b*L-C 3*X^2 := by
    have h : (n : ℤ)-r=4 := by omega
    dsimp only [L]
    rw [h,nEq]
    simp only [b,u,combine,close,closeCycle,unitRoot,star_fst,star_snd,bareCycle,paths,
      show epsilon 0=1 by decide,show epsilon 1= -1 by decide,map_one,map_ofNat,one_mul,
      pow_one,pow_zero,sub_self,zero_mul,add_zero,map_add,map_mul,map_sub,map_neg]
    ring_nf
    simp
  have loss : correction n (old.polynomial-new.polynomial) =
      -b*correction n (L*E)-3*correction n (X^2*E) := by
    have split : old.polynomial-new.polynomial = (0-C b*(L*E))-C 3*(X^2*E) := by
      change (combine u u).polynomial*E-(close q 1 (TransferStates.star q 1)).polynomial*E = _
      rw [← sub_mul,exactDifference]
      ring
    rw [split,correction_sub,correction_sub,correction_constant,correction_constant]
    rw [show correction n 0=0 by simp [correction]]
    ring
  have rSmall : vertices rings ≤ n := by omega
  have low := mul_le_mul_of_nonneg_left (low_terms_integer n (by omega) rings rSmall) b0
  change b*correction n (L*E) ≤ b*(r*E.coeff 0) at low
  have high := quadratic_upper n (by omega) rings rSmall
  change ((n : ℤ)-r)*correction n (X^2*E) ≤ (n : ℤ)*E.coeff 0 at high
  rw [show (n : ℤ)-r=4 by omega] at high
  have payment : -(3*(n : ℤ)*E.coeff 0) ≤
      4*(correction n (old.polynomial-new.polynomial)+b*r*E.coeff 0) := by
    linarith only [loss,low,high]
  have absBound := absolute_trapped q (by omega) rings
  change (q^2-1)*|R| ≤ r*E.coeff 0 at absBound
  have rbound : (n : ℤ)*r ≤ q^2-1 := by
    rw [nEq]
    have h : r ≤ q-1 := by omega
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ q+1 by omega)]
  have trapSmall : (n : ℤ)*|R| ≤ E.coeff 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < q^2-1 by nlinarith)
    have t := mul_le_mul_of_nonneg_left absBound (show 0 ≤ (n : ℤ) by positivity)
    have s := mul_le_mul_of_nonneg_right rbound e0
    nlinarith only [t,s]
  have weak : -(2*(n : ℤ)*E.coeff 0) ≤ (n : ℤ)*b*R := by
    have h := mul_le_mul_of_nonneg_left (neg_abs_le R) (show 0 ≤ (n : ℤ)*b by positivity)
    have t := mul_le_mul_of_nonneg_left trapSmall b0
    have s := mul_le_mul_of_nonneg_right (show b ≤ 2*(n : ℤ) by dsimp [b]; omega) e0
    nlinarith only [h,t,s]
  have base : baseline q new-baseline q old =
      (n : ℤ)*((2*q-2)*E.coeff 0+b*r*E.coeff 0+b*R)+4*E.coeff 0 := by
    have u0 : u.polynomial.coeff 0=q^2-1 := by
      change (close q 0 (TransferStates.star q 0)).polynomial.coeff 0 = _
      rw [hub_constant q (by omega)]
      simp [epsilon]
    have ut : u.trapped=2 := by norm_num [u,close,unitRoot,epsilon]
    have f0 : (close q 1 (TransferStates.star q 1)).polynomial.coeff 0=q*(q^3+1) := by
      rw [hub_constant q (by omega)]
      norm_num [epsilon]
    have ft : (close q 1 (TransferStates.star q 1)).trapped=-(3*q-1) := by
      rw [hub_trapped]
      norm_num [epsilon,leafMass]
    simp only [old,new,baseline,combine,mul_coeff_zero,f0,ft,u0,ut,E,R]
    dsimp only [b]
    rw [nEq,show r=q-3 by omega]
    ring
  have scoreDiff : score n new-score n old = baseline q new-baseline q old+
      (n : ℤ)*correction n (old.polynomial-new.polynomial) := by
    change baseline q new-(n : ℤ)*correction n new.polynomial-
      (baseline q old-(n : ℤ)*correction n old.polynomial) = _
    rw [correction_sub]
    ring
  change score n old ≤ score n new
  have scale := mul_le_mul_of_nonneg_left payment (show 0 ≤ (n : ℤ) by positivity)
  have weakScaled := mul_le_mul_of_nonneg_left weak (show (0 : ℤ) ≤ 4 by decide)
  have margin := mul_nonneg (show 0 ≤ (5*q-19)*(n : ℤ) by
    exact mul_nonneg (by omega) (by positivity)) e0
  have width : (n : ℤ)=q+1 := nEq
  have align := congrArg (fun x : ℤ => 3*(n : ℤ)*x*E.coeff 0) width
  nlinarith only [base,scoreDiff,scale,weakScaled,margin,align,e0]

end DigonPair

-- ExtremalEndpoints
namespace ExtremalEndpoints

open A359628Reduction DisjointCounts EndomapOrbit NearStarScore OMA.S_oeis_a359628 OneRingComponent
  TailScoreBridge TransferStates
open scoped Classical

theorem forbidden_star_tally {m : ℕ} (banned : Fin m) (q : ℤ) :
    tally (q+1) (forbiddenStar banned) = close q 0 (TransferStates.star q (m-1)) := by
  classical
  let h := forbiddenStar banned
  have atZero : h 0 = banned.succ := rfl
  have atSucc (v : Fin m) : h v.succ = 0 := rfl
  have distinct : banned.succ ≠ 0 := Fin.succ_ne_zero banned
  have range (v : Fin (m+1)) : v ∈ Set.range h ↔ v=0 ∨ v=banned.succ := by
    constructor
    · rintro ⟨w,rfl⟩
      induction w using Fin.cases with
      | zero => exact Or.inr atZero
      | succ w => exact Or.inl (atSucc w)
    · rintro (rfl | rfl)
      · exact ⟨banned.succ,atSucc banned⟩
      · exact ⟨0,atZero⟩
  have loopless (v : Fin (m+1)) : h v ≠ v := by
    induction v using Fin.cases with
    | zero => rw [atZero]; exact distinct
    | succ v => rw [atSucc]; exact (Fin.succ_ne_zero v).symm
  have injective : Set.InjOn h (Set.range h) := by
    intro a ha c hc eq
    rcases (range a).mp ha with rfl | rfl <;> rcases (range c).mp hc with rfl | rfl
    · rfl
    · rw [atZero,atSucc] at eq
      exact (distinct eq).elim
    · rw [atZero,atSucc] at eq
      exact (distinct eq.symm).elim
    · rfl
  let hub : Set.range h := ⟨0,(range 0).mpr (Or.inl rfl)⟩
  have share (v : Set.range h) : Meet h v.val hub.val := by
    rcases (range v.val).mp v.property with a | a
    · exact ⟨0,0,a⟩
    · refine ⟨1,0,?_⟩
      change h v.val=0
      rw [a,atSucc]
  have toHub (v : Fin (m+1)) (missing : v ∉ Set.range h) : h v=hub.val := by
    induction v using Fin.cases with
    | zero => exact (missing hub.property).elim
    | succ v => exact atSucc v
  have leavesCard : (leaves h).card=m-1 := by
    have eq : leaves h = Finset.univ \ ({0,banned.succ} : Finset (Fin (m+1))) := by
      ext v
      simp [mem_leaves,range]
    rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_pair distinct.symm]
    omega
  obtain ⟨l,size,weight⟩ := tally_component q h loopless injective hub share toHub
  rw [Fintype.card_fin,leavesCard] at size
  have mpos : 0 < m := by have := banned.isLt; omega
  have l0 : l=0 := by omega
  rw [l0,leavesCard] at weight
  exact weight

theorem digon_reference (n : ℕ) (hn : 2 < n) :
    let q : ℤ := (n : ℤ)-1
    score n (close q 0 (TransferStates.star q (n-2))) =
      (n : ℤ)*((A000435 (n-1)*(n-2) : ℕ) : ℤ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let q : ℤ := ((m+1 : ℕ) : ℤ)-1
  let banned : Fin m := ⟨0,by omega⟩
  let h := forbiddenStar banned
  have loopless (v : Fin (m+1)) : h v ≠ v := by
    induction v using Fin.cases with
    | zero => exact Fin.succ_ne_zero banned
    | succ v => exact (Fin.succ_ne_zero v).symm
  have shown := score_eq_actual (by omega) h loopless
  have tally := forbidden_star_tally banned q
  have size : q+1 = ((m+1 : ℕ) : ℤ) := by dsimp [q]; ring
  rw [size,tally_original] at tally
  change _ = ((m+1 : ℕ) : ℤ)*(countConn (fromForbidden (forbiddenStar banned)) : ℤ) at shown
  rw [tally,count_forbiddenStar,CoreCount.core_eq_A000435 (by omega)] at shown
  simpa only [Nat.succ_eq_add_one,show m+1-2=m-1 by omega,show m+1-1=m by omega] using shown

theorem triangle_reference (n : ℕ) (hn : 2 < n) :
    let q : ℤ := (n : ℤ)-1
    score n (close q 1 (TransferStates.star q (n-3))) =
      (n : ℤ)*((A000435 (n-1)*(n-2) : ℕ) : ℤ) := by
  intro q
  have h := triangle_score (n-3)
  simp only [show n-3+3=n by omega,show n-3+1=n-2 by omega] at h
  exact h.trans (digon_reference n hn)

end ExtremalEndpoints

-- ShorteningCoefficients
namespace ShorteningCoefficients

open Polynomial PowerCoefficientBounds ShorteningIdentity ShorteningTail TailPolynomials

private theorem constant_mul_le {P Q : ℤ[X]} (hP : ∀ k, 0 ≤ P.coeff k)
    (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) :
    P.coeff 0 * Q.coeff k ≤ (P*Q).coeff k := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun a : ℕ × ℕ => P.coeff a.1 * Q.coeff a.2)
    (fun a _ => mul_nonneg (hP _) (hQ _))
    (show (0,k) ∈ Finset.HasAntidiagonal.antidiagonal k by
      simp [Finset.HasAntidiagonal.mem_antidiagonal])

private theorem compensation (q : ℤ) (b : ℕ) (hq : (b : ℤ)+4 ≤ q) :
    ∀ j : ℕ, 2*(b : ℤ)^2+3*((j : ℤ)+5)*(b : ℤ) ≤
      3*(attached q ((b : ℤ)+1) j).coeff 0 := by
  have bNonneg : 0 ≤ (b : ℤ) := by positivity
  have growth := attached_constant_lower q ((b : ℤ)+1) (by omega) (by omega)
  intro j
  induction j with
  | zero =>
    simp only [attached,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,
      add_zero,Nat.cast_zero,zero_add]
    have slack := mul_nonneg (show 0 ≤ (b : ℤ)+2 by omega)
      (show 0 ≤ q-(b : ℤ)-4 by omega)
    nlinarith [sq_nonneg (2*(b : ℤ)-3)]
  | succ j ih =>
    have gpos : 0 ≤ (attached q ((b : ℤ)+1) j).coeff 0 := by
      have nonneg : 0 ≤ (j : ℤ) := by positivity
      linarith [(growth j).1]
    have twice := mul_nonneg (show 0 ≤ q-4 by omega) gpos
    have term : 0 ≤ (j : ℤ)*(b : ℤ) := mul_nonneg (by positivity) bNonneg
    push_cast
    nlinarith [(growth j).2,sq_nonneg (b : ℤ)]

theorem attached_high_nonnegative (q : ℤ) (b : ℕ) (hq : (b : ℤ)+4 ≤ q) (j k : ℕ) :
    0 ≤ (((C q+X)^b)*attachedRaw q ((b : ℤ)+1) j).coeff (k+2) := by
  let A : ℤ[X] := (C q+X)^b
  let G := attached q ((b : ℤ)+1) j
  have qNonneg : 0 ≤ q := by
    have : 0 ≤ (b : ℤ) := by positivity
    omega
  have q4 : 4 ≤ q := by
    have : 0 ≤ (b : ℤ) := by positivity
    omega
  have aNonneg : ∀ i, 0 ≤ A.coeff i := coeffs_pow_nonneg (coeffs_linear_nonneg qNonneg) b
  have bNonneg : 0 ≤ (b : ℤ) := by positivity
  have gNonneg : ∀ i, 0 ≤ G.coeff i := attached_nonnegative q ((b : ℤ)+1)
    (by omega) (by omega) j
  let s : ℤ := (j : ℤ)+5
  have sNonneg : 0 ≤ s := by dsimp [s]; positivity
  have linearNonneg : 0 ≤ q*s-(b : ℤ) := by
    have margin := mul_nonneg qNonneg (show 0 ≤ s-1 by dsimp [s]; omega)
    linarith
  have constantBound : 3*(q*(q+1)*A.coeff (k+2)) ≤ 2*(b : ℤ)^2*A.coeff k := by
    have twice := mul_le_mul_of_nonneg_left (two_steps q qNonneg b k) (show (0 : ℤ) ≤ 2 by norm_num)
    change 2*(2*q^2*A.coeff (k+2)) ≤ 2*((b : ℤ)^2*A.coeff k) at twice
    have slack := mul_nonneg (mul_nonneg qNonneg (show 0 ≤ q-3 by omega)) (aNonneg (k+2))
    nlinarith
  have linearBound : (q*s-(b : ℤ))*A.coeff (k+1) ≤ s*(b : ℤ)*A.coeff k := by
    have step := mul_le_mul_of_nonneg_left (one_step q qNonneg b k) sNonneg
    change s*(q*A.coeff (k+1)) ≤ s*((b : ℤ)*A.coeff k) at step
    nlinarith [mul_nonneg bNonneg (aNonneg (k+1))]
  have enough : q*(q+1)*A.coeff (k+2)+(q*s-(b : ℤ))*A.coeff (k+1) ≤
      (G*A).coeff k := by
    have credit := mul_le_mul_of_nonneg_right (compensation q b hq j) (aNonneg k)
    have product := constant_mul_le gNonneg aNonneg k
    change (2*(b : ℤ)^2+3*s*(b : ℤ))*A.coeff k ≤ 3*G.coeff 0*A.coeff k at credit
    nlinarith
  have split : A*attachedRaw q ((b : ℤ)+1) j =
      -(C (epsilon j)*(C (q*(q+1))*A+C (q*s-(b : ℤ))*(X*A)))+X^2*(G*A) := by
    rw [attached_raw_identity]
    dsimp only [G,s]
    rw [show q*((j : ℤ)+5)-((b : ℤ)+1)+1 = q*((j : ℤ)+5)-(b : ℤ) by ring]
    ring
  change 0 ≤ (A*attachedRaw q ((b : ℤ)+1) j).coeff (k+2)
  rw [split,coeff_add,coeff_neg,coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_X_mul,coeff_X_pow_mul]
  have signs : epsilon j = 1 ∨ epsilon j = -1 := by unfold epsilon; split_ifs <;> simp
  rcases signs with sign | sign
  · rw [sign,one_mul]
    linarith
  · rw [sign]
    have residual := coeffs_mul_nonneg gNonneg aNonneg k
    have c := mul_nonneg (mul_nonneg qNonneg (show 0 ≤ q+1 by omega)) (aNonneg (k+2))
    have l := mul_nonneg linearNonneg (aNonneg (k+1))
    nlinarith

end ShorteningCoefficients

-- EmptyShorteningTail
namespace EmptyShorteningTail

open Polynomial ShorteningIdentity TailPolynomials

private theorem constant_step (q : ℤ) (j : ℕ) :
    (emptyRemainder q (j+2)).coeff 0 =
      (q-1)*(emptyRemainder q (j+1)).coeff 0+q*(emptyRemainder q j).coeff 0+
        epsilon j*((j : ℤ)+3) := by
  simp [emptyRemainder,mul_coeff_zero]

theorem properties (q : ℤ) (hq : 4 ≤ q) : ∀ j : ℕ,
    (∀ k, 0 ≤ (emptyRemainder q j).coeff k) ∧
    1 ≤ (emptyRemainder q j).coeff 0 ∧ (j : ℤ) ≤ (emptyRemainder q j).coeff 0 ∧
    (j ≠ 0 → q-3 ≤ (emptyRemainder q j).coeff 0) := by
  refine Nat.twoStepInduction ?_ ?_ (fun j prev next => ?_)
  · refine ⟨?_,by simp [emptyRemainder],by simp [emptyRemainder],by simp⟩
    intro k
    rw [emptyRemainder,coeff_one]
    split_ifs <;> omega
  · refine ⟨coeffs_linear_nonneg (by omega),?_,?_,?_⟩ <;>
      simp [emptyRemainder] <;> omega
  have absorbed : 0 ≤ q*(emptyRemainder q j).coeff 0+epsilon j*((j : ℤ)+3) := by
    by_cases start : j = 0
    · subst j
      simp [emptyRemainder,epsilon]
      omega
    · have jpos : 1 ≤ (j : ℤ) := by exact_mod_cast Nat.zero_lt_of_ne_zero start
      have size := mul_le_mul_of_nonneg_left prev.2.2.1 (show 0 ≤ q by omega)
      have enough := mul_nonneg (show 0 ≤ q-4 by omega) (show 0 ≤ (j : ℤ) by positivity)
      unfold epsilon
      split_ifs <;> nlinarith
  have growth : (q-1)*(emptyRemainder q (j+1)).coeff 0 ≤ (emptyRemainder q (j+2)).coeff 0 := by
    rw [constant_step q j]
    linarith
  have lower : (j : ℤ)+2 ≤ (emptyRemainder q (j+2)).coeff 0 := by
    have head := next.2.2.1
    push_cast at head
    have stronger := mul_le_mul_of_nonneg_left head (show 0 ≤ q-1 by omega)
    have room := mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ (j : ℤ)+1 by positivity)
    nlinarith
  have positive : 1 ≤ (emptyRemainder q (j+2)).coeff 0 := by
    have jnonneg : 0 ≤ (j : ℤ) := by positivity
    omega
  refine ⟨?_,positive,by simpa only [Nat.cast_add,Nat.cast_ofNat] using lower,fun _ => ?_⟩
  · intro k
    cases k with
    | zero => omega
    | succ k =>
      simp only [emptyRemainder,add_mul,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C,
        Nat.succ_ne_zero,if_false,add_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (by omega) (next.1 _)) (next.1 _))
        (mul_nonneg (by omega) (prev.1 _))
  · have before := next.2.2.2 (by omega)
    have growthFactor := mul_nonneg (show 0 ≤ q-2 by omega)
      (show 0 ≤ (emptyRemainder q (j+1)).coeff 0 from next.1 0)
    nlinarith

end EmptyShorteningTail

-- ShorteningLocal
namespace ShorteningLocal

open Polynomial EmptyShorteningTail PowerCoefficientBounds ShorteningCoefficients ShorteningIdentity ShorteningTail
  SurgeryConstants TailPolynomials TailScoreBridge TransferStates

noncomputable def delta (q : ℤ) (p j : ℕ) : ℤ[X] :=
  (close q (j+2) (TransferStates.star q p)).polynomial -
    (close q (j+1) (TransferStates.star q (p+1))).polynomial

private theorem affine_coeff (a b : ℤ) (k : ℕ) : (C a+C b*X).coeff k =
    (if k=0 then a else 0)+b*(if 1=k then 1 else 0) := by
  rw [coeff_add,coeff_C,coeff_C_mul,coeff_X]

theorem low (q : ℤ) (p j : ℕ) :
    (delta q p j).coeff 0 = -epsilon j*(q+1)*q^p ∧
    (delta q p j).coeff 1 = -epsilon j*((j : ℤ)+4+(p : ℤ))*q^p := by
  have shift (P : ℤ[X]) (k : ℕ) (h : k < 2) : (X^2*P).coeff k = 0 := by
    rw [coeff_X_pow_mul']
    simp [Nat.not_le.mpr h]
  cases p with
  | zero =>
    unfold delta
    rw [empty_delta,empty_raw_identity,← map_neg]
    constructor
    · simp only [coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_zero,shift _ 0 (by decide),
        pow_zero,mul_zero,mul_one,add_zero]
    · simp only [coeff_add,coeff_C_mul,coeff_C_of_ne_zero (by decide : (1:ℕ) ≠ 0),
        coeff_X_one,shift _ 1 (by decide),pow_zero,mul_one,add_zero,zero_add,Nat.cast_zero]
  | succ b =>
    let A : ℤ[X] := (C q+X)^b
    let B := attachedRaw q ((b : ℤ)+1) j
    change (delta q (b+1) j).coeff 0 = _ ∧ (delta q (b+1) j).coeff 1 = _
    have d : delta q (b+1) j = A*B := by
      simpa only [delta,Nat.cast_add,Nat.cast_one] using attached_delta q b j
    have a0 : A.coeff 0 = q^b := by simp [A,coeff_zero_eq_eval_zero]
    have a1 : q*A.coeff 1 = (b : ℤ)*q^b := by
      simpa only [A,a0,zero_add,Nat.cast_zero,Nat.cast_one,mul_one,zero_mul,add_zero] using step_identity q b 0
    have b0 : B.coeff 0 = -epsilon j*(q*(q+1)) := by
      dsimp only [B]
      rw [attached_raw_identity,← map_neg]
      simp only [coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_zero,mul_zero,
        add_zero,shift _ 0 (by decide)]
    have b1 : B.coeff 1 = -epsilon j*(q*((j : ℤ)+5)-(b : ℤ)) := by
      dsimp only [B]
      rw [attached_raw_identity,← map_neg]
      simp only [coeff_add,coeff_C_mul,coeff_C_of_ne_zero (by decide : (1:ℕ) ≠ 0),coeff_X_one,mul_one,
        zero_add, shift _ 1 (by decide),add_zero]
      ring
    rw [d,mul_coeff_zero,mul_coeff_one,a0,b0,b1,pow_succ]
    constructor
    · ring
    · push_cast
      linear_combination -(epsilon j*(q+1))*a1

private theorem empty_high (q : ℤ) (j k : ℕ) :
    (delta q 0 j).coeff (k+2) = (emptyRemainder q j).coeff k := by
  change ((close q (j+2) (TransferStates.star q 0)).polynomial -
    (close q (j+1) (TransferStates.star q 1)).polynomial).coeff (k+2) = _
  have later : k+2 ≠ 0 := by omega
  have beyond : 1 ≠ k+2 := by omega
  rw [empty_delta,empty_raw_identity,← map_neg,coeff_add,coeff_C_mul,affine_coeff,if_neg later,
    if_neg beyond,mul_zero,add_zero,mul_zero,zero_add,coeff_X_pow_mul]

theorem high (q : ℤ) (p j k : ℕ) (hq : (p : ℤ)+3 ≤ q) (q4 : 4 ≤ q) :
    0 ≤ (delta q p j).coeff (k+2) := by
  cases p with
  | zero => rw [empty_high]; exact (properties q q4 j).1 k
  | succ b =>
    have bq : (b : ℤ)+4 ≤ q := by push_cast at hq; omega
    simpa only [delta,attached_delta,Nat.cast_add,Nat.cast_one] using
      attached_high_nonnegative q b bq j k

theorem empty_quadratic (q : ℤ) (q4 : 4 ≤ q) (j : ℕ) :
    1 ≤ (delta q 0 j).coeff 2 ∧ (j ≠ 0 → q-3 ≤ (delta q 0 j).coeff 2) := by
  rw [show (2:ℕ)=0+2 by rfl,empty_high]
  exact ⟨(properties q q4 j).2.1,(properties q q4 j).2.2.2⟩

private theorem odd_constant (q p : ℤ) (hp : 1 ≤ p) (hq : p+3 ≤ q) (j : ℕ) :
    q^2-3*q+5+(q+1)*p ≤ (attached q p (j+1)).coeff 0 := by
  have q4 : 4 ≤ q := by omega
  have all := attached_constant_lower q p hp hq
  induction j with
  | zero =>
    simp only [attached,coeff_add,coeff_C_zero,mul_coeff_zero,coeff_X_zero,mul_zero,add_zero,
      pow_two]
    have gap : 0 ≤ p*((q-1)*(q-2)) := mul_nonneg (by omega)
      (mul_nonneg (by omega) (by omega))
    nlinarith
  | succ j ih =>
    have growth := (all (j+1)).2
    have gpos : 0 ≤ (attached q p (j+1)).coeff 0 := attached_nonnegative q p hp hq _ _
    nlinarith [mul_nonneg (show 0 ≤ q-3 by omega) gpos]

theorem attached_odd_quadratic (q : ℤ) (b j : ℕ) (hq : (b : ℤ)+4 ≤ q)
    (hs : epsilon j = -1) :
    q^b*(q^2-3*q+5+(q+1)*((b : ℤ)+1)) ≤ (delta q (b+1) j).coeff 2 := by
  have b0 : 0 ≤ (b : ℤ) := by positivity
  have q0 : 0 ≤ q := by omega
  have jpos : j ≠ 0 := by
    intro h
    simp [h,epsilon] at hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos
  let G := attached q ((b : ℤ)+1) (k+1)
  let A : ℤ[X] := (C q+X)^b
  let L := C (q*(q+1))+C (q*((k : ℤ)+1+5)-(b : ℤ))*X
  have d : delta q (b+1) (k+1) = A*L+X^2*(A*G) := by
    simp only [delta,attached_delta,Nat.cast_add,Nat.cast_one,attached_raw_identity,hs,map_neg,map_one,neg_neg,one_mul]
    dsimp only [A,L,G]
    rw [show q*((k : ℤ)+1+5)-((b : ℤ)+1)+1 = q*((k : ℤ)+1+5)-(b : ℤ) by ring]
    ring
  have l0 : 0 ≤ q*((k : ℤ)+1+5)-(b : ℤ) := by
    have cross := mul_nonneg q0 (show 0 ≤ (k : ℤ) by positivity)
    nlinarith
  have lowPos : 0 ≤ (A*L).coeff 2 := by
    apply coeffs_mul_nonneg (coeffs_pow_nonneg (coeffs_linear_nonneg q0) b) _
    intro s
    dsimp only [L]
    rw [coeff_add,coeff_C_mul,coeff_X]
    exact add_nonneg (coeffs_C_nonneg (by positivity) s) (mul_nonneg l0 (by split_ifs <;> omega))
  have a0 : A.coeff 0 = q^b := by simp [A,coeff_zero_eq_eval_zero]
  rw [d,show (2:ℕ)=0+2 from rfl,coeff_add,coeff_X_pow_mul,mul_coeff_zero,a0]
  have gain := mul_le_mul_of_nonneg_left (odd_constant q ((b : ℤ)+1) (by omega) (by omega) k)
    (pow_nonneg q0 b)
  change q^b*(q^2-3*q+5+(q+1)*((b : ℤ)+1)) ≤ q^b*G.coeff 0 at gain
  change q^b*(q^2-3*q+5+(q+1)*((b : ℤ)+1)) ≤ (A*L).coeff 2+q^b*G.coeff 0
  linarith only [lowPos,gain]

end ShorteningLocal

-- ShorteningScore
namespace ShorteningScore

open Polynomial ExternalRingBounds PureRingFactors ShorteningCorrection ShorteningLocal SurgeryConstants
  TailPolynomials TailScoreBridge TransferStates

theorem shortens (n p j : ℕ) (hn : 5 ≤ n) (rings : List ℕ)
    (size : n = j+4+p+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    let outside := product q rings
    score n (combine (close q (j+2) (TransferStates.star q p)) outside) ≤
      score n (combine (close q (j+1) (TransferStates.star q (p+1))) outside) := by
  intro q outside
  let old := combine (close q (j+2) (TransferStates.star q p)) outside
  let new := combine (close q (j+1) (TransferStates.star q (p+1))) outside
  let E := outside.polynomial
  let R := outside.trapped
  let D := delta q p j
  let r := vertices rings
  have nz : 0 ≤ (n : ℤ) := by positivity
  have r0 : 0 ≤ (r : ℤ) := by positivity
  have p0 : 0 ≤ (p : ℤ) := by positivity
  have j0 : 0 ≤ (j : ℤ) := by positivity
  have castSize : (n : ℤ) = (j : ℤ)+4+(p : ℤ)+(r : ℤ) := by exact_mod_cast size
  have q4 : 4 ≤ q := by dsimp [q]; omega
  have q0 : 0 ≤ q := by omega
  have large : (p : ℤ)+3 ≤ q := by dsimp [q]; omega
  have scale : q+1 = (n : ℤ) := by dsimp [q]; omega
  have rsmall : r ≤ n := by omega
  have epos : ∀ k, 0 ≤ E.coeff k := by
    dsimp only [E,outside]
    rw [product_polynomial]
    exact (cycleProduct_positive _ (by omega) rings).1
  have trapped : -E.coeff 0 ≤ R ∧ R ≤ E.coeff 0 := by
    have h := trapped_lt_constant q (by omega) rings (by dsimp [q]; omega)
    have bounds := abs_lt.mp h
    exact ⟨bounds.1.le,bounds.2.le⟩
  have sign : epsilon (j+2) = epsilon j := by
    unfold epsilon
    rw [show (j+2)%2=j%2 by omega]
  have base := shortening_baseline q (by omega) (j+1) p r (by
    push_cast
    omega) outside
  change baseline q new-baseline q old = _ at base
  rw [sign,scale] at base
  push_cast at base
  have difference : old.polynomial-new.polynomial = D*E := by
    dsimp only [old,new,combine,D,E,delta]
    exact (sub_mul _ _ _).symm
  have gain : 0 ≤ epsilon j * (((q^p*((p : ℤ)+(r : ℤ))+leafMass q p)*E.coeff 0)+q^p*R)+
      correction n (D*E) := by
    have highPos := fun k => high q p j k large q4
    have signs : epsilon j = 1 ∨ epsilon j = -1 := by unfold epsilon; split_ifs <;> simp
    rcases signs with even | odd
    · have powerPos : 0 ≤ q^p := pow_nonneg q0 p
      have lpos : 0 ≤ leafMass q p := by unfold leafMass; positivity
      have low0 := (low q p j).1
      have low1 := (low q p j).2
      rw [even,scale] at low0
      rw [even] at low1
      have h0 : D.coeff 0 = -(q^p)*(n : ℤ) := by nlinarith only [low0]
      have h1 : D.coeff 1 = -(q^p)*((n : ℤ)-(r : ℤ)) := by
        rw [castSize]
        nlinarith only [low1]
      have payment := even_payment n (by omega) rings rsmall D (q^p) powerPos h0 h1 highPos
      change D.coeff 2*E.coeff 0-q^p*(r : ℤ)*E.coeff 0 ≤ correction n (D*E) at payment
      have trappedPay := mul_le_mul_of_nonneg_left trapped.1 powerPos
      have leafPay := mul_nonneg lpos (epos 0)
      rw [even,one_mul]
      by_cases hp : p=0
      · have d : 1 ≤ D.coeff 2 := by simpa only [D,hp] using (empty_quadratic q q4 j).1
        have extra := mul_le_mul_of_nonneg_right d (epos 0)
        simp only [hp,pow_zero,Nat.cast_zero,zero_add,one_mul] at trappedPay payment leafPay ⊢
        nlinarith only [extra,trappedPay,payment,leafPay]
      · have p1 : 1 ≤ (p : ℤ) := by exact_mod_cast Nat.zero_lt_of_ne_zero hp
        have extra := mul_le_mul_of_nonneg_right p1 (mul_nonneg powerPos (epos 0))
        have additional := mul_nonneg (highPos 0) (epos 0)
        nlinarith only [extra,trappedPay,payment,leafPay,additional]
    · have h0 := (low q p j).1
      have h1 := (low q p j).2
      rw [odd] at h0 h1
      have dPos (k : ℕ) : 0 ≤ D.coeff k := by
        rcases k with _ | k
        · change 0 ≤ (delta q p j).coeff 0
          rw [h0]
          positivity
        rcases k with _ | k
        · change 0 ≤ (delta q p j).coeff 1
          rw [h1]
          positivity
        · exact highPos k
      have jpos : 1 ≤ j := by
        by_contra! h
        have z : j=0 := by omega
        simp [z,epsilon] at odd
      have j1 : 1 ≤ (j : ℤ) := by exact_mod_cast jpos
      have quadratic : q^p*((p : ℤ)+(r : ℤ)+1)+leafMass q p ≤ D.coeff 2 := by
        cases p with
        | zero =>
          have bound := (empty_quadratic q q4 j).2 (by omega)
          simp only [pow_zero,Nat.cast_zero,zero_add,one_mul,leafMass,zero_mul,add_zero]
          change (r : ℤ)+1 ≤ (delta q 0 j).coeff 2
          have available : (r : ℤ)+1 ≤ q-3 := by dsimp [q]; omega
          exact available.trans bound
        | succ b =>
          have bq : (b : ℤ)+4 ≤ q := by push_cast at large; omega
          have margin : 0 ≤ q-(r : ℤ)-4 := by
            dsimp [q]
            push_cast at castSize
            have b0 : 0 ≤ (b : ℤ) := by positivity
            omega
          have bound := attached_odd_quadratic q b j bq odd
          have scalar : q*((b : ℤ)+1+(r : ℤ)+1)+((b : ℤ)+1) ≤ q^2-3*q+5+(q+1)*((b : ℤ)+1) := by
            nlinarith [mul_nonneg q0 margin]
          have scaled := mul_le_mul_of_nonneg_left scalar (pow_nonneg q0 b)
          rw [leafMass_shift,pow_succ]
          push_cast
          nlinarith only [scaled,bound]
      have payment := quadratic_payment n (by omega) dPos epos
      have credit := mul_le_mul_of_nonneg_right quadratic (epos 0)
      have debt := mul_le_mul_of_nonneg_left trapped.2 (pow_nonneg q0 p)
      rw [odd]
      nlinarith only [payment,credit,debt]
  change score n old ≤ score n new
  change baseline q old - (n : ℤ)*correction n old.polynomial ≤
    baseline q new - (n : ℤ)*correction n new.polynomial
  have weighted := mul_nonneg nz gain
  have corrected := congrArg (correction n) difference
  rw [correction_sub] at corrected
  nlinarith [congrArg (fun t : ℤ => (n : ℤ)*t) corrected]

end ShorteningScore

-- TriangleExterior
namespace TriangleExterior

open Polynomial ExteriorDeficit ExternalRingBounds NearStarScore PowerCoefficientBounds PureRingFactors
  SurgeryConstants TailPolynomials TailScoreBridge TransferStates

theorem local_delta (q : ℤ) (p : ℕ) (r : ℤ) (size : q=(p : ℤ)+r+2) :
    (close q 1 (TransferStates.star q p)).polynomial-
      (close q 0 (TransferStates.star q (p+1))).polynomial =
      C (q+1)*((1+X)*(C q+X)^p-X*derivative ((C q+X)^p))-C r*X*(C q+X)^p := by
  have rparam : r = q-(p : ℤ)-2 := by linarith
  subst r
  cases p with
  | zero =>
    simp [close,closeCycle,TransferStates.star,unitRoot,attach,bareCycle,paths,epsilon,map_add,map_sub]
    ring
  | succ p =>
    simp only [close,closeCycle,star_fst,star_snd,derivative_pow_succ,derivative_add,derivative_C,
      derivative_X,zero_add,mul_one]
    let a : ℤ[X] := C q+X
    change
      (a^(p+1)*bareCycle q 1+(a^(p+1)-C ((p+1 : ℕ) : ℤ)*a^p-a^(p+1))*X*paths q 3)-
      (a^(p+2)*bareCycle q 0+(a^(p+2)-C ((p+2 : ℕ) : ℤ)*a^(p+1)-a^(p+2))*X*paths q 2) =
        C (q+1)*((1+X)*a^(p+1)-X*(C ((p+1 : ℕ) : ℤ)*a^p))-
        C (q-((p+1 : ℕ):ℤ)-2)*X*a^(p+1)
    rw [pow_succ a (p+1),pow_succ a p]
    simp [a,bareCycle,paths,epsilon,Nat.cast_add,map_sub,map_add]
    ring

private theorem shifted_payment (n : ℕ) (hn : 0 < n) {A J : ℤ[X]}
    (apos : ∀ i, 0 ≤ A.coeff i) (jpos : ∀ i, 0 ≤ J.coeff i) :
    A.coeff 0*J.coeff 1 ≤ correction n (X*(A*J)) := by
  have one : A.coeff 0*J.coeff 1 ≤ (A*J).coeff 1 := by
    rw [mul_coeff_one]
    linarith [mul_nonneg (apos 1) (jpos 0)]
  apply one.trans
  unfold correction
  simp only [coeff_X_mul]
  simpa only [Nat.factorial_zero,Nat.cast_one,one_mul,zero_add] using
    (Finset.single_le_sum (f := fun k : ℕ => (k.factorial : ℤ)*(A*J).coeff (k+1))
      (fun _ _ => mul_nonneg (by positivity) (coeffs_mul_nonneg apos jpos _))
      (Finset.mem_range.mpr hn))

theorem triangle_dominates (n p : ℕ) (hn : 4 ≤ n) (rings : List ℕ)
    (size : n=p+3+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    let outside := product q rings
    score n (combine (close q 0 (TransferStates.star q (p+1))) outside) ≤
      score n (combine (close q 1 (TransferStates.star q p)) outside) := by
  intro q outside
  let three := combine (close q 1 (TransferStates.star q p)) outside
  let two := combine (close q 0 (TransferStates.star q (p+1))) outside
  let r : ℤ := vertices rings
  let A : ℤ[X] := (C q+X)^p
  let E := outside.polynomial
  let B := A*E
  let J := deficit q r E
  have castSize : (n : ℤ) = (p : ℤ)+3+r := by dsimp only [r]; exact_mod_cast size
  have qGe : 3 ≤ q := by dsimp [q]; omega
  have nEq : (n : ℤ) = q+1 := by dsimp [q]; ring
  have apos : ∀ i, 0 ≤ A.coeff i := coeffs_pow_nonneg (coeffs_linear_nonneg (by omega)) p
  have epos : ∀ i, 0 ≤ E.coeff i := by
    dsimp only [E,outside]
    rw [product_polynomial]
    exact (cycleProduct_positive q (by omega) rings).1
  have jpos : ∀ i, 0 ≤ J.coeff i := nonnegative q qGe rings
  have dsigned := signed q qGe rings
  change J.coeff 0 = 0 ∧ 0 ≤ outside.trapped+J.coeff 1 at dsigned
  have a0 : A.coeff 0 = q^p := by simp [A,coeff_zero_eq_eval_zero]
  have a1 : A.coeff 1 = leafMass q p := by
    apply mul_left_cancel₀ (show q ≠ 0 by omega)
    have step := step_identity q p 0
    change q*((0+1 : ℕ) : ℤ)*A.coeff (0+1) + (0 : ℤ)*A.coeff 0 = (p : ℤ)*A.coeff 0 at step
    simp only [zero_add,Nat.cast_one,mul_one,zero_mul,add_zero,a0] at step
    rw [step,leafMass_mul]
  have e1 : (n : ℤ)*E.coeff 1 = r*E.coeff 0 := by
    have equal := dsigned.1
    simp only [J,deficit,coeff_sub,coeff_C_mul,coeff_derivative,zero_add,Nat.cast_zero,mul_one] at equal
    rw [nEq]
    linarith only [equal]
  have first : (n : ℤ)*B.coeff 1 = (q^p*((p : ℤ)+r)+leafMass q p)*E.coeff 0 := by
    dsimp only [B]
    rw [mul_coeff_one,a0,a1]
    have h := leafMass_mul q p
    rw [nEq] at e1 ⊢
    nlinarith only [congrArg (fun x : ℤ => x*E.coeff 0) h,
      congrArg (fun x : ℤ => q^p*x) e1]
  have difference : three.polynomial-two.polynomial =
      C (n : ℤ)*((1+X)*B-X*derivative B)-X*(A*J) := by
    change (close q 1 (TransferStates.star q p)).polynomial*E-
      (close q 0 (TransferStates.star q (p+1))).polynomial*E = _
    rw [← sub_mul,local_delta q p r (by omega),nEq]
    simp only [B,J,deficit,A,derivative_mul]
    ring
  have correctionBound : correction n (three.polynomial-two.polynomial) ≤
      (n : ℤ)*B.coeff 1-q^p*J.coeff 1 := by
    rw [difference,correction_sub,correction_constant,correction_derivative]
    have missing : 0 ≤ (n.factorial : ℤ)*B.coeff (n+1) := by
      exact mul_nonneg (by positivity) (coeffs_mul_nonneg apos epos _)
    have bound := shifted_payment n (by omega) apos jpos
    rw [a0] at bound
    nlinarith only [bound,mul_nonneg (show 0 ≤ (n : ℤ) by positivity) missing]
  have base := shortening_baseline q (by omega) 0 p (vertices rings) (by
    push_cast
    omega) outside
  change baseline q two-baseline q three = _ at base
  simp only [epsilon,show (1:ℕ)%2 ≠ 0 by decide,if_false,Nat.cast_add] at base
  rw [← nEq] at base
  have trapComp := mul_nonneg (pow_nonneg (show 0 ≤ q by omega) p) dsigned.2
  change score n two ≤ score n three
  change baseline q two - (n : ℤ)*correction n two.polynomial ≤
    baseline q three - (n : ℤ)*correction n three.polynomial
  rw [correction_sub,first] at correctionBound
  have weighted := mul_le_mul_of_nonneg_left correctionBound (show 0 ≤ (n : ℤ) by positivity)
  have weightedTrap := mul_nonneg (show 0 ≤ (n : ℤ) by positivity) trapComp
  change baseline q two-baseline q three =
    -1*(n : ℤ)*((q^p*((p : ℤ)+r)+leafMass q p)*E.coeff 0+q^p*outside.trapped) at base
  nlinarith only [weighted,weightedTrap,base]

end TriangleExterior

-- TriangleReduction
namespace TriangleReduction

open DigonPair ExternalRingBounds ExtremalEndpoints PureRingFactors ShorteningScore TailScoreBridge
  TransferStates TriangleExterior

private theorem combine_comm (x y : Contribution) : combine x y=combine y x := by
  cases x
  cases y
  simp only [combine,Contribution.mk.injEq]
  constructor <;> ring

private theorem combine_assoc (x y z : Contribution) :
    combine (combine x y) z=combine x (combine y z) := by
  cases x
  cases y
  cases z
  simp only [combine,Contribution.mk.injEq,Polynomial.mul_coeff_zero]
  constructor <;> ring

private theorem combine_empty (q : ℤ) (x : Contribution) : combine x (product q [])=x := by
  cases x
  simp [combine,product]

private theorem bare_hub (q : ℤ) (l : ℕ) :
    close q l (TransferStates.star q 0)=close q l unitRoot := rfl

private theorem select_ring (q : ℤ) {rings : List ℕ} {l : ℕ} (mem : l ∈ rings) :
    ∃ rest, vertices rings=l+2+vertices rest ∧
      product q rings=combine (close q l unitRoot) (product q rest) := by
  induction rings with
  | nil => simp at mem
  | cons first rest ih =>
    rcases List.mem_cons.mp mem with same | inside
    · subst first
      exact ⟨rest,rfl,rfl⟩
    · obtain ⟨tail,size,eq⟩ := ih inside
      refine ⟨first::tail,?_,?_⟩
      · change first+2+vertices rest=l+2+(first+2+vertices tail)
        omega
      · change combine (close q first unitRoot) (product q rest) =
          combine (close q l unitRoot) (combine (close q first unitRoot) (product q tail))
        rw [eq,← combine_assoc,combine_comm (close q first unitRoot) (close q l unitRoot),combine_assoc]

private theorem shorten_to_triangle (n : ℕ) (hn : 5 ≤ n) (rings : List ℕ) (j p : ℕ)
    (size : n=p+j+3+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    let E := product q rings
    score n (combine (close q (j+1) (TransferStates.star q p)) E) ≤
      score n (combine (close q 1 (TransferStates.star q (p+j))) E) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    intro q E
    have s₁ := shortens n p j hn rings (by omega)
    have s₂ := ih (p+1) (by omega)
    exact s₁.trans (by simpa only [show p+1+j=p+(j+1) by omega] using s₂)

set_option maxHeartbeats 1000000 in
theorem reaches_triangle (n : ℕ) (hn : 5 ≤ n) (p l : ℕ) (rings : List ℕ)
    (size : n=p+l+2+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    ∃ leafCount other, n=leafCount+3+vertices other ∧
      score n (combine (close q l (TransferStates.star q p)) (product q rings)) ≤
        score n (combine (close q 1 (TransferStates.star q leafCount)) (product q other)) := by
  intro q
  cases l with
  | succ j => exact ⟨p+j,rings,by omega,shorten_to_triangle n hn rings j p (by omega)⟩
  | zero =>
    cases p with
    | succ p =>
      exact ⟨p,rings,by omega,triangle_dominates n p (by omega) rings (by omega)⟩
    | zero =>
      by_cases any : ∃ l ∈ rings, 0 < l
      · obtain ⟨l,member,pos⟩ := any
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        obtain ⟨tail,tailSize,found⟩ := select_ring q member
        have extSize : vertices (0::tail)=2+vertices tail := rfl
        have newSize : n=j+3+vertices (0::tail) := by rw [extSize]; omega
        refine ⟨j,0::tail,newSize,?_⟩
        let a := close q 0 unitRoot
        let b := close q (j+1) unitRoot
        let c := product q tail
        have commuted : combine a (combine b c)=combine b (combine a c) := calc
          _ = combine (combine a b) c := (combine_assoc a b c).symm
          _ = combine (combine b a) c := congrArg (fun v => combine v c) (combine_comm a b)
          _ = _ := combine_assoc b a c
        have rearrange : combine (close q 0 (TransferStates.star q 0)) (product q rings)=
            combine (close q (j+1) (TransferStates.star q 0)) (product q (0::tail)) := by
          change combine a (product q rings)=combine b (combine a c)
          rw [found]
          exact commuted
        rw [rearrange]
        have s := shorten_to_triangle n hn (0::tail) j 0 (by simpa only [Nat.zero_add] using newSize)
        simpa only [Nat.zero_add] using s
      · cases rings with
        | nil => simp [vertices] at size; omega
        | cons m rest =>
          have m0 : m=0 := by
            by_contra hm
            exact any ⟨m,List.mem_cons_self,by omega⟩
          subst m
          have sz : n=4+vertices rest := by
            change n=0+0+2+(0+2+vertices rest) at size
            omega
          refine ⟨1,rest,by omega,?_⟩
          rw [bare_hub,product,← combine_assoc]
          exact pair_improves n hn rest sz

def Absorbs (n : ℕ) : Prop :=
  let q : ℤ := (n : ℤ)-1
  ∀ (p l : ℕ) (rest : List ℕ), n=p+3+(l+2)+vertices rest →
    score n (combine (close q 1 (TransferStates.star q p)) (product q (l::rest))) ≤
      score n (combine (close q 1 (TransferStates.star q (p+l+2))) (product q rest))

theorem consume_exterior (n : ℕ) (takes : Absorbs n) (p : ℕ) (rings : List ℕ)
    (size : n=p+3+vertices rings) :
    let q : ℤ := (n : ℤ)-1
    score n (combine (close q 1 (TransferStates.star q p)) (product q rings)) ≤
      score n (close q 1 (TransferStates.star q (n-3))) := by
  intro q
  induction rings generalizing p with
  | nil =>
    have h0 : vertices []=0 := rfl
    have eq : p=n-3 := by omega
    simp only [combine_empty,eq,le_refl]
  | cons l rest ih =>
    change n=p+3+(l+2+vertices rest) at size
    exact (takes p l rest (by omega)).trans (ih (p+l+2) (by omega))

theorem equality_from_absorption (n : ℕ) (hn : 2 < n) (takes : 5 ≤ n → Absorbs n) :
    OMA.S_oeis_a359628.T n (n-2) = OMA.S_oeis_a359628.A000435 (n-1)*(n-2) := by
  by_cases small : n ≤ 4
  · exact A359628ElementaryBound.main_three_four hn small
  apply le_antisymm _ (CoreCount.lower_bound hn)
  obtain ⟨p,l,rings,hsize,score⟩ := ConcentratedFormula.normalize_maximum hn
  obtain ⟨leaves,rest,size,comp⟩ := reaches_triangle n (by omega) p l rings hsize
  have endBound := consume_exterior n (takes (by omega)) leaves rest size
  have reference := triangle_reference n hn
  have final := comp.trans (endBound.trans (le_of_eq reference))
  rw [← score] at final
  apply le_of_mul_le_mul_left _ (show 0 < n by omega)
  exact_mod_cast final

end TriangleReduction

-- SmallAbsorption
namespace SmallAbsorption

open Polynomial AbsorptionScore ExternalRingBounds PureRingFactors SurgeryConstants TailPolynomials
  TailScoreBridge TransferStates TriangleAbsorption TriangleReduction

private theorem raw_five : raw 4 0 0 =
    monomial 0 (-65)+monomial 1 (-65)+monomial 2 (-13)+monomial 3 1 := by
  simp only [raw_expansion,triangle_empty,bareCycle,paths,epsilon,← C_mul_X_pow_eq_monomial]
  norm_num
  ring

private theorem raw_six_pair : raw 5 1 0 =
    monomial 0 (-630)+monomial 1 (-630)+monomial 2 (-135)+monomial 3 6+monomial 4 3 := by
  rw [raw_expansion,triangle_succ 5 0]
  simp only [bareCycle,paths,epsilon,← C_mul_X_pow_eq_monomial]
  norm_num
  ring

private theorem raw_six_triple : raw 5 0 1 =
    monomial 0 126+monomial 1 126+monomial 2 108+monomial 3 46+monomial 4 6 := by
  simp only [raw_expansion,triangle_empty,bareCycle,paths,epsilon,← C_mul_X_pow_eq_monomial]
  norm_num
  ring

private theorem five : score 5 (combine (close 4 1 (TransferStates.star 4 0)) (product 4 [0])) ≤
    score 5 (combine (close 4 1 (TransferStates.star 4 2)) (product 4 [])) := by
  apply sub_nonneg.mp
  have h := score_difference 5 0 0 (by decide) []
  norm_num at h
  change _ = epsilon 0*(((4-2)*(triangle 4 0).coeff 0+
      (close 4 1 (TransferStates.star 4 0)).trapped)*(1 : ℤ[X]).coeff 0+
      (triangle 4 0).coeff 0*0)+2*4^1*(1 : ℤ[X]).coeff 0+5*correction 5 (raw 4 0 0*1) at h
  rw [h,triangle_zero 4 (by decide),hub_trapped,raw_five]
  norm_num [epsilon,leafMass,rootWeight,correction,Finset.sum_range_succ,coeff_add,coeff_monomial]

private theorem six_pair : score 6 (combine (close 5 1 (TransferStates.star 5 1)) (product 5 [0])) ≤
    score 6 (combine (close 5 1 (TransferStates.star 5 3)) (product 5 [])) := by
  apply sub_nonneg.mp
  have h := score_difference 6 1 0 (by decide) []
  norm_num at h
  change _ = epsilon 0*(((5-2)*(triangle 5 1).coeff 0+
      (close 5 1 (TransferStates.star 5 1)).trapped)*(1 : ℤ[X]).coeff 0+
      (triangle 5 1).coeff 0*0)+2*5^2*(1 : ℤ[X]).coeff 0+6*correction 6 (raw 5 1 0*1) at h
  rw [h,triangle_zero 5 (by decide),hub_trapped,raw_six_pair]
  norm_num [epsilon,leafMass,rootWeight,correction,Finset.sum_range_succ,coeff_add,coeff_monomial]

private theorem six_triple : score 6 (combine (close 5 1 (TransferStates.star 5 0)) (product 5 [1])) ≤
    score 6 (combine (close 5 1 (TransferStates.star 5 3)) (product 5 [])) := by
  apply sub_nonneg.mp
  have h := score_difference 6 0 1 (by decide) []
  norm_num at h
  change _ = epsilon 1*(((5-3)*(triangle 5 0).coeff 0+
      (close 5 1 (TransferStates.star 5 0)).trapped)*(1 : ℤ[X]).coeff 0+
      (triangle 5 0).coeff 0*0)+3*5^2*(1 : ℤ[X]).coeff 0+6*correction 6 (raw 5 0 1*1) at h
  rw [h,triangle_zero 5 (by decide),hub_trapped,raw_six_triple]
  norm_num [epsilon,leafMass,rootWeight,correction,Finset.sum_range_succ,coeff_add,coeff_monomial]

theorem absorbs (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 6) : Absorbs n := by
  intro p l rest size
  have nil : rest=[] := by
    cases rest with
    | nil => rfl
    | cons a b => change n=p+3+(l+2)+(a+2+vertices b) at size; omega
  subst rest
  have dim : n=p+l+5 := by change n=p+3+(l+2)+0 at size; omega
  have cases : (n=5 ∧ p=0 ∧ l=0) ∨ (n=6 ∧ p=1 ∧ l=0) ∨ (n=6 ∧ p=0 ∧ l=1) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact five
  · exact six_pair
  · exact six_triple

end SmallAbsorption

-- SolutionMain
theorem TriangleAbsorption.absorbs_all (n : ℕ) (lower : 5 ≤ n) : TriangleReduction.Absorbs n := by
  by_cases large : 7 ≤ n
  · intro p l rest size
    cases l with
    | zero => exact AbsorbPair.improves n p large rest (by omega)
    | succ l => exact AbsorbLong.improves n p (l+1) large (by omega) rest size
  · exact SmallAbsorption.absorbs n lower (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a359628.main := by
  intro n hn
  exact TriangleReduction.equality_from_absorption n hn (TriangleAbsorption.absorbs_all n)
